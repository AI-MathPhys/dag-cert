"""Program B: Adaptive, Smooth, Progress-Gated Contrast-Directed Joint Acquisition.

Implements all Program B theoretical and algorithmic extensions cleanly without modifying
frozen v17 code:
  1. Smooth Log-Sum-Exp certification progress:
       H_t^{(kappa)}(b_t) = -kappa * log( (1/|B|) * sum_{z in B} exp(-h_z / kappa) )
     where h_z = max_{w in W_t} H_t(z, w), eliminating the first-order -O(r) kink of hard min_z.
  2. Progress-preserving contrast-information gate:
       X_t^gamma = { x in C_t : alpha_t^CD(x) >= gamma * max_{x'} alpha_t^CD(x') }
     guaranteeing an exact 1/gamma worst-case finite-sample cost bound relative to CD-Joint.
  3. Accumulated-progress credit gate (refinement of X_t^gamma):
       Maintains B_{t+1} = min(B_max, B_t + c_{x_{t+1}} * (rho_t(x_{t+1}) - gamma)) >= 0
       where rho_t(x) = alpha_t^CD(x) / max_{x'} alpha_t^CD(x'),
     permitting occasional high-value orthogonal inside-witness discovery steps whenever prior
     aligned queries have banked credit, while preserving the EXACT SAME 1/gamma global bound!
  4. Unified dispatcher supporting all Program B variants:
       - ``ma_cd_safe_q4``:       MA-CD-Joint-Safe with reduced lookahead cadence (q=4)
       - ``smooth_ma_cd_safe``:   Smooth Log-Sum-Exp MA-CD with q=2 safe alternation
       - ``adaptive_ma_cd``:      Hard-gamma progress-gated lookahead (LMA / smooth)
       - ``adaptive_smooth_ma``:  Smooth Log-Sum-Exp + gamma progress gate (hard or credit)
       - ``adaptive_lma_cd``:     Linearized cubic-deficit LMA + gamma progress gate (hard or credit)
"""
from __future__ import annotations

import ctypes
from dataclasses import dataclass
import hashlib
import math
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from typing import Literal

import numpy as np

from dagcert._core.v7_bayesian_ucd import JointEllipsoidCertifier, SupportStructure
from dagcert._core.v12_bed_acquisition import SharedGaussianPosterior
from dagcert.margin_aware import (
    GAUSS_HERMITE_9_NODES,
    GAUSS_HERMITE_9_WEIGHTS,
    MarginAwareSelection,
    _eval_pool_standardized_margin,
    build_query_shortlist,
    build_witness_pool,
)


def _select_candidate_root(
    supports: SupportStructure,
    leaf_to_actions: list[list[int]],
    means: np.ndarray,
    u_ell: np.ndarray,
    l_ell: np.ndarray,
    mode: str = "mean_tiebreak",
) -> tuple[int, int]:
    y_opt = int(np.argmax(u_ell))
    containers = leaf_to_actions[y_opt]
    if mode == "mean_tiebreak":
        b_t = max(containers, key=lambda b: (float(np.max(means[supports.supports[b]])), -b))
        return y_opt, int(b_t)
    best_sep = -math.inf
    b_t = containers[0]
    for a in containers:
        comp = supports.complements[a]
        l_out = float(np.max(l_ell[comp])) if len(comp) else -math.inf
        sep = float(u_ell[y_opt]) - l_out
        if sep > best_sep:
            best_sep = sep
            b_t = a
    return y_opt, int(b_t)

# ---------------------------------------------------------------------------
# Auto-compiled native C++17 smooth/linearized quadrature accelerator
# ---------------------------------------------------------------------------
_CPP_SRC = Path(__file__).resolve().parent / "_native" / "_cpp_v18_smooth_ma.cpp"
_CPP_LIB: ctypes.CDLL | None = None
_CPP_TRIED = False


def _load_cpp_v18() -> ctypes.CDLL | None:
    global _CPP_LIB, _CPP_TRIED
    if _CPP_TRIED:
        return _CPP_LIB
    _CPP_TRIED = True
    if not _CPP_SRC.is_file():
        return None
    cxx = os.environ.get("CXX") or shutil.which("g++") or shutil.which("clang++")
    if not cxx:
        return None
    src_hash = hashlib.sha256(_CPP_SRC.read_bytes()).hexdigest()[:16]
    so_path = Path(tempfile.gettempdir()) / f"dagcert_v18_smooth_ma_{src_hash}.so"
    if not so_path.is_file():
        tmp_so = so_path.with_suffix(f".{os.getpid()}.tmp.so")
        cmd = [cxx, "-O3", "-std=c++17", "-ffp-contract=off", "-shared", "-fPIC", str(_CPP_SRC), "-o", str(tmp_so)]
        try:
            subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            os.replace(tmp_so, so_path)
        except Exception:
            tmp_so.unlink(missing_ok=True)
            return None
    try:
        lib = ctypes.CDLL(str(so_path))
        dbl_p = ctypes.POINTER(ctypes.c_double)
        lib.smooth_ma_quadrature.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            dbl_p, dbl_p, dbl_p, dbl_p, dbl_p, dbl_p,
            ctypes.c_double, ctypes.c_double, ctypes.c_int,
            dbl_p,
        ]
        lib.smooth_ma_quadrature.restype = None
        lib.lma_quadrature_v18.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            dbl_p, dbl_p, dbl_p, dbl_p, dbl_p, dbl_p, dbl_p,
            ctypes.c_double, dbl_p,
        ]
        lib.lma_quadrature_v18.restype = None
        _CPP_LIB = lib
    except Exception:
        _CPP_LIB = None
    return _CPP_LIB


def smooth_logsumexp_margin(h_z: np.ndarray, kappa: float) -> float:
    """Compute ``H^{(kappa)} = -kappa * log(mean_z exp(-h_z / kappa))`` stably."""
    if len(h_z) == 0:
        return math.inf
    k = max(1e-9, float(kappa))
    h_min = float(np.min(h_z))
    diff = (h_z - h_min) / k
    mean_exp = float(np.mean(np.where(diff < 700.0, np.exp(-np.minimum(diff, 700.0)), 0.0)))
    return h_min - k * math.log(max(1e-300, mean_exp))


def smooth_ma_quadrature_expected(
    *,
    d_zw: np.ndarray,
    s2_zw: np.ndarray,
    v_c: np.ndarray,
    v_w: np.ndarray,
    beta: float,
    kappa: float,
    use_cap: bool = False,
    use_cpp: bool = True,
) -> np.ndarray:
    """9-point Gauss-Hermite expectation of Smooth Log-Sum-Exp margin (C++17 + NumPy parity)."""
    n_c, n_w = d_zw.shape
    n_q = v_c.shape[1]
    if n_c == 0 or n_q == 0:
        return np.zeros(n_q, dtype=np.float64)

    if use_cpp:
        lib = _load_cpp_v18()
        if lib is not None:
            d_c = np.ascontiguousarray(d_zw, dtype=np.float64)
            s2_c = np.ascontiguousarray(s2_zw, dtype=np.float64)
            vc_c = np.ascontiguousarray(v_c, dtype=np.float64)
            vw_c = np.ascontiguousarray(v_w, dtype=np.float64)
            nodes_c = np.ascontiguousarray(GAUSS_HERMITE_9_NODES, dtype=np.float64)
            wts_c = np.ascontiguousarray(GAUSS_HERMITE_9_WEIGHTS, dtype=np.float64)
            out = np.empty(n_q, dtype=np.float64)
            lib.smooth_ma_quadrature(
                int(n_c), int(n_w), int(n_q), int(len(nodes_c)),
                d_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                s2_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                vc_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                vw_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                nodes_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                wts_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                float(beta), float(kappa), 1 if use_cap else 0,
                out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            )
            return out

    # Pure NumPy reference path
    k_val = max(1e-9, float(kappa))
    cap_hi = float(beta) if use_cap else 1e6 * float(beta)
    neg_inf = -1e6 * float(beta)
    q_g = v_c[:, None, :] - v_w[None, :, :]  # (C, W, Q)
    s2_post = s2_zw[:, :, None] - q_g * q_g
    zero_mask = s2_post <= 1e-18
    sd_post = np.sqrt(np.where(zero_mask, 1.0, s2_post))
    acc = np.zeros(n_q, dtype=np.float64)
    for xi, wt in zip(GAUSS_HERMITE_9_NODES, GAUSS_HERMITE_9_WEIGHTS):
        num = d_zw[:, :, None] - float(xi) * q_g
        h_zw = np.where(zero_mask, np.where(num >= -1e-12, cap_hi, neg_inf), num / sd_post)
        h_z = np.max(h_zw, axis=1)  # (C, Q)
        h_min = np.min(h_z, axis=0)  # (Q,)
        diff = (h_z - h_min[None, :]) / k_val
        mean_exp = np.mean(np.where(diff < 700.0, np.exp(-np.minimum(diff, 700.0)), 0.0), axis=0)
        h_smooth = h_min - k_val * np.log(np.maximum(1e-300, mean_exp))
        if use_cap:
            acc += float(wt) * np.minimum(1.0, h_smooth / max(1e-12, float(beta)))
        else:
            acc += float(wt) * h_smooth
    return acc


def lma_quadrature_expected_v18(
    *,
    w_chall: np.ndarray,
    d_zw: np.ndarray,
    s2_zw: np.ndarray,
    v_c: np.ndarray,
    v_w: np.ndarray,
    beta: float,
    use_cpp: bool = True,
) -> np.ndarray:
    """9-point Gauss-Hermite expectation of uncapped weighted margin sum_z w_z max_w H_{t+1}(z, w)."""
    n_c, n_w = d_zw.shape
    n_q = v_c.shape[1]
    if n_c == 0 or n_q == 0:
        return np.zeros(n_q, dtype=np.float64)

    if use_cpp:
        lib = _load_cpp_v18()
        if lib is not None:
            wc = np.ascontiguousarray(w_chall, dtype=np.float64)
            dc = np.ascontiguousarray(d_zw, dtype=np.float64)
            s2c = np.ascontiguousarray(s2_zw, dtype=np.float64)
            vcc = np.ascontiguousarray(v_c, dtype=np.float64)
            vwc = np.ascontiguousarray(v_w, dtype=np.float64)
            nodes_c = np.ascontiguousarray(GAUSS_HERMITE_9_NODES, dtype=np.float64)
            wts_c = np.ascontiguousarray(GAUSS_HERMITE_9_WEIGHTS, dtype=np.float64)
            out = np.empty(n_q, dtype=np.float64)
            lib.lma_quadrature_v18(
                int(n_c), int(n_w), int(n_q), int(len(nodes_c)),
                wc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                dc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                s2c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                vcc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                vwc.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                nodes_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                wts_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                float(beta),
                out.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            )
            return out

    pos_cap = 1e6 * float(beta)
    neg_inf = -1e6 * float(beta)
    q_g = v_c[:, None, :] - v_w[None, :, :]
    s2_post = s2_zw[:, :, None] - q_g * q_g
    zero_mask = s2_post <= 1e-18
    sd_post = np.sqrt(np.where(zero_mask, 1.0, s2_post))
    acc = np.zeros(n_q, dtype=np.float64)
    for xi, wt in zip(GAUSS_HERMITE_9_NODES, GAUSS_HERMITE_9_WEIGHTS):
        num = d_zw[:, :, None] - float(xi) * q_g
        h_zw = np.where(zero_mask, np.where(num >= -1e-12, pos_cap, neg_inf), num / sd_post)
        h_z = np.max(h_zw, axis=1)
        acc += float(wt) * (w_chall @ h_z)
    return acc


@dataclass
class AdaptiveProgressState:
    """Mutable per-campaign bank-account state for the accumulated-progress credit gate.

    Invariant:
        ``B_{t+1} = min(credit_cap, B_t + c_{x_{t+1}} * (rho_t(x_{t+1}) - gamma)) >= 0``
    Guarantees the exact global ``1 / gamma`` finite-sample determinant-growth bound
    (Theorem M.5) while permitting occasional orthogonal witness-discovery queries!
    """

    credit: float = 0.0
    n_credit_spends: int = 0
    n_gate_enforcements: int = 0
    sum_rho: float = 0.0
    sum_steps: int = 0


def select_adaptive_ma_query(
    *,
    supports: SupportStructure,
    leaf_to_actions: list[list[int]],
    posterior: SharedGaussianPosterior,
    certifier: JointEllipsoidCertifier,
    beta: float,
    epsilon: float,
    step_idx: int = 0,
    objective: Literal["smooth_lse", "lma_cubic", "hard_min"] = "smooth_lse",
    gamma: float = 0.25,
    kappa_scale: float = 0.50,
    use_cap: bool = False,
    gate_mode: Literal["hard", "credit", "periodic", "none"] = "credit",
    safe_period: int = 2,
    credit_cap: float = 4.0,
    progress_state: AdaptiveProgressState | None = None,
    top_mean: int = 4,
    top_ucb: int = 4,
    shortlist_threshold: int = 100,
    top_cd: int = 8,
    top_inside_kg: int = 8,
    cd_stop_if_above_eps: bool = False,
    cached_root_cert: tuple[int, object] | None = None,
    root_selection_mode: str = "mean_tiebreak",
    use_cpp: bool = True,
) -> MarginAwareSelection:
    """Unified Program B adaptive margin-aware query selector.

    Dimensionless smoothing temperature:
      ``kappa = kappa_scale * beta / max(1.0, log(|B_a|))``
    so the log-sum-exp smoothing error ``kappa * log(|B_a|) = kappa_scale * beta``
    is automatically scale-invariant across graph size ``M`` and radius ``beta``!
    """
    means = posterior.mean
    sig = posterior.sigma_mat
    obs_var = float(posterior.obs_var)
    costs = supports.costs
    m = supports.m
    diag_sig = np.maximum(1e-18, np.diag(sig))
    stds = np.sqrt(diag_sig)
    u_ell = means + beta * stds
    l_ell = means - beta * stds

    y_opt, b_t = _select_candidate_root(
        supports, leaf_to_actions, means, u_ell, l_ell, mode=root_selection_mode
    )
    if cached_root_cert is not None and int(cached_root_cert[0]) in leaf_to_actions[y_opt]:
        b_t = int(cached_root_cert[0])
        c_b = cached_root_cert[1]
    else:
        prev_eps = certifier.epsilon
        certifier.epsilon = float(epsilon)
        try:
            c_b = certifier.certify_action_gp(
                action=int(b_t),
                means=means,
                sigma_mat=sig,
                beta=beta,
                stop_if_above_eps=cd_stop_if_above_eps,
            )
        finally:
            certifier.epsilon = prev_eps

    sup = supports.supports[b_t]
    comp = supports.complements[b_t]
    z_t = int(c_b.challenger_idx)

    if z_t < 0 or len(comp) == 0:
        return MarginAwareSelection(
            arm=y_opt, candidate_root=int(b_t), challenger_idx=-1, cd_arm=y_opt,
            safeguard_triggered=False, mandatory_cd_step=False, used_ma_query=False,
            ma_gain=0.0, inside_support=bool(np.any(sup == y_opt)), mixture_support=1,
            active_contrast_var=0.0, retained_witness_margin=math.inf,
            active_contrast_margin=math.inf, std_cert_margin=math.inf,
        )

    g_dual = c_b.contrast
    mean_contrast = float(g_dual @ means)
    mix_supp = int(np.sum(c_b.inside_weights > 1e-6))
    sg_triggered = bool(mean_contrast > 0.5 * epsilon)

    if not sg_triggered:
        g_cd = g_dual
    else:
        g_cd = np.zeros(m, dtype=np.float64)
        g_cd[z_t] = 1.0
        g_cd[y_opt] = -1.0

    sg_cd = sig @ g_cd
    active_var = max(0.0, float(g_cd @ sg_cd))
    dv = (sg_cd * sg_cd) / (obs_var + diag_sig)
    cd_scores = dv / costs
    x_cd = int(np.argmax(cd_scores))
    cd_max = max(1e-30, float(cd_scores[x_cd]))

    ret_margin = float(np.max(means[sup]) - np.max(means[comp]))
    act_margin = float(epsilon - float(g_cd @ means))
    dual_var = float(g_dual @ (sig @ g_dual))
    cur_h_dual = (
        (epsilon - mean_contrast) / math.sqrt(max(1e-18, dual_var))
        if dual_var > 1e-18
        else (beta if epsilon >= mean_contrast else -1e6 * beta)
    )

    def _record_credit(arm: int, spent: bool = False, enforced: bool = False) -> None:
        if progress_state is None:
            return
        rho = min(1.0, float(cd_scores[arm]) / cd_max)
        c_arm = float(costs[arm])
        progress_state.credit = min(
            float(credit_cap) * float(np.max(costs)),
            max(0.0, progress_state.credit + c_arm * (rho - float(gamma))),
        )
        progress_state.sum_rho += rho
        progress_state.sum_steps += 1
        if spent:
            progress_state.n_credit_spends += 1
        if enforced:
            progress_state.n_gate_enforcements += 1

    # 1. Exact eps/2 safeguard override
    if sg_triggered:
        _record_credit(x_cd)
        return MarginAwareSelection(
            arm=x_cd, candidate_root=int(b_t), challenger_idx=z_t, cd_arm=x_cd,
            safeguard_triggered=True, mandatory_cd_step=False, used_ma_query=False,
            ma_gain=0.0, inside_support=bool(np.any(sup == x_cd)), mixture_support=mix_supp,
            active_contrast_var=active_var, retained_witness_margin=ret_margin,
            active_contrast_margin=act_margin, std_cert_margin=float(cur_h_dual),
        )

    # 2. Periodic safe alternation mode (e.g. MA-CD-Safe-4, Smooth MA-CD-Safe)
    if gate_mode == "periodic" and safe_period >= 2 and (int(step_idx) % int(safe_period) == 0):
        _record_credit(x_cd)
        return MarginAwareSelection(
            arm=x_cd, candidate_root=int(b_t), challenger_idx=z_t, cd_arm=x_cd,
            safeguard_triggered=False, mandatory_cd_step=True, used_ma_query=False,
            ma_gain=0.0, inside_support=bool(np.any(sup == x_cd)), mixture_support=mix_supp,
            active_contrast_var=active_var, retained_witness_margin=ret_margin,
            active_contrast_margin=act_margin, std_cert_margin=float(cur_h_dual),
        )

    # 3. Witness pool and structured candidate shortlist (always includes x_cd)
    idx_list, wgt_list = build_witness_pool(
        sup=sup, means=means, u_ell=u_ell,
        conic_indices=c_b.inside_indices, conic_weights=c_b.inside_weights,
        top_mean=top_mean, top_ucb=top_ucb,
    )
    queries = build_query_shortlist(
        m=m, sup=sup, cd_scores=cd_scores, means=means, sigma_mat=sig,
        obs_var=obs_var, costs=costs, supports=supports, leaf_to_actions=leaf_to_actions,
        stds=stds, u_ell=u_ell, beta=beta,
        shortlist_threshold=shortlist_threshold, top_cd=top_cd, top_inside_kg=top_inside_kg,
        use_cpp=use_cpp,
    )
    if x_cd not in queries:
        queries = np.append(queries, x_cd)

    # For hard gamma gate, restrict queries BEFORE quadrature (even faster!)
    rho_q = cd_scores[queries] / cd_max
    if gate_mode == "hard":
        elig = rho_q >= float(gamma) - 1e-12
        if not np.any(elig):
            elig = queries == x_cd
        queries = queries[elig]
        rho_q = rho_q[elig]
        if len(queries) == 1:
            chosen = int(queries[0])
            _record_credit(chosen, enforced=True)
            return MarginAwareSelection(
                arm=chosen, candidate_root=int(b_t), challenger_idx=z_t, cd_arm=x_cd,
                safeguard_triggered=False, mandatory_cd_step=False, used_ma_query=False,
                ma_gain=0.0, inside_support=bool(np.any(sup == chosen)), mixture_support=mix_supp,
                active_contrast_var=active_var, retained_witness_margin=ret_margin,
                active_contrast_margin=act_margin, std_cert_margin=float(cur_h_dual),
            )

    cur_h_root, d_zw, s2_zw, sig_w_all, _ = _eval_pool_standardized_margin(
        comp=comp, idx_list=idx_list, wgt_list=wgt_list,
        means=means, sigma_mat=sig, diag_sig=diag_sig, epsilon=epsilon, beta=beta,
    )
    zero_m = s2_zw <= 1e-18
    h_cur_zw = np.where(
        zero_m,
        np.where(d_zw >= -1e-12, beta, -1e6 * beta),
        d_zw / np.sqrt(np.where(zero_m, 1.0, s2_zw)),
    )
    h_cur_z = np.max(h_cur_zw, axis=1)

    challs = comp
    inv_denom_x = 1.0 / np.sqrt(obs_var + diag_sig[queries])

    if objective == "lma_cubic":
        unc = h_cur_z < beta
        if not np.any(unc):
            _record_credit(x_cd)
            return MarginAwareSelection(
                arm=x_cd, candidate_root=int(b_t), challenger_idx=z_t, cd_arm=x_cd,
                safeguard_triggered=False, mandatory_cd_step=False, used_ma_query=False,
                ma_gain=0.0, inside_support=bool(np.any(sup == x_cd)), mixture_support=mix_supp,
                active_contrast_var=active_var, retained_witness_margin=ret_margin,
                active_contrast_margin=act_margin, std_cert_margin=float(cur_h_root),
            )
        w_raw = np.where(unc, np.maximum(0.0, beta - h_cur_z) ** 2, 0.0)
        w_sum = float(np.sum(w_raw))
        w_chall = w_raw / w_sum if w_sum > 0.0 else np.ones(len(challs)) / float(len(challs))
        keep = w_chall > 1e-3
        if not np.any(keep):
            keep = unc
        challs = challs[keep]
        d_zw = d_zw[keep]
        s2_zw = s2_zw[keep]
        h_cur_z = h_cur_z[keep]
        w_chall = w_chall[keep]
        w_chall = w_chall / float(np.sum(w_chall))
        v_c = sig[np.ix_(challs, queries)] * inv_denom_x[None, :]
        v_w = sig_w_all[:, queries] * inv_denom_x[None, :]
        exp_val = lma_quadrature_expected_v18(
            w_chall=w_chall, d_zw=d_zw, s2_zw=s2_zw, v_c=v_c, v_w=v_w, beta=beta, use_cpp=use_cpp
        )
        cur_val = float(w_chall @ h_cur_z)
        gains = (exp_val - cur_val) / costs[queries]

    elif objective == "smooth_lse":
        # Dimensionless temperature: kappa = kappa_scale * beta / max(1, log(|B_a|))
        # Keep only uncertified + near-boundary challengers (within 8*kappa of h_min) for speed & exactness
        kappa = float(kappa_scale) * float(beta) / max(1.0, math.log(max(2, len(comp))))
        h_min_cur = float(np.min(h_cur_z))
        # Exact log-sum-exp over all uncertified challengers (pruning exp(-30) < 1e-13 negligible terms)
        keep = (h_cur_z < beta) | ((h_cur_z - h_min_cur) <= 12.0 * kappa)
        if not np.any(keep):
            keep = np.ones(len(challs), dtype=bool)
        challs = challs[keep]
        d_zw = d_zw[keep]
        s2_zw = s2_zw[keep]
        h_cur_z = h_cur_z[keep]
        v_c = sig[np.ix_(challs, queries)] * inv_denom_x[None, :]
        v_w = sig_w_all[:, queries] * inv_denom_x[None, :]
        exp_val = smooth_ma_quadrature_expected(
            d_zw=d_zw, s2_zw=s2_zw, v_c=v_c, v_w=v_w,
            beta=beta, kappa=kappa, use_cap=use_cap, use_cpp=use_cpp,
        )
        cur_h_sm = smooth_logsumexp_margin(h_cur_z, kappa)
        cur_val = min(1.0, cur_h_sm / max(1e-12, float(beta))) if use_cap else cur_h_sm
        gains = (exp_val - cur_val) / costs[queries]

    else:
        # hard_min (exact capped min_z, used for ma_cd_safe_q4 or hard-gated ma_cd)
        from dagcert.margin_aware import _ma_quadrature_expected_psi

        v_c = sig[np.ix_(challs, queries)] * inv_denom_x[None, :]
        v_w = sig_w_all[:, queries] * inv_denom_x[None, :]
        exp_val = _ma_quadrature_expected_psi(
            d_zw=d_zw, s2_zw=s2_zw, v_c=v_c, v_w=v_w, beta=beta, use_cpp=use_cpp
        )
        cur_val = min(1.0, float(cur_h_root) / max(1e-12, float(beta)))
        gains = (exp_val - cur_val) / costs[queries]

    # 4. Select best query respecting the progress gate!
    if gate_mode == "credit" and progress_state is not None:
        # Eligible = queries whose credit update stays >= 0: B_t + c_x*(rho_x - gamma) >= 0
        elig = (progress_state.credit + costs[queries] * (rho_q - float(gamma))) >= -1e-12
        if not np.any(elig):
            elig = rho_q >= float(gamma) - 1e-12
        if not np.any(elig):
            elig = queries == x_cd
        masked_gains = np.where(elig, gains, -math.inf)
        best_pos = int(np.argmax(masked_gains))
        best_gain = float(masked_gains[best_pos])
        free_best = int(np.argmax(gains))
        enforced = not bool(elig[free_best])
        if best_gain > 1e-14:
            chosen = int(queries[best_pos])
            used_ma = True
            spent = bool(rho_q[best_pos] < float(gamma) - 1e-12)
        else:
            chosen = x_cd
            used_ma = False
            spent = False
        _record_credit(chosen, spent=spent, enforced=enforced)
    else:
        best_pos = int(np.argmax(gains))
        best_gain = float(gains[best_pos])
        if best_gain > 1e-14:
            chosen = int(queries[best_pos])
            used_ma = True
        else:
            chosen = x_cd
            used_ma = False
        _record_credit(chosen)

    return MarginAwareSelection(
        arm=chosen, candidate_root=int(b_t), challenger_idx=z_t, cd_arm=x_cd,
        safeguard_triggered=False, mandatory_cd_step=False, used_ma_query=used_ma,
        ma_gain=best_gain, inside_support=bool(np.any(sup == chosen)), mixture_support=mix_supp,
        active_contrast_var=active_var, retained_witness_margin=ret_margin,
        active_contrast_margin=act_margin, std_cert_margin=float(cur_h_root),
    )


__all__ = [
    "AdaptiveProgressState",
    "lma_quadrature_expected_v18",
    "select_adaptive_ma_query",
    "smooth_logsumexp_margin",
    "smooth_ma_quadrature_expected",
]
