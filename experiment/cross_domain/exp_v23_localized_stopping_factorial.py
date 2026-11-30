"""Experiment v23 (Program I E6/E7 + Program III): 5x3 Localized Stopping Factorial & Gap-to-T_*^eps.

Part A — 5x3 Matched Acquisition x Stopping Factorial + Tail-Coupled Acquisition:
  Evaluates 5 matched acquisitions (`kg`, `gp_os`, `gp_root_info`, `cd_joint`, `adaptive_lma_cd`)
  under THREE stopping rules along identical paired trajectories:
    1. `full_ellipsoid`        : Joint contrast credible ellipsoid beta = sqrt(chi2_{r, 0.95})
    2. `summed_tails`          : Program E V6/V7 Q_t(a) = sum_{z notin S(a)} q_eps(c_z, v_z) <= 0.05
                                 with homogeneous QP witness optimization (Theorem v6-e-qp)
    3. `direct_posterior_risk` : Valid anytime union-bound MC posterior risk (N_MC=4096)
  PLUS a 6th separate acquisition condition:
    6. `adaptive_lma_cd_tail_coupled`: Credit-gated Adaptive LMA-CD directly coupled to Summed Tails.

  Benchmarks (200 paired campaigns each):
    - `synthetic_m64`   : 4 conditions x 50 seeds = 200 paired matched-GP campaigns (M=64)
    - `worfbench`       : 5 domains x 4 bases x 10 seeds = 200 paired campaigns (M=81)
    - `gb1_matched_gp`  : 10 GB1 templates x 20 exact prior-drawn GP landscapes = 200 campaigns (M=539)
    - `trpb_matched_gp` : 10 TrpB templates x 20 exact prior-drawn GP landscapes = 200 campaigns (M=670)

Part B — Program III Gap-to-Characteristic-Time T_*^eps & Action-Local IUT Audit:
  100 paired fixed-feature d=4, M=16, K=4 instances computing exact variational T_*^eps via
  `compute_characteristic_rate`, comparing `{kg, gp_os, gp_root_info, cd_joint, adaptive_lma_cd}`
  across `{full_ellipsoid, summed_tails, action_local_iut}` and reporting empirical E[tau] / T_*^eps.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import math
import multiprocessing as mp
from pathlib import Path
import sys
import time
from typing import Any, Sequence

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from dagcert import (
    AdaptiveProgressState,
    JointEllipsoidCertifier,
    SearchDAG,
    SharedGaussianPosterior,
    SummedTailCertifier,
    SupportStructure,
    check_action_local_iut,
    check_ellipsoid_stopping,
    check_summed_tail_stopping,
    chi2_credible_beta,
    compute_characteristic_rate,
    contrast_rank_of_kernel,
    default_check_schedule,
    eval_direct_posterior_risk_valid,
    mc_postrisk_schedule,
    select_adaptive_ma_query,
    select_gp_arm_with_beta,
    select_tail_coupled_adaptive_lma_query,
)
from dagcert._core.v12_bed_acquisition import (
    GaussianPairedDeconfoundedProblem,
)
from dagcert.benchmarks import (
    WORFBENCH_TEST_NPZ_PATH,
    WorFBenchWorkflowProblem,
    hamming_workflow_kernel,
)
from experiment.analysis_v15_stats import (
    _boot_mean_ci,
    _boot_ratio_ci,
    cp_two_sided_95,
    cp_upper_95,
    git_commit_hash,
    write_csv,
    write_manifest,
)
from experiment.cross_domain.exp_v17_margin_aware import (
    ORIG_GB1_TEMPLATES,
    PROT_DELTA,
    PROT_EPS,
    SYN_CONDITIONS,
    SYN_DELTA,
    SYN_EPS,
    TRPB_TEMPLATES,
    WF_DELTA,
    WF_EPS,
    WF_LEN,
    WF_NUG,
    WF_OBS_STD,
    WF_PRIOR_MEAN,
    WF_PRIOR_SCALE,
    WORFBENCH_BASES,
    WORFBENCH_DOMAINS,
    _bayes_check_schedule,
    _load_protein_problem,
    _parse_workflow_config,
)

DEST = ROOT / "results/bayesian_ucd_v1/v23_localized_factorial"

FACTORIAL_POLICIES: tuple[str, ...] = (
    "kg",
    "gp_os",
    "gp_root_info",
    "cd_joint",
    "adaptive_lma_cd",
    "adaptive_lma_cd_tail_coupled",
)
STOP_RULES: tuple[str, ...] = ("full_ellipsoid", "summed_tails", "direct_posterior_risk")
MC_DRAWS = 4096
MC_ETA = 0.01
MC_DELTA_POST = 0.04


class _SimpleGaussianOracle:
    """Deterministic paired-tape Gaussian oracle keyed by (seed, leaf_idx, call_count)."""

    def __init__(self, means: np.ndarray, obs_std: float, seed: int) -> None:
        self.means = np.asarray(means, dtype=np.float64)
        self.obs_std = float(obs_std)
        self.seed = int(seed)
        self._counts: dict[int, int] = {}

    def sample(self, leaf_idx: int) -> float:
        c = self._counts.get(leaf_idx, 0)
        self._counts[leaf_idx] = c + 1
        # SplitMix64-style deterministic seed per (seed, leaf_idx, c)
        x = ((self.seed * 0x9E3779B97F4A7C15 + leaf_idx * 0xBF58476D1CE4E5B9 + c * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF)
        rng = np.random.default_rng(x)
        return float(self.means[leaf_idx] + self.obs_std * rng.standard_normal())


def _run_matched_trajectory_3stop(
    *,
    benchmark: str,
    condition: str,
    template_id: str,
    seed: int,
    policy: str,
    ss: SupportStructure,
    l2a: list[list[int]],
    true_means: np.ndarray,
    true_regrets: Sequence[float],
    kernel: np.ndarray,
    prior_mean: float,
    obs_std: float,
    contrast_rank: int,
    epsilon: float,
    delta: float,
    cap: int,
    oracle_fn: Any,
    check_fn: Any,
    t_star_eps: float | None = None,
    run_iut: bool = False,
) -> list[dict[str, Any]]:
    t_start = time.perf_counter()
    post = SharedGaussianPosterior(
        kernel=kernel,
        prior_mean=prior_mean,
        obs_std=obs_std,
        beta_mode="posterior_credible",
        delta=delta,
        contrast_rank=contrast_rank,
    )
    beta_ell = float(post.beta())
    ell_cert = JointEllipsoidCertifier(ss, epsilon=epsilon, solver="colgen_lazy", exact_linear_mean=False)
    st_cert = SummedTailCertifier(
        ss,
        epsilon=epsilon,
        delta=delta,
        max_pool=24,
        max_qp_outsiders=20,
        optimize_qp=True,
        check_singular=False,
    )
    pstate = AdaptiveProgressState()
    cert_cache: dict[int, Any] = {}
    pol_tag = FACTORIAL_POLICIES.index(policy) + 1
    acq_rng = np.random.default_rng((seed * 1000003 + pol_tag * 9176 + 17) & 0xFFFFFFFFFFFFFFFF)
    mc_rng = np.random.default_rng((seed * 1000003 + pol_tag * 7919 + 42) & 0xFFFFFFFFFFFFFFFF)

    is_tail_coupled = policy == "adaptive_lma_cd_tail_coupled"

    rec_ell: dict[str, Any] | None = None
    rec_st: dict[str, Any] | None = None
    rec_mc: dict[str, Any] | None = None
    rec_iut: dict[str, Any] | None = None if run_iut else {}

    acq_s = 0.0
    cert_s_ell = 0.0
    cert_s_st = 0.0
    cert_s_mc = 0.0
    cert_s_iut = 0.0
    mc_check_idx = 0
    iut_check_idx = 0

    def _pack(stop_rule: str, steps: int, ok: bool, act: int, cert_t: float, q_val: float | None = None) -> dict[str, Any]:
        tr = float(true_regrets[act])
        row: dict[str, Any] = {
            "benchmark": benchmark,
            "condition": condition,
            "template_id": template_id,
            "seed": int(seed),
            "policy": policy,
            "stopping_rule": stop_rule,
            "n_evaluations": int(steps) if ok else int(cap),
            "certified": bool(ok),
            "recommended_root": int(act),
            "true_root_regret": round(tr, 6),
            "false_certificate": bool(ok and tr > float(epsilon) + 1e-12),
            "q_at_stop": round(float(q_val), 6) if (q_val is not None and math.isfinite(q_val)) else None,
            "acq_time_s": round(acq_s, 5),
            "cert_time_s": round(cert_t, 5),
            "total_runtime_s": round(time.perf_counter() - t_start, 5),
        }
        if t_star_eps is not None:
            row["t_star_eps"] = round(float(t_star_eps), 4)
            row["ratio_to_t_star"] = round((int(steps) if ok else int(cap)) / max(1e-9, float(t_star_eps)), 4)
        return row

    for step in range(1, cap + 1):
        t_done = step - 1
        if t_done > 0 and check_fn(t_done):
            cert_cache.clear()
            # 1. Summed Tails (Program E)
            if rec_st is None:
                ts0 = time.perf_counter()
                ok_s, act_s, q_s, _ = check_summed_tail_stopping(st_cert, post.mean, post.sigma_mat)
                cert_s_st += time.perf_counter() - ts0
                if ok_s:
                    rec_st = _pack("summed_tails", t_done, True, act_s, cert_s_st, q_s)

            # 2. Full Ellipsoid (skip for tail-coupled once st+mc done to avoid wasting budget)
            if rec_ell is None and (not is_tail_coupled):
                te0 = time.perf_counter()
                ok_e, act_e, reg_e = check_ellipsoid_stopping(
                    ell_cert, ss, post.mean, post.sigma_mat, beta_ell, epsilon
                )
                cert_s_ell += time.perf_counter() - te0
                if ok_e:
                    rec_ell = _pack("full_ellipsoid", t_done, True, act_e, cert_s_ell, reg_e)

            # 3. Optional Action-Local IUT (Program III)
            if run_iut and rec_iut is None:
                iut_check_idx += 1
                ti0 = time.perf_counter()
                ok_i, act_i, gap_i = check_action_local_iut(
                    ss, post.mean, post.sigma_mat, epsilon=epsilon, delta=delta, check_idx=iut_check_idx, anytime=True
                )
                cert_s_iut += time.perf_counter() - ti0
                if ok_i:
                    rec_iut = _pack("action_local_iut", t_done, True, act_i, cert_s_iut, gap_i)

        # 4. Valid Anytime Direct Posterior Risk
        if rec_mc is None and t_done > 0 and mc_postrisk_schedule(t_done, cap):
            mc_check_idx += 1
            tm0 = time.perf_counter()
            ok_m, act_m, q_m, _ = eval_direct_posterior_risk_valid(
                post.mean, post.sigma_mat, ss.supports, epsilon, mc_check_idx,
                n_mc=MC_DRAWS, eta=MC_ETA, delta_post=MC_DELTA_POST, rng=mc_rng,
            )
            cert_s_mc += time.perf_counter() - tm0
            if ok_m:
                rec_mc = _pack("direct_posterior_risk", t_done, True, act_m, cert_s_mc, q_m)

        # Early break when all tracked rules have stopped
        if is_tail_coupled:
            if rec_st is not None and rec_mc is not None:
                break
        else:
            if rec_ell is not None and rec_st is not None and rec_mc is not None and rec_iut is not None:
                break

        # Acquire next observation
        ta0 = time.perf_counter()
        if policy == "adaptive_lma_cd":
            cached_rc: tuple[int, Any] | None = None
            means = post.mean
            sig = post.sigma_mat
            stds = np.sqrt(np.maximum(1e-18, np.diag(sig)))
            u_ell = means + beta_ell * stds
            y_opt_m = int(np.argmax(u_ell))
            cont_m = l2a[y_opt_m]
            if cert_cache and int(next(iter(cert_cache.keys()))) in cont_m:
                kb = int(next(iter(cert_cache.keys())))
                cached_rc = (kb, cert_cache[kb])
            else:
                kb = max(cont_m, key=lambda b: (float(np.max(means[ss.supports[b]])), -b))
                cb_m = ell_cert.certify_action_gp(
                    action=int(kb), means=means, sigma_mat=sig, beta=beta_ell, stop_if_above_eps=True
                )
                cert_cache.clear()
                cert_cache[int(kb)] = cb_m
                cached_rc = (int(kb), cb_m)
            sel = select_adaptive_ma_query(
                supports=ss,
                leaf_to_actions=l2a,
                posterior=post,
                certifier=ell_cert,
                beta=beta_ell,
                epsilon=epsilon,
                step_idx=t_done,
                objective="lma_cubic",
                gamma=0.75,
                kappa_scale=0.5,
                gate_mode="credit",
                credit_cap=4.0,
                progress_state=pstate,
                cd_stop_if_above_eps=True,
                cached_root_cert=cached_rc,
                root_selection_mode="mean_tiebreak",
                use_cpp=True,
            )
            arm = int(sel.arm)
        elif policy == "adaptive_lma_cd_tail_coupled":
            sel = select_tail_coupled_adaptive_lma_query(
                supports=ss,
                leaf_to_actions=l2a,
                posterior=post,
                st_certifier=st_cert,
                delta=delta,
                epsilon=epsilon,
                step_idx=t_done,
                gamma=0.75,
                credit_cap=4.0,
                progress_state=pstate,
                use_cpp=True,
            )
            arm = int(sel.arm)
        else:
            arm = select_gp_arm_with_beta(
                policy, ss, l2a, post, ell_cert, beta=beta_ell, epsilon=epsilon, step=step, delta=delta, rng=acq_rng
            )
        acq_s += time.perf_counter() - ta0

        y = float(oracle_fn(arm))
        post.observe(arm, y)

    emp_a = int(np.argmax([float(np.max(post.mean[sup])) for sup in ss.supports]))
    out: list[dict[str, Any]] = []
    if rec_st is None:
        ts0 = time.perf_counter()
        ok_s, act_s, q_s, _ = check_summed_tail_stopping(st_cert, post.mean, post.sigma_mat)
        cert_s_st += time.perf_counter() - ts0
        rec_st = _pack("summed_tails", cap, ok_s, act_s if ok_s else emp_a, cert_s_st, q_s)
    out.append(rec_st)

    if rec_mc is None:
        mc_check_idx += 1
        tm0 = time.perf_counter()
        ok_m, act_m, q_m, _ = eval_direct_posterior_risk_valid(
            post.mean, post.sigma_mat, ss.supports, epsilon, mc_check_idx,
            n_mc=MC_DRAWS, eta=MC_ETA, delta_post=MC_DELTA_POST, rng=mc_rng,
        )
        cert_s_mc += time.perf_counter() - tm0
        rec_mc = _pack("direct_posterior_risk", cap, ok_m, act_m if ok_m else emp_a, cert_s_mc, q_m)
    out.append(rec_mc)

    if not is_tail_coupled:
        if rec_ell is None:
            te0 = time.perf_counter()
            ok_e, act_e, reg_e = check_ellipsoid_stopping(
                ell_cert, ss, post.mean, post.sigma_mat, beta_ell, epsilon
            )
            cert_s_ell += time.perf_counter() - te0
            rec_ell = _pack("full_ellipsoid", cap, ok_e, act_e if ok_e else emp_a, cert_s_ell, reg_e)
        out.append(rec_ell)

    if run_iut:
        if rec_iut is None:
            iut_check_idx += 1
            ti0 = time.perf_counter()
            ok_i, act_i, gap_i = check_action_local_iut(
                ss, post.mean, post.sigma_mat, epsilon=epsilon, delta=delta, check_idx=iut_check_idx, anytime=True
            )
            cert_s_iut += time.perf_counter() - ti0
            rec_iut = _pack("action_local_iut", cap, ok_i, act_i if ok_i else emp_a, cert_s_iut, gap_i)
        out.append(rec_iut)
    return out


def _worker_v23(task: tuple) -> list[dict[str, Any]]:
    kind, spec, seeds, policies = task
    rows: list[dict[str, Any]] = []

    if kind == "synthetic_m64":
        cid, omega, rho = spec
        cap = 4000
        for s in seeds:
            prob_seed = 5000 + s * 17 + int(round(omega * 100)) * 7 + int(round(rho * 100)) * 3
            obs_seed = 920000 + s * 97 + int(round(omega * 100)) * 13 + int(round(rho * 100)) * 5
            prob = GaussianPairedDeconfoundedProblem(
                seed=prob_seed, overlap=omega, rho=rho, target_margin=0.055, tau0=0.14, hw=0.14
            )
            ss = SupportStructure(prob.graph)
            l2a: list[list[int]] = [[] for _ in range(ss.m)]
            for a, sup in enumerate(ss.supports):
                for i in sup:
                    l2a[int(i)].append(a)
            vals = prob.graph.optimal_values(prob.means)
            opt_mu = float(vals[prob.graph.root])
            regrets = [max(0.0, opt_mu - float(vals[c])) for c in prob.graph.children[prob.graph.root]]
            tmeans = np.array([float(prob.means[z]) for z in ss.leaves], dtype=np.float64)
            r_rank = contrast_rank_of_kernel(prob.kernel)
            for pol in policies:
                orc = prob.oracle(obs_seed)
                rows.extend(
                    _run_matched_trajectory_3stop(
                        benchmark="synthetic_m64",
                        condition=cid,
                        template_id=cid,
                        seed=s,
                        policy=pol,
                        ss=ss,
                        l2a=l2a,
                        true_means=tmeans,
                        true_regrets=regrets,
                        kernel=prob.kernel,
                        prior_mean=prob.prior_mean,
                        obs_std=prob.obs_std,
                        contrast_rank=r_rank,
                        epsilon=SYN_EPS,
                        delta=SYN_DELTA,
                        cap=cap,
                        oracle_fn=lambda arm, _orc=orc, _ss=ss: _orc.sample(_ss.leaves[arm]),
                        check_fn=lambda t, _cap=cap: default_check_schedule(t, _cap),
                    )
                )

    elif kind == "worfbench":
        dom, bname, bcfg, max_u = spec
        cap = 4000
        prob = WorFBenchWorkflowProblem(domain=dom, base_config=bcfg, max_upgrades=max_u)
        ss = SupportStructure(prob.graph)
        l2a = [[] for _ in range(ss.m)]
        for a, sup in enumerate(ss.supports):
            for i in sup:
                l2a[int(i)].append(a)
        cfgs = [_parse_workflow_config(prob.leaf_workflow_name[z]) for z in ss.leaves]
        kernel = hamming_workflow_kernel(
            cfgs, prior_scale=WF_PRIOR_SCALE, lengthscale=WF_LEN, nugget_frac=WF_NUG
        )
        r_rank = contrast_rank_of_kernel(kernel)
        vals = prob.graph.optimal_values(prob.means)
        opt_mu = float(vals[prob.graph.root])
        regrets = [max(0.0, opt_mu - float(vals[c])) for c in prob.graph.children[prob.graph.root]]
        tmeans = np.array([float(prob.means[z]) for z in ss.leaves], dtype=np.float64)
        tid = f"{dom}:{bname}"
        for s in seeds:
            for pol in policies:
                orc = prob.oracle(s)
                rows.extend(
                    _run_matched_trajectory_3stop(
                        benchmark="worfbench",
                        condition=dom,
                        template_id=tid,
                        seed=s,
                        policy=pol,
                        ss=ss,
                        l2a=l2a,
                        true_means=tmeans,
                        true_regrets=regrets,
                        kernel=kernel,
                        prior_mean=WF_PRIOR_MEAN,
                        obs_std=WF_OBS_STD,
                        contrast_rank=r_rank,
                        epsilon=WF_EPS,
                        delta=WF_DELTA,
                        cap=cap,
                        oracle_fn=lambda arm, _orc=orc, _ss=ss: _orc.sample(_ss.leaves[arm]),
                        check_fn=lambda t, _cap=cap: _bayes_check_schedule(t, _cap),
                    )
                )

    elif kind in ("gb1_matched_gp", "trpb_matched_gp"):
        landscape = "gb1" if kind == "gb1_matched_gp" else "trpb"
        start_seq = spec
        cap = 4000
        prob, ss, l2a, kernel, prior_m, obs_s, _, _, _, r_rank, regime_tag = _load_protein_problem(
            landscape, start_seq
        )
        sym = 0.5 * (kernel + kernel.T)
        chol = np.linalg.cholesky(sym + 1e-12 * np.eye(ss.m, dtype=np.float64))
        for s in seeds:
            # Exact matched GP prior draw mu ~ N(prior_m, kernel)!
            draw_rng = np.random.default_rng((s * 100003 + sum(ord(c) for c in start_seq) * 97) & 0xFFFFFFFFFFFFFFFF)
            tmeans = prior_m + chol @ draw_rng.standard_normal(ss.m)
            # Compute true root regrets for this prior draw
            act_vals = [float(np.max(tmeans[sup])) for sup in ss.supports]
            opt_v = max(act_vals)
            regrets = [max(0.0, opt_v - av) for av in act_vals]
            for pol in policies:
                orc = _SimpleGaussianOracle(tmeans, obs_s, seed=s * 131 + 7)
                rows.extend(
                    _run_matched_trajectory_3stop(
                        benchmark=kind,
                        condition=regime_tag,
                        template_id=start_seq,
                        seed=s,
                        policy=pol,
                        ss=ss,
                        l2a=l2a,
                        true_means=tmeans,
                        true_regrets=regrets,
                        kernel=kernel,
                        prior_mean=prior_m,
                        obs_std=obs_s,
                        contrast_rank=r_rank,
                        epsilon=PROT_EPS,
                        delta=PROT_DELTA,
                        cap=cap,
                        oracle_fn=orc.sample,
                        check_fn=lambda t, _cap=cap: _bayes_check_schedule(t, _cap),
                    )
                )

    elif kind == "gap_to_tstar_d4":
        cap = 4000
        eps_t = 0.02
        delta_t = 0.05
        obs_std_t = 0.25
        supports_list = [sorted({4 * a, 4 * a + 1, 4 * a + 2, 4 * a + 3, 4 * ((a + 1) % 4)}) for a in range(4)]
        dag_d4 = SearchDAG.from_supports(supports_list)
        ss = SupportStructure(dag_d4)
        l2a = [[] for _ in range(ss.m)]
        for a, sup in enumerate(ss.supports):
            for i in sup:
                l2a[int(i)].append(a)
        for s in seeds:
            inst_rng = np.random.default_rng(23000 + s * 37)
            phi_mat = inst_rng.normal(0.0, 0.28, size=(16, 4))
            theta_true = inst_rng.normal(0.0, 0.35, size=4)
            f_vec = phi_mat @ theta_true
            av = [float(np.max(f_vec[sup])) for sup in ss.supports]
            best_a = int(np.argmax(av))
            ext_gap = av[best_a] - float(np.max(f_vec[ss.complements[best_a]]))
            if ext_gap <= 1e-4:
                phi_mat[ss.supports[0][1]] += 0.5 * theta_true / max(1e-6, float(np.linalg.norm(theta_true)))
                f_vec = phi_mat @ theta_true
                av = [float(np.max(f_vec[sup])) for sup in ss.supports]
                best_a = int(np.argmax(av))
                ext_gap = av[best_a] - float(np.max(f_vec[ss.complements[best_a]]))
            theta_true = theta_true * (0.08 / ext_gap)
            tmeans = phi_mat @ theta_true
            act_vals = [float(np.max(tmeans[sup])) for sup in ss.supports]
            opt_mu = max(act_vals)
            regrets = [max(0.0, opt_mu - av_i) for av_i in act_vals]
            # Well-scaled Gaussian prior matching theta_true variance
            tau_prior = max(0.35, float(np.linalg.norm(theta_true)) / 2.0)
            kernel = (tau_prior**2) * (phi_mat @ phi_mat.T) + 1e-6 * np.eye(ss.m, dtype=np.float64)
            r_rank = 4

            # Exact variational characteristic time T_*^eps = log(1/(2.4*delta)) / I_*^eps
            rate_res = compute_characteristic_rate(
                phi=phi_mat,
                theta_star=theta_true,
                support_struct=ss,
                epsilon=eps_t,
                sigma=obs_std_t,
            )
            i_star = float(rate_res.rate)
            t_star_eps = math.log(1.0 / (2.4 * delta_t)) / i_star if (math.isfinite(i_star) and i_star > 1e-12) else math.nan

            for pol in policies:
                if pol == "adaptive_lma_cd_tail_coupled":
                    continue
                orc = _SimpleGaussianOracle(tmeans, obs_std_t, seed=930000 + s * 101)
                rows.extend(
                    _run_matched_trajectory_3stop(
                        benchmark="gap_to_tstar_d4",
                        condition="fixed_d4",
                        template_id=f"d4_s{s}",
                        seed=s,
                        policy=pol,
                        ss=ss,
                        l2a=l2a,
                        true_means=tmeans,
                        true_regrets=regrets,
                        kernel=kernel,
                        prior_mean=0.0,
                        obs_std=obs_std_t,
                        contrast_rank=r_rank,
                        epsilon=eps_t,
                        delta=delta_t,
                        cap=cap,
                        oracle_fn=orc.sample,
                        check_fn=lambda t, _cap=cap: default_check_schedule(t, _cap),
                        t_star_eps=t_star_eps if math.isfinite(t_star_eps) else None,
                        run_iut=True,
                    )
                )
    return rows


def _b_mean(arr: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(arr), size=(n_boot, len(arr)))
    return _boot_mean_ci(arr, idx)


def _b_ratio(num: np.ndarray, den: np.ndarray, rng: np.random.Generator, n_boot: int = 5000) -> tuple[float, float, float]:
    idx = rng.integers(0, len(num), size=(n_boot, len(num)))
    return _boot_ratio_ci(num, den, idx)


def _summarize_v23(df: pd.DataFrame) -> dict[str, Any]:
    summary: dict[str, Any] = {"benchmarks": {}}
    rng = np.random.default_rng(202623)
    for bench, bdf in df.groupby("benchmark"):
        b_out: dict[str, Any] = {"cells": {}, "paired_ratios_vs_full_ellipsoid": {}, "paired_ratios_vs_cd_joint": {}}
        for (pol, srule), gdf in bdf.groupby(["policy", "stopping_rule"]):
            ev = gdf["n_evaluations"].to_numpy(dtype=np.float64)
            cert = gdf["certified"].to_numpy(dtype=bool)
            fc = gdf["false_certificate"].to_numpy(dtype=bool)
            n_tot = len(gdf)
            n_cert = int(np.sum(cert))
            n_fc = int(np.sum(fc))
            m_mean, m_lo, m_hi = _b_mean(ev, rng, n_boot=5000)
            cp_all_lo, cp_all_hi = cp_two_sided_95(n_fc, n_tot)
            cp_ret_lo, cp_ret_hi = cp_two_sided_95(n_fc, max(1, n_cert)) if n_cert > 0 else (0.0, 1.0)
            cell = {
                "n_total": n_tot,
                "n_certified": n_cert,
                "cert_rate": round(n_cert / max(1, n_tot), 5),
                "mean_evals": round(m_mean, 2),
                "mean_evals_ci95": [round(m_lo, 2), round(m_hi, 2)],
                "median_evals": round(float(np.median(ev)), 2),
                "n_false_certs": n_fc,
                "overall_err_rate": round(n_fc / max(1, n_tot), 5),
                "overall_err_cp95": [round(cp_all_lo, 5), round(cp_all_hi, 5)],
                "cond_err_rate_given_cert": round(n_fc / max(1, n_cert), 5) if n_cert > 0 else None,
                "cond_err_cp95": [round(cp_ret_lo, 5), round(cp_ret_hi, 5)] if n_cert > 0 else None,
                "mean_runtime_s": round(float(gdf["total_runtime_s"].mean()), 4),
            }
            if "ratio_to_t_star" in gdf.columns and gdf["ratio_to_t_star"].notna().any():
                rt = gdf["ratio_to_t_star"].dropna().to_numpy(dtype=np.float64)
                rm, rlo, rhi = _b_mean(rt, rng, n_boot=5000)
                cell["mean_ratio_to_t_star"] = round(rm, 3)
                cell["ratio_to_t_star_ci95"] = [round(rlo, 3), round(rhi, 3)]
                cell["median_ratio_to_t_star"] = round(float(np.median(rt)), 3)
            b_out["cells"][f"{pol}__{srule}"] = cell

        # Paired ratios: summed_tails vs full_ellipsoid within each policy
        for pol in bdf["policy"].unique():
            g_ell = bdf[(bdf["policy"] == pol) & (bdf["stopping_rule"] == "full_ellipsoid")].sort_values(
                ["template_id", "seed"]
            )
            g_st = bdf[(bdf["policy"] == pol) & (bdf["stopping_rule"] == "summed_tails")].sort_values(
                ["template_id", "seed"]
            )
            if len(g_ell) == len(g_st) and len(g_ell) > 0:
                r_m, r_lo, r_hi = _b_ratio(
                    g_st["n_evaluations"].to_numpy(dtype=np.float64),
                    g_ell["n_evaluations"].to_numpy(dtype=np.float64),
                    rng,
                    n_boot=5000,
                )
                b_out["paired_ratios_vs_full_ellipsoid"][pol] = {
                    "ratio_st_over_ell": round(r_m, 4),
                    "ci95": [round(r_lo, 4), round(r_hi, 4)],
                }

        # Paired ratios: each policy vs cd_joint under summed_tails
        ref_st = bdf[(bdf["policy"] == "cd_joint") & (bdf["stopping_rule"] == "summed_tails")].sort_values(
            ["template_id", "seed"]
        )
        for pol in bdf["policy"].unique():
            if pol == "cd_joint":
                continue
            cand = bdf[(bdf["policy"] == pol) & (bdf["stopping_rule"] == "summed_tails")].sort_values(
                ["template_id", "seed"]
            )
            if len(cand) == len(ref_st) and len(ref_st) > 0:
                r_m, r_lo, r_hi = _b_ratio(
                    cand["n_evaluations"].to_numpy(dtype=np.float64),
                    ref_st["n_evaluations"].to_numpy(dtype=np.float64),
                    rng,
                    n_boot=5000,
                )
                b_out["paired_ratios_vs_cd_joint"][pol] = {
                    "ratio_over_cd_joint_st": round(r_m, 4),
                    "ci95": [round(r_lo, 4), round(r_hi, 4)],
                }
        summary["benchmarks"][str(bench)] = b_out
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description="Experiment v23: 5x3 Localized Stopping Factorial + Gap-to-T_*^eps")
    parser.add_argument("--out-dir", type=Path, default=DEST)
    parser.add_argument("--workers", type=int, default=max(1, min(48, (os.cpu_count() or 8) - 2)))
    parser.add_argument("--smoke", action="store_true")
    parser.add_argument("--refresh-benchmark", type=str, default=None, help="Re-run only one benchmark slice and splice into existing parquet")
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    tasks: list[tuple] = []

    if args.smoke:
        tasks.append(("synthetic_m64", SYN_CONDITIONS[0], [0, 1], FACTORIAL_POLICIES))
        bname0, bcfg0, maxu0 = WORFBENCH_BASES[0]
        tasks.append(("worfbench", (WORFBENCH_DOMAINS[0], bname0, bcfg0, maxu0), [700001, 700002], FACTORIAL_POLICIES))
        tasks.append(("gb1_matched_gp", ORIG_GB1_TEMPLATES[0], [910001, 910002], FACTORIAL_POLICIES))
        tasks.append(("gap_to_tstar_d4", None, [0, 1, 2], FACTORIAL_POLICIES))
    elif args.refresh_benchmark == "gap_to_tstar_d4":
        for start in range(0, 100, 10):
            tasks.append(("gap_to_tstar_d4", None, list(range(start, start + 10)), ("kg", "gp_os", "gp_root_info", "cd_joint", "adaptive_lma_cd")))
    else:
        # 1. Synthetic M=64: 4 conditions x 50 seeds = 200 paired campaigns (1 policy/chunk for balanced scheduling)
        for cond in SYN_CONDITIONS:
            for pol in FACTORIAL_POLICIES:
                for start in range(0, 50, 25):
                    tasks.append(("synthetic_m64", cond, list(range(start, start + 25)), (pol,)))
        # 2. WorFBench: 5 domains x 4 bases x 10 seeds = 200 paired campaigns
        wf_seeds = [700001 + i for i in range(10)]
        for dom in WORFBENCH_DOMAINS:
            for bname, bcfg, max_u in WORFBENCH_BASES:
                for pol in FACTORIAL_POLICIES:
                    tasks.append(("worfbench", (dom, bname, bcfg, max_u), wf_seeds, (pol,)))
        # 3. Matched-GP GB1: 10 original templates x 20 exact prior draws = 200 paired campaigns (5 seeds x 1 policy/chunk)
        for tmpl in ORIG_GB1_TEMPLATES:
            for pol in FACTORIAL_POLICIES:
                for start in range(0, 20, 5):
                    tasks.append(
                        ("gb1_matched_gp", tmpl, [910001 + start + j for j in range(5)], (pol,))
                    )
        # 4. Matched-GP TmTrpB: 10 templates x 20 exact prior draws = 200 paired campaigns (5 seeds x 1 policy/chunk)
        for tmpl in TRPB_TEMPLATES[:10]:
            for pol in FACTORIAL_POLICIES:
                for start in range(0, 20, 5):
                    tasks.append(
                        ("trpb_matched_gp", tmpl, [920001 + start + j for j in range(5)], (pol,))
                    )
        # 5. Program III Gap-to-T_*^eps (d=4 fixed-feature): 100 paired instances
        for start in range(0, 100, 10):
            tasks.append(("gap_to_tstar_d4", None, list(range(start, start + 10)), ("kg", "gp_os", "gp_root_info", "cd_joint", "adaptive_lma_cd")))

    all_rows: list[dict[str, Any]] = []
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=args.workers, mp_context=ctx) as ex:
        futs = [ex.submit(_worker_v23, t) for t in tasks]
        for idx, fut in enumerate(as_completed(futs), 1):
            all_rows.extend(fut.result())
            if idx % 40 == 0 or idx == len(futs):
                print(f"[v23] {idx}/{len(futs)} chunks done ({len(all_rows)} rows, {time.perf_counter()-t0:.1f}s)", flush=True)

    df = pd.DataFrame(all_rows)
    csv_path = args.out_dir / "v23_localized_factorial_runs.csv"
    pq_path = args.out_dir / "v23_localized_factorial_runs.parquet"
    sum_path = args.out_dir / "summary.json"
    if args.refresh_benchmark and pq_path.is_file():
        old_df = pd.read_parquet(pq_path)
        old_df = old_df[old_df["benchmark"] != args.refresh_benchmark]
        df = pd.concat([old_df, df], ignore_index=True)
    df.to_csv(csv_path, index=False)
    df.to_parquet(pq_path, index=False)

    summary = _summarize_v23(df)
    summary["total_rows"] = int(len(df))
    summary["wall_time_s"] = round(time.perf_counter() - t0, 2)
    summary["git_commit"] = git_commit_hash(ROOT)
    sum_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    write_manifest(
        args.out_dir,
        experiment_name="v23_localized_factorial",
        smoke=args.smoke,
        elapsed_s=time.perf_counter() - t0,
        extra={"script": "experiment/cross_domain/exp_v23_localized_stopping_factorial.py", "policies": list(FACTORIAL_POLICIES), "stop_rules": list(STOP_RULES)},
    )
    print(f"[v23] COMPLETE in {time.perf_counter()-t0:.1f}s -> {args.out_dir}", flush=True)


if __name__ == "__main__":
    main()
