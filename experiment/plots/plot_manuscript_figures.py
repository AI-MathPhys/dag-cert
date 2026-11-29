"""Generate every figure of the manuscript (Figures 1-18) as vector PDFs.

Each figure is drawn at its final printed size in the shared ICLR style
(`paper_style.py`) and reads only the SHA-256-verified archives under `results/`.
Nothing is hard-coded from the manuscript text: where the paper quotes a number,
the same number is recomputed here from the archive.

  Fig.  1  fig1_concept_overview.pdf (+ .png)       schematic (README banner; the paper uses its own Figure 1)
  Fig.  2  fig2_main_results.pdf                    task schematics (a-c); exp1, e0 (d-e); v14, v13 (f-h)
  Fig.  3  fig3_acquisition_and_latency.pdf         v12
  Fig.  4  fig4_overlap_mechanism.pdf               exp1, exp8
  Fig.  5  fig5_correlation_factorial.pdf           v8_3
  Fig.  6  fig6_overlap_crossover.pdf               exp8
  Fig.  7  fig7_inside_witness.pdf                  exp11
  Fig.  8  supp_protein_credibility_audit.pdf       v14
  Fig.  9  supp_live_workflow_validation.pdf        v11_2
  Fig. 10  supp_information_tracking.pdf            v8_2
  Fig. 11  supp_protein_calibration_robustness.pdf  v8_1
  Fig. 12  supp_eprocess_safety_and_compute.pdf     v9_3, v9_1
  Fig. 13  supp_sparse_variance_tracking.pdf        v9_1, v9_2
  Fig. 14  supp_native_solver_and_workflows.pdf     v10_1, v10_2, v10_3
  Fig. 15  supp_7method_cross_domain.pdf            v15_synth, v15_prot, v15_worf
  Fig. 16  supp_margin_aware_cd_joint.pdf           v17_phaseb, v17b_phaseb
  Fig. 17  supp_growing_dag_benchmarks.pdf          v16_scale, v16_prot, v16_mve
  Fig. 18  supp_growing_real_and_stress.pdf         v16_real_prot
"""
from __future__ import annotations

import argparse
import csv
import json
import sys
import warnings
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.lines import Line2D
from matplotlib.patches import Ellipse, FancyBboxPatch, Patch
from matplotlib.ticker import FixedLocator, FuncFormatter, NullFormatter, NullLocator

sys.path.insert(0, str(Path(__file__).resolve().parent))
import paper_style as ps  # noqa: E402
from paper_style import BAD, BLUE, INK, MUTED, ORANGE, OURS, PINK, REF  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
RES = ROOT / "results"
BAY = RES / "bayesian_ucd_v1"
V2 = RES / "uct_v2_extensions"
V4 = RES / "uct_v4_icml_baselines"
DEFAULT_OUT = ROOT / "figures"

RHOS = (0.0, 0.25, 0.5, 0.75, 0.88)


def _csv(path: Path) -> list[dict]:
    with path.open("r", encoding="utf-8") as fh:
        return list(csv.DictReader(fh))


def _jsonl(path: Path) -> list[dict]:
    with path.open("r", encoding="utf-8") as fh:
        return [json.loads(line) for line in fh if line.strip()]


def _k(v: float, nd: int = 1) -> str:
    return f"{v / 1000.0:.{nd}f}k"


def _plain_log(ax, axis: str, ticks, fmt="{:g}") -> None:
    a = ax.yaxis if axis == "y" else ax.xaxis
    a.set_major_locator(FixedLocator(list(ticks)))
    a.set_major_formatter(FuncFormatter(lambda v, _: fmt.format(v)))
    a.set_minor_locator(NullLocator())
    a.set_minor_formatter(NullFormatter())


# ----------------------------------------------------------------------------
# Shared data loaders
# ----------------------------------------------------------------------------
def _overlap_ratio() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Exact/marginal stopping ratio at M=256 (Bernoulli): mean over the two gap settings, and their range."""
    rows = [r for r in _csv(V2 / "exp1_exact_regret/statistical_summary.csv")
            if r["M"] == "256" and r["reward_mode"] == "bernoulli"]
    per_gap = {}
    for r in rows:
        per_gap.setdefault(float(r["gap"]), {})[float(r["rho"])] = float(r["med_ratio"])
    mat = np.array([[per_gap[g][rho] for rho in RHOS] for g in sorted(per_gap)])
    return mat.mean(axis=0), mat.min(axis=0), mat.max(axis=0)


def _overlap_axis(ax) -> None:
    ax.set_xlim(-0.04, 0.92)
    ax.set_xticks(RHOS)
    ax.set_xticklabels(["0", ".25", ".5", ".75", ".88"])


# ----------------------------------------------------------------------------
# Main text
# ----------------------------------------------------------------------------
def fig1_concept_overview(out: Path) -> None:
    """Schematic of the paper: shared-outcome DAG -> joint root certificate -> contrast-directed acquisition.

    Panels (a)-(b) use the worked example of the introduction (intervals
    [.72,.80], [.40,.95], [.30,.55]); panel (c) is an illustrative geometry.
    """
    soft_green, soft_orange = "#DDF1EA", "#FBEBD0"
    fig, (ax, bx, cx) = ps.figure(3, height=1.36, gridspec_kw={"width_ratios": [1.0, 1.3, 1.12]})

    # (a) the search DAG ------------------------------------------------------
    ps.panel(ax, "a", "Search DAG, shared outcome")
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")
    pos = {"root": (0.5, 0.92), "a1": (0.26, 0.60), "a2": (0.74, 0.60),
           "z1": (0.12, 0.25), "zs": (0.50, 0.25), "z2": (0.88, 0.25)}
    ax.add_patch(FancyBboxPatch((0.0, 0.13), 0.64, 0.24, boxstyle="round,pad=0,rounding_size=0.05",
                                facecolor=soft_green, edgecolor="none", zorder=1))
    ax.add_patch(FancyBboxPatch((0.76, 0.13), 0.24, 0.24, boxstyle="round,pad=0,rounding_size=0.05",
                                facecolor=soft_orange, edgecolor="none", zorder=1))
    for s, t, col in (("root", "a1", OURS), ("root", "a2", ps.AXIS), ("a1", "z1", OURS), ("a1", "zs", OURS),
                      ("a2", "zs", ps.AXIS), ("a2", "z2", ps.AXIS)):
        ax.annotate("", xy=pos[t], xytext=pos[s], zorder=2,
                    arrowprops=dict(arrowstyle="-|>", color=col, linewidth=1.0, shrinkA=6.5, shrinkB=6.5, mutation_scale=6))
    for key, text, edge in (("root", "start", ps.AXIS), ("a1", "$a_1$", OURS), ("a2", "$a_2$", ps.AXIS),
                            ("z1", "$z_1$", OURS), ("zs", "$z_s$", OURS), ("z2", "$z_2$", ORANGE)):
        ax.text(*pos[key], text, ha="center", va="center", fontsize=ps.fs(7.5), zorder=4,
                bbox=dict(boxstyle="round,pad=0.25", facecolor="white", edgecolor=edge, linewidth=0.9))
    ax.text(0.32, 0.055, "retained by $a_1$", ha="center", va="center", fontsize=ps.fs(6.8))
    ax.text(0.88, 0.055, "excluded", ha="center", va="center", fontsize=ps.fs(6.8))

    # (b) the certificate -----------------------------------------------------
    ps.panel(bx, "b", "Joint root certificate for $a_1$")
    rows = (("$z_1$", 2, 0.72, 0.80, OURS), ("$z_s$", 1, 0.40, 0.95, OURS), ("$z_2$", 0, 0.30, 0.55, ORANGE))
    for _, y, lo, hi, col in rows:
        bx.plot([lo, hi], [y, y], color=col, linewidth=4.2, solid_capstyle="round", zorder=3)
        bx.annotate(f"{lo:.2f}".lstrip("0"), (lo, y), xytext=(-5, 0), textcoords="offset points", ha="right",
                    va="center", fontsize=ps.fs(6.4))
        bx.annotate(f"{hi:.2f}".lstrip("0"), (hi, y), xytext=(5, 0), textcoords="offset points", ha="left",
                    va="center", fontsize=ps.fs(6.4))
    bx.plot([0.72, 0.72], [-0.45, 2.3], color=OURS, linestyle=(0, (1.5, 2)), linewidth=0.8, zorder=2)
    arrow = dict(arrowstyle="<|-|>", linewidth=0.9, shrinkA=0, shrinkB=0, mutation_scale=5)
    bx.annotate("", xy=(0.95, 1.5), xytext=(0.72, 1.5), arrowprops=dict(color=BAD, **arrow), zorder=4)
    bx.text(0.69, 1.5, "marginal gap .23", ha="right", va="center", fontsize=ps.fs(6.4), linespacing=1.0)
    bx.annotate("", xy=(0.72, 0.5), xytext=(0.55, 0.5), arrowprops=dict(color=OURS, **arrow), zorder=4)
    bx.text(0.52, 0.5, "certified: .55 < .72", ha="right", va="center", fontsize=ps.fs(6.4),
            linespacing=1.0)
    bx.set_xlim(0.0, 1.05)
    bx.set_ylim(-0.5, 2.45)
    bx.set_yticks([2, 1, 0])
    bx.set_yticklabels(["$z_1$", "$z_s$", "$z_2$"])
    bx.set_xticks([0.25, 0.5, 0.75, 1.0])
    bx.set_xticklabels([".25", ".5", ".75", "1"])
    bx.tick_params(axis="y", length=0)
    bx.spines["left"].set_visible(False)
    bx.set_xlabel("Plausible terminal value")

    # (c) the experiment ------------------------------------------------------
    ps.panel(cx, "c", "CD-Joint: shrink the contrast")
    off, centre = 0.12, np.array([1.0, 0.48])  # schematic axes: the boundary is mu_z = mu_y + eps
    xs = np.array([-0.5, 2.5])
    cx.fill_between(xs, xs - off, 3.0, color=soft_orange, linewidth=0, zorder=1)
    cx.plot(xs, xs - off, color=ORANGE, linewidth=0.9, zorder=2)
    cx.add_patch(Ellipse(centre, 1.0, 0.68, angle=45, facecolor="none", edgecolor=MUTED, linewidth=0.9,
                         linestyle=(0, (3, 2)), zorder=3))
    cx.add_patch(Ellipse(centre, 0.90, 0.19, angle=45, facecolor=OURS, alpha=0.30, edgecolor="none", zorder=4))
    cx.add_patch(Ellipse(centre, 0.90, 0.19, angle=45, facecolor="none", edgecolor=OURS, linewidth=1.1, zorder=5))
    g = np.array([-1.0, 1.0]) / np.sqrt(2.0)
    for sign in (1.0, -1.0):
        cx.annotate("", xy=centre + sign * 0.115 * g, xytext=centre + sign * 0.33 * g, zorder=6,
                    arrowprops=dict(arrowstyle="-|>", color=INK, linewidth=0.9, shrinkA=0, shrinkB=0, mutation_scale=6))
    cx.text(0.03, 0.97, "$a_1$ invalid", transform=cx.transAxes, ha="left", va="top", fontsize=ps.fs(6.6))
    cx.text(0.97, 0.97, "prior", transform=cx.transAxes, ha="right", va="top", fontsize=ps.fs(6.6), color=MUTED)
    cx.text(0.97, 0.03, "queries shrink\ncontrast $g$", transform=cx.transAxes, ha="right", va="bottom",
            fontsize=ps.fs(6.6), linespacing=1.0)
    cx.set_xlim(0.2, 1.7)
    cx.set_ylim(0.06, 0.92)
    cx.set_aspect("equal", adjustable="datalim")
    cx.set_xticks([])
    cx.set_yticks([])
    cx.set_xlabel("Best retained value $\\mu_y$")
    cx.set_ylabel("Excluded value $\\mu_z$")

    with warnings.catch_warnings():  # the equal-aspect panel adjusts its own data limits
        warnings.simplefilter("ignore", UserWarning)
        fig.savefig(out / "fig1_concept_overview.png", dpi=300)
        ps.save(fig, out / "fig1_concept_overview.pdf")


def _draw_mechanism_panels(ax, bx) -> None:
    """Panels (d)-(e) of Figure 2: structural overlap and the low-value proxy."""
    mean, lo, hi = _overlap_ratio()
    toy = {r["method"]: r for r in _csv(BAY / "e0_and_toy/summary_toy.csv")}

    ps.panel(ax, "d", "Shared support changes stopping")
    ax.grid(color=ps.GRID, linewidth=0.5)
    ax.fill_between(RHOS, lo, hi, color=OURS, alpha=0.18, linewidth=0)
    ax.plot(RHOS, mean, color=OURS, marker="o", markeredgecolor="white", markeredgewidth=0.7, zorder=4)
    ax.axhline(1.0, color=MUTED, linestyle=(0, (4, 2.5)), linewidth=0.7, zorder=2)
    ps.label(ax, 0.90, 1.0, "marginal stopping", dy=-2.5, ha="right", va="top", size=6.4, color=MUTED)
    ps.label(ax, RHOS[-1], mean[-1], f"{mean[-1]:.3f}", dy=5, dx=1, ha="center")
    _overlap_axis(ax)
    ax.set_ylim(0, 1.12)
    ax.set_yticks([0, 0.5, 1.0])
    ax.set_xlabel("Root-support overlap $\\rho$")
    ax.set_ylabel("Exact / marginal")

    ps.panel(bx, "e", "Queries to a low-value proxy")
    ps.xgrid(bx)
    names = ("Direct witness", "Bayes-IDS", "CD-Joint")
    keys = ("direct_witness_joint", "bayes_ids_joint", "contrast_directed_joint")
    vals = [100.0 * float(toy[k]["mean_proxy_frac"]) for k in keys]
    ys = np.arange(3)[::-1]
    bx.barh(ys, vals, height=0.56, color=(REF, ORANGE, OURS), edgecolor=ps.EDGE, linewidth=0.6, zorder=3)
    for y, v in zip(ys, vals):
        bx.annotate(f"{v:.1f}%", (v, y), xytext=(3, 0), textcoords="offset points", va="center", fontsize=ps.fs(6.8))
    bx.set_yticks(ys)
    bx.set_yticklabels(names)
    bx.set_xlim(0, 100)
    bx.set_xticks([0, 25, 50, 75, 100])
    bx.set_xlabel("Queries assigned to the proxy (%)")


PROTEIN_METHODS = (("kg", "KG", BLUE), ("gp_os", "GP-OS", ORANGE), ("cd_joint", "CD-Joint", OURS))
LANDSCAPES = (("gb1", "GB1"), ("trpb", "TmTrpB"))


def _grouped(ax, groups: int, series: int, width: float = 0.8):
    w = width / series
    base = np.arange(groups)
    return [base + (i - (series - 1) / 2) * w for i in range(series)], w


def _draw_protein_panels(ax, bx, cx, legend_host) -> None:
    """Panels (f)-(h) of Figure 2: protein campaigns under three stopping rules."""
    v14 = {(r["condition"], r["landscape"], r["method"]): r
           for r in _csv(BAY / "v14_protein_credible_ellipsoid/v14_protein_credible_summary.csv")}
    v13 = {(r["landscape"], r["method"]): r for r in _csv(BAY / "v13_protein_bed_vs_kg/v13_protein_summary.csv")
           if r["stopping_regime"] == "df_emp_bernstein" and abs(float(r["eps"]) - 0.015) < 1e-9}

    xs3, w3 = _grouped(ax, 2, 3, width=0.78)

    for axis, cond, scale, title, ylabel, fmt in (
        (ax, "B_chi95", 1000.0, "Joint credible ellipsoid", "Mean assays ($\\times 10^3$)", "{:.1f}"),
        (bx, "E_postrisk", 1.0, "Direct posterior-risk stop", "Mean assays", "{:.0f}"),
    ):
        ps.ygrid(axis)
        for (m, _, col), x in zip(PROTEIN_METHODS, xs3):
            rows = [v14[(cond, land, m)] for land, _ in LANDSCAPES]
            vals = [float(r["restricted_mean"]) / scale for r in rows]
            ps.bars(axis, x, vals, col, width=w3 * 0.9,
                    lo=[float(r["rm_ci95_lo"]) / scale for r in rows],
                    hi=[float(r["rm_ci95_hi"]) / scale for r in rows],
                    labels=[fmt.format(v) for v in vals], label_size=6.0)
        axis.set_xticks(range(2))
        axis.set_xticklabels([n for _, n in LANDSCAPES])
        axis.set_ylabel(ylabel)
    ps.panel(ax, "f", "Joint credible ellipsoid")
    ps.panel(bx, "g", "Posterior-risk stop")
    ax.set_ylim(0, 29.5)
    ax.set_yticks([0, 10, 20])
    bx.set_ylim(0, 290)
    bx.set_yticks([0, 100, 200])

    ps.panel(cx, "h", "Distribution-free")
    ps.ygrid(cx)
    df_methods = PROTEIN_METHODS + (("gp_root_info_df", "GP-Root-Info (DF)", PINK), ("df_os", "DF-OS", REF))
    xs5, w5 = _grouped(cx, 2, 5, width=0.86)
    for (m, _, col), x in zip(df_methods, xs5):
        vals = [100.0 * float(v13[(land, m)]["cert_rate"]) for land, _ in LANDSCAPES]
        ps.bars(cx, x, vals, col, width=w5 * 0.9, labels=["" if v > 99.5 else f"{v:.0f}" for v in vals], label_size=6.0)
    cx.set_xticks(range(2))
    cx.set_xticklabels([n for _, n in LANDSCAPES])
    cx.set_ylim(0, 118)
    cx.set_yticks([0, 50, 100])
    cx.set_ylabel("Certified (%)")

    legend_host.legend([Patch(facecolor=c, edgecolor=ps.EDGE, linewidth=0.6) for _, _, c in df_methods],
                       [n for _, n, _ in df_methods], loc="outside lower center", ncol=len(df_methods),
                       handlelength=0.9, handleheight=0.7, columnspacing=1.0)


# Light fills for the task schematics.
_SHARED_FILL = "#F8DCC8"  # shared outcomes (light orange)
_PRIVATE_FILL = "#E6DAF3"  # outcomes reachable from one action only (light purple)


def _node(ax, x, y, text, *, fill="white", edge=None, size=6.4, weight="normal", pad=0.22, color=None, z=4):
    ax.text(x, y, text, ha="center", va="center", fontsize=ps.fs(size), fontweight=weight, zorder=z,
            color=color or INK,
            bbox=dict(boxstyle=f"round,pad={pad},rounding_size=0.18", facecolor=fill, edgecolor=edge or ps.EDGE,
                      linewidth=0.7))


def _edge(ax, a, b, *, color=MUTED, lw=0.8, shrink=6.0, z=2, arrow=True):
    ax.annotate("", xy=b, xytext=a, zorder=z,
                arrowprops=dict(arrowstyle="-|>" if arrow else "-", color=color, linewidth=lw,
                                shrinkA=shrink, shrinkB=shrink, mutation_scale=5))


def _schematic_axes(ax):
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")


def _draw_simulated_task(ax) -> None:
    """(a) Synthetic overlap DAG: each root action reaches private terminals and a shared hub."""
    _schematic_axes(ax)
    ps.panel(ax, "a", "Simulated search graphs")
    _node(ax, 0.5, 0.93, "root", fill="white", size=6.0)
    xs = (0.17, 0.5, 0.83)
    for i, x in enumerate(xs, start=1):
        _edge(ax, (0.5, 0.93), (x, 0.66))
        _node(ax, x, 0.66, f"$a_{i}$", fill="white", edge=BLUE, size=6.6)
        for dx in (-0.07, 0.0, 0.07):
            _edge(ax, (x, 0.66), (x + dx, 0.38), color=ORANGE, lw=0.6, shrink=5.0)
            ax.plot([x + dx], [0.36], marker="s", markersize=4.0, color=_PRIVATE_FILL, markeredgecolor=ORANGE,
                    markeredgewidth=0.7, zorder=4)
        _edge(ax, (x, 0.66), (0.5 + (x - 0.5) * 0.45, 0.17), color=OURS, lw=0.8, shrink=5.0)
    ax.add_patch(FancyBboxPatch((0.06, 0.04), 0.88, 0.14, boxstyle="round,pad=0,rounding_size=0.04",
                                facecolor=_SHARED_FILL, edgecolor=OURS, linewidth=0.8, zorder=3))
    ax.text(0.5, 0.115, "shared terminals (fraction $\\rho$)", ha="center", va="center", fontsize=ps.fs(5.8),
            zorder=5)


def _seq(ax, x, y, seq, mutated=(), *, w=0.052, h=0.12):
    """Four amino-acid tiles centred at (x, y); mutated sites are filled orange."""
    for i, aa in enumerate(seq):
        cx = x + (i - 1.5) * w
        fill = PINK if i in mutated else "white"
        ax.add_patch(FancyBboxPatch((cx - w / 2 + 0.003, y - h / 2), w - 0.006, h,
                                    boxstyle="round,pad=0,rounding_size=0.01", facecolor=fill,
                                    edgecolor=ps.EDGE, linewidth=0.6, zorder=4))
        ax.text(cx, y, aa, ha="center", va="center", fontsize=ps.fs(6.2), zorder=5)


def _draw_protein_task(ax) -> None:
    """(b) Protein engineering: substitutions on GB1; two mutation orders reach the same variant."""
    _schematic_axes(ax)
    ps.panel(ax, "b", "Protein engineering")
    _seq(ax, 0.5, 0.86, "VDGV")
    for i, site in enumerate(("39", "40", "41", "54")):
        ax.text(0.5 + (i - 1.5) * 0.052, 0.965, site, ha="center", va="center", fontsize=ps.fs(4.8), color=MUTED)
    ax.text(0.5 + 2.2 * 0.052 + 0.01, 0.86, "parent", ha="left", va="center", fontsize=ps.fs(5.6), color=MUTED)
    left, right, bottom = (0.24, 0.5), (0.76, 0.5), (0.5, 0.13)
    _seq(ax, *left, "ADGV", mutated=(0,))
    _seq(ax, *right, "VWGV", mutated=(1,))
    _seq(ax, *bottom, "AWGV", mutated=(0, 1))
    _edge(ax, (0.45, 0.8), (0.3, 0.57), color=BLUE)
    _edge(ax, (0.55, 0.8), (0.7, 0.57), color=BLUE)
    ax.text(0.33, 0.7, "V39A", ha="right", va="center", fontsize=ps.fs(5.6), color=BLUE)
    ax.text(0.67, 0.7, "D40W", ha="left", va="center", fontsize=ps.fs(5.6), color=BLUE)
    _edge(ax, (0.3, 0.43), (0.45, 0.2), color=OURS)
    _edge(ax, (0.7, 0.43), (0.55, 0.2), color=OURS)
    ax.text(0.34, 0.27, "D40W", ha="right", va="center", fontsize=ps.fs(5.6), color=OURS)
    ax.text(0.66, 0.27, "V39A", ha="left", va="center", fontsize=ps.fs(5.6), color=OURS)
    ax.text(0.5 + 2.2 * 0.052 + 0.01, 0.13, "shared variant", ha="left", va="center", fontsize=ps.fs(5.6),
            color=OURS)


def _draw_workflow_task(ax) -> None:
    """(c) Agentic workflows: one module per stage, 3^4 = 81 configurations run by Qwen3-0.6B."""
    _schematic_axes(ax)
    ps.panel(ax, "c", "Agentic workflows")
    stages = (
        ("Tools", ("raw", "compact", "embed")),
        ("Plan", ("0-shot", "CoT", "1-shot")),
        ("Decode", ("greedy", "sample", "MBR")),
        ("Verify", ("parse", "norm", "repair")),
    )
    xs = (0.12, 0.37, 0.62, 0.87)
    ys = (0.73, 0.52, 0.31)
    chosen = (2, 1, 2, 2)
    pts = []
    for (name, mods), x, pick in zip(stages, xs, chosen):
        ax.text(x, 0.93, name, ha="center", va="center", fontsize=ps.fs(5.9), fontweight="bold")
        for j, (mod, y) in enumerate(zip(mods, ys)):
            on = j == pick
            _node(ax, x, y, mod, fill=_SHARED_FILL if on else "white", edge=OURS if on else REF,
                  size=5.3, pad=0.18, color=INK if on else MUTED)
        pts.append((x, ys[pick]))
    for a, b in zip(pts[:-1], pts[1:]):
        _edge(ax, a, b, color=OURS, lw=0.9, shrink=11.0)
    ax.text(0.5, 0.08, "$3^4=81$ workflows · Qwen3-0.6B · F$_1$ vs. gold", ha="center", va="center",
            fontsize=ps.fs(5.6), color=MUTED)


def fig2_main_results(out: Path) -> None:
    """Figure 2: (a)-(c) the three task families, (d)-(e) decision-relevant information, (f)-(h) protein stopping regimes."""
    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 3.62))
    tasks, top, bottom = fig.subfigures(3, 1, height_ratios=[1.08, 1.0, 1.3], hspace=0.03)
    ta, tb, tc = tasks.subplots(1, 3)
    _draw_simulated_task(ta)
    _draw_protein_task(tb)
    _draw_workflow_task(tc)
    ax, bx = top.subplots(1, 2)
    _draw_mechanism_panels(ax, bx)
    cx, dx, ex = bottom.subplots(1, 3)
    _draw_protein_panels(cx, dx, ex, bottom)
    ps.save(fig, out / "fig2_main_results.pdf")


# ----------------------------------------------------------------------------
# Appendix G
# ----------------------------------------------------------------------------
def fig3_acquisition_and_latency(out: Path) -> None:
    rows = {(r["condition"], r["policy"]): r for r in _csv(BAY / "v12_bed_vs_bo/v12_main64_summary.csv")
            if r["beta_mode"] == "posterior_credible"}
    conds = (("A_indep", "A", "(0, 0)"), ("B_struct", "B", "(.75, 0)"), ("C_stat", "C", "(0, .9)"), ("D_both", "D", "(.75, .9)"))
    pols = (("kg", "Correlated KG", BLUE), ("cd_joint", "CD-Joint", OURS))

    fig, (ax, bx) = ps.figure(2, height=1.95)
    ps.panel(ax, "a", "Evaluations to certification")
    ps.ygrid(ax)
    xs, w = _grouped(ax, 4, 2, width=0.68)
    for (p, name, col), x in zip(pols, xs):
        rs = [rows[(c, p)] for c, _, _ in conds]
        vals = [float(r["restricted_mean"]) / 1000.0 for r in rs]
        ps.bars(ax, x, vals, col, width=w * 0.9, legend=name,
                lo=[float(r["rm_ci95_lo"]) / 1000.0 for r in rs], hi=[float(r["rm_ci95_hi"]) / 1000.0 for r in rs],
                labels=[f"{v:.1f}" for v in vals], label_size=6.2)
    ax.set_xticks(range(4))
    ax.set_xticklabels([f"{a}\n{b}" for _, a, b in conds])
    ax.set_xlabel("Condition (overlap $\\omega$, correlation $\\rho$)")
    ax.set_ylabel("Mean evaluations ($\\times 10^3$)")
    ax.set_ylim(0, 8.4)
    ax.set_yticks([0, 2, 4, 6, 8])
    ax.legend(loc="upper right", ncol=2)

    ps.panel(bx, "b", "Evaluation-latency crossover")
    bx.grid(color=ps.GRID, linewidth=0.5)
    c = np.linspace(0, 10, 101)
    model = {}
    for p, name, col in pols:
        r = rows[("ALL", p)]
        tau, acq = float(r["restricted_mean"]), float(r["med_acq_ms_per_step"])
        model[p] = (tau / 1000.0, tau * acq / 1000.0)  # seconds per ms of latency, fixed seconds
        slope, icpt = model[p]
        bx.plot(c, icpt + slope * c, color=col, zorder=4, label=name)
    cross = (model["cd_joint"][1] - model["kg"][1]) / (model["kg"][0] - model["cd_joint"][0])
    ycross = model["kg"][1] + model["kg"][0] * cross
    bx.plot([cross, cross], [0, ycross], color=MUTED, linestyle=(0, (1.5, 2)), linewidth=0.8, zorder=3)
    bx.plot([cross], [ycross], marker="o", color=INK, markersize=3.6, zorder=5)
    ps.label(bx, cross, ycross, f"crossover at {cross:.1f} ms", dx=5, dy=-11, ha="left", va="top", size=6.6)
    bx.set_xlim(0, 10)
    bx.set_ylim(0, 56)
    bx.set_yticks([0, 20, 40])
    bx.set_xlabel("Evaluation latency (ms)")
    bx.set_ylabel("Modelled total time (s)")
    bx.legend(loc="upper left", handlelength=1.8)
    ps.save(fig, out / "fig3_acquisition_and_latency.pdf")


def fig4_overlap_mechanism(out: Path) -> None:
    mean, lo, hi = _overlap_ratio()
    er = {float(r["rho"]): r for r in _csv(V4 / "icml_figures_data/fig2a_overlap_sweep.csv")
          if r["suite"] == "overlap_256_box" and r["method"] == "exact_dag_lucb"}

    fig, (ax, bx) = ps.figure(2, height=1.85)
    ps.panel(ax, "a", "Passive stopping ratio")
    ax.grid(color=ps.GRID, linewidth=0.5)
    ax.fill_between(RHOS, lo, hi, color=OURS, alpha=0.18, linewidth=0)
    ax.plot(RHOS, mean, color=OURS, marker="o", markeredgecolor="white", markeredgewidth=0.7, zorder=4)
    for rho, v in zip(RHOS[2:], mean[2:]):
        ps.label(ax, rho, v, f"{v:.3f}", dy=4, dx=3, ha="left", size=6.4)
    _overlap_axis(ax)
    ax.set_xlim(-0.04, 1.0)
    ax.set_ylim(0, 1.12)
    ax.set_yticks([0, 0.25, 0.5, 0.75, 1.0])
    ax.set_xlabel("Support overlap $\\rho$")
    ax.set_ylabel("Exact / marginal observations")

    ps.panel(bx, "b", "Active exact-regret sampler (ER)")
    bx.grid(color=ps.GRID, linewidth=0.5)
    med = np.array([float(er[r]["steps_med"]) for r in RHOS]) / 1000.0
    q25 = np.array([float(er[r]["steps_q25"]) for r in RHOS]) / 1000.0
    q75 = np.array([float(er[r]["steps_q75"]) for r in RHOS]) / 1000.0
    bx.errorbar(RHOS, med, yerr=[med - q25, q75 - med], color=BLUE, marker="s", markeredgecolor="white",
                markeredgewidth=0.7, ecolor=INK, elinewidth=0.7, capsize=1.6, zorder=4)
    for rho, v in zip(RHOS, med):
        ps.label(bx, rho, v, f"{v:.1f}", dy=4, dx=3, ha="left", size=6.4)
    _overlap_axis(bx)
    bx.set_xlim(-0.04, 1.0)
    bx.set_ylim(0, 14)
    bx.set_yticks([0, 4, 8, 12])
    bx.set_xlabel("Support overlap $\\rho$")
    bx.set_ylabel("ER observations ($\\times 10^3$)")
    ps.save(fig, out / "fig4_overlap_mechanism.pdf")


def fig5_correlation_factorial(out: Path) -> None:
    runs = [r for r in _jsonl(BAY / "v8_exp3_factorial_phase/v8_exp3_phase_runs.jsonl") if abs(r["xi"]) < 1e-12]
    methods = (
        ("indep_box__os", "Empirical-Bernstein OS", REF),
        ("diag_gp__os", "Diagonal Gaussian OS", ORANGE),
        ("corr_gp__os", "Correlated GP OS", BLUE),
        ("corr_gp__cd", "CD-Joint", OURS),
    )
    fig, (ax,) = ps.figure(1, height=1.55, width=4.3)
    ps.xgrid(ax)
    ys = np.arange(len(methods))[::-1]
    for y, (m, _, col) in zip(ys, methods):
        steps = np.array([r["capped_steps"] for r in runs if r["method"] == m], dtype=float)
        med, q25, q75 = np.median(steps), np.percentile(steps, 25), np.percentile(steps, 75)
        ax.barh(y, med, height=0.56, color=col, edgecolor=ps.EDGE, linewidth=0.6, zorder=3)
        ax.plot([q25, q75], [y, y], color=INK, linewidth=0.7, zorder=4)
        ax.plot([q25, q75], [y, y], linestyle="none", marker="|", color=INK, markersize=3.2, markeredgewidth=0.7, zorder=4)
        ax.annotate(f"{med:,.0f}", (max(med, q75), y), xytext=(4, 0), textcoords="offset points", va="center", fontsize=ps.fs(6.8))
    ax.set_yticks(ys)
    ax.set_yticklabels([n for _, n, _ in methods])
    ax.set_xlim(0, 9000)
    ax.xaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:,.0f}"))
    ax.set_xlabel("Median evaluations to certification (lower is better)")
    ps.save(fig, out / "fig5_correlation_factorial.pdf")


def fig6_overlap_crossover(out: Path) -> None:
    rows = {float(r["rho"]): r for r in _csv(V4 / "exp8_external_baselines/summary_2x2_overlap256.csv")}
    cap = 1000.0
    er = [float(rows[r]["exact_dag_lucb_ms"]) for r in RHOS]
    lucb = [float(rows[r]["lucb_micro_marg_ms"]) for r in RHOS]
    done = [v < cap for v in lucb]

    fig, (ax,) = ps.figure(1, height=1.9, width=3.7)
    ax.grid(color=ps.GRID, linewidth=0.5)
    ax.set_yscale("log")
    ax.axhline(cap, color=MUTED, linestyle=(0, (4, 2.5)), linewidth=0.7, zorder=2)
    ps.label(ax, 0.0, cap, "1 s cap", dy=2.5, ha="left", size=6.4, color=MUTED)
    n_done = sum(done)
    ax.plot(RHOS[:n_done + 1], [min(v, cap) for v in lucb[:n_done + 1]], color=ORANGE, zorder=3)
    ax.plot(RHOS[n_done:], [cap] * (len(RHOS) - n_done), color=ORANGE, linestyle=(0, (1.5, 2)), zorder=3)
    ax.plot([r for r, d in zip(RHOS, done) if d], [v for v, d in zip(lucb, done) if d], linestyle="none",
            marker="s", color=ORANGE, markeredgecolor="white", markeredgewidth=0.7, zorder=4)
    ax.plot([r for r, d in zip(RHOS, done) if not d], [cap] * (len(RHOS) - n_done), linestyle="none", marker="^",
            markerfacecolor="white", markeredgecolor=ORANGE, markeredgewidth=1.0, markersize=5, zorder=4)
    ax.plot(RHOS, er, color=OURS, marker="o", markeredgecolor="white", markeredgewidth=0.7, zorder=5)
    _overlap_axis(ax)
    ax.set_ylim(40, 1700)
    _plain_log(ax, "y", (50, 100, 300, 1000))
    ax.set_xlabel("Support overlap $\\rho$")
    ax.set_ylabel("Cold time to certification (ms)")
    handles = [
        Line2D([], [], color=OURS, marker="o", markeredgecolor="white", markeredgewidth=0.7),
        Line2D([], [], color=ORANGE, marker="s", markeredgecolor="white", markeredgewidth=0.7),
        Line2D([], [], linestyle="none", marker="^", markerfacecolor="white", markeredgecolor=ORANGE, markeredgewidth=1.0),
    ]
    ax.legend(handles, ["Exact-Regret-DAG-LUCB", "LUCB-micro (marginal)", "LUCB-micro, capped"],
              loc="lower left", borderaxespad=0.6, handlelength=2.0)
    ps.save(fig, out / "fig6_overlap_crossover.pdf")


def fig7_inside_witness(out: Path) -> None:
    fam = {(r["family"], r["method"]): 100.0 * float(r["cert_rate"])
           for r in _csv(V4 / "exp11_hybrid_and_os/summary_hybrid_by_family.csv")}
    star = {r["method"]: 100.0 * float(r["cert_rate"])
            for r in _csv(V4 / "exp11_hybrid_and_os/summary_star_eps.csv") if abs(float(r["eps"])) < 1e-12}
    tasks = (("decoy_trap_16", "Decoy-16"), ("window_64", "Window-64"), ("hetero_support_256", "Hetero-256"), (None, "Tied-Star"))
    methods = (("ucb", "UCB-inside", BLUE), ("hybrid", "Safeguarded-LCB", OURS), ("opt_sep", "Optimistic-Separation", ORANGE))

    fig, (ax,) = ps.figure(1, height=1.8, width=4.3)
    ps.ygrid(ax)
    xs, w = _grouped(ax, len(tasks), len(methods), width=0.72)
    for (m, name, col), x in zip(methods, xs):
        vals = [star[m] if f is None else fam[(f, m)] for f, _ in tasks]
        ps.bars(ax, x, vals, col, width=w * 0.9, legend=name, labels=[f"{v:.0f}" for v in vals], label_size=6.2)
    ax.set_xticks(range(len(tasks)))
    ax.set_xticklabels([n for _, n in tasks])
    ax.set_ylim(0, 114)
    ax.set_yticks([0, 25, 50, 75, 100])
    ax.set_ylabel("Certified trials (%)")
    h, l = ax.get_legend_handles_labels()
    ps.legend_below(fig, h, l)
    ps.save(fig, out / "fig7_inside_witness.pdf")


# ----------------------------------------------------------------------------
# Appendices H-L (external figures referenced as supp_*.pdf)
# ----------------------------------------------------------------------------
def fig9_protein_credibility_audit(out: Path) -> None:
    lk = {(r["landscape"], r["method"]): r
          for r in _csv(BAY / "v14_protein_credible_ellipsoid/v14_protein_credible_summary.csv") if r["condition"] == "B_chi95"}
    names = [n for _, n, _ in PROTEIN_METHODS]
    cols = [c for _, _, c in PROTEIN_METHODS]

    fig, axes = ps.figure(3, height=1.95)
    xs = np.arange(3)
    for ax, letter, (land, lname), n, ymax in zip(axes[:2], "ab", LANDSCAPES, (200, 210), (31.0, 12.6)):
        rs = [lk[(land, m)] for m, _, _ in PROTEIN_METHODS]
        vals = [float(r["restricted_mean"]) / 1000.0 for r in rs]
        ps.panel(ax, letter, f"{lname} ($n={n}$)")
        ps.ygrid(ax)
        ps.bars(ax, xs, vals, cols, width=0.58,
                lo=[float(r["rm_ci95_lo"]) / 1000.0 for r in rs], hi=[float(r["rm_ci95_hi"]) / 1000.0 for r in rs],
                labels=[f"{v:.1f}k\n({100 * float(r['cert_rate']):.0f}%)" for v, r in zip(vals, rs)], label_size=6.2)
        ax.set_xticks(xs)
        ax.set_xticklabels(names)
        ax.set_ylim(0, ymax)
        ax.set_ylabel("Mean assays ($\\times 10^3$)")

    cx = axes[2]
    ps.panel(cx, "c", "Joint coverage")
    ps.ygrid(cx)
    gx, w = _grouped(cx, 2, 3, width=0.78)
    for (m, name, col), x in zip(PROTEIN_METHODS, gx):
        cov = [100.0 * float(lk[(land, m)]["joint_contrast_cov"]) for land, _ in LANDSCAPES]
        ps.bars(cx, x, cov, col, width=w * 0.9, labels=[f"{v:.0f}" for v in cov], label_size=6.2, legend=name)
    ps.reference(cx, 95.0, "95% nominal")
    cx.set_xticks(range(2))
    cx.set_xticklabels([n for _, n in LANDSCAPES])
    cx.set_ylim(0, 112)
    cx.set_yticks([0, 25, 50, 75, 100])
    cx.set_ylabel("Joint contrast coverage (%)")
    ps.save(fig, out / "supp_protein_credibility_audit.pdf")


def fig10_live_workflow_validation(out: Path) -> None:
    lk = {r["method"]: r for r in _csv(BAY / "v11_exp2_live_worfbench_36campaigns/v11_exp2_live_summary.csv")
          if r["scope_kind"] == "ALL"}
    methods = ("indep_os", "eb_acq_df_stop", "cd_joint_calibrated")
    ticks = ("DF-OS", "GP+DF", "EB+LOO")
    cols = (REF, ORANGE, OURS)
    xs = np.arange(3)
    rs = [lk[m] for m in methods]

    fig, (ax, bx, cx) = ps.figure(3, height=1.85)
    for a in (ax, bx, cx):
        ps.ygrid(a)
        a.set_xticks(xs)
        a.set_xticklabels(ticks)
        a.tick_params(axis="x", labelsize=ps.fs(6.6))

    ps.panel(ax, "a", "Certification")
    vals = [100.0 * float(r["cert_rate"]) for r in rs]
    ps.bars(ax, xs, vals, cols, width=0.58,
            lo=[100.0 * float(r["cert_cp95_lo"]) for r in rs], hi=[100.0 * float(r["cert_cp95_hi"]) for r in rs],
            labels=[f"{int(r['certified_count'])}/{int(r['campaigns'])}" for r in rs])
    ax.set_ylim(0, 118)
    ax.set_yticks([0, 25, 50, 75, 100])
    ax.set_ylabel("Campaigns certified (%)")

    ps.panel(bx, "b", "Fresh tokens")
    vals = [float(r["med_live_tokens"]) / 1000.0 for r in rs]
    ps.bars(bx, xs, vals, cols, width=0.58,
            lo=[float(r["q25_live_tokens"]) / 1000.0 for r in rs], hi=[float(r["q75_live_tokens"]) / 1000.0 for r in rs],
            labels=[f"{v:.1f}k" for v in vals])
    bx.set_ylim(0, 44)
    bx.set_ylabel("Median tokens ($\\times 10^3$)")

    ps.panel(cx, "c", "Held-out quality")
    vals = [float(r["mean_unseen_test_f1"]) for r in rs]
    ps.bars(cx, xs, vals, cols, width=0.58, labels=[f"{v:.3f}" for v in vals])
    cx.set_ylim(0, 0.56)
    cx.set_ylabel("Mean held-out $F_1$")
    ps.save(fig, out / "supp_live_workflow_validation.pdf")


def fig11_information_tracking(out: Path) -> None:
    rows_a = [r for r in _csv(BAY / "v8_exp2_info_tracking/v8_exp2_partA_summary.csv") if r["instance"] == "proxy_M5_d3"]
    rows_b = _csv(BAY / "v8_exp2_info_tracking/v8_exp2_partB_summary.csv")
    rows_c = {r["method"]: r for r in _csv(BAY / "v8_exp2_info_tracking/v8_exp2_partC_summary.csv")}
    style = {
        "indep_gauss_os": ("Independent OS", REF, "D"),
        "cd_joint": ("CD-Joint", OURS, "o"),
        "hybrid_cd_tracking": ("Hybrid CD$\\rightarrow$Track", PINK, "s"),
        "info_tracking": ("Info-Tracking", BLUE, "^"),
    }

    fig, (ax, bx, cx) = ps.figure(3, height=1.95)

    ps.panel(ax, "a", "Proxy DAG")
    ax.grid(color=ps.GRID, linewidth=0.5)
    deltas = sorted({float(r["delta"]) for r in rows_a}, reverse=True)
    lka = {(float(r["delta"]), r["method"]): float(r["med_norm_ratio"]) for r in rows_a}
    x = np.arange(len(deltas))
    for m in ("cd_joint", "hybrid_cd_tracking", "info_tracking"):
        _, col, mk = style[m]
        ax.plot(x, [lka[(d, m)] for d in deltas], color=col, marker=mk, markeredgecolor="white", markeredgewidth=0.7, zorder=4)
    ax.axhline(1.0, color=MUTED, linestyle=(0, (4, 2.5)), linewidth=0.7, zorder=2)
    ps.label(ax, x[-1], 1.0, "lower bound", dy=2, ha="right", size=6.4, color=MUTED)
    ax.set_xticks(x)
    ax.set_xticklabels([f"{d:g}".replace("0.", ".") if d >= 0.001 else "$10^{-4}$" for d in deltas])
    ax.tick_params(axis="x", labelsize=ps.fs(6.6))
    ax.set_ylim(0, 13)
    ax.set_yticks([0, 4, 8, 12])
    ax.set_xlabel("Confidence level $\\delta$")
    ax.set_ylabel("Median $\\tau\\,/\\,(T^{\\varepsilon}_{*}\\log(1/\\delta))$")

    ps.panel(bx, "b", "Gaussian DAGs")
    ps.ygrid(bx)
    scales = sorted({int(r["m_leaves"]) for r in rows_b})
    lkb = {(int(r["m_leaves"]), r["method"]): float(r["med_steps"]) / 1000.0 for r in rows_b}
    gx, w = _grouped(bx, len(scales), 3, width=0.78)
    for m, x in zip(("indep_gauss_os", "cd_joint", "info_tracking"), gx):
        _, col, _ = style[m]
        vals = [lkb[(s, m)] for s in scales]
        ps.bars(bx, x, vals, col, width=w * 0.9)
    bx.set_xticks(range(len(scales)))
    bx.set_xticklabels([str(s) for s in scales])
    bx.set_xlabel("Terminals $M$")
    bx.set_ylim(0, 5.6)
    bx.set_ylabel("Median evaluations ($\\times 10^3$)")

    ps.panel(cx, "c", "Multiple answers")
    ps.xgrid(cx)
    cx.grid(axis="x", which="major", color=ps.GRID, linewidth=0.5)
    order = ("indep_gauss_os", "cd_joint", "hybrid_cd_tracking", "info_tracking")
    ys = np.arange(len(order))[::-1]
    cx.set_xscale("log")
    for y, m in zip(ys, order):
        _, col, mk = style[m]
        r = rows_c[m]
        med, q25, q75 = float(r["med_steps"]), float(r["q25_steps"]), float(r["q75_steps"])
        capped = float(r["cert_rate"]) == 0.0
        cx.plot([q25, q75], [y, y], color=col, linewidth=1.6, solid_capstyle="round", zorder=3)
        cx.plot([med], [y], marker=mk, color="white" if capped else col, markeredgecolor=col if capped else "white",
                markeredgewidth=1.0 if capped else 0.7, markersize=5.2, zorder=4)
        txt = f"{med:,.0f} (cap)" if capped else f"{med:,.0f}"
        cx.annotate(txt, (max(med, q75), y), xytext=(-5 if capped else 5, 6 if capped else 0), textcoords="offset points",
                    va="center", ha="right" if capped else "left", fontsize=ps.fs(6.6))
    cx.set_yticks(ys)
    cx.set_yticklabels(["Indep. OS", "CD-Joint", "Hybrid", "Info-Track"])
    cx.set_ylim(-0.6, len(order) - 0.4)
    cx.set_xlim(20, 6000)
    _plain_log(cx, "x", (30, 100, 1000), "{:g}")
    cx.set_xlabel("Median evaluations (log)")

    handles = [Line2D([], [], color=style[m][1], marker=style[m][2], markeredgecolor="white", markeredgewidth=0.7)
               for m in order]
    fig.legend(handles, [style[m][0] for m in order], loc="outside lower center", ncol=4, handlelength=2.0)
    ps.save(fig, out / "supp_information_tracking.pdf")


def fig12_protein_calibration_robustness(out: Path) -> None:
    prows = {(r["landscape"], r["method"]): r
             for r in _csv(BAY / "v8_exp1_calibrated_proteins/v8_exp1_protein_summary.csv") if r["stratum"] == "all"}
    crows = _csv(BAY / "v8_exp1_calibrated_proteins/v8_exp1_controlled_summary.csv")

    fig, (ax, bx, cx) = ps.figure(3, height=1.95)

    ps.panel(ax, "a", "Assays to certify")
    ps.ygrid(ax)
    gx, w = _grouped(ax, 2, 2, width=0.7)
    for (m, name, col), x in zip((("indep_os", "Formal DF-OS", REF), ("cd_joint_calibrated", "Calibrated EB+LOO", OURS)), gx):
        vals = [float(prows[(land, m)]["med_steps_25k"]) / 1000.0 for land, _ in LANDSCAPES]
        ps.bars(ax, x, vals, col, width=w * 0.9, labels=[f"{v:.1f}k" for v in vals], legend=name)
    ax.set_xticks(range(2))
    ax.set_xticklabels([n for _, n in LANDSCAPES])
    ax.set_ylim(0, 25.5)
    ax.set_yticks([0, 5, 10, 15, 20])
    ax.set_ylabel("Median assays ($\\times 10^3$)")
    ax.legend(loc="upper left", borderaxespad=0.0)

    ps.panel(bx, "b", "Rough-kernel stress")
    ps.ygrid(bx)
    c3 = {r["method"]: r for r in crows if r["study"] == "C3_misspec_gp_cure"}
    ms = ("bayes_post_nominal", "cd_joint_nominal", "cd_joint_calibrated_eb")
    vals = [100.0 * float(c3[m]["false_cert_rate"]) for m in ms]
    ps.bars(bx, np.arange(3), vals, (BAD, ORANGE, OURS), width=0.58, labels=[f"{v:.1f}%" for v in vals])
    ps.reference(bx, 5.0, "$\\delta=5\\%$", dy=7)
    bx.set_xticks(range(3))
    bx.set_xticklabels(["Nominal\nBayes", "Nominal\nCD-Joint", "EB+LOO"])
    bx.tick_params(axis="x", labelsize=ps.fs(6.6))
    bx.set_ylim(0, 46)
    bx.set_ylabel("False certificates (%)")

    ps.panel(cx, "c", "Residual frontier")
    cx.grid(color=ps.GRID, linewidth=0.5)
    c4 = [r for r in crows if r["study"] == "C4_xi_eps_frontier"]
    xis = sorted({float(r["xi"]) for r in c4})
    lk4 = {(float(r["xi"]), r["method"]): 100.0 * float(r["cert_rate"]) for r in c4}
    cx.axvline(0.015, color=MUTED, linestyle=(0, (1.5, 2)), linewidth=0.8, zorder=2)
    cx.annotate("$2\\xi=\\varepsilon$", (0.015, 14), xytext=(3, 0), textcoords="offset points", fontsize=ps.fs(6.6),
                color=MUTED, va="center")
    for m, name, col, mk in (
        ("indep_os", "DF-OS", REF, "D"),
        ("cd_joint_hybrid", "Hybrid", PINK, "s"),
        ("cd_joint_robust", "Robust", BLUE, "o"),
    ):
        cx.plot(xis, [lk4[(xi, m)] for xi in xis], color=col, marker=mk, markeredgecolor="white", markeredgewidth=0.7,
                label=name, zorder=4)
    cx.set_xlim(-0.004, 0.084)
    cx.set_xticks([0, 0.02, 0.04, 0.06, 0.08])
    cx.set_xticklabels(["0", ".02", ".04", ".06", ".08"])
    cx.set_ylim(-6, 112)
    cx.set_yticks([0, 25, 50, 75, 100])
    cx.set_xlabel("Residual bound $\\xi$")
    cx.set_ylabel("Completion rate (%)")
    cx.legend(loc="center right", bbox_to_anchor=(1.0, 0.6), handlelength=2.0)
    ps.save(fig, out / "supp_protein_calibration_robustness.pdf")


def fig13_eprocess_safety_and_compute(out: Path) -> None:
    r_b = {r["method"]: r for r in _csv(BAY / "v9_exp3_switching_and_safety/v9_exp3_partB_summary.csv")
           if r["part"] == "B1_null_reset"}
    r_a = {r["method"]: float(r["med_null_calls"])
           for r in _csv(BAY / "v9_exp3_switching_and_safety/v9_exp3_partA_summary.csv")
           if r["sub_regime"] == "natural_hard_init"}
    d4 = {r["method"]: float(r["med_total_ms"]) / 1000.0
          for r in _csv(BAY / "v9_exp1_v34_vs_v33_dag/v9_exp1_summary.csv")
          if r["track"] == "gend_d4_bnb" and int(r["K"]) == 32 and abs(float(r["delta"]) - 0.01) < 1e-6}
    xs = np.arange(3)

    fig, (ax, bx, cx) = ps.figure(3, height=1.95)
    for a in (ax, bx, cx):
        ps.ygrid(a)
        a.set_xticks(xs)

    ps.panel(ax, "a", "Wealth preservation")
    ms = ("neg_ctrl_reset_on_revisit", "v33_preserved_all", "v34_preserved_skip")
    vals = [100.0 * float(r_b[m]["false_cert_rate"]) for m in ms]
    ps.bars(ax, xs, vals, (BAD, BLUE, OURS), width=0.58, labels=[f"{v:.1f}%" for v in vals])
    ps.reference(ax, 100.0 * float(r_b[ms[0]]["delta"]), "$\\delta=5\\%$", dy=7)
    ax.set_xticklabels(["Reset\n(invalid)", "Preserved\n(V33)", "Skip\n(V34)"])
    ax.tick_params(axis="x", labelsize=ps.fs(6.6))
    ax.set_ylim(0, 47)
    ax.set_ylabel("Null false certificates (%)")

    ps.panel(bx, "b", "Hard-switch cohort")
    vals = [r_a[m] for m in ("v33_all_action", "v34_bonferroni_j", "v34_full")]
    ps.bars(bx, xs, vals, (BLUE, ORANGE, OURS), width=0.58, labels=[f"{v:.0f}" for v in vals])
    bx.set_xticklabels(["Dense", "Local\nBonferroni", "Local IUT\n(V34)"])
    bx.tick_params(axis="x", labelsize=ps.fs(6.6))
    bx.set_ylim(0, 520)
    bx.set_ylabel("Median null-component solves")

    ps.panel(cx, "c", "$d=4$, $K=32$")
    vals = [d4[m] for m in ("v33_full", "v33_sparse", "v34_full")]
    ps.bars(cx, xs, vals, (BLUE, ORANGE, OURS), width=0.58, labels=[f"{v:.1f} s" for v in vals])
    cx.set_xticklabels(["Dense\n(V33)", "Sparse\nrefresh", "Sparse +\nlocal (V34)"])
    cx.tick_params(axis="x", labelsize=ps.fs(6.6))
    cx.set_ylim(0, 62)
    cx.set_ylabel("Median total compute (s)")
    ps.save(fig, out / "supp_eprocess_safety_and_compute.pdf")


def fig14_sparse_variance_tracking(out: Path) -> None:
    k64 = {r["method"]: float(r["med_total_ms"]) / 1000.0
           for r in _csv(BAY / "v9_exp1_v34_vs_v33_dag/v9_exp1_summary.csv")
           if r["track"] == "rank2_cubic" and int(r["K"]) == 64 and r["regime"] == "unique"
           and abs(float(r["delta"]) - 0.01) < 1e-6}
    lk = {(r["profile"], r["method"]): 100.0 * float(r["false_cert_rate"])
          for r in _csv(BAY / "v9_exp2_heteroscedastic_info/v9_exp2_partC_summary.csv")}

    fig, (ax, bx) = ps.figure(2, height=1.95, gridspec_kw={"width_ratios": [1.0, 1.15]})

    ps.panel(ax, "a", "$K=64$ rank-two ablation")
    ps.ygrid(ax)
    ms = ("v33_full", "v33_sparse", "v33_local", "v34_full")
    vals = [k64[m] for m in ms]
    ps.bars(ax, np.arange(4), vals, (BLUE, ORANGE, PINK, OURS), width=0.58, labels=[f"{v:.2f} s" for v in vals])
    ax.set_xticks(range(4))
    ax.set_xticklabels(["Dense\n(V33)", "Sparse\nonly", "Local\nonly", "Sparse +\nlocal (V34)"])
    ax.set_ylim(0, 39)
    ax.set_ylabel("Median cold wall time (s)")

    ps.panel(bx, "b", "Heteroscedastic stress")
    ps.ygrid(bx)
    profs = ("sig_025_025", "sig_050_200", "sig_025_400", "sig_400_400")
    gx, w = _grouped(bx, 4, 2, width=0.7)
    for (m, name, col), x in zip((("cd_joint_nom_sig1", "Nominal fixed-$\\sigma$", BAD),
                                  ("v34_vanilla", "Unknown-variance V34", OURS)), gx):
        vals = [lk[(p, m)] for p in profs]
        ps.bars(bx, x, vals, col, width=w * 0.9, labels=[f"{v:.0f}%" for v in vals], legend=name)
    ps.reference(bx, 5.0, "$\\delta=5\\%$", dy=7)
    bx.set_xticks(range(4))
    bx.set_xticklabels(["(.25, .25)", "(.5, 2)", "(.25, 4)", "(4, 4)"])
    bx.set_ylim(0, 72)
    bx.set_xlabel("True noise profile $(\\sigma_{\\mathrm{in}},\\sigma_{\\mathrm{out}})$")
    bx.set_ylabel("False certificates (%)")
    bx.legend(loc="upper left", borderaxespad=0.0)
    ps.save(fig, out / "supp_sparse_variance_tracking.pdf")


def fig15_native_solver_and_workflows(out: Path) -> None:
    paired = [r for r in _csv(BAY / "v10_exp1_cpp_v34_scaling/v10_exp1_cpp_speedup.csv") if r["py_total_ms"] != "NA"]
    gb1 = {r["method"]: r for r in _csv(BAY / "v10_exp2_real_heteroscedastic_v34/v10_exp2_summary.csv")
           if r["dataset"] == "gb1" and r["track"] == "projected_fixed_feat"}
    live = {r["method"]: r for r in _csv(BAY / "v10_exp3_live_worfbench_expanded/v10_exp3_live_summary.csv")
            if r["scope"] == "ALL"}

    fig, (ax, bx, cx) = ps.figure(3, height=1.95)

    # (a) paired Python / C++ wall time: dumbbells on a log axis (no bars: a log axis has no zero baseline).
    ps.panel(ax, "a", "B&B wall time")
    ax.grid(axis="y", color=ps.GRID, linewidth=0.5)
    ax.tick_params(axis="x", length=0)
    ax.set_yscale("log")
    for i, r in enumerate(paired):
        py, cpp = float(r["py_total_ms"]) / 1000.0, float(r["cpp_total_ms"]) / 1000.0
        ax.plot([i, i], [cpp, py], color=ps.AXIS, linewidth=0.9, zorder=3)
        ax.plot([i], [py], marker="D", color=REF, markeredgecolor="white", markeredgewidth=0.7, markersize=4.6, zorder=4)
        ax.plot([i], [cpp], marker="o", color=OURS, markeredgecolor="white", markeredgewidth=0.7, markersize=5.0, zorder=4)
        ax.annotate(f"{float(r['total_speedup_x']):.0f}$\\times$", (i, np.sqrt(py * cpp)), xytext=(4, 0),
                    textcoords="offset points", va="center", fontsize=ps.fs(6.6))
    ax.set_xticks(range(len(paired)))
    ax.set_xticklabels([f"{r['d']}, {r['K']}" for r in paired])
    ax.set_xlabel("$d$, $K$")
    ax.tick_params(axis="x", labelsize=ps.fs(6.6))
    ax.set_xlim(-0.5, len(paired) - 0.3)
    ax.set_ylim(0.04, 400)
    _plain_log(ax, "y", (0.1, 1, 10, 100))
    ax.set_ylabel("Median wall time (s)")
    ax.legend([Line2D([], [], linestyle="none", marker="D", color=REF, markeredgecolor="white"),
               Line2D([], [], linestyle="none", marker="o", color=OURS, markeredgecolor="white")],
              ["Python", "C++17"], loc="upper left", ncol=2, borderaxespad=0.0, handletextpad=0.1, columnspacing=0.8)

    # (b) projected heteroscedastic GB1: lollipop-free dot plot on a log axis.
    ps.panel(bx, "b", "Heteroscedastic GB1")
    bx.grid(axis="y", color=ps.GRID, linewidth=0.5)
    bx.tick_params(axis="x", length=0)
    bx.set_yscale("log")
    for i, (m, col, mk) in enumerate((("indep_student_os", REF, "D"), ("calibrated_eb_loo", OURS, "s"), ("v34_full_cpp", BLUE, "o"))):
        v = float(gb1[m]["med_samples"])
        capped = float(gb1[m]["cert_rate"]) < 0.5
        bx.plot([i], [v], marker=mk, markersize=5.6, color="white" if capped else col,
                markeredgecolor=col if capped else "white", markeredgewidth=1.0 if capped else 0.7, zorder=4)
        ps.label(bx, i, v, f"{v:,.0f}" + ("\n(cap)" if capped else ""), dy=5)
    bx.set_xticks(range(3))
    bx.set_xticklabels(["Student-$t$\nOS", "EB+\nLOO", "V34\n(C++)"])
    bx.tick_params(axis="x", labelsize=ps.fs(6.6))
    bx.set_xlim(-0.6, 2.6)
    bx.set_ylim(100, 400000)
    _plain_log(bx, "y", (100, 1000, 10000, 100000), "{:,.0f}")
    bx.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"$10^{{{int(round(np.log10(v)))}}}$"))
    bx.set_ylabel("Median assays")

    ps.panel(cx, "c", "Live campaigns")
    ps.ygrid(cx)
    ms = ("indep_os", "cd_joint_hybrid", "cd_joint_calibrated")
    vals = [float(live[m]["med_live_tokens"]) / 1000.0 for m in ms]
    runs = [int(live[m]["runs"]) for m in ms]
    cert = [round(float(live[m]["live_cert_rate"]) * n) for m, n in zip(ms, runs)]
    ps.bars(cx, np.arange(3), vals, (REF, PINK, OURS), width=0.58,
            labels=[f"{v:.1f}k\n{c}/{n} cert." for v, c, n in zip(vals, cert, runs)], label_size=6.2)
    cx.set_xticks(range(3))
    cx.set_xticklabels(["DF-OS", "Hybrid\nEB", "EB+LOO"])
    cx.tick_params(axis="x", labelsize=ps.fs(6.6))
    cx.set_ylim(0, 92)
    cx.set_yticks([0, 20, 40, 60, 80])
    cx.set_ylabel("Median fresh tokens ($\\times 10^3$)")
    ps.save(fig, out / "supp_native_solver_and_workflows.pdf")


def fig16_seven_method_cross_domain(out: Path) -> None:
    """Unified 7-method matched Gaussian acquisition comparison across all 4 benchmarks + CD-Joint ablation."""
    syn_rows = _csv(BAY / "v15_synthetic_7method/v15_synthetic_main64_full1000_summary.csv")
    syn_all = {r["acquisition_method"]: r for r in syn_rows if r["condition"] == "ALL"}
    syn_cond = {(r["condition"], r["acquisition_method"]): r for r in syn_rows}
    prot_rows = _csv(BAY / "v15_protein_7method/v15_protein_7method_summary.csv")
    prot = {
        (r["landscape"], r["cohort"], r["acquisition_method"]): r
        for r in prot_rows
        if r["stopping_rule"] == "credible_ellipsoid_chi95"
    }
    worf_all = {
        r["acquisition_method"]: r
        for r in _csv(BAY / "v15_worfbench_7method/v15_worfbench_full1000_summary.csv")
        if r["domain"] == "OVERALL" and r["stopping_rule"] == "credible_ellipsoid_chi95"
    }

    seven = (
        ("gp_ucb", "GP-UCB", BAD),
        ("gp_ts", "GP-TS", BAD),
        ("gp_ei", "Noisy GP-EI", BAD),
        ("kg", "Correlated KG", BLUE),
        ("gp_os", "GP-OS", ORANGE),
        ("gp_root_info", "GP-Root-Info", PINK),
        ("cd_joint", "CD-Joint", OURS),
    )

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.15))
    top, mid, bot = fig.subfigures(3, 1, height_ratios=[1.15, 1.15, 1.0], hspace=0.04)
    ax, bx = top.subplots(1, 2)
    cx, dx = mid.subplots(1, 2)
    (ex,) = (bot.subplots(1, 1),)

    ys = np.arange(len(seven))[::-1]
    labels_y = [n for _, n, _ in seven]

    def _hbar_panel(axis, letter, title, lookup, cap_k, xlim_k, xlabel, show_y=True, overlay=None):
        ps.panel(axis, letter, title)
        ps.xgrid(axis)
        for y, (m, _, col) in zip(ys, seven):
            r = lookup[m]
            v = float(r["restricted_mean"]) / 1000.0
            lo = float(r["rm_ci95_lo"]) / 1000.0
            hi = float(r["rm_ci95_hi"]) / 1000.0
            cert = 100.0 * float(r["cert_rate"])
            axis.barh(y, v, height=0.62, color=col, edgecolor=ps.EDGE, linewidth=0.55, zorder=3)
            if hi - lo > 0.05:
                axis.plot([lo, hi], [y, y], color=INK, linewidth=0.8, zorder=4)
            txt = f"{v:.1f}k ({cert:.0f}%)"
            x_txt = max(v, hi)
            if overlay is not None:
                ro = overlay[m]
                vo = float(ro["restricted_mean"]) / 1000.0
                co = 100.0 * float(ro["cert_rate"])
                axis.plot([vo], [y], marker="D", markersize=3.6, color="white",
                          markeredgecolor=INK, markeredgewidth=0.85, zorder=5)
                x_txt = max(x_txt, vo)
                txt = f"{v:.1f}k ({cert:.0f}%) | {co:.0f}%"
            axis.annotate(
                txt, (x_txt, y), xytext=(4.5 if overlay is not None else 3.2, 0),
                textcoords="offset points", va="center", ha="left", fontsize=ps.fs(5.9), color=INK,
                bbox=dict(boxstyle="square,pad=0.06", facecolor="white", edgecolor="none", alpha=0.85),
                zorder=6,
            )
        axis.axvline(cap_k, color=MUTED, linestyle=(0, (3, 2)), linewidth=0.7, zorder=2)
        axis.set_yticks(ys)
        axis.set_yticklabels(labels_y if show_y else [""] * len(seven))
        axis.set_xlim(0, xlim_k)
        axis.set_xlabel(xlabel)

    _hbar_panel(ax, "a", "Synthetic $M=64$ ($n=1{,}000$)", syn_all, 12.0, 18.2,
                "Mean evals ($\\times 10^3$)", show_y=True)
    _hbar_panel(bx, "b", "TmTrpB ($n=1{,}050$, 21 tmpls)",
                {m: prot[("trpb", "expanded", m)] for m, _, _ in seven}, 25.0, 38.0,
                "Mean assays ($\\times 10^3$)", show_y=False)
    _hbar_panel(cx, "c", "GB1 ($n=200$ bar; $\\diamond$ 50-tmpl $n=1{,}000$)",
                {m: prot[("gb1", "orig_cohort", m)] for m, _, _ in seven}, 25.0, 46.5,
                "Mean assays ($\\times 10^3$)", show_y=True,
                overlay={m: prot[("gb1", "expanded", m)] for m, _, _ in seven})
    _hbar_panel(dx, "d", "Cached WorFBench ($n=1{,}000$)", worf_all, 35.0, 53.5,
                "Mean evals ($\\times 10^3$)", show_y=False)

    # (e) CD-Joint safeguard & single-witness ablation across Conditions A-D + ALL
    ps.panel(ex, "e", "CD-Joint mechanism ablation on synthetic $M=64$ ($n=1{,}000$)")
    ps.ygrid(ex)
    conds = (("A_indep", "A (0,0)"), ("B_struct", "B (.75,0)"), ("C_stat", "C (0,.9)"),
             ("D_both", "D (.75,.9)"), ("ALL", "ALL (1,000)"))
    abl_pols = (
        ("cd_joint", "CD-Joint (full)", OURS),
        ("cd_joint_no_safeguard", "No safeguard", BAD),
        ("cd_joint_single_witness", "Single witness", PINK),
    )
    gx, w = _grouped(ex, len(conds), len(abl_pols), width=0.72)
    for (m, name, col), x in zip(abl_pols, gx):
        rs = [syn_cond[(c, m)] for c, _ in conds]
        vals = [float(r["restricted_mean"]) / 1000.0 for r in rs]
        lo = [float(r["rm_ci95_lo"]) / 1000.0 for r in rs]
        hi = [float(r["rm_ci95_hi"]) / 1000.0 for r in rs]
        lbls = [
            f"{v:.1f}k\n({100 * float(r['cert_rate']):.0f}%)" if float(r["cert_rate"]) < 0.999 else f"{v:.1f}k"
            for v, r in zip(vals, rs)
        ]
        ps.bars(ex, x, vals, col, width=w * 0.9, lo=lo, hi=hi, labels=lbls, label_size=5.8, legend=name)
    ex.set_xticks(range(len(conds)))
    ex.set_xticklabels([lbl for _, lbl in conds])
    ex.set_ylim(0, 14.5)
    ex.set_yticks([0, 4, 8, 12])
    ex.set_ylabel("Mean evals ($\\times 10^3$)")
    h, l = ex.get_legend_handles_labels()
    bot.legend(h, l, loc="outside lower center", ncol=3, handlelength=1.0, columnspacing=1.4)

    ps.save(fig, out / "supp_7method_cross_domain.pdf")


def fig17_margin_aware_cd_joint(out: Path) -> None:
    """Margin-Aware & Linearized MA-CD-Joint (v17 + v17b Phase B): cross-domain ratios, cert rates & trajectories."""
    pb = BAY / "v17_ma_cd_joint_phaseb"
    pb_lma = BAY / "v17b_lma_cd_joint_phaseb"
    all_rows = _csv(pb / "v17_phaseb_all_benchmarks_summary.csv")
    gb1_orig = _csv(pb / "v17_gb1_orig10_summary.csv")
    lookup = {(r["dataset"], r["acquisition_method"]): r for r in all_rows if r["scope"] == "ALL"}
    for r in gb1_orig:
        lookup[("gb1_orig10", r["acquisition_method"])] = r

    has_lma = (pb_lma / "v17b_phaseb_all_benchmarks_summary.csv").is_file()
    if has_lma:
        for r in _csv(pb_lma / "v17b_phaseb_all_benchmarks_summary.csv"):
            if r["scope"] == "ALL":
                lookup[(r["dataset"], r["acquisition_method"])] = r
        if (pb_lma / "v17b_gb1_orig10_summary.csv").is_file():
            for r in _csv(pb_lma / "v17b_gb1_orig10_summary.csv"):
                lookup[("gb1_orig10", r["acquisition_method"])] = r

    wf_tr = _csv(pb / "v17_worfbench_cached_trajectory_summary.csv")
    trpb_tr = _csv(pb / "v17_trpb_trajectory_summary.csv")
    if has_lma and (pb_lma / "v17b_worfbench_cached_trajectory_summary.csv").is_file():
        wf_tr = wf_tr + _csv(pb_lma / "v17b_worfbench_cached_trajectory_summary.csv")
    if has_lma and (pb_lma / "v17b_trpb_trajectory_summary.csv").is_file():
        trpb_tr = trpb_tr + _csv(pb_lma / "v17b_trpb_trajectory_summary.csv")

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 4.85))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.14, 1.05], hspace=0.06)
    ax, bx = top.subplots(1, 2, gridspec_kw={"width_ratios": [1.26, 1.0]})
    cx, dx, ex = bot.subplots(1, 3)

    benches = (
        ("synthetic_main64", "Synth\n$M{=}64$"),
        ("synthetic_confirm_freq_d8", "Synth\n$d{=}8$ AY"),
        ("worfbench_cached", "WorF\nBench"),
        ("trpb", "TmTrpB\n(21 tmpl)"),
        ("gb1_orig10", "GB1\n(10 tmpl)"),
    )
    comp_pols = (
        ("gp_os", "GP-OS", ORANGE),
        ("gp_root_info", "GP-Root-Info", "#56B4E9"),
        ("cd_joint_single_witness", "CD-Single", REF),
        ("ma_cd_joint_safe", "MA-CD-Safe", BLUE),
        *((("lma_cd_joint", "LMA-CD-Joint", OURS),) if has_lma else ()),
    )

    # (a) Paired restricted-mean ratio vs CD-Joint (1.00x dashed ref)
    ps.panel(ax, "a", "Cost ratio vs. CD-Joint (Phase B, $<1$ better)")
    ps.ygrid(ax)
    gx, w = _grouped(ax, len(benches), len(comp_pols), width=0.82)
    y_cap = 2.55
    for (m, name, col), xs in zip(comp_pols, gx):
        vals, lo, hi, lbls = [], [], [], []
        for ds, _ in benches:
            r = lookup[(ds, m)]
            v = float(r["ratio_vs_cd"])
            v_lo = float(r["ratio_vs_cd_ci95_lo"])
            v_hi = float(r["ratio_vs_cd_ci95_hi"])
            vals.append(min(v, y_cap))
            lo.append(min(v_lo, y_cap))
            hi.append(min(v_hi, y_cap))
            if v > y_cap:
                lbls.append(f"{v:.2f}x")
            elif m == ("lma_cd_joint" if has_lma else "ma_cd_joint_safe"):
                lbls.append(f"{v:.2f}")
            else:
                lbls.append("")
        ps.bars(ax, xs, vals, col, width=w * 0.9, lo=lo, hi=hi, labels=lbls, label_size=5.3, legend=name)
    ax.axhline(1.0, color="#555555", linestyle="--", linewidth=0.9, zorder=1)
    ax.annotate("CD-Joint = 1.00", xy=(2.0, 1.02), xytext=(2.0, 1.48),
                ha="center", va="bottom", fontsize=ps.fs(5.3), color="#444444",
                arrowprops=dict(arrowstyle="-", color="#777777", lw=0.65),
                bbox=dict(facecolor="white", edgecolor="none", pad=0.6, alpha=0.9), zorder=6)
    ax.set_xticks(range(len(benches)))
    ax.set_xticklabels([lbl for _, lbl in benches])
    ax.tick_params(axis="x", labelsize=ps.fs(6.1))
    ax.set_ylim(0, 2.95)
    ax.set_yticks([0.0, 0.5, 1.0, 1.5, 2.0, 2.5])
    ax.set_ylabel("Eval. ratio vs. CD-Joint")

    # (b) Certification rate (%) highlighting unconstrained MA-CD stall, single-witness collapse & LMA recovery
    ps.panel(bx, "b", "Certification rate (%)")
    ps.ygrid(bx)
    cert_pols = (
        ("cd_joint", "CD-Joint", PINK),
        *((("lma_cd_joint", "LMA-CD-Joint", OURS),) if has_lma else ()),
        ("ma_cd_joint_safe", "MA-CD-Safe", BLUE),
        ("cd_joint_single_witness", "CD-Single", REF),
        ("ma_cd_joint", "MA-CD (unconstr.)", BAD),
    )
    gx_b, w_b = _grouped(bx, len(benches), len(cert_pols), width=0.82)
    for (m, name, col), xs in zip(cert_pols, gx_b):
        vals = [100.0 * float(lookup[(ds, m)]["cert_rate"]) for ds, _ in benches]
        lo = [100.0 * float(lookup[(ds, m)]["cert_ci95_lo"]) for ds, _ in benches]
        hi = [100.0 * float(lookup[(ds, m)]["cert_ci95_hi"]) for ds, _ in benches]
        ps.bars(bx, xs, vals, col, width=w_b * 0.9, lo=lo, hi=hi, legend=name)
    bx.set_xticks(range(len(benches)))
    bx.set_xticklabels([lbl for _, lbl in benches])
    bx.tick_params(axis="x", labelsize=ps.fs(6.1))
    bx.set_ylim(0, 114)
    bx.set_yticks([0, 25, 50, 75, 100])
    bx.set_ylabel("Certified (%)")

    # Shared legend for top row
    h_a, l_a = ax.get_legend_handles_labels()
    h_b, l_b = bx.get_legend_handles_labels()
    seen_leg = {}
    for h, l in list(zip(h_a, l_a)) + list(zip(h_b, l_b)):
        if l not in seen_leg:
            seen_leg[l] = h
    top.legend(list(seen_leg.values()), list(seen_leg.keys()), loc="outside lower center",
               ncol=7 if has_lma else 6, handlelength=0.85, columnspacing=0.75, fontsize=ps.fs(5.9))

    # Bottom row: mechanistic trajectories
    traj_series = (
        *((("lma_cd_joint", "LMA-CD-Joint", OURS, "-", "D", 3.6),) if has_lma else ()),
        ("ma_cd_joint_safe", "MA-CD-Safe", BLUE, "-", "^", 3.2),
        ("cd_joint", "CD-Joint", PINK, "-", "o", 3.2),
        ("gp_os", "GP-OS", ORANGE, "--", "s", 2.9),
        ("ma_cd_joint", "MA-CD (unconstr.)", BAD, ":", "v", 2.9),
    )

    def _plot_traj(axis, rows, col_key, min_active=50, scale=1.0):
        for pol, name, col, ls, mk, ms in traj_series:
            sub = [r for r in rows if r["acquisition_method"] == pol and int(r["n_active"]) >= min_active]
            if not sub:
                continue
            xs = [int(r["checkpoint"]) for r in sub]
            ys = [scale * float(r[col_key]) for r in sub]
            is_hero = pol == ("lma_cd_joint" if has_lma else "ma_cd_joint_safe")
            axis.plot(xs, ys, color=col, linestyle=ls, marker=mk, markersize=ms,
                      linewidth=1.6 if is_hero else 1.2, label=name, zorder=5 if is_hero else 3)
        axis.set_xscale("log")
        ps.ygrid(axis)
        axis.set_xlabel("Evaluation step $t$")

    ps.panel(cx, "c", "WorFBench: progress $\\Psi(H_t)$")
    _plot_traj(cx, wf_tr, "mean_std_cert_progress", min_active=100, scale=1.0)
    cx.set_ylabel("Mean $\\min(1, H_t/\\beta_t)$")
    cx.set_ylim(0, 0.92)

    ps.panel(dx, "d", "TmTrpB: witness margin")
    _plot_traj(dx, trpb_tr, "mean_retained_witness_margin", min_active=100, scale=1.0)
    dx.set_ylabel("Mean $m_t(\\mathrm{in})-m_t(\\mathrm{out})$")
    dx.set_ylim(-0.03, 0.21)

    ps.panel(ex, "e", "WorFBench: in-set")
    _plot_traj(ex, wf_tr, "mean_inside_query_frac", min_active=100, scale=100.0)
    ex.set_ylabel("Inside-support queries (%)")
    ex.set_ylim(0, 105)

    h_c, l_c = cx.get_legend_handles_labels()
    bot.legend(h_c, l_c, loc="outside lower center", ncol=5, handlelength=1.1, columnspacing=0.95, fontsize=ps.fs(6.0))
    ps.save(fig, out / "supp_margin_aware_cd_joint.pdf")


def fig18_growing_dag_benchmarks(out: Path) -> None:
    """Growing Implicit Search DAGs (v16 Suites 1-4): formal separation, scaling, 10-site proteins & eta Pareto."""
    s1 = _csv(BAY / "v16_growing_scaling/v16_growing_scaling_summary.csv")
    s3 = _csv(BAY / "v16_growing_deep_proteins/v16_growing_deep_proteins_summary.csv")
    s4 = _csv(BAY / "v16_growing_measure_vs_expand/v16_growing_measure_vs_expand_summary.csv")

    fig, axes = plt.subplots(2, 2, figsize=(ps.TEXT_WIDTH, 4.65))
    ax, bx = axes[0]
    cx, dx = axes[1]

    pol_styles = (
        ("growing_cd_joint", "Growing CD-Joint", OURS, "-", "D", 4.0),
        ("growing_best_leaf", "Growing Best-Leaf", BLUE, "--", "s", 3.6),
        ("growing_gp_os", "Growing GP-OS", ORANGE, "-.", "o", 3.4),
        ("growing_marginal", "Growing Marginal", REF, ":", "^", 3.4),
    )

    # (a) Suite 1B: Formal exponential separation O(D) vs Omega(2^D)
    ps.panel(ax, "a", "Formal separation $G_D$: $|V_\\tau|$ vs. depth")
    ps.ygrid(ax)
    for pol, name, col, ls, mk, ms in pol_styles:
        sub = sorted([r for r in s1 if r["suite"] == "1B_formal_separation" and r["policy"] == pol],
                     key=lambda r: int(r["depth"]))
        xs = [int(r["depth"]) for r in sub]
        ys = [float(r["mean_nodes"]) for r in sub]
        ax.plot(xs, ys, color=col, linestyle=ls, marker=mk, markersize=ms,
                linewidth=1.6 if pol == "growing_cd_joint" else 1.3, label=name, zorder=4 if pol == "growing_cd_joint" else 3)
    ax.set_yscale("log")
    ax.set_xticks([4, 6, 8, 10, 12])
    ax.set_xlabel("DAG depth $D$ ($|Z| = 3\\cdot 2^{D-1}$)")
    ax.set_ylabel("Materialized nodes $|V_\\tau|$ (log)")
    ax.set_ylim(15, 8000)
    ps.label(ax, 12, 4144, "4,144\n(57.6x)", dy=-16, dx=-22, size=5.9, color=BLUE, weight="bold")
    ps.label(ax, 12, 72, "72\n($O(D)$)", dy=4, dx=-12, size=5.9, color=OURS, weight="bold")

    # (b) Suite 1A: Commuting DAG depth scaling up to |Z| = 5.22e7
    ps.panel(bx, "b", "Commuting DAG scaling")
    ps.ygrid(bx)
    for pol, name, col, ls, mk, ms in pol_styles:
        sub = sorted([r for r in s1 if r["suite"] == "1A_commuting_scaling" and r["policy"] == pol],
                     key=lambda r: int(r["total_leaf_count"]))
        xs = [float(r["total_leaf_count"]) for r in sub]
        ys = [float(r["restricted_mean_evals"]) for r in sub]
        lo = [float(r["evals_ci95_lo"]) for r in sub]
        hi = [float(r["evals_ci95_hi"]) for r in sub]
        bx.plot(xs, ys, color=col, linestyle=ls, marker=mk, markersize=ms,
                linewidth=1.6 if pol == "growing_cd_joint" else 1.3, label=name, zorder=4 if pol == "growing_cd_joint" else 3)
        bx.fill_between(xs, lo, hi, color=col, alpha=0.12, zorder=2)
    bx.set_xscale("log")
    bx.set_xlabel("Total implicit leaves $|Z|$ (log)")
    bx.set_ylabel("Mean evaluations")
    bx.set_ylim(0, 1650)
    bx.set_yticks([0, 400, 800, 1200, 1600])
    ps.label(bx, 5.22e7, 181.2, "181\n(0.009%)", dy=6, dx=-18, size=5.8, color=OURS, weight="bold")
    ps.label(bx, 5.22e7, 292.4, "292", dy=7, dx=-6, size=5.8, color=BLUE)

    # (c) Suite 3: Deep 10-site combinatorial protein mutagenesis up to |Z| = 2.41e9
    ps.panel(cx, "c", "10-site proteins ($|Z|$ up to $2.41\\times 10^9$)")
    ps.ygrid(cx)
    s3_map = {(r["landscape"], int(r["k_mut"]), r["policy"]): r for r in s3}
    horizons = (
        ("gb1_calibrated", 4, "GB1\n$k{=}4$"),
        ("gb1_calibrated", 6, "GB1\n$k{=}6$"),
        ("gb1_calibrated", 8, "GB1\n$k{=}8$"),
        ("trpb_calibrated", 4, "TrpB\n$k{=}4$"),
        ("trpb_calibrated", 6, "TrpB\n$k{=}6$"),
        ("trpb_calibrated", 8, "TrpB\n$k{=}8$"),
        ("trpb_calibrated", 10, "TrpB\n$k{=}10$\n(2.4B)"),
    )
    bar_pols = (
        ("growing_cd_joint", "Growing CD-Joint", OURS),
        ("growing_best_leaf", "Growing Best-Leaf", BLUE),
        ("growing_gp_os", "Growing GP-OS", ORANGE),
    )
    gx_c, w_c = _grouped(cx, len(horizons), len(bar_pols), width=0.80)
    for (pol, name, col), xs in zip(bar_pols, gx_c):
        vals = [float(s3_map[(l, k, pol)]["restricted_mean_evals"]) for l, k, _ in horizons]
        lo = [float(s3_map[(l, k, pol)]["evals_ci95_lo"]) for l, k, _ in horizons]
        hi = [float(s3_map[(l, k, pol)]["evals_ci95_hi"]) for l, k, _ in horizons]
        lbls = []
        for (l, k, _), v in zip(horizons, vals):
            if pol == "growing_cd_joint" and k in (8, 10):
                lbls.append(f"{v:.0f}")
            else:
                lbls.append("")
        ps.bars(cx, xs, vals, col, width=w_c * 0.9, lo=lo, hi=hi, labels=lbls, label_size=5.3)
    # Clean non-overlapping callout for Best-Leaf k=10 (1,498 assays, 52% cert)
    cx.annotate("1,498 (52%)", xy=(6.0, 1730), xytext=(5.55, 2170),
                ha="center", va="bottom", fontsize=ps.fs(5.3), color=BLUE, fontweight="bold",
                arrowprops=dict(arrowstyle="-", color=BLUE, lw=0.7),
                bbox=dict(facecolor="white", edgecolor="none", pad=0.6, alpha=0.9), zorder=6)
    cx.set_xticks(range(len(horizons)))
    cx.set_xticklabels([lbl for _, _, lbl in horizons])
    cx.tick_params(axis="x", labelsize=ps.fs(5.8))
    cx.set_ylim(0, 2480)
    cx.set_yticks([0, 500, 1000, 1500, 2000])
    cx.set_ylabel("Mean assays (cap 2,000)")

    # (d) Suite 4: Measure-vs-Expand eta Pareto frontier on 8-stage workflows
    ps.panel(dx, "d", "Measure-vs-Expand Pareto ($\\eta$)")
    ps.ygrid(dx)
    ps.xgrid(dx)
    eta_order = [0.0, 0.25, 0.5, 1.0, 2.0, float("inf")]
    for dom, d_lbl, col, mk in (
        ("workflow_8stage_b3", "$3^8{=}6.6\\mathrm{k}$", PINK, "o"),
        ("workflow_8stage_b4", "$4^8{=}65.5\\mathrm{k}$", OURS, "D"),
    ):
        sub = [r for r in s4 if r["domain"] == dom and r["policy"] == "growing_cd_joint"]
        by_e = {float(r["eta"]): r for r in sub}
        xs = [float(by_e[e]["mean_nodes"]) for e in eta_order]
        ys = [float(by_e[e]["restricted_mean_evals"]) for e in eta_order]
        dx.plot(xs, ys, color=col, marker=mk, markersize=4.0, linewidth=1.6, label=f"CD-Joint ({d_lbl})", zorder=4)
        # Annotate key eta points on b4 curve
        if dom == "workflow_8stage_b4":
            for e, txt, dxx, dyy in (
                (0.0, "$\\eta{=}0$", -18, 2),
                (0.25, "$\\eta{=}0.25$", 20, -4),
                (0.5, "$\\eta{=}0.5$", 18, -2),
                (float("inf"), "$\\eta{\\geq}2$", 15, 5),
            ):
                ps.label(dx, float(by_e[e]["mean_nodes"]), float(by_e[e]["restricted_mean_evals"]),
                         txt, dx=dxx, dy=dyy, size=5.6, color=OURS, weight="bold" if e == 0.25 else "normal")
        # Plot Best-Leaf comparator point
        bl = next(r for r in s4 if r["domain"] == dom and r["policy"] == "growing_best_leaf")
        dx.scatter([float(bl["mean_nodes"])], [float(bl["restricted_mean_evals"])],
                   color=BLUE, marker="s", s=26, edgecolor=ps.EDGE, linewidth=0.6, zorder=5,
                   label="Best-Leaf ($\\eta{=}1$)" if dom == "workflow_8stage_b4" else None)
    dx.set_xscale("log")
    dx.set_xlabel("Materialized nodes $|V_\\tau|$ (log)")
    dx.set_ylabel("Mean evaluations")
    dx.set_ylim(0, 1650)
    dx.set_yticks([0, 400, 800, 1200, 1600])
    dx.legend(loc="upper center", bbox_to_anchor=(0.48, 0.99), fontsize=ps.fs(5.6),
              handlelength=1.0, frameon=True, facecolor="white", framealpha=0.92, edgecolor="none")

    h, l = ax.get_legend_handles_labels()
    ps.legend_below(fig, h, l, ncol=4)
    ps.save(fig, out / "supp_growing_dag_benchmarks.pdf")


def fig19_growing_real_and_stress(out: Path) -> None:
    """Growing-DAG Suite 5: controlled bar_xi stress frontier (2.30M) & unsubsampled real GB1 (149k) / TrpB (159k)."""
    s5_path = BAY / "v16_growing_real_proteins_and_stress/v16_growing_real_proteins_and_stress_summary.csv"
    if not s5_path.is_file():
        return
    rows = _csv(s5_path)
    p5a = [r for r in rows if r["part"] == "5A_xi_stress"]
    p5b = [r for r in rows if r["part"] == "5B_real_unsubsampled"]

    fig, axes = plt.subplots(2, 2, figsize=(ps.TEXT_WIDTH, 4.55))
    ax, bx = axes[0]
    cx, dx = axes[1]

    # (a) & (b): Controlled bar_xi stress sweep on 10-site deep proteins (|Z*| = 2.30M)
    for axis, letter, ls_key, title in (
        (ax, "a", "gb1_calibrated", r"$\bar\xi$ stress: GB1-cal. ($2.30\mathrm{M}$)"),
        (bx, "b", "trpb_calibrated", r"$\bar\xi$ stress: TrpB-cal. ($2.30\mathrm{M}$)"),
    ):
        ps.panel(axis, letter, title)
        ps.ygrid(axis)
        for pol, name, col, lsty, mk in (
            ("growing_cd_joint", "Growing CD-Joint", OURS, "-", "D"),
            ("growing_best_leaf", "Growing Best-Leaf", BLUE, "--", "s"),
        ):
            sub = sorted(
                [r for r in p5a if r["landscape"] == ls_key and r["policy"] == pol],
                key=lambda r: float(r["working_xi"]),
            )
            xis = [1000.0 * float(r["working_xi"]) for r in sub]
            ys = [float(r["restricted_mean_evals"]) for r in sub]
            lo = [float(r["evals_ci95_lo"]) for r in sub]
            hi = [float(r["evals_ci95_hi"]) for r in sub]
            certs = [100.0 * float(r["cert_rate"]) for r in sub]
            axis.plot(xis, ys, color=col, linestyle=lsty, marker=mk, markersize=3.8,
                      linewidth=1.55 if pol == "growing_cd_joint" else 1.25, label=name,
                      zorder=4 if pol == "growing_cd_joint" else 3)
            axis.fill_between(xis, lo, hi, color=col, alpha=0.13, zorder=2)
            for xv, yv, cv in zip(xis, ys, certs):
                if cv < 99.5 and xv in (8.0, 15.0, 25.0):
                    if ls_key == "trpb_calibrated" and xv == 25.0:
                        dy = 8 if pol == "growing_cd_joint" else -12
                        dx_off = -12
                    else:
                        dy = 6 if pol == "growing_best_leaf" else -11
                        dx_off = -6
                    ps.label(axis, xv, yv, f"{cv:.0f}%", dx=dx_off, dy=dy, size=5.3, color=col)
        axis.set_xlabel("Epistatic residual bound $\\bar\\xi$ ($\\times 10^{-3}$)")
        axis.set_ylabel("Mean assays (cap 2,000)")
        axis.set_ylim(0, 2220)
        axis.set_yticks([0, 500, 1000, 1500, 2000])
        axis.set_xticks([0, 4, 8, 15, 25])
    ax.legend(loc="upper left", fontsize=ps.fs(5.8), frameon=True, facecolor="white", framealpha=0.9, edgecolor="none")

    # (c) Unsubsampled 20-AA Real Wet-Lab GB1 (149k) & TmTrpB (159k): materialized node fraction vs max_edits
    ps.panel(cx, "c", "Real 20-AA proteins: materialized fraction")
    ps.ygrid(cx)
    p5b_map = {
        (r["landscape"], int(r["depth_or_k"]), round(float(r["working_xi"]), 3), r["policy"]): r
        for r in p5b
    }
    depths = [2, 3, 4]
    for ls_key, xi_v, name, col, lsty, mk in (
        ("gb1", 0.0, "GB1 ($\\bar\\xi{=}0$, uncal.)", OURS, "-", "D"),
        ("gb1", 0.05, "GB1 ($\\bar\\xi{=}0.05$, guard)", OURS, "--", "o"),
        ("trpb", 0.0, "TrpB ($\\bar\\xi{=}0$, uncal.)", PINK, "-", "s"),
        ("trpb", 0.05, "TrpB ($\\bar\\xi{=}0.05$, guard)", PINK, "--", "^"),
    ):
        ys = [100.0 * float(p5b_map[(ls_key, k, xi_v, "growing_cd_joint")]["mean_expanded_frac"]) for k in depths]
        cx.plot(depths, ys, color=col, linestyle=lsty, marker=mk, markersize=3.8, linewidth=1.45, label=name, zorder=4)
    cx.set_yscale("log")
    cx.set_xticks(depths)
    cx.set_xticklabels(["$k{=}2$\n($2.2\\mathrm{k}$)", "$k{=}3$\n($29\\mathrm{k}$)", "$k{=}4$\n($149\\mathrm{k}/159\\mathrm{k}$)"])
    cx.set_ylabel("Materialized $|V_\\tau|/|Z^*|$ (%, log)")
    cx.set_ylim(0.5, 115)
    _plain_log(cx, "y", [1, 3, 10, 30, 100], fmt="{:g}%")
    cx.legend(loc="lower left", fontsize=ps.fs(5.5), frameon=True, facecolor="white", framealpha=0.92, edgecolor="none")

    # (d) Real 20-AA calibration audit: cert rate & false-cert rate (uncalibrated vs residual-guarded)
    ps.panel(dx, "d", "Real 20-AA: cert. vs. false-cert.")
    ps.ygrid(dx)
    groups = (
        ("gb1", 2, "GB1\n$k{=}2$"),
        ("gb1", 3, "GB1\n$k{=}3$"),
        ("gb1", 4, "GB1\n$k{=}4$"),
        ("trpb", 2, "TrpB\n$k{=}2$"),
        ("trpb", 3, "TrpB\n$k{=}3$"),
        ("trpb", 4, "TrpB\n$k{=}4$"),
    )
    audit_bars = (
        (0.0, "cert_rate", r"Cert. ($\bar\xi{=}0$, uncal.)", BLUE),
        (0.0, "false_cert_rate", r"False cert. ($\bar\xi{=}0$)", BAD),
        (0.05, "false_cert_rate", r"False cert. ($\bar\xi{=}0.05$)", OURS),
    )
    gx_d, w_d = _grouped(dx, len(groups), len(audit_bars), width=0.78)
    for (xi_v, key, name, col), xs in zip(audit_bars, gx_d):
        vals = [100.0 * float(p5b_map[(l, k, xi_v, "growing_cd_joint")][key]) for l, k, _ in groups]
        lbls = [f"{v:.0f}" if (key == "false_cert_rate" and xi_v == 0.0 and v > 0.5) else "" for v in vals]
        ps.bars(dx, xs, vals, col, width=w_d * 0.9, labels=lbls, label_size=5.3, legend=name)
    dx.set_xticks(range(len(groups)))
    dx.set_xticklabels([lbl for _, _, lbl in groups])
    dx.tick_params(axis="x", labelsize=ps.fs(5.8))
    dx.set_ylim(0, 142)
    dx.set_yticks([0, 25, 50, 75, 100])
    dx.set_ylabel("Rate (% of 30 campaigns)")
    dx.legend(loc="upper center", ncol=2, fontsize=ps.fs(5.2), columnspacing=0.8, handlelength=0.9,
              frameon=True, facecolor="white", framealpha=0.95, edgecolor="none")

    ps.save(fig, out / "supp_growing_real_and_stress.pdf")


def fig20_adaptive_and_mixtures(out: Path) -> None:
    """Programs B & E: Adaptive progress-gated CD-Joint (v18) & conic mixture-sparsity + Maurey audit (v21)."""
    v18_dev_p = BAY / "v18_adaptive_cd_joint/v18_dev_grid_summary.csv"
    v18_main_p = BAY / "v18_adaptive_cd_joint/v18_all_benchmarks_summary.csv"
    v21_sum_p = BAY / "v21_mixture_sparsity/v21_mixture_sparsity_summary.csv"
    v21_aud_p = BAY / "v21_mixture_sparsity/v21_maurey_bound_audit.csv"
    if not (v18_dev_p.is_file() and v18_main_p.is_file() and v21_sum_p.is_file() and v21_aud_p.is_file()):
        return

    r18_dev = _csv(v18_dev_p)
    r18_main = _csv(v18_main_p)
    r21_sum = _csv(v21_sum_p)
    r21_aud = _csv(v21_aud_p)

    # Also load v17 Phase B & v17b Phase B for matched reference bars on panel (b)
    v17_pb = _csv(BAY / "v17_ma_cd_joint_phaseb/v17_phaseb_all_benchmarks_summary.csv")
    v17b_pb = _csv(BAY / "v17b_lma_cd_joint_phaseb/v17b_phaseb_all_benchmarks_summary.csv")

    fig, axes = plt.subplots(2, 2, figsize=(ps.TEXT_WIDTH, 4.85))
    ax, bx = axes[0]
    cx, dx = axes[1]

    # (a) Program B Dev Sensitivity: Credit-gated vs Hard-gated LMA across gamma in {0.10, 0.25, 0.50, 0.75}
    ps.panel(ax, "a", "Dev $\\gamma$-sweep (credit vs. hard gate)")
    ps.ygrid(ax)
    ax.axhline(1.0, color=REF, linestyle="--", linewidth=0.85, zorder=1)
    gammas = [0.10, 0.25, 0.50, 0.75]
    dev_map = {(r["dataset"], r["acquisition_method"]): float(r["ratio_vs_cd"]) for r in r18_dev}
    dev_benches = (
        ("worfbench_cached", "WorFBench", OURS, "-", "D"),
        ("trpb", "TmTrpB", BLUE, "-", "s"),
        ("synthetic_confirm_freq_d8", "Synth $d{=}8$ AY", PINK, "-", "o"),
        ("synthetic_main64", "Synth $M{=}64$ (D)", ORANGE, "-", "^"),
    )
    for ds, lbl, col, ls, mk in dev_benches:
        ys_cr = [dev_map[(ds, f"dev_lma_g{g:.2f}")] for g in gammas]
        ys_hd = [dev_map[(ds, f"dev_hard_lma_g{g:.2f}")] for g in gammas]
        ax.plot(gammas, ys_cr, color=col, linestyle=ls, marker=mk, markersize=3.8, linewidth=1.45, label=lbl, zorder=4)
        ax.plot(gammas, ys_hd, color=col, linestyle=":", marker=mk, markersize=2.6, linewidth=0.95, alpha=0.55, zorder=2)
    ax.axvline(0.75, color="#444444", linestyle=":", linewidth=0.85, zorder=1)
    ps.label(ax, 0.75, 0.708, "$\\gamma^*=0.75$\n($\\leq 1.33\\times$)", dx=-42, dy=-4, size=5.3, color=OURS, weight="bold")
    ax.set_xticks(gammas)
    ax.set_xticklabels(["0.10", "0.25", "0.50", "0.75"])
    ax.set_xlabel("Progress-gate threshold $\\gamma$ (solid: credit; dotted: hard)")
    ax.set_ylabel("Dev eval. ratio vs. CD-Joint")
    ax.set_ylim(0.62, 1.44)
    ax.legend(loc="upper right", ncol=2, fontsize=ps.fs(4.8), handlelength=0.95, columnspacing=0.55,
              frameon=True, facecolor="white", framealpha=0.94, edgecolor="none")

    # (b) Program B Frozen Main: 4-benchmark paired ratio vs CD-Joint (<1 better!)
    ps.panel(bx, "b", "Frozen Main ($\\gamma^*{=}0.75$): vs. CD")
    ps.ygrid(bx)
    bx.axhline(1.0, color="#555555", linestyle="--", linewidth=0.85, zorder=1)
    m_main = {(r["dataset"], r["scope"], r["acquisition_method"]): r for r in r18_main}
    for r in v17_pb + v17b_pb:
        m_main[(r["dataset"], r["scope"], r["acquisition_method"])] = r
    main_benches = (
        ("worfbench_cached", "ALL", "WorF\nBench"),
        ("synthetic_main64", "D_both", "Synth\nCond D"),
        ("synthetic_confirm_freq_d8", "ALL", "Synth\n$d{=}8$ AY"),
        ("trpb", "ALL", "TmTrpB\n(21 tmpl)"),
    )
    main_pols = (
        ("adaptive_lma_cd", "Adapt. LMA-CD", OURS),
        ("adaptive_smooth_ma", "Adapt. Smooth", BLUE),
        ("adaptive_ma_cd", "Hard-Gate LMA", PINK),
        ("lma_cd_joint", "Ungated LMA", ORANGE),
        ("ma_cd_joint_safe", "MA-CD-Safe", BAD),
    )
    gx_b, w_b = _grouped(bx, len(main_benches), len(main_pols), width=0.82)
    for (pol, name, col), xs in zip(main_pols, gx_b):
        vals = [float(m_main[(ds, sc, pol)]["ratio_vs_cd"]) for ds, sc, _ in main_benches]
        lo = [float(m_main[(ds, sc, pol)]["ratio_vs_cd_ci95_lo"]) for ds, sc, _ in main_benches]
        hi = [float(m_main[(ds, sc, pol)]["ratio_vs_cd_ci95_hi"]) for ds, sc, _ in main_benches]
        lbls = [f"{v:.2f}" if pol == "adaptive_lma_cd" else "" for v in vals]
        ps.bars(bx, xs, vals, col, width=w_b * 0.9, lo=lo, hi=hi, labels=lbls, label_size=5.1, legend=name)
    bx.set_xticks(range(len(main_benches)))
    bx.set_xticklabels([lbl for _, _, lbl in main_benches])
    bx.set_ylabel("Eval. ratio vs. CD-Joint")
    bx.set_ylim(0.55, 1.32)
    bx.set_yticks([0.6, 0.8, 1.0, 1.2])
    bx.legend(loc="upper right", ncol=2, fontsize=ps.fs(4.7), handlelength=0.85, columnspacing=0.5,
              frameon=True, facecolor="white", framealpha=0.94, edgecolor="none")

    # (c) Program E (v21): Sample-complexity ratio vs unrestricted across witness sparsity k & covariance rank
    ps.panel(cx, "c", "Mixture sparsity ($k$-sparse vs. unr.)")
    ps.ygrid(cx)
    cx.axhline(1.0, color=REF, linestyle="--", linewidth=0.85, zorder=1)
    m21 = {(r["axis"], r["config"], r["policy"]): r for r in r21_sum}
    sp_x = ["$k{=}1$", "$k{=}2$", "$k{=}4$", "$k{=}8$", "Adapt.-$k$", "Unr."]
    sp_keys = ["k1_single", "k2", "k4", "k8", "adaptive_k", "unrestricted"]
    for ax_k, cfg, name, col, lsty, mk in (
        ("cov_rank", "rank=low", "Low-rank ($W{=}8$, $d{=}16$)", OURS, "-", "D"),
        ("spread", "spread=0.150_lead", "Low-rank (spread $0.15$)", BLUE, "--", "s"),
        ("feature_dim", "d=4", "Low-dim ($d{=}4$)", PINK, "-.", "o"),
        ("cov_rank", "rank=full", "Full-rank isotropic", ORANGE, ":", "^"),
    ):
        ys = [float(m21[(ax_k, cfg, pk)]["ratio_vs_unrestricted"]) for pk in sp_keys]
        lo = [float(m21[(ax_k, cfg, pk)]["ratio_ci95_lo"]) for pk in sp_keys]
        hi = [float(m21[(ax_k, cfg, pk)]["ratio_ci95_hi"]) for pk in sp_keys]
        cx.plot(range(len(sp_keys)), ys, color=col, linestyle=lsty, marker=mk, markersize=3.6,
                linewidth=1.5 if cfg == "rank=low" else 1.2, label=name, zorder=4 if cfg == "rank=low" else 3)
        if cfg == "rank=low":
            cx.fill_between(range(len(sp_keys)), lo, hi, color=col, alpha=0.14, zorder=2)
    ps.label(cx, 0, 1.327, "1.33x", dx=8, dy=3, size=5.4, color=OURS, weight="bold")
    ps.label(cx, 4, 1.012, "1.01x", dx=-6, dy=-12, size=5.3, color=OURS, weight="bold")
    cx.set_xticks(range(len(sp_x)))
    cx.set_xticklabels(sp_x)
    cx.set_xlabel("Witness support policy")
    cx.set_ylabel("Eval. ratio vs. unrestricted")
    cx.set_ylim(0.88, 1.48)
    cx.legend(loc="upper right", fontsize=ps.fs(4.9), handlelength=1.0, frameon=True,
              facecolor="white", framealpha=0.94, edgecolor="none")

    # (d) Program E (v21): Exact Maurey bound audit (Theorem M.6) at t=15 on rank=low (0/1,108 violations!)
    ps.panel(dx, "d", "Maurey bound audit (0/1,108 viol.)")
    ps.ygrid(dx)
    ks_aud = [1, 2, 4, 8]
    obs_m, sharp_m, sqrt_m = [], [], []
    for kv in ks_aud:
        sub = [r for r in r21_aud if r["axis"] == "cov_rank" and r["config"] == "rank=low" and int(r["k_max"]) == kv]
        obs_m.append(float(np.mean([float(r["excess_gap"]) for r in sub])))
        sharp_m.append(float(np.mean([float(r["maurey_sharp_bound"]) for r in sub])))
        sqrt_m.append(float(np.mean([float(r["maurey_sqrt_bound"]) for r in sub])))
    dx.plot(ks_aud, sqrt_m, color=REF, linestyle=":", marker="^", markersize=3.5, linewidth=1.2,
            label=r"$O(k^{-1/2})$ Maurey $\beta\sigma_{\mathrm{wit}}/\sqrt{k}$")
    dx.plot(ks_aud, sharp_m, color=BLUE, linestyle="--", marker="s", markersize=3.7, linewidth=1.4,
            label=r"Sharp $O(k^{-1})$ bound (Thm. M.6)")
    dx.plot(ks_aud, obs_m, color=OURS, linestyle="-", marker="D", markersize=4.1, linewidth=1.65,
            label=r"Observed $D_t^{(k)} - D_t$ ($t{=}15$)", zorder=5)
    dx.fill_between(ks_aud, obs_m, sharp_m, color=BLUE, alpha=0.09, zorder=2)
    for kv, ov in zip(ks_aud, obs_m):
        ps.label(dx, kv, ov, f"{ov:.3f}", dx=4 if kv < 8 else -14, dy=5 if kv < 4 else 6, size=5.2, color=OURS, weight="bold")
    dx.set_xticks(ks_aud)
    dx.set_xticklabels(["1", "2", "4", "8"])
    dx.set_xlabel("Maximum witness support $k$")
    dx.set_ylabel("Conic excess gap $D_t^{(k)} - D_t$")
    dx.set_ylim(-0.02, max(sqrt_m) * 1.16)
    dx.legend(loc="upper right", fontsize=ps.fs(4.9), handlelength=1.1, frameon=True,
              facecolor="white", framealpha=0.94, edgecolor="none")

    ps.save(fig, out / "supp_adaptive_and_mixtures.pdf")


def fig21_joint_cost_and_robustness(out: Path) -> None:
    """Programs A & F: Unified zero-peek Joint-Cost CD-Joint (v19) and misspecification robustness (v22)."""
    v19_path = BAY / "v19_joint_cost_growing/v19_joint_cost_summary.csv"
    v22_path = BAY / "v22_growing_robustness/v22_growing_robustness_summary.csv"
    if not (v19_path.is_file() and v22_path.is_file()):
        return
    r19 = _csv(v19_path)
    r22 = _csv(v22_path)

    fig, axes = plt.subplots(2, 2, figsize=(ps.TEXT_WIDTH, 4.70))
    ax, bx = axes[0]
    cx, dx = axes[1]

    # (a) & (b): Program A (v19) — total cost ratio vs Joint-Cost CD-Joint across c_exp / c_meas
    c_vals = [0.01, 0.1, 1.0, 10.0, 100.0]
    c_lbls = ["0.01", "0.1", "1", "10", "100"]
    pol19 = (
        ("joint_cost_cd_joint", "Joint-Cost (zero-tune)", OURS, "-", "D", 4.0),
        ("tuned_growing_cd_joint", "Pilot-Tuned CD ($\\eta^*$)", BLUE, "--", "s", 3.4),
        ("growing_cd_joint", "Fixed CD ($\\eta{=}1$)", PINK, "-.", "o", 3.4),
        ("measure_first", "Measure-First ($\\eta{=}\\infty$)", ORANGE, ":", "^", 3.2),
        ("expand_first", "Expand-First ($\\eta{=}0$)", BAD, ":", "v", 3.2),
    )
    m19 = {(r["domain"], round(float(r["c_exp"]), 4), r["policy"]): r for r in r19}
    for axis, letter, dom, title in (
        (ax, "a", "commuting_d5", "Commuting $D{=}5$ ($24\\mathrm{k}$ leaves)"),
        (bx, "b", "workflow_8stage_b4", "8-Stage Workflow ($4^8{=}65.5\\mathrm{k}$)"),
    ):
        ps.panel(axis, letter, title)
        ps.ygrid(axis)
        axis.axhline(1.0, color=REF, linestyle="--", linewidth=0.8, zorder=1)
        for pol, name, col, lsty, mk, ms in pol19:
            ys = [float(m19[(dom, c, pol)]["cost_ratio_vs_joint_cost"]) for c in c_vals]
            lo = [float(m19[(dom, c, pol)]["cost_ratio_vs_jc_ci95_lo"]) for c in c_vals]
            hi = [float(m19[(dom, c, pol)]["cost_ratio_vs_jc_ci95_hi"]) for c in c_vals]
            is_h = pol == "joint_cost_cd_joint"
            axis.plot(range(len(c_vals)), ys, color=col, linestyle=lsty, marker=mk, markersize=ms,
                      linewidth=1.7 if is_h else 1.2, label=name, zorder=5 if is_h else 3)
            if pol in ("tuned_growing_cd_joint", "growing_cd_joint"):
                axis.fill_between(range(len(c_vals)), lo, hi, color=col, alpha=0.12, zorder=2)
        axis.set_yscale("log")
        axis.set_xticks(range(len(c_vals)))
        axis.set_xticklabels(c_lbls)
        axis.set_xlabel("Relative expansion cost $c_{\\mathrm{exp}} / c_{\\mathrm{meas}}$")
        axis.set_ylabel("Total cost vs. Joint-Cost (log)")
        axis.set_ylim(0.55, 65.0 if dom == "commuting_d5" else 28.0)
        _plain_log(axis, "y", [1, 2, 5, 10, 20] if dom == "workflow_8stage_b4" else [1, 2, 5, 10, 30], fmt="{:g}x")
        # Crisp callout at c_exp = 0.01 showing speedup over Fixed CD (eta=1)
        v_fix = float(m19[(dom, 0.01, "growing_cd_joint")]["cost_ratio_vs_joint_cost"])
        ps.label(axis, 0, v_fix, f"{v_fix:.2f}x", dx=10, dy=4, size=5.6, color=PINK, weight="bold")
    ax.legend(loc="upper right", ncol=2, fontsize=ps.fs(4.8), handlelength=0.9, columnspacing=0.6,
              frameon=True, facecolor="white", framealpha=0.94, edgecolor="none")

    # (c): Program F (v22) — smooth misspecification certification rate vs bar_xi / eps
    ps.panel(cx, "c", "Smooth misspec.: cert. & safety")
    ps.ygrid(cx)
    m22_sm = {(round(float(r["xi_over_eps"]), 3), r["cert_mode"]): r for r in r22 if r["regime"] == "smooth_misspec"}
    xis_sm = [0.0, 0.1, 0.25, 0.5, 1.0, 2.0]
    modes22 = (
        ("hybrid_safeguard", "Hybrid Safeguard", OURS, "-", "D", 3.9),
        ("robust_global", "Robust Global ($\\bar\\xi\\sqrt{t}$)", BLUE, "--", "s", 3.4),
        ("model_based", "Model-Based ($\\bar\\xi{=}0$)", BAD, "-.", "o", 3.4),
    )
    for mode, name, col, lsty, mk, ms in modes22:
        ys = [100.0 * float(m22_sm[(x, mode)]["cert_rate"]) for x in xis_sm]
        lo = [100.0 * float(m22_sm[(x, mode)]["cert_ci95_lo"]) for x in xis_sm]
        hi = [100.0 * float(m22_sm[(x, mode)]["cert_ci95_hi"]) for x in xis_sm]
        cx.plot(xis_sm, ys, color=col, linestyle=lsty, marker=mk, markersize=ms,
                linewidth=1.6 if mode == "hybrid_safeguard" else 1.25, label=name, zorder=4 if mode == "hybrid_safeguard" else 3)
        cx.fill_between(xis_sm, lo, hi, color=col, alpha=0.11, zorder=2)
    # Callout on Model-Based 14% false certificates at xi/eps = 2.0 (high-contrast dark plum)
    cx.annotate("14% false\ncerts!", xy=(2.0, 94.0), xytext=(1.56, 80.0),
                ha="center", va="center", fontsize=ps.fs(5.4), color="#6B2D5C", fontweight="bold",
                arrowprops=dict(arrowstyle="->", color="#6B2D5C", lw=0.8),
                bbox=dict(facecolor="white", edgecolor="none", pad=0.6, alpha=0.94), zorder=6)
    cx.annotate("40% vs 32%\n(0% FC)", xy=(2.0, 40.0), xytext=(1.35, 22.0),
                ha="center", va="center", fontsize=ps.fs(5.3), color=OURS, fontweight="bold",
                arrowprops=dict(arrowstyle="->", color=OURS, lw=0.8),
                bbox=dict(facecolor="white", edgecolor="none", pad=0.6, alpha=0.92), zorder=6)
    cx.set_xlabel("True residual ratio $\\bar\\xi / \\varepsilon$")
    cx.set_ylabel("Certified (%)")
    cx.set_ylim(0, 114)
    cx.set_yticks([0, 25, 50, 75, 100])
    cx.set_xticks([0.0, 0.5, 1.0, 1.5, 2.0])
    cx.legend(loc="lower left", fontsize=ps.fs(5.3), handlelength=1.1, frameon=True,
              facecolor="white", framealpha=0.93, edgecolor="none")

    # (d): Program F (v22) — Adversarial Hidden Spike (+0.65): false-cert rate vs online detection rate
    ps.panel(dx, "d", "Adversarial spike ($+0.65$): audit")
    ps.ygrid(dx)
    m22_sp = {r["cert_mode"]: r for r in r22 if r["regime"] == "hidden_spike"}
    sp_order = (
        ("robust_global", "Robust\nGlobal"),
        ("model_based", "Model-\nBased"),
        ("hybrid_safeguard", "Hybrid\nSafeguard"),
    )
    sp_bars = (
        ("false_cert_rate", "False cert. (%)", BAD),
        ("misspec_detect_rate", "Online detected (%)", OURS),
    )
    gx_d, w_d = _grouped(dx, len(sp_order), len(sp_bars), width=0.72)
    for (key, name, col), xs in zip(sp_bars, gx_d):
        vals = [100.0 * float(m22_sp[m][key]) for m, _ in sp_order]
        lbls = [f"{v:.0f}%" if v > 0.5 else "0%" for v in vals]
        ps.bars(dx, xs, vals, col, width=w_d * 0.9, labels=lbls, label_size=5.6, legend=name)
    dx.set_xticks(range(len(sp_order)))
    dx.set_xticklabels([lbl for _, lbl in sp_order])
    dx.tick_params(axis="x", labelsize=ps.fs(6.0))
    dx.set_ylim(0, 105)
    dx.set_yticks([0, 25, 50, 75, 100])
    dx.set_ylabel("Rate (% of 50 campaigns)")
    dx.legend(loc="upper right", fontsize=ps.fs(5.4), handlelength=0.95, frameon=True,
              facecolor="white", framealpha=0.93, edgecolor="none")

    ps.save(fig, out / "supp_joint_cost_and_robustness.pdf")


def fig22_real_implicit_search(out: Path) -> None:
    """Program C (v20): Hidden-landscape lazy proteins (149k/159k) & 150 stratified model-free SameGame endgames."""
    v20_path = BAY / "v20_real_implicit_search/v20_real_implicit_search_summary.csv"
    if not v20_path.is_file():
        return
    r20 = _csv(v20_path)
    m20 = {(r["part"], r["landscape"], r["stratum_or_depth"], r["regime"], r["policy"]): r for r in r20}

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.10))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.02, 1.0], hspace=0.06)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) Part C1: Full 20-AA k=4 (149k GB1 / 159k TrpB) uncalibrated assays (cap 800)
    ps.panel(ax, "a", "Real 20-AA $k{=}4$: assays (uncal.)")
    ps.ygrid(ax)
    c1_pols = (
        ("growing_cd_joint", "Growing CD-Joint", OURS),
        ("joint_cost_cd_joint", "Joint-Cost CD", BLUE),
        ("growing_gp_root_info", "GP-Root-Info", PINK),
        ("progressive_widening_puct", "PW-PUCT", ORANGE),
        ("growing_best_leaf", "Best-Leaf", BAD),
    )
    c1_grps = (("trpb", "TmTrpB $k{=}4$\n($159.1\\mathrm{k}$)"), ("gb1", "GB1 $k{=}4$\n($149.4\\mathrm{k}$)"))
    gx_a, w_a = _grouped(ax, len(c1_grps), len(c1_pols), width=0.80)
    for (pol, name, col), xs in zip(c1_pols, gx_a):
        vals = [float(m20[("C1_real_proteins", ls, "k=4", "empirical_uncal", pol)]["restricted_mean_evals"]) for ls, _ in c1_grps]
        lo = [float(m20[("C1_real_proteins", ls, "k=4", "empirical_uncal", pol)]["evals_ci95_lo"]) for ls, _ in c1_grps]
        hi = [float(m20[("C1_real_proteins", ls, "k=4", "empirical_uncal", pol)]["evals_ci95_hi"]) for ls, _ in c1_grps]
        certs = [100.0 * float(m20[("C1_real_proteins", ls, "k=4", "empirical_uncal", pol)]["cert_rate"]) for ls, _ in c1_grps]
        lbls = [f"{v:.0f}\n({c:.0f}%)" if c > 1.0 else "0%" for v, c in zip(vals, certs)]
        ps.bars(ax, xs, vals, col, width=w_a * 0.9, lo=lo, hi=hi, labels=lbls, label_size=4.7, legend=name)
    ax.set_xticks(range(len(c1_grps)))
    ax.set_xticklabels([lbl for _, lbl in c1_grps])
    ax.set_ylabel("Mean assays (cap 800)")
    ax.set_ylim(0, 990)
    ax.set_yticks([0, 200, 400, 600, 800])

    # (b) Part C1: Full 20-AA k=4 materialized node fraction (%) under formal guarded (0/300 FC)
    ps.panel(bx, "b", "Real 20-AA $k{=}4$: nodes (guarded)")
    ps.ygrid(bx)
    gx_b, w_b = _grouped(bx, len(c1_grps), len(c1_pols), width=0.80)
    for (pol, name, col), xs in zip(c1_pols, gx_b):
        vals = [100.0 * float(m20[("C1_real_proteins", ls, "k=4", "formal_guarded", pol)]["mean_expanded_frac"]) for ls, _ in c1_grps]
        lbls = [f"{v:.1f}%" for v in vals]
        ps.bars(bx, xs, vals, col, width=w_b * 0.9, labels=lbls, label_size=5.0)
    bx.set_xticks(range(len(c1_grps)))
    bx.set_xticklabels([lbl for _, lbl in c1_grps])
    bx.set_ylabel("Materialized $|V_\\tau|/|Z^*|$ (%)")
    bx.set_ylim(0, 8.2)
    bx.set_yticks([0, 2, 4, 6, 8])
    h_a, l_a = ax.get_legend_handles_labels()
    top.legend(h_a, l_a, loc="outside lower center", ncol=5, handlelength=0.9, columnspacing=0.85, fontsize=ps.fs(5.7))

    # (c) & (d): Part C2 — 150 Stratified Model-Free (d=0) SameGame Endgames (0/750 false certs!)
    sg_strata = (
        ("S1_endgame_12_18", "$S_1$\n(12–18t)"),
        ("S2_endgame_19_26", "$S_2$\n(19–26t)"),
        ("S3_large_22_30_std", "$S_3$\n(22–30t)"),
    )
    sg_pols = (
        ("growing_cd_joint", "Growing CD-Joint", OURS),
        ("progressive_widening_uct", "PW-UCT (OS cert.)", BLUE),
        ("growing_best_leaf", "Best-Leaf", PINK),
        ("best_first_bnb", "Best-First B&B", ORANGE),
        ("growing_marginal", "Marginal", BAD),
    )

    ps.panel(cx, "c", "150 SameGame ($d{=}0$, 0 FC): cert.")
    ps.ygrid(cx)
    gx_c, w_c = _grouped(cx, len(sg_strata), len(sg_pols), width=0.82)
    for (pol, name, col), xs in zip(sg_pols, gx_c):
        vals = [100.0 * float(m20[("C2_samegame_150", "samegame", st, "formal_d0", pol)]["cert_rate"]) for st, _ in sg_strata]
        lo = [100.0 * float(m20[("C2_samegame_150", "samegame", st, "formal_d0", pol)]["cert_ci95_lo"]) for st, _ in sg_strata]
        hi = [100.0 * float(m20[("C2_samegame_150", "samegame", st, "formal_d0", pol)]["cert_ci95_hi"]) for st, _ in sg_strata]
        lbls = [f"{v:.0f}" if pol in ("growing_cd_joint", "best_first_bnb") and i > 0 else "" for i, v in enumerate(vals)]
        ps.bars(cx, xs, vals, col, width=w_c * 0.9, lo=lo, hi=hi, labels=lbls, label_size=5.0, legend=name)
    cx.set_xticks(range(len(sg_strata)))
    cx.set_xticklabels([lbl for _, lbl in sg_strata])
    cx.set_ylabel("Certified (% of 50 boards)")
    cx.set_ylim(0, 118)
    cx.set_yticks([0, 25, 50, 75, 100])

    ps.panel(dx, "d", "150 SameGame ($d{=}0$): evals")
    ps.ygrid(dx)
    gx_d, w_d = _grouped(dx, len(sg_strata), len(sg_pols), width=0.82)
    for (pol, name, col), xs in zip(sg_pols, gx_d):
        vals = [float(m20[("C2_samegame_150", "samegame", st, "formal_d0", pol)]["restricted_mean_evals"]) for st, _ in sg_strata]
        lo = [float(m20[("C2_samegame_150", "samegame", st, "formal_d0", pol)]["evals_ci95_lo"]) for st, _ in sg_strata]
        hi = [float(m20[("C2_samegame_150", "samegame", st, "formal_d0", pol)]["evals_ci95_hi"]) for st, _ in sg_strata]
        lbls = [f"{v:.0f}" if pol == "growing_cd_joint" and i > 0 else "" for i, v in enumerate(vals)]
        ps.bars(dx, xs, vals, col, width=w_d * 0.9, lo=lo, hi=hi, labels=lbls, label_size=5.0)
    dx.set_xticks(range(len(sg_strata)))
    dx.set_xticklabels([lbl for _, lbl in sg_strata])
    dx.set_ylabel("Mean evaluations (cap 1,000)")
    dx.set_ylim(0, 1120)
    dx.set_yticks([0, 250, 500, 750, 1000])

    h_c, l_c = cx.get_legend_handles_labels()
    bot.legend(h_c, l_c, loc="outside lower center", ncol=5, handlelength=0.9, columnspacing=0.85, fontsize=ps.fs(5.7))
    ps.save(fig, out / "supp_real_implicit_search.pdf")


def fig23_localized_stopping_and_proteins(out: Path) -> None:
    """App. O.1: 5x3 localized stopping factorial (v23) & 2,050-campaign measured proteins (v24)."""
    p23 = BAY / "v23_localized_factorial/summary.json"
    p24 = BAY / "v24_measured_proteins_localized/summary.json"
    if not (p23.is_file() and p24.is_file()):
        return
    s23 = json.loads(p23.read_text(encoding="utf-8"))
    s24 = json.loads(p24.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.15))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.02, 1.0], hspace=0.08)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) v23 matched-GP benchmarks: Full Ellipsoid vs Summed Tails vs Direct Post. Risk (Adaptive LMA-CD)
    ps.panel(ax, "a", "Matched GP (v23): stopping rules")
    ps.ygrid(ax)
    benches = (
        ("synthetic_m64", "Synth\n$M{=}64$"),
        ("worfbench", "WorFBench\n$M{=}81$"),
        ("gb1_matched_gp", "GB1 GP\n$M{=}539$"),
        ("trpb_matched_gp", "TrpB GP\n$M{=}670$"),
    )
    rules_a = (
        ("full_ellipsoid", "Full $\\chi^2$ Ellipsoid", BAD),
        ("direct_posterior_risk", "Direct Post. Risk (MC)", ORANGE),
        ("summed_tails", "Summed Tails (Prog. E)", OURS),
    )
    gx_a, w_a = _grouped(ax, len(benches), len(rules_a), width=0.78)
    for (rk, rname, col), xs in zip(rules_a, gx_a):
        vals, lo, hi = [], [], []
        for bk, _ in benches:
            c = s23["benchmarks"][bk]["cells"][f"adaptive_lma_cd__{rk}"]
            vals.append(float(c["mean_evals"]))
            lo.append(float(c["mean_evals_ci95"][0]))
            hi.append(float(c["mean_evals_ci95"][1]))
        lbls = [f"{v/1000:.1f}k" if v >= 1000 else f"{v:.0f}" for v in vals]
        ps.bars(ax, xs, vals, col, width=w_a * 0.9, lo=lo, hi=hi, labels=lbls, label_size=4.6, legend=rname)
    ax.set_yscale("log")
    ax.set_xticks(range(len(benches)))
    ax.set_xticklabels([lbl for _, lbl in benches])
    ax.set_ylabel("Mean evals (log scale)")
    ax.set_ylim(10, 12000)

    # (b) v23 Part B: Gap to exact variational characteristic time T_*^eps (d=4)
    ps.panel(bx, "b", "Gap to $T_*^\\varepsilon$ ($d{=}4$, Prog. III)")
    ps.ygrid(bx)
    pols_b = (
        ("cd_joint", "CD-Joint"),
        ("adaptive_lma_cd", "Adapt.\nLMA-CD"),
        ("gp_os", "GP-OS"),
        ("gp_root_info", "GP-Root"),
        ("kg", "Corr. KG"),
    )
    srules_b = (
        ("full_ellipsoid", "Full Ellipsoid", BAD),
        ("action_local_iut", "Action-Local IUT", BLUE),
        ("summed_tails", "Summed Tails", OURS),
    )
    gx_b, w_b = _grouped(bx, len(pols_b), len(srules_b), width=0.78)
    for (rk, rname, col), xs in zip(srules_b, gx_b):
        vals, lo, hi = [], [], []
        for pk, _ in pols_b:
            c = s23["benchmarks"]["gap_to_tstar_d4"]["cells"][f"{pk}__{rk}"]
            vals.append(float(c.get("mean_ratio_to_t_star", 0.0)))
            ci = c.get("ratio_to_t_star_ci95", [0.0, 0.0])
            lo.append(float(ci[0]))
            hi.append(float(ci[1]))
        ps.bars(bx, xs, vals, col, width=w_b * 0.9, lo=lo, hi=hi, legend=rname if rk == "action_local_iut" else None)
    bx.axhline(1.0, color="#444444", ls="--", lw=0.7)
    bx.set_yscale("log")
    bx.set_ylim(0.5, 130.0)
    bx.set_xticks(range(len(pols_b)))
    bx.set_xticklabels([lbl for _, lbl in pols_b], fontsize=ps.fs(5.3))
    bx.set_ylabel("$\\mathbb{E}[\\tau] / T_*^\\varepsilon$ (log)")
    h_a, l_a = ax.get_legend_handles_labels()
    h_b, l_b = bx.get_legend_handles_labels()
    top.legend(h_a + h_b, l_a + l_b, loc="outside lower center", ncol=4, handlelength=0.9, columnspacing=0.8, fontsize=ps.fs(5.6))

    # (c) & (d) v24 Measured GB1 (1,000 campaigns) & TmTrpB (1,050 campaigns)
    prot_pols = (
        ("kg", "Corr. KG", ORANGE),
        ("gp_os", "GP-OS", PINK),
        ("gp_root_info", "GP-Root", BLUE),
        ("cd_joint", "CD-Joint", "#4E79A7"),
        ("adaptive_lma_cd", "Adapt. LMA-CD", OURS),
        ("adaptive_lma_cd_tail_coupled", "Tail-Coupled LMA", "#2CA02C"),
    )
    for sub_ax, dk, title_s, plab in (
        (cx, "gb1_all50", "Measured GB1 ($n{=}1{,}000$, 50 tmpl.)", "c"),
        (dx, "trpb_all21", "Measured TmTrpB ($n{=}1{,}050$)", "d"),
    ):
        ps.panel(sub_ax, plab, title_s)
        ps.ygrid(sub_ax)
        d_cells = s24["datasets"][dk]["cells"]
        grp_rules = (("full_ellipsoid", "Full $\\chi^2$\nEllipsoid"), ("summed_tails", "Summed\nTails"), ("direct_posterior_risk", "Direct Post.\nRisk (MC)"))
        gx_p, w_p = _grouped(sub_ax, len(grp_rules), len(prot_pols), width=0.84)
        for (pk, pname, col), xs in zip(prot_pols, gx_p):
            vals, lo, hi, xs_use = [], [], [], []
            for gi, (rk, _) in enumerate(grp_rules):
                key = f"{pk}__{rk}"
                if key not in d_cells:
                    continue
                c = d_cells[key]
                xs_use.append(xs[gi])
                vals.append(float(c["mean_evals"]))
                lo.append(float(c["mean_evals_ci95"][0]))
                hi.append(float(c["mean_evals_ci95"][1]))
            ps.bars(
                sub_ax, np.asarray(xs_use), vals, col, width=w_p * 0.9, lo=lo, hi=hi,
                legend=pname if plab == "c" else None,
            )
        sub_ax.set_yscale("log")
        sub_ax.set_xticks(range(len(grp_rules)))
        sub_ax.set_xticklabels([lbl for _, lbl in grp_rules])
        sub_ax.set_ylabel("Mean assays (log scale)")
        sub_ax.set_ylim(50, 35000)

    h_c, l_c = cx.get_legend_handles_labels()
    bot.legend(h_c, l_c, loc="outside lower center", ncol=3, handlelength=0.9, columnspacing=0.8, fontsize=ps.fs(5.5))
    ps.save(fig, out / "supp_localized_stopping_and_proteins.pdf")


def fig24_lipschitz_and_discovery_oracle(out: Path) -> None:
    """App. N: Local Lipschitz phase transition (v25) & exact finite-catalog LP oracle gap (v26)."""
    p25 = BAY / "v25_lipschitz_robust_growing/summary.json"
    p26 = BAY / "v26_exact_discovery_oracle/summary.json"
    if not (p25.is_file() and p26.is_file()):
        return
    s25 = json.loads(p25.read_text(encoding="utf-8"))
    s26 = json.loads(p26.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.05))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.0, 1.0], hspace=0.09)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) v25 Part A: Total queries across Lipschitz constant L -> spike (L=inf)
    ps.panel(ax, "a", "Lipschitz sweep ($|Z^*|{=}128$, v25)")
    ps.ygrid(ax)
    regimes = ("L_0.00", "L_0.03", "L_0.08", "L_0.20", "L_0.50", "L_1.20", "spike_unreg")
    r_lbls = ("0", ".03", ".08", ".20", ".50", "1.2", "Spike\n($\\infty$)")
    pols_25 = (
        ("local_lipschitz_cd", "Local Lipschitz CD (0 FC)", OURS, "-o"),
        ("global_xi", "Global $\\bar\\xi$ (0 FC)", BLUE, "--s"),
        ("exhaustive_model_free", "Exhaustive Model-Free (0 FC)", ORANGE, ":^"),
        ("uncalibrated_linear", "Uncal. Linear (23% FC@Spike)", BAD, "-.x"),
    )
    xs_r = np.arange(len(regimes))
    for pk, pname, col, fmt in pols_25:
        ys = [float(s25["part_a_sweep"][f"{rg}__{pk}"]["mean_total_queries"]) for rg in regimes]
        lo = [float(s25["part_a_sweep"][f"{rg}__{pk}"]["mean_total_queries_ci95"][0]) for rg in regimes]
        hi = [float(s25["part_a_sweep"][f"{rg}__{pk}"]["mean_total_queries_ci95"][1]) for rg in regimes]
        ax.plot(xs_r, ys, fmt, color=col, lw=1.2, ms=3.4, label=pname)
        ax.fill_between(xs_r, lo, hi, color=col, alpha=0.14, lw=0)
    ax.set_xticks(xs_r)
    ax.set_xticklabels(r_lbls, fontsize=ps.fs(5.5))
    ax.set_xlabel("Residual Lipschitz constant $L$")
    ax.set_ylabel("Mean total queries")
    ax.set_ylim(200, 1180)

    # (b) v25 Part B: Materialized terminal fraction vs |Z*| (smooth L=0.05 vs Spike)
    ps.panel(bx, "b", "Covering-number vs. $\\Omega(N)$ scaling")
    ps.ygrid(bx)
    ns = (32, 64, 128, 256)
    xs_n = np.arange(len(ns))
    for rg, pk, lbl, col, fmt in (
        ("L_0.05", "local_lipschitz_cd", "Local Lip. ($L{=}0.05$)", OURS, "-o"),
        ("L_0.05", "global_xi", "Global $\\bar\\xi$ ($L{=}0.05$)", BLUE, "--s"),
        ("spike_unreg", "local_lipschitz_cd", "Local Lip. (Spike $L{=}\\infty$)", PINK, "-.d"),
        ("L_0.05", "exhaustive_model_free", "Exhaustive Model-Free", ORANGE, ":^"),
    ):
        ys = [100.0 * float(s25["part_b_scaling"][f"{rg}__{n}__{pk}"]["mean_frac_leaves"]) for n in ns]
        bx.plot(xs_n, ys, fmt, color=col, lw=1.2, ms=3.5, label=lbl)
    bx.set_xticks(xs_n)
    bx.set_xticklabels([str(n) for n in ns])
    bx.set_xlabel("Total implicit leaves $|Z^*|$")
    bx.set_ylabel("Materialized leaves (%)")
    bx.set_ylim(45, 106)
    bx.legend(loc="lower left", fontsize=ps.fs(5.2), frameon=True, framealpha=0.9)
    h_a, l_a = ax.get_legend_handles_labels()
    top.legend(h_a, l_a, loc="outside lower center", ncol=2, handlelength=1.4, columnspacing=1.0, fontsize=ps.fs(5.5))

    # (c) v26 Overall optimality ratio E[C] / C_LP* across 18 exact-LP regimes (36,000 episodes)
    ps.panel(cx, "c", "Exact LP oracle gap (18 regimes, v26)")
    ps.ygrid(cx)
    p26_list = (
        ("exact_lp_oracle", "Exact LP\nOracle", "#555555"),
        ("joint_cost_cd", "Joint-Cost\nCD", OURS),
        ("fixed_eta_cd", "Fixed-$\\eta$\nCD", BLUE),
        ("measurement_first", "Meas.-\nFirst", ORANGE),
        ("discovery_first", "Disc.-\nFirst", BAD),
    )
    vals_c = [float(s26["overall_by_policy"][pk]["mean_optimality_ratio"]) for pk, _, _ in p26_list]
    lo_c = [float(s26["overall_by_policy"][pk]["mean_optimality_ratio_ci95"][0]) for pk, _, _ in p26_list]
    hi_c = [float(s26["overall_by_policy"][pk]["mean_optimality_ratio_ci95"][1]) for pk, _, _ in p26_list]
    for xi, (pk, plbl, col) in enumerate(p26_list):
        ps.bars(cx, np.array([xi]), [vals_c[xi]], col, width=0.62, lo=[lo_c[xi]], hi=[hi_c[xi]], labels=[f"{vals_c[xi]:.2f}x"], label_size=5.3)
    cx.axhline(1.0, color="#444444", ls="--", lw=0.7)
    cx.axhline(1.25, color=OURS, ls=":", lw=0.9)
    cx.annotate(
        "$1/(1{-}2\\delta){=}1.25\\times$",
        xy=(0.45, 1.25),
        xytext=(-0.44, 1.66),
        color=OURS,
        fontsize=ps.fs(4.9),
        ha="left",
        va="bottom",
        arrowprops=dict(arrowstyle="->", color=OURS, lw=0.65, shrinkA=1, shrinkB=2),
    )
    cx.set_xticks(range(len(p26_list)))
    cx.set_xticklabels([plbl for _, plbl, _ in p26_list], fontsize=ps.fs(5.3))
    cx.set_ylabel("Mean cost / $C_{\\mathrm{LP}}^*$")
    cx.set_ylim(0, 2.20)

    # (d) v26 Cost ratio sweep on M=4, p_err=0.04 across c_exp / c_meas in {0.25, 1.0, 4.0}
    ps.panel(dx, "d", "Cost-ratio adaptation ($M{=}4, p{=}0.04$)")
    ps.ygrid(dx)
    ratios_d = ("0.25", "1.00", "4.00")
    gx_d, w_d = _grouped(dx, len(ratios_d), 4, width=0.80)
    for (pk, pname, col), xs in zip(
        (
            ("joint_cost_cd", "Joint-Cost CD", OURS),
            ("fixed_eta_cd", "Fixed-$\\eta$ CD", BLUE),
            ("measurement_first", "Meas.-First", ORANGE),
            ("discovery_first", "Disc.-First", BAD),
        ),
        gx_d,
    ):
        ys = [float(s26["by_condition"][f"M4_r{r}_p0.04__{pk}"]["gap_ratio_to_lp_opt"]) for r in ratios_d]
        lo = [float(s26["by_condition"][f"M4_r{r}_p0.04__{pk}"]["gap_ratio_ci95"][0]) for r in ratios_d]
        hi = [float(s26["by_condition"][f"M4_r{r}_p0.04__{pk}"]["gap_ratio_ci95"][1]) for r in ratios_d]
        ps.bars(dx, xs, ys, col, width=w_d * 0.9, lo=lo, hi=hi, legend=pname)
    dx.axhline(1.0, color="#444444", ls="--", lw=0.7)
    dx.set_xticks(range(len(ratios_d)))
    dx.set_xticklabels([f"$c_{{\\mathrm{{exp}}}}/c_{{\\mathrm{{meas}}}}={r}$" for r in ("0.25", "1", "4")], fontsize=ps.fs(5.3))
    dx.set_ylabel("Cost / $C_{\\mathrm{LP}}^*$")
    dx.set_ylim(0, 3.55)
    h_d, l_d = dx.get_legend_handles_labels()
    bot.legend(h_d, l_d, loc="outside lower center", ncol=4, handlelength=0.9, columnspacing=0.8, fontsize=ps.fs(5.6))

    ps.save(fig, out / "supp_lipschitz_and_discovery_oracle.pdf")


def fig25_nuisance_and_mixture_separation(out: Path) -> None:
    """App. M & O.2: Nuisance-aware frequentist inference (v27) & Program F V4 separation (v29)."""
    p27 = BAY / "v27_nuisance_local_frequentist/summary.json"
    p29 = BAY / "v29_mixture_separation_safeguard/summary.json"
    if not (p27.is_file() and p29.is_file()):
        return
    s27 = json.loads(p27.read_text(encoding="utf-8"))
    s29 = json.loads(p29.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.30))
    top, bot = fig.subfigures(2, 1, height_ratios=[0.95, 1.05], hspace=0.10)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) v27 r=4 high-rank unavoidable coupling across d_nuis in {4, 16, 48} at kappa=0.8
    ps.panel(ax, "a", "Nuisance dim. $d_{\\mathrm{nuis}}$ ($r{=}4, \\kappa{=}0.8$, v27)")
    ps.ygrid(ax)
    dns = (4, 16, 48)
    pols_27 = (
        ("full_ay_cd", "Full-AY CD", ORANGE),
        ("naive_proj_cd", "Naive Proj. CD", BAD),
        ("nuisance_balancing_cd", "Nuis.-Bal. CD", BLUE),
        ("schur_hybrid_cd", "Schur-Hybrid CD", OURS),
    )
    gx_a, w_a = _grouped(ax, len(dns), len(pols_27), width=0.80)
    for (pk, pname, col), xs in zip(pols_27, gx_a):
        vals = [float(s27["cells"][f"unavoidable__r4__dn{dn}__k0.8__{pk}"]["mean_evals"]) for dn in dns]
        lo = [float(s27["cells"][f"unavoidable__r4__dn{dn}__k0.8__{pk}"]["mean_evals_ci95"][0]) for dn in dns]
        hi = [float(s27["cells"][f"unavoidable__r4__dn{dn}__k0.8__{pk}"]["mean_evals_ci95"][1]) for dn in dns]
        ps.bars(ax, xs, vals, col, width=w_a * 0.9, lo=lo, hi=hi, legend=pname)
    ax.set_xticks(range(len(dns)))
    ax.set_xticklabels([f"$d_{{\\mathrm{{nuis}}}}={dn}$" for dn in dns])
    ax.set_ylabel("Mean evals (0 FC)")
    ax.set_ylim(0, 1220)

    # (b) v27 r=4, d_nuis=48 across kappa in {0.0, 0.3, 0.8}
    ps.panel(bx, "b", "Coupling $\\kappa$ sweep ($r{=}4, d_{\\mathrm{nuis}}{=}48$)")
    ps.ygrid(bx)
    kaps = ((0.0, "cancellable"), (0.3, "unavoidable"), (0.8, "unavoidable"))
    gx_b, w_b = _grouped(bx, len(kaps), len(pols_27), width=0.80)
    for (pk, pname, col), xs in zip(pols_27, gx_b):
        vals = [float(s27["cells"][f"{cm}__r4__dn48__k{kp:.1f}__{pk}"]["mean_evals"]) for kp, cm in kaps]
        lo = [float(s27["cells"][f"{cm}__r4__dn48__k{kp:.1f}__{pk}"]["mean_evals_ci95"][0]) for kp, cm in kaps]
        hi = [float(s27["cells"][f"{cm}__r4__dn48__k{kp:.1f}__{pk}"]["mean_evals_ci95"][1]) for kp, cm in kaps]
        ps.bars(bx, xs, vals, col, width=w_b * 0.9, lo=lo, hi=hi)
    bx.set_xticks(range(len(kaps)))
    bx.set_xticklabels([f"$\\kappa={kp:.1f}$" for kp, _ in kaps])
    bx.set_ylabel("Mean evals (0 FC)")
    bx.set_ylim(0, 1220)
    h_a, l_a = ax.get_legend_handles_labels()
    top.legend(h_a, l_a, loc="outside lower center", ncol=4, handlelength=0.9, columnspacing=0.8, fontsize=ps.fs(5.6))

    # (c) v29 Program F V4/V5: proxy-enabled O(1) vs Theta(H log H), actual safeguard, & terminal-only Omega(R^2)
    ps.panel(cx, "c", "Program F V4/V5 scaling ($\\theta^*{=}0$, v29)")
    ps.ygrid(cx)
    hs = (4, 8, 16, 32, 64, 128)
    hs_to = (4, 8, 16, 32)
    for pk, pname, col, fmt, hlist in (
        ("v4_mixture_cd", "V4 Mix (proxy, unsafeg.)", OURS, "-o", hs),
        ("prod_cd_joint", "Prod. CD-Joint ($g^\\top m > \\varepsilon/2$)", BLUE, "-^", hs),
        ("v4_singleton_forced", "V4 Singleton ($q{=}H$)", ORANGE, "--s", hs),
        ("terminal_only_cd_joint", "Terminal-Only CD ($\\Theta(R^2)$)", BAD, ":d", hs_to),
    ):
        ys = [float(s29["cells"][f"c0.00__H{h}__{pk}"]["mean_tau"]) for h in hlist]
        lo = [float(s29["cells"][f"c0.00__H{h}__{pk}"]["mean_tau_ci95"][0]) for h in hlist]
        hi = [float(s29["cells"][f"c0.00__H{h}__{pk}"]["mean_tau_ci95"][1]) for h in hlist]
        cx.plot(hlist, ys, fmt, color=col, lw=1.25, ms=3.5, label=pname)
        cx.fill_between(hlist, lo, hi, color=col, alpha=0.14, lw=0)
    cx.set_xscale("log", base=2)
    cx.set_yscale("log")
    cx.set_xticks(hs)
    cx.set_xticklabels([str(h) for h in hs])
    cx.set_xlabel("Separation parameter $H = R = q$")
    cx.set_ylabel("Mean stopping time $\\mathbb{E}[\\tau]$")
    cx.set_ylim(25, 220000)

    # (d) v29 Separation ratio Sing / Mix across V4 (exact, small, fixed caveat) & Prod safeguard
    ps.panel(dx, "d", "Separation ratio & scope")
    ps.ygrid(dx)
    hs_sub = (8, 32, 128)
    for c_key, rk, lbl, col, fmt in (
        ("c0.00", "v4_sing_over_mix", "V4 $\\theta^*{=}0$ (proxy)", OURS, "-o"),
        ("c0.25", "v4_sing_over_mix", "V4 $\\theta_1^*{=}0.25a$", BLUE, "--^"),
        ("c0.00", "prod_sing_over_mix", "Prod. w/ safeguard ($\\theta^*{=}0$)", PINK, "-.d"),
        ("c-0.25", "v4_sing_over_mix", "Fixed $\\theta_1^*{=}0.25$ (caveat)", ORANGE, ":s"),
    ):
        ys = [float(s29["separation_ratios"][f"{c_key}__H{h}__{rk}"]["ratio"]) for h in hs_sub]
        lo = [float(s29["separation_ratios"][f"{c_key}__H{h}__{rk}"]["ci95"][0]) for h in hs_sub]
        hi = [float(s29["separation_ratios"][f"{c_key}__H{h}__{rk}"]["ci95"][1]) for h in hs_sub]
        dx.plot(hs_sub, ys, fmt, color=col, lw=1.25, ms=3.5, label=lbl)
        dx.fill_between(hs_sub, lo, hi, color=col, alpha=0.13, lw=0)
    dx.set_xscale("log", base=2)
    dx.set_yscale("log")
    dx.set_xticks(hs_sub)
    dx.set_xticklabels([str(h) for h in hs_sub])
    dx.set_xlabel("Separation parameter $H$")
    dx.set_ylabel("Ratio $\\mathbb{E}[\\tau_{\\mathrm{sing}}] / \\mathbb{E}[\\tau_{\\mathrm{mix}}]$")
    dx.set_ylim(1.8, 450)
    h_c, l_c = cx.get_legend_handles_labels()
    h_d, l_d = dx.get_legend_handles_labels()
    bot.legend(h_c + h_d, l_c + l_d, loc="outside lower center", ncol=2, handlelength=1.3, columnspacing=0.8, fontsize=ps.fs(5.0))

    ps.save(fig, out / "supp_nuisance_and_mixture_separation.pdf")


def fig26_minmax_certification(out: Path) -> None:
    """App. O.3: Adversarial MIN--MAX winning--blocking cancellation & opposing-mixture CD (v28)."""
    p28 = BAY / "v28_minmax_certification/summary.json"
    if not p28.is_file():
        return
    s28 = json.loads(p28.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.05))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.0, 1.0], hspace=0.09)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) d=2 identical-trajectory stopping across (D, rho)
    # (b) d=6 identical-trajectory stopping across (D, rho)
    configs = (
        (2, 0.0, "$D{=}2$\n$\\rho{=}0$"),
        (2, 0.8, "$D{=}2$\n$\\rho{=}.8$"),
        (3, 0.4, "$D{=}3$\n$\\rho{=}.4$"),
        (3, 0.8, "$D{=}3$\n$\\rho{=}.8$"),
        (4, 0.4, "$D{=}4$\n$\\rho{=}.4$"),
        (4, 0.8, "$D{=}4$\n$\\rho{=}.8$"),
    )
    smodes = (
        ("exact_opposing", "Exact Opposing-Mixture", OURS),
        ("tractable_relaxation", "Tractable Relaxation (poly-time)", BLUE),
        ("marginal_interval", "Marginal Interval Prop.", BAD),
    )
    for sub_ax, df_i, plab, title_s in (
        (ax, 2, "a", "Planar $d{=}2$ (verified vs. exact surd oracle)"),
        (bx, 6, "b", "Higher-$d$ ($d{=}6$): stopping"),
    ):
        ps.panel(sub_ax, plab, title_s)
        ps.ygrid(sub_ax)
        gx, w = _grouped(sub_ax, len(configs), len(smodes), width=0.80)
        for (sm, sname, col), xs in zip(smodes, gx):
            vals = [float(s28["cells"][f"d{df_i}__D{D}__rho{rho:.1f}__opposing_mixture_cd__{sm}"]["mean_evals"]) for D, rho, _ in configs]
            lo = [float(s28["cells"][f"d{df_i}__D{D}__rho{rho:.1f}__opposing_mixture_cd__{sm}"]["mean_evals_ci95"][0]) for D, rho, _ in configs]
            hi = [float(s28["cells"][f"d{df_i}__D{D}__rho{rho:.1f}__opposing_mixture_cd__{sm}"]["mean_evals_ci95"][1]) for D, rho, _ in configs]
            ps.bars(sub_ax, xs, vals, col, width=w * 0.9, lo=lo, hi=hi, legend=sname if plab == "a" else None)
        sub_ax.set_xticks(range(len(configs)))
        sub_ax.set_xticklabels([lbl for _, _, lbl in configs], fontsize=ps.fs(5.2))
        sub_ax.set_ylabel("Mean evals (cap 1,200; 0 FC)")
        sub_ax.set_ylim(0, 1280)
    h_a, l_a = ax.get_legend_handles_labels()
    top.legend(h_a, l_a, loc="outside lower center", ncol=3, handlelength=0.9, columnspacing=0.9, fontsize=ps.fs(5.6))

    # (c) Winning--blocking label cancellation fraction vs transposition rho
    ps.panel(cx, "c", "Winning\u2013blocking pair cancellation ($d{=}6$)")
    ps.ygrid(cx)
    rhos = (0.0, 0.4, 0.8)
    for dep, col, fmt in ((2, BLUE, "-o"), (3, OURS, "--s"), (4, PINK, "-.^")):
        ys = []
        rs_use = []
        for r in rhos:
            key = f"d6__D{dep}__rho{r:.1f}__opposing_mixture_cd__exact_opposing"
            if key in s28["cells"]:
                rs_use.append(r)
                ys.append(100.0 * float(s28["cells"][key]["mean_cancel_frac"]))
        cx.plot(rs_use, ys, fmt, color=col, lw=1.3, ms=4.0, label=f"Depth $D={dep}$")
    cx.set_xticks(rhos)
    cx.set_xticklabels(["0.0", "0.4", "0.8"])
    cx.set_xlabel("Transposition sharing rate $\\rho$")
    cx.set_ylabel("Cancelled $(W, H)$ pairs (%)")
    cx.set_ylim(-5, 108)
    cx.legend(loc="lower right", fontsize=ps.fs(5.4), frameon=True, framealpha=0.9)

    # (d) Matched active acquisition under IDENTICAL exact opposing-mixture stopping (d=6)
    ps.panel(dx, "d", "Active acquisition ($d{=}6$, exact)")
    ps.ygrid(dx)
    acq_cfgs = ((2, 0.0, "$D{=}2$\n$\\rho{=}0$"), (2, 0.8, "$D{=}2$\n$\\rho{=}.8$"), (3, 0.4, "$D{=}3$\n$\\rho{=}.4$"), (3, 0.8, "$D{=}3$\n$\\rho{=}.8$"), (4, 0.4, "$D{=}4$\n$\\rho{=}.4$"), (4, 0.8, "$D{=}4$\n$\\rho{=}.8$"))
    gx_d, w_d = _grouped(dx, len(acq_cfgs), 2, width=0.76)
    for (cmp_k, cname, col), xs in zip(
        (("marginal_minmax_lucb", "CD / Marginal MIN\u2013MAX LUCB", OURS), ("best_leaf", "CD / Best-Leaf", ORANGE)),
        gx_d,
    ):
        ys = [float(s28["paired_acq_under_exact_stopping"][f"d6__D{D}__rho{rho:.1f}__cd_over_{cmp_k}"]["ratio"]) for D, rho, _ in acq_cfgs]
        lo = [float(s28["paired_acq_under_exact_stopping"][f"d6__D{D}__rho{rho:.1f}__cd_over_{cmp_k}"]["ci95"][0]) for D, rho, _ in acq_cfgs]
        hi = [float(s28["paired_acq_under_exact_stopping"][f"d6__D{D}__rho{rho:.1f}__cd_over_{cmp_k}"]["ci95"][1]) for D, rho, _ in acq_cfgs]
        ps.bars(dx, xs, ys, col, width=w_d * 0.9, lo=lo, hi=hi, legend=cname)
    dx.axhline(1.0, color="#444444", ls="--", lw=0.7)
    dx.set_xticks(range(len(acq_cfgs)))
    dx.set_xticklabels([lbl for _, _, lbl in acq_cfgs], fontsize=ps.fs(5.2))
    dx.set_ylabel("Paired eval ratio ($<1$: CD wins)")
    dx.set_ylim(0, 1.38)
    h_d, l_d = dx.get_legend_handles_labels()
    bot.legend(h_d, l_d, loc="outside lower center", ncol=2, handlelength=0.9, columnspacing=1.0, fontsize=ps.fs(5.6))

    ps.save(fig, out / "supp_minmax_certification.pdf")


def fig27_completeness_and_symbolic_exchange(out: Path) -> None:
    """App. N.13: Program B V10-V12 completeness safeguard (v30) & E V9-V12 symbolic exchange (v31)."""
    p30 = BAY / "v30_completeness_safeguard_audit/summary.json"
    p31 = BAY / "v31_symbolic_constrained_exchange/summary.json"
    if not (p30.is_file() and p31.is_file()):
        return
    s30 = json.loads(p30.read_text(encoding="utf-8"))
    s31 = json.loads(p31.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.20))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.0, 1.0], hspace=0.10)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) v30 Part A: Live-lock reproduction & cure (Certification rate % on B V10 & B V11)
    ps.panel(ax, "a", "B V10/V11 live-lock cure (v30, 0 FC)")
    ps.ygrid(ax)
    doms_a = (
        ("bv10_absorbing", "B V10 Absorbing\n($n{=}400$)"),
        ("bv11_retention_stall", "B V11 Retention Stall\n($n{=}200$)"),
    )
    pols_30 = (
        ("joint_cost_cd_joint", "Orig. Joint-Cost", BAD),
        ("joint_cost_cd_retention", "Retention-Only (V10)", ORANGE),
        ("joint_cost_cd_complete", "Info-Floor Guard (V11/V12)", OURS),
    )
    gx_a, w_a = _grouped(ax, len(doms_a), len(pols_30), width=0.76)
    for (pk, pname, col), xs in zip(pols_30, gx_a):
        ys = [100.0 * float(s30["cells"][f"{dk}__cexp3__{pk}"]["cert_rate"]) for dk, _ in doms_a]
        lo = [100.0 * float(s30["cells"][f"{dk}__cexp3__{pk}"]["cert_rate_cp95"][0]) for dk, _ in doms_a]
        hi = [100.0 * float(s30["cells"][f"{dk}__cexp3__{pk}"]["cert_rate_cp95"][1]) for dk, _ in doms_a]
        ps.bars(ax, xs, ys, col, width=w_a * 0.88, lo=lo, hi=hi, legend=pname)
        for xi, yi in zip(xs, ys):
            ax.text(xi, min(105.0, yi + 3.0), f"{yi:.0f}%", ha="center", va="bottom", fontsize=ps.fs(5.0))
    ax.set_xticks(range(len(doms_a)))
    ax.set_xticklabels([lbl for _, lbl in doms_a], fontsize=ps.fs(5.4))
    ax.set_ylabel("Certification rate (%)")
    ax.set_ylim(0, 118)

    # (b) v30 Part B: Zero-overhead audit on v19 benchmarks across c_exp in {0.01, 1, 100}
    ps.panel(bx, "b", "Zero-overhead audit (v19, $n{=}200$)")
    ps.ygrid(bx)
    cexps = ("0.01", "1", "100")
    gx_b, w_b = _grouped(bx, len(cexps), 2, width=0.72)
    for (dk, dname, col), xs in zip(
        (("commuting_d5", "Commuting $D{=}5$", BLUE), ("workflow_8stage_b4", "8-Stage Workflow ($4^8$)", PINK)),
        gx_b,
    ):
        ys = [float(s30["paired_overhead_ratios"][f"{dk}__cexp{ce}"]["total_cost_ratio_comp_over_orig"]) for ce in cexps]
        lo = [float(s30["paired_overhead_ratios"][f"{dk}__cexp{ce}"]["total_cost_ratio_ci95"][0]) for ce in cexps]
        hi = [float(s30["paired_overhead_ratios"][f"{dk}__cexp{ce}"]["total_cost_ratio_ci95"][1]) for ce in cexps]
        ps.bars(bx, xs, ys, col, width=w_b * 0.88, lo=lo, hi=hi, legend=dname)
    bx.axhline(1.0, color="#444444", ls="--", lw=0.75)
    bx.set_xticks(range(len(cexps)))
    bx.set_xticklabels([f"$c_{{\\mathrm{{exp}}}}={ce}$" for ce in cexps], fontsize=ps.fs(5.4))
    bx.set_ylabel("Paired cost ratio (Guard / Orig.)")
    bx.set_ylim(0.95, 1.035)
    h_a, l_a = ax.get_legend_handles_labels()
    h_b, l_b = bx.get_legend_handles_labels()
    top.legend(h_a + h_b, l_a + l_b, loc="outside lower center", ncol=3, handlelength=0.9, columnspacing=0.8, fontsize=ps.fs(5.1))

    # (c) v31 Part A: Resource-constrained commuting DAGs (A1 coupled 2-resource, D in {3,4,5,6})
    ps.panel(cx, "c", "Coupled 2-res. exchange (v31)")
    ps.ygrid(cx)
    deps = (3, 4, 5, 6)
    pols_31 = (
        ("joint_cost_cd_complete", "Plain Complete (no sym.)", BAD, "--s"),
        ("composed_v11_dom", "Composed V11-Dom", ORANGE, ":^"),
        ("composed_v12_topq", "Composed V12-Top-$q$", BLUE, "-.d"),
        ("composed_v12_lp", "Composed V12-LP (dual)", OURS, "-o"),
    )
    for pk, pname, col, fmt in pols_31:
        ys = [float(s31["part_a_cells"][f"A1_coupled_2res__D{d}__{pk}"]["mean_total_cost"]) for d in deps]
        lo = [float(s31["part_a_cells"][f"A1_coupled_2res__D{d}__{pk}"]["mean_total_cost_ci95"][0]) for d in deps]
        hi = [float(s31["part_a_cells"][f"A1_coupled_2res__D{d}__{pk}"]["mean_total_cost_ci95"][1]) for d in deps]
        cx.plot(deps, ys, fmt, color=col, lw=1.3, ms=3.8, label=pname)
        cx.fill_between(deps, lo, hi, color=col, alpha=0.14, lw=0)
    cx.set_xticks(deps)
    cx.set_xticklabels([f"$D={d}$" for d in deps])
    cx.set_xlabel("Depth $D$ ($n{=}2D$ sites, $r{=}2$ resources)")
    cx.set_ylabel("Mean total cost (0 FC)")
    cx.set_yscale("log")

    # (d) v31 Part B: Joint (theta, b) residual-flow LP vs best decoupled across beta in {0.5, 2, 8}
    ps.panel(dx, "d", "E V9 joint $(\\theta, b)$ residual-flow LP")
    ps.ygrid(dx)
    betas = ("0.5", "2", "8")
    bvals = (0.5, 2.0, 8.0)
    for reg, field, lbl, col, fmt in (
        ("B1_identified", "mean_joint_slack", "Joint LP (identified)", OURS, "-o"),
        ("B1_identified", "mean_best_decoupled_slack", "Decoupled (identified)", BAD, "--s"),
        ("B2_non_identified", "mean_joint_slack", "Joint LP (non-id.)", BLUE, "-.^"),
        ("B2_non_identified", "mean_best_decoupled_slack", "Decoupled (non-id.)", ORANGE, ":d"),
    ):
        ys = [float(s31["part_b_cells"][f"{reg}__beta{b}"][field]) for b in betas]
        ci_key = field + "_ci95"
        lo = [float(s31["part_b_cells"][f"{reg}__beta{b}"][ci_key][0]) for b in betas]
        hi = [float(s31["part_b_cells"][f"{reg}__beta{b}"][ci_key][1]) for b in betas]
        dx.plot(bvals, ys, fmt, color=col, lw=1.3, ms=3.8, label=lbl)
        dx.fill_between(bvals, lo, hi, color=col, alpha=0.13, lw=0)
    dx.set_xscale("log", base=2)
    dx.set_yscale("log")
    dx.set_xticks(bvals)
    dx.set_xticklabels(["0.5", "2.0", "8.0"])
    dx.set_xlabel("Ellipsoid radius $\\beta$")
    dx.set_ylabel("Mean upper-bound slack (100% sound)")
    h_c, l_c = cx.get_legend_handles_labels()
    h_d, l_d = dx.get_legend_handles_labels()
    bot.legend(h_c + h_d, l_c + l_d, loc="outside lower center", ncol=2, handlelength=1.3, columnspacing=0.8, fontsize=ps.fs(5.0))

    ps.save(fig, out / "supp_completeness_and_symbolic_exchange.pdf")


def fig28_df_localized_validation(out: Path) -> None:
    """Fig. 28 (v32): Distribution-Free Localized Contrast Validation (DF-LCV-SE) vs DF-OS / DF-Root-Info."""
    p32 = BAY / "v32_df_localized_validation/summary.json"
    if not p32.is_file():
        return
    s32 = json.loads(p32.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 4.95))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.08, 1.0], hspace=0.10)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) Cross-domain mean evaluations: DF-OS vs DF-Root-Info vs Hoef-SE vs EB-SE vs Adaptive-SE
    ps.panel(ax, "a", "DF cost across benchmarks (0 FC)")
    ps.ygrid(ax)
    cohs = (
        ("gb1_orig10", "GB1\nOrig 10"),
        ("gb1_conf20", "GB1\nConf 20"),
        ("trpb_21", "TmTrpB\nFull 21"),
        ("worfbench", "WorFBench\nCached"),
    )
    meths_a = (
        ("df_os", "DF-OS (zero GP)", BAD),
        ("df_root_info", "DF-Root-Info", ORANGE),
        ("df_lcv_hoef_se", "Hoef-SE", BLUE),
        ("df_lcv_eb_se", "EB-SE", PINK),
        ("df_lcv_adaptive_se", "Adaptive-SE", OURS),
    )
    gx_a, w_a = _grouped(ax, len(cohs), len(meths_a), width=0.82)
    for (mk, mname, col), xs in zip(meths_a, gx_a):
        ys = [float(s32["part_a_cells"][f"{ck}__{mk}"]["mean_evals"]) for ck, _ in cohs]
        lo = [float(s32["part_a_cells"][f"{ck}__{mk}"]["ci95"][0]) for ck, _ in cohs]
        hi = [float(s32["part_a_cells"][f"{ck}__{mk}"]["ci95"][1]) for ck, _ in cohs]
        ps.bars(ax, xs, ys, col, width=w_a * 0.88, lo=lo, hi=hi, legend=mname)
    ax.set_yscale("log")
    ax.set_xticks(range(len(cohs)))
    ax.set_xticklabels([lbl for _, lbl in cohs], fontsize=ps.fs(5.3))
    ax.set_ylabel("Restricted mean evals (log)")
    ax.set_ylim(400, 35000)

    # (b) Paired hierarchical cost ratio vs DF-OS (lower is better; < 1 = speedup)
    ps.panel(bx, "b", "Paired ratio vs. DF-OS (hier. 95% CI)")
    ps.ygrid(bx)
    meths_b = (
        ("df_root_info", "DF-Root-Info", ORANGE),
        ("df_lcv_hoef_se", "Hoef-SE", BLUE),
        ("df_lcv_eb_se", "EB-SE", PINK),
        ("df_lcv_adaptive_se", "Adaptive-SE", OURS),
    )
    gx_b, w_b = _grouped(bx, len(cohs), len(meths_b), width=0.80)
    for (mk, mname, col), xs in zip(meths_b, gx_b):
        ys = [float(s32["part_a_ratios_vs_df_os"][f"{ck}__{mk}"]["ratio"]) for ck, _ in cohs]
        lo = [float(s32["part_a_ratios_vs_df_os"][f"{ck}__{mk}"]["hier_ci95"][0]) for ck, _ in cohs]
        hi = [float(s32["part_a_ratios_vs_df_os"][f"{ck}__{mk}"]["hier_ci95"][1]) for ck, _ in cohs]
        ps.bars(bx, xs, ys, col, width=w_b * 0.88, lo=lo, hi=hi, legend=mname)
    bx.axhline(1.0, color="#444444", ls="--", lw=0.8)
    bx.set_xticks(range(len(cohs)))
    bx.set_xticklabels([lbl for _, lbl in cohs], fontsize=ps.fs(5.3))
    bx.set_ylabel("Cost ratio (Method / DF-OS)")
    bx.set_ylim(0.0, 1.18)
    h_a, l_a = ax.get_legend_handles_labels()
    top.legend(h_a, l_a, loc="outside lower center", ncol=5, handlelength=0.9, columnspacing=0.65, fontsize=ps.fs(4.9))

    # (c) Controlled component ablation on GB1-Orig10 and TmTrpB-21
    ps.panel(cx, "c", "Mechanism ablation (GB1 & TmTrpB)")
    ps.ygrid(cx)
    abl_specs = (
        ("df_lcv_adaptive_se", "Adaptive-SE\n(full)", OURS),
        ("df_lcv_eb_se", "EB-SE\n(no KL)", PINK),
        ("df_lcv_hoef_se", "Hoef-SE\n(no EB/KL)", BLUE),
        ("df_lcv_adaptive_full", "Full-Block\n(no SE)", ORANGE),
        ("df_lcv_adaptive_se_noreuse", "No Reuse\n(pilot only)", BAD),
    )
    gx_c, w_c = _grouped(cx, len(abl_specs), 2, width=0.76)
    for (ck, cname, col), xs in zip((("gb1_orig10", "GB1 Orig 10", "#3B6E8C"), ("trpb_21", "TmTrpB 21", "#D95F02")), gx_c):
        ys = [float(s32["part_a_cells"][f"{ck}__{mk}"]["mean_evals"]) / 1000.0 for mk, _, _ in abl_specs]
        lo = [float(s32["part_a_cells"][f"{ck}__{mk}"]["ci95"][0]) / 1000.0 for mk, _, _ in abl_specs]
        hi = [float(s32["part_a_cells"][f"{ck}__{mk}"]["ci95"][1]) / 1000.0 for mk, _, _ in abl_specs]
        ps.bars(cx, xs, ys, col, width=w_c * 0.88, lo=lo, hi=hi, legend=cname)
    cx.set_xticks(range(len(abl_specs)))
    cx.set_xticklabels([lbl for _, lbl, _ in abl_specs], fontsize=ps.fs(4.8))
    cx.set_ylabel("Mean assays (thousands)")
    cx.set_ylim(0, 27.5)
    cx.legend(loc="upper left", frameon=False, handlelength=0.9, fontsize=ps.fs(5.0))

    # (d) Part B: Adversarial wrong-GP non-Gaussian calibration audit (empirical error + CP 95% CI vs delta)
    ps.panel(dx, "d", "Wrong-GP non-Gaussian audit (2,700)")
    ps.ygrid(dx)
    dists = (("bernoulli", "Bernoulli"), ("bimodal_extreme", "Bimodal\n{0,1}"), ("skewed_beta", "Skewed\nBeta"))
    fams_d = (("hoeffding", "Hoef-SE", BLUE), ("emp_bernstein", "EB-SE", PINK), ("adaptive", "Adaptive-SE", OURS))
    gx_d, w_d = _grouped(dx, len(dists) * 2, len(fams_d), width=0.78)
    x_labels_d = []
    keys_d = []
    for dk, dlbl in dists:
        for dv in ("0.05", "0.10"):
            keys_d.append((dk, dv))
            x_labels_d.append(f"{dlbl}\n$\\delta={dv}$")
    for (fk, fname, col), xs in zip(fams_d, gx_d):
        ys = [100.0 * float(s32["part_b_audit"][f"{dk}__d{dv}__{fk}"]["false_cert_rate"]) for dk, dv in keys_d]
        lo = [100.0 * float(s32["part_b_audit"][f"{dk}__d{dv}__{fk}"]["cp95"][0]) for dk, dv in keys_d]
        hi = [100.0 * float(s32["part_b_audit"][f"{dk}__d{dv}__{fk}"]["cp95"][1]) for dk, dv in keys_d]
        ps.bars(dx, xs, ys, col, width=w_d * 0.88, lo=lo, hi=hi, legend=fname)
    dx.axhline(5.0, color="#555555", ls="--", lw=0.75)
    dx.axhline(10.0, color="#888888", ls=":", lw=0.75)
    dx.text(5.42, 5.25, r"$\delta{=}5\%$", ha="right", va="bottom", fontsize=ps.fs(4.6), color="#555555")
    dx.text(5.42, 10.25, r"$\delta{=}10\%$", ha="right", va="bottom", fontsize=ps.fs(4.6), color="#666666")
    dx.set_xticks(range(len(keys_d)))
    dx.set_xticklabels(x_labels_d, fontsize=ps.fs(4.6))
    dx.set_ylabel("Empirical FC rate (%, CP 95%)")
    dx.set_ylim(0, 11.8)
    dx.legend(loc="upper left", bbox_to_anchor=(0.0, 0.86), frameon=False, ncol=3, handlelength=0.8, columnspacing=0.6, fontsize=ps.fs(4.8))

    ps.save(fig, out / "supp_df_localized_validation.pdf")


def fig29_unified_pareto_reliability(out: Path) -> None:
    """Fig. 29 (v33): Definitive Unified Accuracy-Cost-Reliability Pareto Frontier across 4 Benchmarks."""
    p33 = BAY / "v33_unified_accuracy_reliability/summary.json"
    if not p33.is_file():
        return
    s33 = json.loads(p33.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.45))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.0, 1.08], hspace=0.14)
    axes = [top.subplots(1, 2), bot.subplots(1, 2)]
    flat_ax = [axes[0][0], axes[0][1], axes[1][0], axes[1][1]]

    bms = (
        ("synthetic_gp", "a", "Synthetic GP ($\\varepsilon{=}0.015, \\delta{=}0.05$)"),
        ("gb1", "b", "Measured GB1 (Dev 10 + Conf 20)"),
        ("trpb", "c", "Measured TmTrpB (Dev 10 + Conf 11)"),
        ("worfbench", "d", "Cached WorFBench (192 runs)"),
    )
    # Distinct Okabe-Ito-inspired colorblind-safe palette for acquisitions
    acq_colors = {
        "kg": "#333333",
        "gp_os": "#009E73",
        "gp_root_info": "#7570B3",
        "cd_joint": "#0072B2",
        "adaptive_lma_cd": "#E69F00",
        "tail_coupled_lma_cd": "#D55E00",
        "df_os": "#B2182B",
    }
    sr_markers = {
        "full_ellipsoid": ("s", 34),
        "summed_tails": ("o", 38),
        "direct_posterior_risk": ("D", 34),
        "df_lcv_se": ("*", 100),
        "df_emp_bernstein": ("^", 48),
        "df_os": ("^", 48),
    }

    for ax, (bm_key, plbl, ptitle) in zip(flat_ax, bms):
        ps.panel(ax, plbl, ptitle)
        ps.ygrid(ax)
        pinfo = s33["pareto_primary"].get(bm_key, {})
        pts = pinfo.get("all_points", [])
        front_set = set(pinfo.get("pareto_frontier", []))

        front_pts = []
        max_err = 6.2
        dflcv_x = None
        dfos_x = None
        for pt in pts:
            lbl = str(pt["label"])
            acq, sr = lbl.split("__", 1)
            x = max(1.0, float(pt["mean_evals"]))
            y = 100.0 * float(pt["emp_error"])
            max_err = max(max_err, y + 1.6)
            col = acq_colors.get(acq, "#333333")
            mk, sz = sr_markers.get(sr, ("o", 30))
            if sr == "df_lcv_se":
                col = "#1B7837"
                dflcv_x = x
            elif sr in ("df_os", "df_emp_bernstein"):
                col = "#B2182B"
                dfos_x = x
            is_f = lbl in front_set
            ax.scatter(
                [x], [y],
                c=col, marker=mk, s=sz * (1.22 if is_f else 0.90),
                edgecolors="#111111" if is_f else "#444444",
                linewidths=1.05 if is_f else 0.55,
                alpha=0.96 if is_f else 0.78,
                zorder=5 if (is_f or sr in ("df_lcv_se", "df_emp_bernstein")) else 3,
            )
            if is_f:
                front_pts.append((x, y, acq, sr))

        if len(front_pts) >= 2:
            front_pts.sort(key=lambda t: t[0])
            ax.plot(
                [t[0] for t in front_pts],
                [t[1] for t in front_pts],
                "--", color="#222222", lw=0.85, alpha=0.65, zorder=2,
            )

        y_hi = min(15.5, max(6.8, max_err))
        if dflcv_x is not None:
            ax.annotate(
                "DF-LCV-SE",
                xy=(dflcv_x, 0.15),
                xytext=(dflcv_x * 0.78, y_hi * 0.24),
                ha="center", va="bottom", fontsize=ps.fs(4.35), fontweight="bold", color="#1B7837",
                arrowprops=dict(arrowstyle="-", color="#1B7837", lw=0.6, shrinkA=1, shrinkB=2),
            )
        if dfos_x is not None:
            ax.annotate(
                "DF-OS",
                xy=(dfos_x, 0.15),
                xytext=(dfos_x * 0.85, y_hi * 0.40),
                ha="center", va="bottom", fontsize=ps.fs(4.25), color="#B2182B",
                arrowprops=dict(arrowstyle="-", color="#B2182B", lw=0.55, shrinkA=1, shrinkB=2),
            )

        ax.axhline(5.0, color="#555555", ls=":", lw=0.85, zorder=1)
        ax.set_xscale("log")
        ax.set_ylim(-0.65, y_hi)
        ax.set_xlabel("Restricted mean evaluations (log)")
        ax.set_ylabel("Empirical decision error (%)")

    # Shared compact three-row legend (ncol=4): clean spacing, zero clipping
    from matplotlib.lines import Line2D
    h_leg = [
        Line2D([0], [0], marker="o", color="none", markerfacecolor=acq_colors["kg"], markeredgecolor="#222", ms=5.0, label="KG"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor=acq_colors["gp_os"], markeredgecolor="#222", ms=5.0, label="GP-OS"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor=acq_colors["gp_root_info"], markeredgecolor="#222", ms=5.0, label="GP-Root-Info"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor=acq_colors["cd_joint"], markeredgecolor="#222", ms=5.0, label="CD-Joint"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor=acq_colors["adaptive_lma_cd"], markeredgecolor="#222", ms=5.0, label="Adap. LMA-CD (fresh)"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor=acq_colors["tail_coupled_lma_cd"], markeredgecolor="#222", ms=5.0, label="Tail-Cpl. LMA"),
        Line2D([0], [0], marker="s", color="none", markerfacecolor="#E0E0E0", markeredgecolor="#111", ms=5.0, label="Full Ellipsoid"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor="#E0E0E0", markeredgecolor="#111", ms=5.0, label="Summed Tails"),
        Line2D([0], [0], marker="D", color="none", markerfacecolor="#E0E0E0", markeredgecolor="#111", ms=4.8, label="Direct Post. Risk"),
        Line2D([0], [0], marker="*", color="none", markerfacecolor="#1B7837", markeredgecolor="#111", ms=7.2, label="DF-LCV-SE (0 FC)"),
        Line2D([0], [0], marker="^", color="none", markerfacecolor="#B2182B", markeredgecolor="#111", ms=5.4, label="DF-OS (zero GP)"),
        Line2D([0], [0], ls="--", color="#222222", lw=0.9, label="Empirical Pareto"),
    ]
    bot.legend(
        h_leg,
        [h.get_label() for h in h_leg],
        loc="outside lower center",
        ncol=4,
        handlelength=1.1,
        columnspacing=0.9,
        fontsize=ps.fs(4.8),
    )

    ps.save(fig, out / "supp_unified_pareto_reliability.pdf")


def fig30_intrinsic_contrast_prod_sep_intersection(out: Path) -> None:
    """Fig. 30 (v34, v35, v36): Intrinsic contrast-space invariance, prod. mixture separation & structural intersections."""
    p34 = BAY / "v34_intrinsic_contrast_space/summary.json"
    p35 = BAY / "v35_prod_mixture_separation/summary.json"
    p36 = BAY / "v36_structural_intersection/summary.json"
    if not (p34.is_file() and p35.is_file() and p36.is_file()):
        return
    s34 = json.loads(p34.read_text(encoding="utf-8"))
    s35 = json.loads(p35.read_text(encoding="utf-8"))
    s36 = json.loads(p36.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.15))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.0, 1.0], hspace=0.14)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) v34 Part A: Ambient-dimension invariance (d=8..512, r=4, kappa=0.3, growing)
    ps.panel(ax, "a", "Intrinsic $d$-invariance ($r{=}4, \\kappa{=}0.3$, 0 FC)")
    ps.ygrid(ax)
    dvals = (8, 32, 128, 512)
    for cm, pol, lbl, col, fmt in (
        ("cancellable", "ambient__common_full_d", "Amb.+Full-$d$ (canc.)", BAD, "--s"),
        ("cancellable", "contrast__local_projected", "Con.+Local (canc.)", OURS, "-o"),
        ("unavoidable", "ambient__common_full_d", "Amb.+Full-$d$ (unav.)", ORANGE, ":d"),
        ("unavoidable", "contrast__local_projected", "Con.+Local (unav.)", BLUE, "-.^"),
    ):
        ys = [float(s34["part_a_cells"][f"d{d}_r4_k0.3_{cm}_growing__{pol}"]["mean_evals"]) for d in dvals]
        lo = [float(s34["part_a_cells"][f"d{d}_r4_k0.3_{cm}_growing__{pol}"]["ci95"][0]) for d in dvals]
        hi = [float(s34["part_a_cells"][f"d{d}_r4_k0.3_{cm}_growing__{pol}"]["ci95"][1]) for d in dvals]
        ax.plot(dvals, ys, fmt, color=col, lw=1.35, ms=4.0, label=lbl)
        ax.fill_between(dvals, lo, hi, color=col, alpha=0.13, lw=0)
    ax.axhline(800.0, color="#666666", ls=":", lw=0.75)
    ax.set_xscale("log", base=2)
    ax.set_xticks(dvals)
    ax.set_xticklabels([str(d) for d in dvals])
    ax.set_xlabel("Ambient dimension $d$ (intrinsic $r{=}4$)")
    ax.set_ylabel("Mean evaluations (cap 800)")
    ax.set_ylim(0, 880)
    ax.legend(loc="center right", bbox_to_anchor=(1.0, 0.56), frameon=False, fontsize=ps.fs(4.7), handlelength=1.4)

    # (b) v34 Part B: Direct safeguard isolation under identical beta_t^loc
    ps.panel(bx, "b", "Safeguard isolation (identical $\\beta_t^{\\mathrm{loc}}$)")
    ps.ygrid(bx)
    gx_b, w_b = _grouped(bx, len(dvals), 2, width=0.72)
    for (gm, glbl, col), xs in zip((("ambient", "Ambient floor (0% SG)", BAD), ("contrast", "Contrast floor (55–64% SG)", OURS)), gx_b):
        ys = [float(s34["part_b_cells"][f"d{d}_r4_k0.3_cancellable_growing__{gm}__local_projected"]["mean_evals"]) for d in dvals]
        lo = [float(s34["part_b_cells"][f"d{d}_r4_k0.3_cancellable_growing__{gm}__local_projected"]["ci95"][0]) for d in dvals]
        hi = [float(s34["part_b_cells"][f"d{d}_r4_k0.3_cancellable_growing__{gm}__local_projected"]["ci95"][1]) for d in dvals]
        ps.bars(bx, xs, ys, col, width=w_b * 0.88, lo=lo, hi=hi, legend=glbl)
    for idx_d, d in enumerate(dvals):
        sp = float(s34["part_b_guard_ratios"][f"d{d}__local_projected"]["speedup"])
        if sp >= 1.5:
            y_top = float(s34["part_b_cells"][f"d{d}_r4_k0.3_cancellable_growing__ambient__local_projected"]["ci95"][1])
            bx.text(idx_d, y_top + 24, f"{sp:.2f}$\\times$", ha="center", va="bottom", fontsize=ps.fs(5.0), fontweight="bold", color=OURS)
    bx.set_xticks(range(len(dvals)))
    bx.set_xticklabels([f"$d={d}$" for d in dvals])
    bx.set_xlabel("Ambient dimension $d$ (nuisance distractors)")
    bx.set_ylabel("Mean evaluations (0 FC)")
    bx.set_ylim(0, 960)
    bx.legend(loc="upper right", frameon=False, fontsize=ps.fs(4.7), handlelength=1.0)

    # (c) v35: Terminal-only zero-proxy production safeguarded separation
    ps.panel(cx, "c", "Prod. safeguarded sep. (0 proxy)")
    ps.ygrid(cx)
    pvals = (4, 8, 16, 32, 64, 128)
    for fam, pol, lbl, col, fmt in (
        ("F1_bounded_unif", "prod_cd_single_witness", "F1 Singleton (bounded)", "#777777", "--s"),
        ("F1_bounded_unif", "prod_cd_joint", "F1 Prod. CD-Joint", BLUE, "-o"),
        ("F2_fixed_eps_bounded", "prod_cd_opt_singleton", "F2 Opt. Sing. (fixed $\\varepsilon$)", ORANGE, ":^"),
        ("F2_fixed_eps_bounded", "prod_cd_joint", "F2 Prod. CD-Joint", "#1B7837", "-d"),
        ("F1_gaussian", "prod_cd_joint", "F1 Gauss. raw SG", PINK, "-.v"),
        ("F1_gaussian", "prod_cd_joint_conf_guard", "F1 Gauss. conf-gated SG", OURS, "-*"),
    ):
        ys = [float(s35["cells"][f"{fam}__P{p}__{pol}"]["mean_tau"]) for p in pvals]
        lo = [float(s35["cells"][f"{fam}__P{p}__{pol}"]["ci95"][0]) for p in pvals]
        hi = [float(s35["cells"][f"{fam}__P{p}__{pol}"]["ci95"][1]) for p in pvals]
        cx.plot(pvals, ys, fmt, color=col, lw=1.25, ms=3.8, label=lbl)
        cx.fill_between(pvals, lo, hi, color=col, alpha=0.12, lw=0)
    cx.set_xscale("log", base=2)
    cx.set_yscale("log")
    cx.set_xticks(pvals)
    cx.set_xticklabels([str(p) for p in pvals])
    cx.set_xlabel("Scale $R$ (F1) / $m$ (F2, fixed $\\varepsilon{=}0.25$)")
    cx.set_ylabel("Mean evaluations $\\tau$ (log, 0 FC)")
    cx.set_ylim(2.0, 12000)
    cx.legend(loc="upper left", frameon=False, ncol=1, fontsize=ps.fs(4.3), handlelength=1.3, labelspacing=0.18)

    # (d) v36: Structural intersection cell-level tightness ratio across M_pol & margin regimes (Part B)
    ps.panel(dx, "d", "Intersection cell tightness (3k cells)")
    ps.ygrid(dx)
    mpols = (1, 2, 3, 4, 6)
    for reg, rlbl, col, fmt in (
        ("zero", "Zero margin ($\\mu_g = \\varepsilon$)", OURS, "-o"),
        ("tight", "Tight margin ($\\mu_g \\approx \\varepsilon{-}0.08$)", BLUE, "-s"),
        ("moderate", "Moderate margin ($\\mu_g \\approx \\varepsilon{-}0.20$)", ORANGE, "-.^"),
    ):
        ys = [float(s36["part_b_tightness"][f"{reg}__M{m}"]["median_tightness_ratio"]) for m in mpols]
        dx.plot(mpols, ys, fmt, color=col, lw=1.35, ms=4.2, label=rlbl)
    dx.set_yscale("log")
    dx.set_xticks(mpols)
    dx.set_xticklabels([f"$M={m}$" for m in mpols])
    dx.set_xlabel("Matching policies $M_{\\mathrm{pol}}$ per cell")
    dx.set_ylabel("Median tightness $P_{\\mathrm{scalar}} / P_{\\mathrm{inter}}$ (log)")
    dx.axhline(1.0, color="#555555", ls="--", lw=0.75)
    dx.legend(loc="upper left", frameon=False, fontsize=ps.fs(4.65), handlelength=1.3)

    ps.save(fig, out / "supp_intrinsic_contrast_and_prod_sep.pdf")


def fig31_df_lower_bound_and_loo_calibration(out: Path) -> None:
    """Fig. 31 (v37, v38): Exact nonparametric [0,1] DF lower bounds & online LOO-calibrated Summed Tails."""
    p37 = BAY / "v37_df_lower_bound/summary.json"
    p38 = BAY / "v38_loo_calibrated_summed_tails/summary.json"
    if not (p37.exists() and p38.exists()):
        return
    s37 = json.loads(p37.read_text(encoding="utf-8"))
    s38 = json.loads(p38.read_text(encoding="utf-8"))

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 4.95))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.04, 1.0], hspace=0.18)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    cohorts = (
        ("gb1_orig10", "GB1\nOrig 10"),
        ("gb1_conf20", "GB1\nConf 20"),
        ("trpb_21", "TmTrpB\nFull 21"),
        ("worfbench", "WorFBench\nUniq 20"),
    )
    # Matching Bayesian KG+Raw ST costs (from v38 cells / pooled) for reference markers in panel (a)
    bayes_kg = {
        "gb1_orig10": float(s38["cells"]["gb1__dev__e0.015__kg__raw_st"]["mean_evals"]),
        "gb1_conf20": float(s38["cells"]["gb1__conf__e0.015__kg__raw_st"]["mean_evals"]),
        "trpb_21": float(s38["pooled"]["trpb__e0.015__kg__raw_st"]["mean_evals"]),
        "worfbench": float(s38["pooled"]["worfbench__e0.015__kg__raw_st"]["mean_evals"]),
    }

    # (a) v37: Exact DF lower bounds vs. DF-LCV-SE, DF-OS, and Bayesian Summed Tails (log scale)
    ps.panel(ax, "a", "Exact $[0,1]$ DF floors vs. empirical cost")
    ps.ygrid(ax)
    xs5, w5 = _grouped(ax, len(cohorts), 5, width=0.84)
    series_a = (
        ("mean_t_pac_np_lb", "$T_{\\mathrm{PAC,NP}}$ (univ.)", "#7F7F7F", False),
        ("mean_t_ver_np_lb", "$T_{\\mathrm{ver,NP}}^*$", "#222222", False),
        ("mean_t_ver_bern_lb", "$T_{\\mathrm{ver,Bern}}^*$", BLUE, False),
        ("df_lcv_adaptive_se", "DF-LCV-SE", OURS, True),
        ("df_os", "DF-OS", "#B2182B", True),
    )
    for (k, lbl, col, is_m), x_pos in zip(series_a, xs5):
        vals = [
            float(s37["cohorts"][ck]["methods_vs_lb"][k]["mean_evals"])
            if is_m
            else float(s37["cohorts"][ck][k])
            for ck, _ in cohorts
        ]
        ax.bar(x_pos, vals, width=w5 * 0.90, color=col, edgecolor=ps.EDGE, linewidth=0.55, label=lbl, zorder=3)
    # Overlay Bayesian KG+Summed Tails diamond markers on each cohort left edge
    b_vals = [bayes_kg[ck] for ck, _ in cohorts]
    ax.scatter(
        np.arange(len(cohorts)) - 0.34, b_vals,
        marker="D", s=26, c=ORANGE, edgecolors="#111111", linewidths=0.7,
        label="Bayes KG+ST", zorder=6,
    )
    ax.set_yscale("log")
    ax.set_ylim(30, 280000)
    ax.set_xticks(range(len(cohorts)))
    ax.set_xticklabels([lbl for _, lbl in cohorts])
    ax.set_ylabel("Mean evaluations (log)")
    ax.legend(loc="upper center", frameon=False, ncol=3, fontsize=ps.fs(4.25), handlelength=0.9, columnspacing=0.65)

    # (b) v37: Optimality ratio Method / T_ver,NP^* + outsider-only share
    ps.panel(bx, "b", "Optimality ratio vs. $T_{\\mathrm{ver,NP}}^*$")
    ps.ygrid(bx)
    xs3, w3 = _grouped(bx, len(cohorts), 3, width=0.80)
    for (mk, lbl, col), x_pos in zip(
        (
            ("df_os", "DF-OS", "#B2182B"),
            ("df_lcv_eb_se", "DF-LCV-EB-SE", BLUE),
            ("df_lcv_adaptive_se", "DF-LCV-Adap-SE", OURS),
        ),
        xs3,
    ):
        rats = [float(s37["cohorts"][ck]["methods_vs_lb"][mk]["ratio_mean_vs_t_ver_np"]) for ck, _ in cohorts]
        ps.bars(
            bx, x_pos, rats, col, width=w3 * 0.90,
            labels=[f"{r:.1f}$\\times$" for r in rats], label_size=4.5,
        )
    bx.axhline(1.0, color="#222222", ls="--", lw=0.75, zorder=2)
    bx.set_xticks(range(len(cohorts)))
    bx.set_xticklabels([
        f"{lbl}\n({s37['cohorts'][ck]['outsider_share_of_ver_pct']:.0f}% out)"
        for ck, lbl in cohorts
    ])
    bx.set_ylim(0, 23.8)
    bx.set_ylabel("Mean evals / $T_{\\mathrm{ver,NP}}^*$")
    bx.legend(
        [Patch(facecolor=c, edgecolor=ps.EDGE, lw=0.55) for c in ("#B2182B", BLUE, OURS)],
        ["DF-OS", "DF-LCV-EB-SE", "DF-LCV-Adap-SE"],
        loc="upper right", frameon=False, fontsize=ps.fs(4.5), handlelength=0.9,
    )

    # (c) v38: TmTrpB Pooled (n=126, eps=0.015) empirical error across LOO stopping rules
    ps.panel(cx, "c", "TmTrpB pooled ($n{=}126$): LOO-calibrated ST")
    ps.ygrid(cx)
    trpb_acqs = (
        ("kg", "KG"),
        ("tail_coupled_lma_cd", "Tail-Cpl\nLMA"),
        ("adaptive_lma_cd", "Adap.\nLMA-CD"),
        ("cd_joint", "CD-Joint"),
    )
    rules_c = (
        ("raw_st", "Raw ST", "#969696"),
        ("loo_chi2_st", "LOO-$\\chi^2$", BLUE),
        ("loo_spike_st", "LOO-Spike", OURS),
        ("eb_loo_st", "EB+LOO", ORANGE),
    )
    xs4c, w4c = _grouped(cx, len(trpb_acqs), len(rules_c), width=0.84)
    for (rk, rlbl, col), x_pos in zip(rules_c, xs4c):
        errs = [100.0 * float(s38["pooled"][f"trpb__e0.015__{ak}__{rk}"]["emp_error"]) for ak, _ in trpb_acqs]
        cx.bar(x_pos, errs, width=w4c * 0.90, color=col, edgecolor=ps.EDGE, linewidth=0.55, label=rlbl, zorder=3)
        for xp, ev, (ak, _) in zip(x_pos, errs, trpb_acqs):
            if rk in ("raw_st", "loo_spike_st"):
                cx.text(xp, ev + 0.30, f"{ev:.1f}", ha="center", va="bottom", fontsize=ps.fs(4.2),
                        fontweight="bold" if rk == "loo_spike_st" else "normal",
                        color=OURS if rk == "loo_spike_st" else "#444444")
    cx.axhline(5.0, color="#B2182B", ls=":", lw=0.95, zorder=4)
    cx.text(3.45, 5.30, "$\\delta{=}5\\%$", ha="right", va="bottom", fontsize=ps.fs(4.4), color="#B2182B")
    cx.set_xticks(range(len(trpb_acqs)))
    cx.set_xticklabels([
        f"{lbl}\n({s38['pooled'][f'trpb__e0.015__{ak}__loo_spike_st']['mean_evals']:.0f} ev)"
        for ak, lbl in trpb_acqs
    ])
    cx.set_ylim(0, 17.2)
    cx.set_ylabel("Empirical decision error (%)")
    cx.legend(loc="upper right", frameon=False, ncol=2, fontsize=ps.fs(4.4), handlelength=0.9, columnspacing=0.6)

    # (d) v38: Cross-domain overhead & GB1 tight-eps mechanistic boundary
    ps.panel(dx, "d", "Cross-domain & GB1 peak-bias limit")
    ps.ygrid(dx)
    slices_d = (
        ("synthetic_gp__e0.015__kg", "Synth\nKG", False),
        ("worfbench__e0.015__kg", "WorF\nKG", False),
        ("gb1__e0.015__tail_coupled_lma_cd", "GB1 .015\nTC-LMA", True),
        ("gb1__e0.010__tail_coupled_lma_cd", "GB1 .010\nTC-LMA", True),
        ("gb1__e0.010__kg", "GB1 .010\nKG", True),
    )
    xs4d, w4d = _grouped(dx, len(slices_d), 4, width=0.82)
    for (rk, rlbl, col), x_pos in zip(rules_c, xs4d):
        for idx_s, (sk, _, has_eb) in enumerate(slices_d):
            if rk == "eb_loo_st" and not has_eb:
                continue
            dcell = s38["pooled"][f"{sk}__{rk}"]
            ev = 100.0 * float(dcell["emp_error"])
            dx.bar([x_pos[idx_s]], [ev], width=w4d * 0.88, color=col, edgecolor=ps.EDGE, linewidth=0.55, zorder=3)
            if rk == "loo_spike_st":
                raw_ev = float(s38["pooled"][f"{sk}__raw_st"]["mean_evals"])
                sp_ev = float(dcell["mean_evals"])
                dx.text(x_pos[idx_s] - 0.03, ev + 0.45, f"{sp_ev/raw_ev:.1f}$\\times$", ha="center", va="bottom",
                        fontsize=ps.fs(4.2), fontweight="bold", color=OURS, zorder=6)
            elif rk == "eb_loo_st" and sk == "gb1__e0.010__tail_coupled_lma_cd":
                dx.text(x_pos[idx_s], ev + 0.35, f"{ev:.1f}%", ha="center", va="bottom",
                        fontsize=ps.fs(4.1), fontweight="bold", color=ORANGE, zorder=6)
    dx.axhline(5.0, color="#B2182B", ls=":", lw=0.95, zorder=4)
    dx.set_xticks(range(len(slices_d)))
    dx.set_xticklabels([lbl for _, lbl, _ in slices_d], fontsize=ps.fs(5.8))
    dx.set_ylim(0, 17.2)
    dx.set_ylabel("Empirical decision error (%)")
    dx.text(0.02, 0.94, "Bold labels: LOO-Spike / Raw cost", transform=dx.transAxes,
            ha="left", va="top", fontsize=ps.fs(4.35), color=OURS, fontweight="bold")

    ps.save(fig, out / "supp_df_lower_bound_and_loo_calib.pdf")


def fig32_samegame_policy_indep_cert(out: Path) -> None:
    """Fig. 32 (v40): Search-policy-independent matched-trajectory joint certification on 450 SameGame endgames."""
    p40_sum = BAY / "v40_samegame_policy_indep_cert/summary.json"
    p40_pq = BAY / "v40_samegame_policy_indep_cert/v40_samegame_policy_indep_cert.parquet"
    if not (p40_sum.is_file() and p40_pq.is_file()):
        return
    import pandas as pd
    from matplotlib.lines import Line2D

    s40 = json.loads(p40_sum.read_text(encoding="utf-8"))
    df = pd.read_parquet(p40_pq)

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.10))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.0, 1.04], hspace=0.17)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    grid = np.unique(np.concatenate([
        np.arange(1, 31, 1),
        np.arange(35, 105, 5),
        np.arange(120, 320, 20),
        np.arange(350, 1001, 50),
    ]))

    def _ecdf_curve(sub: pd.DataFrame) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
        n = max(1, len(sub))
        ev = sub["n_evaluations"].to_numpy(dtype=float)
        ce = sub["certified"].to_numpy(dtype=bool)
        p_hat = np.array([float(np.mean(ce & (ev <= b))) for b in grid], dtype=float)
        # Normal-approx / Wilson 95% band for visual clarity
        z = 1.96
        denom = 1.0 + z * z / n
        center = (p_hat + z * z / (2.0 * n)) / denom
        half = (z * np.sqrt((p_hat * (1.0 - p_hat) + z * z / (4.0 * n)) / n)) / denom
        return 100.0 * p_hat, 100.0 * np.clip(center - half, 0.0, 1.0), 100.0 * np.clip(center + half, 0.0, 1.0)

    # (a) PW-UCT structural decomposition on pooled_450: Marg-Tree -> Marg-DAG -> Joint-DAG
    ps.panel(ax, "a", "PW-UCT structural control ($n{=}450$ boards)")
    ps.ygrid(ax)
    sub_pw = df[df["policy"] == "pw_uct"]
    for mon, lbl, col, ls, lw in (
        ("marginal_tree", "Marg.-Tree (no merge)", "#777777", ":", 1.25),
        ("marginal_dag", "Marg.-DAG (merge only)", BLUE, "--", 1.35),
        ("joint_dag", "Joint-DAG (matched traj.)", OURS, "-", 1.75),
    ):
        y, lo, hi = _ecdf_curve(sub_pw[sub_pw["monitor"] == mon])
        ax.plot(grid, y, ls=ls, color=col, lw=lw, label=lbl, zorder=4 if mon == "joint_dag" else 3)
        ax.fill_between(grid, lo, hi, color=col, alpha=0.12 if mon != "marginal_tree" else 0.08, lw=0)
    # Direct double-headed annotation at b=180 showing cancellation gain vs merge gain
    ax.annotate(
        "", xy=(180, 75.8), xytext=(180, 39.2),
        arrowprops=dict(arrowstyle="<->", color=OURS, lw=1.05), zorder=6,
    )
    ax.text(205, 57.5, "+35.3 pp\n(2.49$\\times$)", ha="left", va="center",
            fontsize=ps.fs(4.8), fontweight="bold", color=OURS)
    ax.set_xscale("log")
    ax.set_xlim(2, 1050)
    ax.set_xticks([2, 5, 10, 25, 100, 250, 1000])
    ax.set_xticklabels(["2", "5", "10", "25", "100", "250", "1000"])
    ax.set_ylim(0, 100)
    ax.set_xlabel("Evaluation budget $b$ (log scale)")
    ax.set_ylabel("Certified boards $F_{\\mathrm{cert}}(b)$ (%)")
    ax.legend(loc="upper left", frameon=False, fontsize=ps.fs(4.5), handlelength=1.5)

    # (b) Held-out disjoint conf_300: all 3 search policies matched-trajectory Marg-DAG vs Joint-DAG
    ps.panel(bx, "b", "Held-out confirmation ($n{=}300$)")
    ps.ygrid(bx)
    pol_specs = (
        ("pw_uct", "PW-UCT", OURS),
        ("best_first_bnb", "Best-First B&B", BLUE),
        ("growing_cd_joint", "Growing CD-Joint", ORANGE),
    )
    sub_conf = df[df["cohort"] == "conf_300"]
    for pol, plbl, col in pol_specs:
        yj, _, _ = _ecdf_curve(sub_conf[(sub_conf["policy"] == pol) & (sub_conf["monitor"] == "joint_dag")])
        ym, _, _ = _ecdf_curve(sub_conf[(sub_conf["policy"] == pol) & (sub_conf["monitor"] == "marginal_dag")])
        bx.plot(grid, yj, "-", color=col, lw=1.55, zorder=4)
        bx.plot(grid, ym, "--", color=col, lw=1.15, alpha=0.88, zorder=3)
    bx.text(14, 83.5, "Joint-DAG (solid): 76.3\u201377.3%", ha="left", va="bottom",
            fontsize=ps.fs(4.6), fontweight="bold", color="#222222")
    bx.text(14, 21.0, "Marg.-DAG (dashed): 35.0\u201342.3%", ha="left", va="top",
            fontsize=ps.fs(4.6), color="#555555")
    bx.set_xscale("log")
    bx.set_xlim(2, 1050)
    bx.set_xticks([2, 5, 10, 25, 100, 250, 1000])
    bx.set_xticklabels(["2", "5", "10", "25", "100", "250", "1000"])
    bx.set_ylim(0, 100)
    bx.set_xlabel("Evaluation budget $b$ (log scale)")
    bx.set_ylabel("Certified boards $F_{\\mathrm{cert}}(b)$ (%)")
    h_b = [
        Line2D([0], [0], color=col, lw=1.6, label=f"{plbl} ({s40['paired_joint_vs_marg_dag'][f'conf_300__ALL__{pol}']['evaluations']['speedup_m_over_j']:.2f}$\\times$)")
        for pol, plbl, col in pol_specs
    ]
    bx.legend(handles=h_b, loc="center right", bbox_to_anchor=(1.0, 0.54),
              frameon=False, fontsize=ps.fs(4.4), handlelength=1.25)

    # (c) Stratum-by-stratum Tree / Marg-DAG / Joint-DAG across all 3 policies (pooled_450)
    ps.panel(cx, "c", "Stratum decomposition ($n{=}150$/stratum)")
    ps.ygrid(cx)
    strata = (
        ("S1_endgame_12_18", "$S_1$\n(12\u201318)"),
        ("S2_endgame_19_26", "$S_2$\n(19\u201326)"),
        ("S3_large_22_30_std", "$S_3$\n(22\u201330)"),
    )
    offsets = (-0.24, 0.0, 0.24)
    for idx_s, (sk, _) in enumerate(strata):
        for (pol, _, col), dx_off in zip(pol_specs, offsets):
            xp = idx_s + dx_off
            ct = float(s40["cells"][f"pooled_450__{sk}__{pol}__marginal_tree"]["cert_pct"])
            cm = float(s40["cells"][f"pooled_450__{sk}__{pol}__marginal_dag"]["cert_pct"])
            cj = float(s40["cells"][f"pooled_450__{sk}__{pol}__joint_dag"]["cert_pct"])
            spd = float(s40["paired_joint_vs_marg_dag"][f"pooled_450__{sk}__{pol}"]["evaluations"]["speedup_m_over_j"])
            # Vertical paired jump segment Marg-DAG -> Joint-DAG
            cx.plot([xp, xp], [cm, cj], color=col, lw=1.8, zorder=3)
            cx.scatter([xp], [ct], marker="d", s=16, facecolor="none", edgecolor="#777777", lw=0.85, zorder=4)
            cx.scatter([xp], [cm], marker="o", s=24, facecolor="white", edgecolor=col, lw=1.15, zorder=5)
            cx.scatter([xp], [cj], marker="o", s=28, facecolor=col, edgecolor="#111111", lw=0.55, zorder=6)
            cx.text(xp, cj + 2.8, f"{spd:.1f}$\\times$", ha="center", va="bottom",
                    fontsize=ps.fs(4.1), fontweight="bold", color=col)
    cx.set_xticks(range(len(strata)))
    cx.set_xticklabels([lbl for _, lbl in strata])
    cx.set_xlim(-0.52, 2.52)
    cx.set_ylim(0, 108)
    cx.set_xlabel("SameGame endgame stratum (tiles)")
    cx.set_ylabel("Certification rate (%)")
    h_c = [
        Line2D([0], [0], marker="o", color="none", markerfacecolor="#333", markeredgecolor="#111", ms=4.8, label="Joint-DAG"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor="white", markeredgecolor="#333", mew=1.1, ms=4.6, label="Marg.-DAG"),
        Line2D([0], [0], marker="d", color="none", markerfacecolor="none", markeredgecolor="#777", mew=0.9, ms=4.3, label="Marg.-Tree"),
    ]
    cx.legend(handles=h_c, loc="lower left", frameon=False, fontsize=ps.fs(4.35), handlelength=0.9)

    # (d) Overlap-quartile mechanism on pooled_450 (speedup ratio with 95% paired bootstrap CIs)
    ps.panel(dx, "d", "Speedup vs. shared-sink quartile")
    ps.ygrid(dx)
    q_x = np.arange(4, dtype=float)
    q_offsets = (-0.10, 0.0, 0.10)
    for (pol, plbl, col), q_off in zip(pol_specs, q_offsets):
        qrows = s40["overlap_mechanism"][pol]
        ys = np.array([float(r["evaluations"]["speedup_m_over_j"]) for r in qrows])
        lo = np.array([float(r["evaluations"]["speedup_ci95"][0]) for r in qrows])
        hi = np.array([float(r["evaluations"]["speedup_ci95"][1]) for r in qrows])
        xp = q_x + q_off
        dx.errorbar(
            xp, ys, yerr=[np.maximum(0.0, ys - lo), np.maximum(0.0, hi - ys)],
            fmt="-o", color=col, lw=1.35, ms=4.2, elinewidth=0.9, capsize=2.2,
            label=plbl, zorder=4,
        )
    dx.axhline(1.0, color="#444444", ls="--", lw=0.8, zorder=2)
    dx.set_yscale("log")
    dx.set_xticks(q_x)
    dx.set_xticklabels(["Q1\n($\\leq 0.50$)", "Q2\n(0.50\u20130.75)", "Q3\n(0.75\u20131.0)", "Q4\n($=1.00$)"])
    dx.set_ylim(0.85, 32.0)
    dx.set_yticks([1, 2, 5, 10, 20])
    dx.set_yticklabels(["1$\\times$", "2$\\times$", "5$\\times$", "10$\\times$", "20$\\times$"])
    dx.set_xlabel("Revealed shared-sink fraction quartile")
    dx.set_ylabel("Matched speedup $M_{\\mathrm{marg}}/M_{\\mathrm{joint}}$ (log)")
    dx.legend(loc="upper left", frameon=False, fontsize=ps.fs(4.5), handlelength=1.2)

    ps.save(fig, out / "supp_samegame_policy_indep_cert.pdf")


def fig33_gb1_adaptive_lma_and_8method_curves(out: Path) -> None:
    """Fig. 33 (v15 + v18 + v39): Complete 8-method matched ellipsoidal F_cert(b) curves across all 4 domains."""
    p15_sy = BAY / "v15_synthetic_7method/v15_synthetic_main64_records.parquet"
    p15_pr = BAY / "v15_protein_7method/v15_protein_7method_records.parquet"
    p15_wf = BAY / "v15_worfbench_7method/v15_worfbench_7method_records.parquet"
    p18_sy = BAY / "v18_adaptive_cd_joint/v18_synthetic_main64_records.parquet"
    p18_tr = BAY / "v18_adaptive_cd_joint/v18_trpb_records.parquet"
    p18_wf = BAY / "v18_adaptive_cd_joint/v18_worfbench_cached_records.parquet"
    p39_gb = BAY / "v39_gb1_adaptive_lma_fresh/v39_gb1_adaptive_lma_fresh_records.parquet"
    p24_pr = BAY / "v24_measured_proteins_localized/v24_measured_proteins_localized_runs.parquet"
    if not all(p.is_file() for p in (p15_sy, p15_pr, p15_wf, p18_sy, p18_tr, p18_wf, p39_gb, p24_pr)):
        return
    import pandas as pd
    from matplotlib.lines import Line2D

    d15_sy = pd.read_parquet(p15_sy)
    d15_sy = d15_sy[d15_sy["stopping_rule"] == "credible_ellipsoid_chi95"]
    d15_pr = pd.read_parquet(p15_pr)
    d15_pr = d15_pr[d15_pr["stopping_rule"] == "credible_ellipsoid_chi95"]
    d15_gb = d15_pr[d15_pr["dataset"] == "gb1"]
    d15_tr = d15_pr[d15_pr["dataset"] == "trpb"]
    d15_wf = pd.read_parquet(p15_wf)
    d15_wf = d15_wf[d15_wf["stopping_rule"] == "credible_ellipsoid_chi95"]

    d18_sy = pd.read_parquet(p18_sy)
    d18_sy = d18_sy[d18_sy["acquisition_method"] == "adaptive_lma_cd"]
    d18_tr = pd.read_parquet(p18_tr)
    d18_tr = d18_tr[d18_tr["acquisition_method"] == "adaptive_lma_cd"]
    d18_wf = pd.read_parquet(p18_wf)
    d18_wf = d18_wf[d18_wf["acquisition_method"] == "adaptive_lma_cd"]
    d39_gb = pd.read_parquet(p39_gb)
    d39_gb = d39_gb[d39_gb["stopping_rule"] == "credible_ellipsoid_chi95"]
    d24_pr = pd.read_parquet(p24_pr)
    d24_gb_c = d24_pr[
        (d24_pr["dataset"] == "gb1")
        & (d24_pr["stopping_rule"] == "full_ellipsoid")
        & (d24_pr["policy"] == "adaptive_lma_cd")
    ]

    # Consistent 8-method taxonomy styles
    styles = {
        "gp_ucb":        ("GP-UCB",                 "#9E9E9E", ":",  1.15, 2),
        "gp_ts":         ("GP-TS",                  "#BDBDBD", "-.", 1.05, 2),
        "gp_ei":         ("Noisy GP-EI",            "#757575", "--", 1.05, 2),
        "kg":            ("Correlated KG",          "#B2182B", "--", 1.30, 3),
        "gp_os":         ("GP-OS",                  BLUE,      "-.", 1.30, 4),
        "gp_root_info":  ("GP-Root-Info",           "#1B7837", "--", 1.35, 4),
        "cd_joint":      ("CD-Joint",               ORANGE,    "-",  1.55, 5),
        "adaptive_lma":  ("Adaptive LMA-CD (fresh)", OURS,     "-",  1.80, 6),
        "adaptive_cach": ("Adap. LMA-CD (v24 cach.)", "#444444", ":", 1.35, 5),
    }

    def _plot_ecdf(ax_i, df_m: pd.DataFrame, grid: np.ndarray, key: str) -> None:
        _, col, ls, lw, zo = styles[key]
        ev = df_m["n_evaluations"].to_numpy(dtype=float)
        ce = df_m["certified"].to_numpy(dtype=bool)
        ys = np.array([100.0 * float(np.mean(ce & (ev <= b))) for b in grid], dtype=float)
        ax_i.plot(grid, ys, ls=ls, color=col, lw=lw, zorder=zo)

    fig = plt.figure(figsize=(ps.TEXT_WIDTH, 5.20))
    top, bot = fig.subfigures(2, 1, height_ratios=[1.0, 1.16], hspace=0.12)
    ax, bx = top.subplots(1, 2)
    cx, dx = bot.subplots(1, 2)

    # (a) Synthetic M=64 (n=1,000, cap 12,000)
    ps.panel(ax, "a", "Synthetic $M{=}64$ ($n{=}1{,}000$, cap 12k)")
    ps.ygrid(ax)
    g_sy = np.geomspace(150, 12000, 160)
    for m in ("gp_ucb", "gp_ts", "gp_ei", "kg", "gp_os", "gp_root_info", "cd_joint"):
        _plot_ecdf(ax, d15_sy[d15_sy["acquisition_method"] == m], g_sy, m)
    _plot_ecdf(ax, d18_sy, g_sy, "adaptive_lma")
    ax.set_xscale("log")
    ax.set_xlim(150, 12500)
    ax.set_xticks([200, 500, 1000, 2500, 5000, 12000])
    ax.set_xticklabels(["200", "500", "1k", "2.5k", "5k", "12k"])
    ax.set_ylim(-2, 103)
    ax.set_xlabel("Evaluation budget $b$ (log)")
    ax.set_ylabel("Certified $F_{\\mathrm{cert}}(b)$ (%)")
    ax.text(0.03, 0.94, "Adap. LMA: 2,018 RM (100%)\nCD-Joint: 2,336 | GRI: 2,183",
            transform=ax.transAxes, ha="left", va="top", fontsize=ps.fs(4.25), color="#222222")

    # (b) TmTrpB 21 templates (n=1,050, cap 25,000)
    ps.panel(bx, "b", "TmTrpB 21 tmpl. ($n{=}1{,}050$, cap 25k)")
    ps.ygrid(bx)
    g_tr = np.geomspace(400, 25000, 160)
    for m in ("gp_ucb", "gp_ts", "gp_ei", "kg", "gp_os", "gp_root_info", "cd_joint"):
        _plot_ecdf(bx, d15_tr[d15_tr["acquisition_method"] == m], g_tr, m)
    _plot_ecdf(bx, d18_tr, g_tr, "adaptive_lma")
    bx.set_xscale("log")
    bx.set_xlim(400, 26000)
    bx.set_xticks([500, 1000, 2500, 5000, 10000, 25000])
    bx.set_xticklabels(["500", "1k", "2.5k", "5k", "10k", "25k"])
    bx.set_ylim(-2, 103)
    bx.set_xlabel("Assay budget $b$ (log)")
    bx.set_ylabel("Certified $F_{\\mathrm{cert}}(b)$ (%)")
    bx.text(0.03, 0.94, "Adap. LMA: 3,318 RM (100%)\nCD: 3,631 | GRI: 4,004 | KG: 9,375",
            transform=bx.transAxes, ha="left", va="top", fontsize=ps.fs(4.25), color="#222222")

    # (c) GB1 50 templates (n=1,000, cap 25,000) — includes v39 fresh dual + v24 cached comparison!
    ps.panel(cx, "c", "GB1 50 tmpl. ($n{=}1{,}000$, v39 fresh)")
    ps.ygrid(cx)
    g_gb = np.linspace(8000, 25000, 160)
    for m in ("gp_ucb", "gp_ts", "gp_ei", "kg", "gp_os", "gp_root_info", "cd_joint"):
        _plot_ecdf(cx, d15_gb[d15_gb["acquisition_method"] == m], g_gb, m)
    _plot_ecdf(cx, d24_gb_c, g_gb, "adaptive_cach")
    _plot_ecdf(cx, d39_gb, g_gb, "adaptive_lma")
    cx.set_xlim(8000, 25300)
    cx.set_xticks([8000, 12000, 16000, 20000, 25000])
    cx.set_xticklabels(["8k", "12k", "16k", "20k", "25k"])
    cx.set_ylim(-0.6, 22.8)
    cx.set_xlabel("Assay budget $b$ (0% cert. for $b < 8$k)")
    cx.set_ylabel("Certified $F_{\\mathrm{cert}}(b)$ (%)")
    cx.text(0.03, 0.95,
            "Full ellip.: CD 19.4% | GRI 16.9% | OS 15.7%\n"
            "Adap. LMA: 13.2% fresh (23.9k) vs 24.1k cach.\n"
            "Sum. Tails (100%): 931 fresh vs 1,239 cach.",
            transform=cx.transAxes, ha="left", va="top", fontsize=ps.fs(4.1), color="#222222")

    # (d) Cached WorFBench (n=1,000, cap 35,000)
    ps.panel(dx, "d", "WorFBench ($n{=}1{,}000$, cap 35k)")
    ps.ygrid(dx)
    g_wf = np.geomspace(150, 35000, 160)
    for m in ("gp_ucb", "gp_ts", "gp_ei", "kg", "gp_os", "gp_root_info", "cd_joint"):
        _plot_ecdf(dx, d15_wf[d15_wf["acquisition_method"] == m], g_wf, m)
    _plot_ecdf(dx, d18_wf, g_wf, "adaptive_lma")
    dx.set_xscale("log")
    dx.set_xlim(150, 37000)
    dx.set_xticks([200, 500, 1000, 2500, 10000, 35000])
    dx.set_xticklabels(["200", "500", "1k", "2.5k", "10k", "35k"])
    dx.set_ylim(-2, 103)
    dx.set_xlabel("Evaluation budget $b$ (log)")
    dx.set_ylabel("Certified $F_{\\mathrm{cert}}(b)$ (%)")
    dx.text(0.98, 0.34, "OS/GRI: 1,012/1,014\nAdap. LMA: 1,181\nCD: 1,754 | KG: 3,564",
            transform=dx.transAxes, ha="right", va="bottom", fontsize=ps.fs(4.25), color="#222222")

    # Shared compact 3-row legend across all 8 methods + v24 cached reference
    leg_order = (
        "gp_ucb", "gp_ts", "gp_ei",
        "kg", "gp_os", "gp_root_info",
        "cd_joint", "adaptive_lma", "adaptive_cach",
    )
    h_leg = [
        Line2D([0], [0], color=styles[k][1], ls=styles[k][2], lw=styles[k][3], label=styles[k][0])
        for k in leg_order
    ]
    bot.legend(
        h_leg,
        [h.get_label() for h in h_leg],
        loc="outside lower center",
        ncol=3,
        handlelength=1.8,
        columnspacing=1.1,
        fontsize=ps.fs(4.6),
    )

    ps.save(fig, out / "supp_gb1_adaptive_lma_and_8method_curves.pdf")


FIGURES = (
    fig1_concept_overview,
    fig2_main_results,
    fig3_acquisition_and_latency,
    fig4_overlap_mechanism,
    fig5_correlation_factorial,
    fig6_overlap_crossover,
    fig7_inside_witness,
    fig9_protein_credibility_audit,
    fig10_live_workflow_validation,
    fig11_information_tracking,
    fig12_protein_calibration_robustness,
    fig13_eprocess_safety_and_compute,
    fig14_sparse_variance_tracking,
    fig15_native_solver_and_workflows,
    fig16_seven_method_cross_domain,
    fig17_margin_aware_cd_joint,
    fig18_growing_dag_benchmarks,
    fig19_growing_real_and_stress,
    fig20_adaptive_and_mixtures,
    fig21_joint_cost_and_robustness,
    fig22_real_implicit_search,
    fig23_localized_stopping_and_proteins,
    fig24_lipschitz_and_discovery_oracle,
    fig25_nuisance_and_mixture_separation,
    fig26_minmax_certification,
    fig27_completeness_and_symbolic_exchange,
    fig28_df_localized_validation,
    fig29_unified_pareto_reliability,
    fig30_intrinsic_contrast_prod_sep_intersection,
    fig31_df_lower_bound_and_loo_calibration,
    fig32_samegame_policy_indep_cert,
    fig33_gb1_adaptive_lma_and_8method_curves,
)


def generate_all(out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    ps.setup()
    for fn in FIGURES:
        fn(out_dir)
    print(f"Generated {len(FIGURES)} manuscript figure PDFs in {out_dir}")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_OUT)
    args = ap.parse_args()
    generate_all(args.out_dir)


if __name__ == "__main__":
    main()
