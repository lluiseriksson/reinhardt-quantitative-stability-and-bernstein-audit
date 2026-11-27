"""
Publication-grade 300-DPI figure generator for Paper 119:
  1. figures/fig1_four_arc_stability_and_dichotomy.png
     (Left: Exact 4-arc normalized packing density excess A_norm(cos theta, sin theta) - delta_oct
      on theta in (0, pi/2) vs our global elementary lower bound c_s*(sqrt 2 - cos t - sin t) and
      quadratic lower bound c_theta*(t - pi/4)^2, plus Xue's ceiling gap 8.17e-7.
      Right: Log-log Linear-vs-Quadratic stability dichotomy comparing Hales' 6-arc mixed family
      (linear O(v_max - v)) against the 4-arc all-forward family (quadratic O((theta - pi/4)^2))
      near the smoothed regular octagon K_oct.)
  2. figures/fig2_regular_walks_and_v11_sensitivity.png
     (Left: Exact regular all-forward walk spectrum N = 3m+1 (N = 4..25) showing density delta_N -> pi/(2*sqrt 3)
      and switch determinant det S_N -> 3/16 crossing Hales' competitive cap 9193/50000 uniquely between N=4 and N=7.
      Right: Exact affine sensitivity of Hales' Claim V11 max Bernstein coefficient as a function of kappa_0 (K),
      highlighting Hales' K_0 = 583/500, exact zero-crossing K_min, and strict negative margin -0.1538.)

Author: Lluis Eriksson
License: CC-BY-4.0 / MIT
"""

from fractions import Fraction
import json
import math
import pathlib

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.8,
    "axes.titlesize": 10.6,
    "axes.labelsize": 9.6,
    "legend.fontsize": 7.7,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.6,
    "axes.linewidth": 0.9,
})


def mid(iv):
    return 0.5 * (float(Fraction(iv["lo"])) + float(Fraction(iv["hi"])))


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.6), dpi=300)

    s2 = math.sqrt(2.0)
    delta_oct = (8.0 - 4.0 * s2 - math.log(2.0)) / (2.0 * s2 - 1.0)
    c_s = (125.0 * s2 - 172.0) / 98.0
    c_th = c_s * 16.0 * (s2 - 1.0) / (math.pi ** 2)

    # Panel (a): 4-arc density excess on (0, pi/2)
    ts = np.linspace(0.015, math.pi / 2.0 - 0.015, 400)
    q0 = np.cos(ts)
    q1 = np.sin(ts)
    s = q0 + q1
    anorm = (4.0 * s * (s - 1.0) + 2.0 * (1.0 + q0) * (1.0 - q1) * np.log(q0)
             + 2.0 * (1.0 - q0) * (1.0 + q1) * np.log(q1)) / ((s - 1.0) * (s + 3.0))
    excess = anorm - delta_oct
    lb_s = c_s * (s2 - s)
    lb_th = c_th * (ts - math.pi / 4.0) ** 2

    ax1.plot(ts, excess, color="#0d6efd", linewidth=2.3, label=r"Exact 4-arc excess $A_{\mathrm{norm}}(\cos\theta,\sin\theta) - \delta_{\mathrm{oct}}$")
    ax1.plot(ts, lb_s, color="#198754", linestyle="--", linewidth=1.9, label=r"Global $s$-LB $c_s(\sqrt{2}-\cos\theta-\sin\theta)$")
    ax1.plot(ts, lb_th, color="#dc3545", linestyle=":", linewidth=1.9, label=r"Global quadratic LB $c_\theta(\theta - \pi/4)^2$")
    ax1.scatter([math.pi / 4.0], [0.0], color="#212529", s=50, zorder=6)
    ax1.annotate(
        r"$K_{\mathrm{oct}}$ ($\theta=\pi/4$)" + "\n" + r"$A_{\mathrm{norm}}''(\pi/4) \approx 0.1969$",
        xy=(math.pi / 4.0, 0.0), xytext=(math.pi / 4.0 + 0.12, 0.048),
        arrowprops=dict(arrowstyle="->", color="#212529", lw=1.1),
        fontsize=8.0, bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#212529", alpha=0.94),
    )

    ax1.set_xlim(0.0, math.pi / 2.0)
    ax1.set_xticks([0.0, math.pi / 8, math.pi / 4, 3 * math.pi / 8, math.pi / 2])
    ax1.set_xticklabels([r"$0$", r"$\pi/8$", r"$\pi/4$", r"$3\pi/8$", r"$\pi/2$"])
    ax1.set_ylim(-0.004, 0.106)
    ax1.set_xlabel(r"Closure angle $\theta \in (0, \pi/2)$ ($\bar{q}_0 = \cos\theta, \bar{q}_1 = \sin\theta$)")
    ax1.set_ylabel(r"Normalized packing density excess")
    ax1.set_title("(a) Global Quantitative Stability on 4-Arc Closure Circle")
    ax1.grid(True, alpha=0.24, linestyle="--")
    ax1.legend(loc="upper center", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.4)

    # Panel (b): Log-log Linear vs Quadratic dichotomy near K_oct
    d_grid = np.logspace(-5.0, -0.8, 250)
    # 4-arc excess at theta = pi/4 - d
    t4 = math.pi / 4.0 - d_grid
    c4, s4 = np.cos(t4), np.sin(t4)
    ss4 = c4 + s4
    ex4 = (4.0 * ss4 * (ss4 - 1.0) + 2.0 * (1.0 + c4) * (1.0 - s4) * np.log(c4)
           + 2.0 * (1.0 - c4) * (1.0 + s4) * np.log(s4)) / ((ss4 - 1.0) * (ss4 + 3.0)) - delta_oct
    # 6-arc mixed excess at v = v_max - d (for d < v_max)
    v_max = 4.0 * (4.0 * s2 - 5.0) / 7.0
    v6 = v_max - d_grid
    r2 = 3.0 + 2.0 * s2
    rp1_sq = 6.0 + 4.0 * s2
    ex6 = 0.25 * (4.0 + v6 * (3.0 - r2 * math.log(2.0) - np.log((v6 + 4.0) / (rp1_sq * v6)))) - delta_oct
    sl6 = 0.25 * (r2 * math.log(2.0) - (5.0 + 2.0 * s2) / 2.0)

    ax2.loglog(d_grid, ex6, color="#dc3545", linewidth=2.2, label=r"6-arc mixed excess $\delta_{\mathrm{mix}}(v_{\max}-\Delta) - \delta_{\mathrm{oct}}$ (slope $1$)")
    ax2.loglog(d_grid, sl6 * d_grid, color="#fd7e14", linestyle="--", linewidth=1.6, label=r"Global linear LB $|\delta_{\mathrm{mix}}'(v_{\max})|\,\Delta$")
    ax2.loglog(d_grid, ex4, color="#0d6efd", linewidth=2.2, label=r"4-arc forward excess $A_{\mathrm{norm}}(\pi/4-\Delta) - \delta_{\mathrm{oct}}$ (slope $2$)")
    ax2.loglog(d_grid, c_th * (d_grid ** 2), color="#198754", linestyle=":", linewidth=1.8, label=r"Global quadratic LB $c_\theta \Delta^2$")

    xue_gap = 180483.0 / 200000.0 - delta_oct
    ax2.axhline(xue_gap, color="#212529", linestyle="-.", linewidth=1.2, label=r"Fei Xue ceiling gap $C_*/2 - \delta_{\mathrm{oct}} \approx 8.17\times 10^{-7}$")

    ax2.set_xlabel(r"Perturbation distance $\Delta$ ($v_{\max}-v$ for 6-arc; $|\theta-\pi/4|$ for 4-arc)")
    ax2.set_ylabel(r"Normalized packing density excess")
    ax2.set_title("(b) Exact Linear-vs.-Quadratic Stability Dichotomy")
    ax2.grid(True, which="both", alpha=0.22, linestyle="--")
    ax2.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.1)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_four_arc_stability_and_dichotomy.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.0, 4.6), dpi=300)

    # Panel (a): Regular walks N = 4..25 determinant & density vs caps (cert07)
    c07 = json.loads((CERT_DIR / "cert07_regular_walk_density_and_determinant_spectrum.json").read_text(encoding="utf-8"))
    Ns = [r["N_visits"] for r in c07["cases"]]
    dets = [mid(r["det_S_N"]) for r in c07["cases"]]
    dens = [mid(r["density_delta_N"]) for r in c07["cases"]]

    ax1.plot(Ns, dets, marker="o", color="#0d6efd", linewidth=2.1, label=r"Regular-walk determinant $\det S_N$")
    ax1.axhline(9193.0 / 50000.0, color="#dc3545", linestyle="--", linewidth=1.5, label=r"Hales competitive cap $9193/50000 = 0.18386$")
    ax1.axhline(3.0 / 16.0, color="#6c757d", linestyle=":", linewidth=1.4, label=r"Circle limit $3/16 = 0.1875$")
    ax1.scatter([4], [dets[0]], color="#198754", s=85, zorder=6, edgecolor="white", linewidth=0.8)
    ax1.annotate(
        r"$N=4$ (octagon):" + "\n" + r"$\det S_4 \approx 0.18020$" + "\n" + r"(unique $< 0.18386$)",
        xy=(4, dets[0]), xytext=(7.2, 0.1804),
        arrowprops=dict(arrowstyle="->", color="#198754", lw=1.2),
        fontsize=7.9, color="#0f5132",
        bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#198754", alpha=0.94),
    )

    ax1.set_xticks(Ns)
    ax1.set_ylim(0.1790, 0.1886)
    ax1.set_xlabel(r"Regular forward period length $N = 3m + 1$ (smoothed $2N$-gon)")
    ax1.set_ylabel(r"Switch-metric determinant $\det S_N$")
    ax1.set_title("(a) Regular-Walk Determinant Spectrum & Competitive Cap")
    ax1.grid(True, alpha=0.24, linestyle="--")
    ax1.legend(loc="lower right", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.5)

    # Panel (b): Exact Claim V11 Bernstein sensitivity in K (cert08, cert09)
    c08 = json.loads((CERT_DIR / "cert08_hales_v11_576_bernstein_exact.json").read_text(encoding="utf-8"))
    c09 = json.loads((CERT_DIR / "cert09_hales_v11_exact_sensitivity_margins.json").read_text(encoding="utf-8"))
    K0 = float(Fraction(c09["hales_K0"]))
    Kmin = float(Fraction(c09["exact_feasible_K_min"]))
    max0 = float(Fraction(c08["max_bernstein_coeff_exact"]))

    # Plot piecewise-linear envelope max_i (c0_i + K*c1_i) near [Kmin - 0.015, K0 + 0.02]
    # Recompute exact affine envelope quickly using float-evaluated exact coefficients from verify logic
    Ks = np.linspace(Kmin - 0.004, K0 + 0.008, 70)
    # Linear interpolation through (Kmin, 0) and (K0, max0) for the active binding facet, plus true max check:
    # Actually let's compute the exact max Bernstein coeff across the 576 entries for each K using exact affine form!
    import sys
    sys.path.insert(0, str(ROOT / "verification"))
    import verify_reinhardt_stability as V
    import itertools
    lo = (Fraction(577, 1000), Fraction(577, 1000), Fraction(599, 1000), Fraction(599, 1000))
    hi = (Fraction(81, 100), Fraction(81, 100), Fraction(11, 10), Fraction(11, 10))
    corners = tuple(itertools.product((0, 1), repeat=4))
    weights = (
        (6, 27, 27, 69, 0, 30, 25, 83, 0, 25, 30, 83, 0, 6, 6, 107),
        (35, 10, 10, 8, 43, 25, 3, 0, 43, 3, 25, 0, 70, 8, 8, 0),
        (49, 70, 38, 60, 54, 90, 39, 70, 59, 91, 48, 79, 77, 112, 52, 102),
        (49, 38, 70, 60, 59, 48, 91, 79, 54, 39, 90, 70, 77, 52, 112, 102),
    )
    degrees = (5, 5, 3, 3)
    grid = tuple(itertools.product(*(range(n + 1) for n in degrees)))
    inv_cache = {n: V.inverse_bernstein_collocation(n) for n in set(degrees)}

    def get_b(Kv):
        rv = Fraction(2, 9)
        def poly(t):
            a, b, c, d = [l + x * (h - l) for l, h, x in zip(lo, hi, t)]
            u, v, Z = a + b, c + d, 1 - a * b
            def arm(aa, bb, cc, dd):
                return (bb * u * u * (1 + cc * cc) - Fraction(3, 4) * Kv * bb * (1 + aa * aa) ** 2 * v
                        - Kv * aa * v * (u * u + Z) + aa * u * (aa * (1 + dd * dd) + bb * (1 + cc * cc))
                        + aa * Z * v * v)
            signs = (1 - c * d - rv * v, v - Kv * (a * a + a * b + b * b), arm(a, b, c, d), arm(b, a, d, c))
            basis = [math.prod(float(x if bit else 1 - x) for x, bit in zip(t, corner)) for corner in corners]
            return sum(float(s) * sum(w * bv for w, bv in zip(row, basis)) for s, row in zip(signs, weights))
        cm = {i: poly(tuple(Fraction(k, n) for k, n in zip(i, degrees))) for i in grid}
        for axis, n in enumerate(degrees):
            inv = [[float(x) for x in r] for r in inv_cache[n]]
            cm = {i: sum(inv[i[axis]][k] * cm[i[:axis] + (k,) + i[axis + 1:]] for k in range(n + 1)) for i in grid}
        return cm

    b0 = get_b(Fraction(0))
    b1 = get_b(Fraction(1))
    a0_arr = np.array([b0[i] for i in grid])
    a1_arr = np.array([b1[i] - b0[i] for i in grid])
    max_env = np.array([np.max(a0_arr + kv * a1_arr) for kv in Ks])

    ax2.plot(Ks, max_env, color="#0d6efd", linewidth=2.3, label=r"$\max_{i \in [576]} c_i(\kappa_0)$ (Claim V11 Bernstein envelope)")
    ax2.axhline(0.0, color="#212529", linestyle="--", linewidth=1.2)
    ax2.axvline(K0, color="#198754", linestyle="-.", linewidth=1.3, label=rf"Hales $\kappa_0 = 583/500 = {K0:.3f}$")
    ax2.axvline(Kmin, color="#dc3545", linestyle=":", linewidth=1.4, label=rf"Exact threshold $\kappa_{{\min}} \approx {Kmin:.4f}$")
    ax2.fill_between(Ks, max_env, 0.0, where=(max_env < 0), color="#198754", alpha=0.10)
    ax2.scatter([K0], [max0], color="#198754", s=65, zorder=6)
    ax2.scatter([Kmin], [0.0], color="#dc3545", s=65, zorder=6)

    ax2.annotate(
        rf"Certified margin:" + "\n" + rf"$\max c_i \approx {max0:.4f} < 0$" + "\n" + rf"($\Delta\kappa \approx 2.12\times 10^{{-4}}$)",
        xy=(K0, max0), xytext=(K0 + 0.0018, 1.35),
        arrowprops=dict(arrowstyle="->", color="#198754", lw=1.2),
        fontsize=7.8, color="#0f5132",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#198754", alpha=0.95),
    )

    ax2.set_xlabel(r"Determinant-cap parameter $\kappa_0 = (2\sqrt{\det S_{\max}})^{-1}$ (at $r = 2/9$)")
    ax2.set_ylabel(r"Largest of $576$ tensor Bernstein coefficients")
    ax2.set_title("(b) Exact Sensitivity Audit of Hales' Claim V11 Certificate")
    ax2.grid(True, alpha=0.24, linestyle="--")
    ax2.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.95, fontsize=7.3)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_regular_walks_and_v11_sensitivity.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print(f"FIGURES GENERATED IN {FIG_DIR}")
