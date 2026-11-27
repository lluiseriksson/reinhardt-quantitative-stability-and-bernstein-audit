"""
Adversarial 56-test verification suite for Paper 119:
  Quantitative Stability of the Smoothed Regular Octagon, Exact Linear-vs-Quadratic
  Perturbation Dichotomy, and Independent Zero-Float Bernstein Certification for the
  Reinhardt Conjecture.

Author: Lluis Eriksson
License: MIT
"""

import ast
from fractions import Fraction
import hashlib
import json
import pathlib
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
VERIFY_PY = ROOT / "verification" / "verify_reinhardt_stability.py"
LEAN_FILE = ROOT / "lean" / "ReinhardtQuantitativeStability.lean"
MANIFEST = CERT_DIR / "manifest.json"


def load_cert(name):
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


def iv(d):
    return (Fraction(d["lo"]), Fraction(d["hi"]))


# ---------------------------------------------------------------------------
# 1-8: AST Zero-Float Audit, No limit_denominator, & SHA-256 Manifest Integrity
# ---------------------------------------------------------------------------

def test_01_verify_script_exists():
    assert VERIFY_PY.exists()


def test_02_strict_zero_float_ast_no_float_literals():
    tree = ast.parse(VERIFY_PY.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found: {node.value}")


def test_03_strict_zero_float_ast_no_banned_imports():
    banned = {"numpy", "scipy", "sympy", "math", "cmath", "cvxpy", "mpmath", "decimal"}
    tree = ast.parse(VERIFY_PY.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in banned, f"Banned import: {alias.name}"
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in banned, f"Banned import: {node.module}"


def test_04_strict_zero_float_ast_no_float_or_limit_denominator():
    tree = ast.parse(VERIFY_PY.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id != "float", "float() call forbidden"
        if isinstance(node, ast.Attribute):
            assert node.attr != "limit_denominator", "limit_denominator forbidden"


def test_05_manifest_has_16_certificates():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16
    assert m["zero_float_policy"] is True
    assert len(m["certificates"]) == 16


def test_06_all_16_sha256_hashes_match_exact_bytes():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        p = CERT_DIR / entry["file"]
        assert p.exists(), f"Missing {entry['file']}"
        raw = p.read_bytes()
        assert len(raw) == entry["bytes"]
        assert hashlib.sha256(raw).hexdigest() == entry["sha256"]


def test_07_all_certificates_verified_true():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        d = load_cert(entry["file"])
        assert d["verified"] is True


def test_08_lean_file_has_20_theorems_and_zero_sorry():
    txt = LEAN_FILE.read_text(encoding="utf-8")
    code_lines = [ln for ln in txt.splitlines() if not ln.strip().startswith(("--", "/-", "Paper", "Targets", "Author", "License", "Constructive", "Perturbation", "Reinhardt"))]
    code_only = "\n".join(code_lines)
    assert "sorry" not in code_only
    assert "axiom " not in code_only
    assert txt.count("\ntheorem ") == 20
    assert txt.count("#print axioms ") == 20


# ---------------------------------------------------------------------------
# 9-22: Theorem 1 Curvature, Global Stability & Xue Radius (cert01-04, cert11-12, cert15)
# ---------------------------------------------------------------------------

def test_09_cert01_exact_curvature_bracket():
    c = load_cert("cert01_exact_four_arc_curvature.json")
    lo, hi = iv(c["A_norm_d2_at_pi_over_4"])
    assert Fraction(1969143, 10 ** 7) < lo < hi < Fraction(1969144, 10 ** 7)


def test_10_cert01_half_d2_is_exact_half():
    c = load_cert("cert01_exact_four_arc_curvature.json")
    dlo, dhi = iv(c["A_norm_d2_at_pi_over_4"])
    hlo, hhi = iv(c["quadratic_taylor_coeff_half_d2"])
    assert hlo <= dlo / 2 <= dhi / 2 <= hhi


def test_11_cert02_c_s_exact_algebraic_bracket():
    c = load_cert("cert02_global_elementary_stability_constants.json")
    lo, hi = iv(c["c_s"])
    # c_s = (125*sqrt 2 - 172)/98 <=> (98*x + 172)^2 = 2 * 125^2 = 31250
    assert (98 * lo + 172) ** 2 <= 31250 <= (98 * hi + 172) ** 2


def test_12_cert02_c_theta_bracket():
    c = load_cert("cert02_global_elementary_stability_constants.json")
    lo, hi = iv(c["c_theta"])
    assert Fraction(32730, 10 ** 6) < lo < hi < Fraction(32731, 10 ** 6)


def test_13_cert02_algebraic_curvature_captures_70_percent():
    c1 = load_cert("cert01_exact_four_arc_curvature.json")
    c2 = load_cert("cert02_global_elementary_stability_constants.json")
    exact_hi = iv(c1["A_norm_d2_at_pi_over_4"])[1]
    alg_lo = iv(c2["algebraic_curvature_at_pi_over_4"])[0]
    assert alg_lo / exact_hi > Fraction(7, 10)


def test_14_cert03_all_7_checkpoints_satisfy_strict_chain():
    c = load_cert("cert03_four_arc_stability_checkpoints.json")
    assert len(c["cases"]) == 7
    for r in c["cases"]:
        assert iv(r["global_theta_sq_lb"])[1] < iv(r["global_s_lb"])[0] < iv(r["A_norm_excess"])[0]
        assert r["strict_chain_verified"] is True


def test_15_cert04_delta_oct_bracket_12_digits():
    c = load_cert("cert04_xue_ceiling_and_stability_radius.json")
    lo, hi = iv(c["delta_oct"])
    assert Fraction(9024141829, 10 ** 10) < lo < hi < Fraction(9024141830, 10 ** 10)


def test_16_cert04_xue_gap_exact_magnitude():
    c = load_cert("cert04_xue_ceiling_and_stability_radius.json")
    assert Fraction(c["xue_ceiling_Cstar_over_2"]) == Fraction(180483, 200000)
    lo, hi = iv(c["xue_gap"])
    assert Fraction(81700, 10 ** 11) < lo < hi < Fraction(81701, 10 ** 11)


def test_17_cert04_stability_radius_below_5e_3():
    c = load_cert("cert04_xue_ceiling_and_stability_radius.json")
    assert Fraction(c["certified_theta_radius_rad_hi"]) < Fraction(5, 1000)
    assert Fraction(c["certified_q_bar_radius_hi"]) < Fraction(36, 10000)


def test_18_cert11_pythagorean_closure_all_4_triples():
    c = load_cert("cert11_four_arc_pythagorean_closure_exact.json")
    assert len(c["cases"]) == 4
    for r in c["cases"]:
        a, b, h = r["pythagorean_triple"]
        assert a * a + b * b == h * h
        assert r["T_product_equals_neg_I"] is True
        assert r["quadric_exact_match"] is True


def test_19_cert12_g_monotonicity_strict_decreasing():
    c = load_cert("cert12_g_monotonicity_exact_derivative.json")
    assert c["degree_4_six_point_identity_verified"] is True
    vals = [Fraction(r["g_s"]) for r in c["checkpoints"]]
    for i in range(len(vals) - 1):
        assert vals[i] > vals[i + 1]


def test_20_cert15_global_quadratic_ratio_exceeds_half_d2():
    c = load_cert("cert15_four_arc_global_quadratic_ratio.json")
    half_hi = iv(c["half_d2_at_pi_over_4"])[1]
    assert iv(c["limit_at_theta_0"])[0] > half_hi
    for r in c["checkpoints"]:
        assert iv(r["quadratic_ratio"])[0] > half_hi


def test_21_cert15_theta_0_limit_value():
    c = load_cert("cert15_four_arc_global_quadratic_ratio.json")
    lo, hi = iv(c["limit_at_theta_0"])
    assert Fraction(158199, 10 ** 6) < lo < hi < Fraction(158201, 10 ** 6)


def test_22_cert03_monotone_decrease_toward_pi_over_4():
    c = load_cert("cert03_four_arc_stability_checkpoints.json")
    prev_lo = Fraction(1)
    for r in c["cases"]:
        lo, hi = iv(r["A_norm_excess"])
        assert hi < prev_lo
        prev_lo = lo


# ---------------------------------------------------------------------------
# 23-36: Theorem 2 Linear-vs-Quadratic Dichotomy & Regular Walks (cert05-07, cert13-14)
# ---------------------------------------------------------------------------

def test_23_cert05_vmax_exact_algebraic_bracket():
    c = load_cert("cert05_six_arc_mixed_linear_dichotomy.json")
    lo, hi = iv(c["v_max"])
    # v_max = 4*(4*sqrt 2 - 5)/7 <=> (7*v + 20)^2 = 512
    assert (7 * lo + 20) ** 2 <= 512 <= (7 * hi + 20) ** 2


def test_24_cert05_density_slope_magnitude():
    c = load_cert("cert05_six_arc_mixed_linear_dichotomy.json")
    lo, hi = iv(c["density_slope_magnitude"])
    assert Fraction(31436, 10 ** 6) < lo < hi < Fraction(31437, 10 ** 6)


def test_25_cert05_area_slope_magnitude():
    c = load_cert("cert05_six_arc_mixed_linear_dichotomy.json")
    lo, hi = iv(c["area_slope_magnitude"])
    assert Fraction(108897, 10 ** 6) < lo < hi < Fraction(108898, 10 ** 6)


def test_26_cert05_xue_mixed_v_radius_below_26e_6():
    c = load_cert("cert05_six_arc_mixed_linear_dichotomy.json")
    assert Fraction(c["xue_competitive_v_radius_hi"]) < Fraction(26, 10 ** 6)


def test_27_cert06_all_5_mixed_checkpoints_strictly_above_tangent():
    c = load_cert("cert06_six_arc_mixed_checkpoints.json")
    assert len(c["cases"]) == 5
    for r in c["cases"]:
        assert iv(r["global_linear_lb"])[1] < iv(r["delta_mix_excess"])[0]
        assert r["strict_convexity_verified"] is True


def test_28_cert07_regular_walks_8_cases_N_4_to_25():
    c = load_cert("cert07_regular_walk_density_and_determinant_spectrum.json")
    assert [r["N_visits"] for r in c["cases"]] == [4, 7, 10, 13, 16, 19, 22, 25]


def test_29_cert07_regular_walk_strict_monotonicity():
    c = load_cert("cert07_regular_walk_density_and_determinant_spectrum.json")
    circle_lo = iv(c["circle_packing_density"])[0]
    prev_d, prev_det = Fraction(0), Fraction(0)
    for r in c["cases"]:
        dlo, dhi = iv(r["density_delta_N"])
        slo, shi = iv(r["det_S_N"])
        assert prev_d < dlo <= dhi < circle_lo
        assert prev_det < slo <= shi < Fraction(3, 16)
        assert dhi - dlo < Fraction(1, 10 ** 10)
        assert shi - slo < Fraction(1, 10 ** 10)
        prev_d, prev_det = dhi, shi


def test_30_cert07_only_N4_below_hales_det_cap():
    c = load_cert("cert07_regular_walk_density_and_determinant_spectrum.json")
    cap = Fraction(9193, 50000)
    for r in c["cases"]:
        slo, shi = iv(r["det_S_N"])
        if r["N_visits"] == 4:
            assert shi < cap and r["exceeds_hales_det_cap"] is False
        else:
            assert slo > cap and r["exceeds_hales_det_cap"] is True


def test_31_cert07_circle_packing_density_bracket():
    c = load_cert("cert07_regular_walk_density_and_determinant_spectrum.json")
    lo, hi = iv(c["circle_packing_density"])
    assert Fraction(906899, 10 ** 6) < lo < hi < Fraction(906900, 10 ** 6)


def test_32_cert13_determinant_hierarchy_strict():
    c = load_cert("cert13_determinant_window_hierarchy.json")
    lb = Fraction(c["mixed_lower_bound_27_256"])
    d4 = iv(c["octagon_det_S4"])
    cap = Fraction(c["hales_competitive_cap_9193_50000"])
    d7 = iv(c["seven_arc_det_S7"])
    lim = Fraction(c["circle_limit_3_16"])
    assert lb < d4[0] <= d4[1] < cap < d7[0] <= d7[1] < lim


def test_33_cert14_octagon_A_oct_strictly_below_pi():
    c = load_cert("cert14_octagon_control_invariants.json")
    assert iv(c["A_oct"])[1] < iv(c["pi_iv"])[0]
    assert c["A_oct_strictly_below_pi"] is True


def test_34_cert14_p_oct_and_delta_t_oct_brackets():
    c = load_cert("cert14_octagon_control_invariants.json")
    plo, phi = iv(c["p_oct"])
    tlo, thi = iv(c["delta_t_oct"])
    assert Fraction(1479, 1000) < plo < phi < Fraction(1480, 1000)
    assert Fraction(256, 1000) < tlo < thi < Fraction(257, 1000)


def test_35_dichotomy_ratio_linear_vs_quadratic_at_xue_scale():
    # At Xue gap ~ 8.17e-7: 4-arc radius ~ 4.99e-3 vs 6-arc mixed radius ~ 2.60e-5 (~192x tighter!)
    c4 = load_cert("cert04_xue_ceiling_and_stability_radius.json")
    c5 = load_cert("cert05_six_arc_mixed_linear_dichotomy.json")
    r4 = Fraction(c4["certified_theta_radius_rad_hi"])
    r6 = Fraction(c5["xue_competitive_v_radius_hi"])
    assert r4 / r6 > 100


def test_36_cert07_N4_matches_delta_oct():
    c4 = load_cert("cert04_xue_ceiling_and_stability_radius.json")
    c7 = load_cert("cert07_regular_walk_density_and_determinant_spectrum.json")
    d4 = iv(c7["cases"][0]["density_delta_N"])
    doct = iv(c4["delta_oct"])
    assert max(d4[0], doct[0]) <= min(d4[1], doct[1])


# ---------------------------------------------------------------------------
# 37-56: Theorem 3 Independent Bernstein Audits (V11 & V6), Intervals & Lean Purity
# ---------------------------------------------------------------------------

def test_37_cert08_hales_v11_576_coeffs_exact_match():
    c = load_cert("cert08_hales_v11_576_bernstein_exact.json")
    assert c["num_coefficients"] == 576
    assert c["multidegree"] == [5, 5, 3, 3]
    assert c["all_strictly_negative"] is True
    assert Fraction(c["max_bernstein_coeff_exact"]) == -Fraction(12977579752000390297, 84375000000000000000)


def test_38_cert08_hales_v11_margin_magnitude():
    c = load_cert("cert08_hales_v11_576_bernstein_exact.json")
    mx = Fraction(c["max_bernstein_coeff_exact"])
    assert Fraction(-1539, 10000) < mx < Fraction(-1538, 10000)


def test_39_cert08_hales_v11_min_below_max():
    c = load_cert("cert08_hales_v11_576_bernstein_exact.json")
    assert Fraction(c["min_bernstein_coeff_exact"]) < Fraction(c["max_bernstein_coeff_exact"]) < 0


def test_40_cert09_v11_K_downward_sensitivity_strictly_positive():
    c = load_cert("cert09_hales_v11_exact_sensitivity_margins.json")
    K0 = Fraction(c["hales_K0"])
    Kmin = Fraction(c["exact_feasible_K_min"])
    assert K0 == Fraction(583, 500)
    assert Kmin < K0
    assert Fraction(c["K_downward_margin_exact"]) == K0 - Kmin > 0


def test_41_cert09_v11_det_cap_expansion_at_K_min():
    c = load_cert("cert09_hales_v11_exact_sensitivity_margins.json")
    d0 = iv(c["det_cap_at_K0"])
    dm = iv(c["det_cap_at_K_min"])
    assert d0[1] < dm[0]


def test_42_cert09_v11_r_downward_sensitivity_strictly_positive():
    c = load_cert("cert09_hales_v11_exact_sensitivity_margins.json")
    r0 = Fraction(c["hales_r0"])
    rmin = Fraction(c["exact_feasible_r_min"])
    assert r0 == Fraction(2, 9)
    assert rmin < r0
    assert Fraction(c["r_downward_margin_exact"]) == r0 - rmin > 0
    assert c["all_6_auxiliary_box_guards_preserved"] is True


def test_43_cert10_hales_v6_exact_min_23_over_768():
    c = load_cert("cert10_hales_v6_5d_bernstein_exact.json")
    assert c["all_strictly_positive"] is True
    assert Fraction(c["min_bernstein_coeff_exact"]) == Fraction(23, 768)
    assert c["matches_hales_v6_23_over_768"] is True


def test_44_cert10_hales_v6_multidegree_and_count():
    c = load_cert("cert10_hales_v6_5d_bernstein_exact.json")
    prod = 1
    for d in c["multidegree"]:
        prod *= (d + 1)
    assert prod == c["num_coefficients"]
    assert Fraction(c["max_bernstein_coeff_exact"]) > Fraction(23, 768)


def test_45_cert16_master_summary_cross_consistency():
    c16 = load_cert("cert16_master_reinhardt_audit_summary.json")
    c08 = load_cert("cert08_hales_v11_576_bernstein_exact.json")
    c10 = load_cert("cert10_hales_v6_5d_bernstein_exact.json")
    assert c16["hales_v11_max_bernstein"] == c08["max_bernstein_coeff_exact"]
    assert c16["hales_v6_min_bernstein"] == c10["min_bernstein_coeff_exact"]


def test_46_all_intervals_nonempty():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    def walk(obj):
        if isinstance(obj, dict):
            if set(obj.keys()) == {"lo", "hi"}:
                assert Fraction(obj["lo"]) <= Fraction(obj["hi"])
            else:
                for v in obj.values():
                    walk(v)
        elif isinstance(obj, list):
            for v in obj:
                walk(v)
    for e in m["certificates"]:
        walk(load_cert(e["file"]))


def test_47_all_intervals_tight_below_1e_8():
    m = json.loads(MANIFEST.read_text(encoding="utf-8"))
    def walk(obj):
        if isinstance(obj, dict):
            if set(obj.keys()) == {"lo", "hi"}:
                assert Fraction(obj["hi"]) - Fraction(obj["lo"]) <= Fraction(1, 10 ** 8)
            else:
                for v in obj.values():
                    walk(v)
        elif isinstance(obj, list):
            for v in obj:
                walk(v)
    for e in m["certificates"]:
        walk(load_cert(e["file"]))


def test_48_comb_int_matches_pascal_identity():
    import sys
    sys.path.insert(0, str(ROOT / "verification"))
    import verify_reinhardt_stability as V
    for n in range(1, 10):
        assert sum(V.comb_int(n, k) for k in range(n + 1)) == 2 ** n


def test_49_inverse_bernstein_matrix_exact_identity():
    import sys
    sys.path.insert(0, str(ROOT / "verification"))
    import verify_reinhardt_stability as V
    for n in (3, 5):
        inv = V.inverse_bernstein_collocation(n)
        # Reconstruct Bernstein eval matrix B and check B * inv == I
        B = [[Fraction(V.comb_int(n, j)) * (Fraction(i, n) ** j) * ((1 - Fraction(i, n)) ** (n - j))
              for j in range(n + 1)] for i in range(n + 1)]
        for i in range(n + 1):
            for j in range(n + 1):
                s = sum(B[i][k] * inv[k][j] for k in range(n + 1))
                assert s == (1 if i == j else 0)


def test_50_delta_oct_strictly_below_circle_density():
    c4 = load_cert("cert04_xue_ceiling_and_stability_radius.json")
    c7 = load_cert("cert07_regular_walk_density_and_determinant_spectrum.json")
    assert iv(c4["delta_oct"])[1] < iv(c7["circle_packing_density"])[0]


def test_51_xue_ceiling_strictly_below_7arc_density():
    c4 = load_cert("cert04_xue_ceiling_and_stability_radius.json")
    c7 = load_cert("cert07_regular_walk_density_and_determinant_spectrum.json")
    assert Fraction(c4["xue_ceiling_Cstar_over_2"]) < iv(c7["cases"][1]["density_delta_N"])[0]


def test_52_hales_v11_symmetry_in_ab_and_cd():
    c8 = load_cert("cert08_hales_v11_576_bernstein_exact.json")
    # Polynomial is symmetric under (a, c) <-> (b, d), so argmax indices come in symmetric pairs or on diagonal
    idxs = [tuple(x) for x in c8["argmax_multi_indices"]]
    for a, b, c, d in idxs:
        assert (b, a, d, c) in idxs


def test_53_curvature_beats_global_algebraic_bound():
    c1 = load_cert("cert01_exact_four_arc_curvature.json")
    c2 = load_cert("cert02_global_elementary_stability_constants.json")
    assert iv(c2["algebraic_curvature_at_pi_over_4"])[1] < iv(c1["A_norm_d2_at_pi_over_4"])[0]


def test_54_quarter_circle_pythagorean_triples_strictly_inside_open_arc():
    c11 = load_cert("cert11_four_arc_pythagorean_closure_exact.json")
    for r in c11["cases"]:
        assert Fraction(r["q0"]) > 1 and Fraction(r["q1"]) > 1


def test_55_lean_compiles_with_warning_as_error():
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", str(LEAN_FILE)],
        capture_output=True, text=True, check=False,
    )
    assert proc.returncode == 0, f"Lean failed:\n{proc.stdout}\n{proc.stderr}"
    assert "sorryAx" not in proc.stdout
    assert "Classical.choice" not in proc.stdout


def test_56_lean_axiom_purity_all_20():
    proc = subprocess.run(
        ["lean", "-DwarningAsError=true", str(LEAN_FILE)],
        capture_output=True, text=True, check=True,
    )
    lines = [ln for ln in proc.stdout.splitlines() if "ReinhardtQuantitativeStability." in ln]
    assert len(lines) == 20
    for ln in lines:
        assert "sorryAx" not in ln
        assert "Classical.choice" not in ln
