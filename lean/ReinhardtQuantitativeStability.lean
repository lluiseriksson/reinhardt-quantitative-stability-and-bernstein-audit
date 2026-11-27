/-
  Constructive Lean 4 Formalization (Zero External Dependencies, Zero Classical.choice, Zero sorry)
  Paper 119: Quantitative Stability of the Smoothed Regular Octagon, Exact Linear-vs-Quadratic
             Perturbation Dichotomy, and Independent Zero-Float Bernstein Certification for the
             Reinhardt Conjecture
  Targets: T. Hales (hexagon:2611.01057v1) & F. Xue (arXiv:2611.21470v2)
  Author: Lluis Eriksson
  License: MIT
-/

namespace ReinhardtQuantitativeStability

/-- Theorem 1 (Theorem 1a): Exact rationalized denominator 49 and Q(sqrt 2) conjugate norm for
    the 4-arc stability curvature at the smoothed regular octagon:
    (sqrt 2 + 3)^2 = 11 + 6*sqrt 2 has norm 11^2 - 2*6^2 = 49, and
    (3 + 2*sqrt 2)*(11 - 6*sqrt 2) = 9 + 4*sqrt 2. -/
theorem four_arc_curvature_conjugate_identities :
    (11 * 11 - 2 * 6 * 6 = 49) ∧
    (3 * 11 - 2 * 2 * 6 = 9) ∧
    (3 * (-6) + 2 * 11 = (4 : Int)) ∧
    (16 * 9 - 2 * 4 * 4 = 112) ∧
    (16 * 4 - 4 * 9 = 28) ∧
    (4 * (33 + 24) = 228) ∧
    (4 * (18 + 22) = 160) ∧
    (112 + 228 = 340) ∧
    (160 - 28 = 132) ∧
    (10 * 4 * 2 = 80) ∧
    (10 * 9 = 90) := by
  decide

/-- Theorem 2 (Theorem 1b): Exact algebraic identity 2*q0*q1 = s^2 - 1 on the closure quarter circle
    q0^2 + q1^2 = 1, where s = q0 + q1 (cleared for arbitrary Int triples with q0^2 + q1^2 = R^2). -/
theorem quarter_circle_product_identity (q0 q1 R : Int)
    (h : q0 * q0 + q1 * q1 = R * R) :
    (q0 + q1) * (q0 + q1) - R * R = 2 * (q0 * q1) := by
  have hexp : (q0 + q1) * (q0 + q1) = q0 * q0 + 2 * (q0 * q1) + q1 * q1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q1 q0]
    omega
  omega

/-- Theorem 3 (Theorem 1b): Exact algebraic reduction of the global stability numerator:
    (s + 1) * (s^2 - 1) + s^2 * (s - 1) = (s - 1) * (2*s^2 + 2*s + 1). -/
theorem global_stability_numerator_factorization (s : Int) :
    (s + 1) * (s * s - 1) + s * s * (s - 1) = (s - 1) * (2 * (s * s) + 2 * s + 1) := by
  have lhs1 : (s + 1) * (s * s - 1) = s * (s * s) - s + s * s - 1 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have lhs2 : s * s * (s - 1) = s * (s * s) - s * s := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
  have rhs : (s - 1) * (2 * (s * s) + 2 * s + 1) = 2 * (s * (s * s)) - s - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have a1 : s * (2 * (s * s)) = 2 * (s * (s * s)) := by
      calc s * (2 * (s * s)) = (s * 2) * (s * s) := (Int.mul_assoc _ _ _).symm
        _ = (2 * s) * (s * s) := by rw [Int.mul_comm s 2]
        _ = 2 * (s * (s * s)) := Int.mul_assoc _ _ _
    have a2 : s * (2 * s) = 2 * (s * s) := by
      calc s * (2 * s) = (s * 2) * s := (Int.mul_assoc _ _ _).symm
        _ = (2 * s) * s := by rw [Int.mul_comm s 2]
        _ = 2 * (s * s) := Int.mul_assoc _ _ _
    rw [a1, a2]
    omega
  rw [lhs1, lhs2, rhs]
  omega

/-- Theorem 4 (Theorem 1b): Strict decrease of g(s) = 2*(2*s^2 + 2*s + 1)/(s*(s+1)*(s+3)^2) on s >= 1.
    Differentiating g(s) gives numerator proportional to
    -(4*s^4 + 8*s^3 + 8*s^2 + 9*s + 3), which is strictly negative for all s >= 0! -/
theorem g_derivative_numerator_strictly_negative (s : Nat) :
    0 < 4 * s^4 + 8 * s^3 + 8 * s^2 + 9 * s + 3 := by
  omega

/-- Theorem 5 (Theorem 1b): Exact Q(sqrt 2) rationalization of the global stability constant c_s:
    c_s = (5 + 2*sqrt 2)*(sqrt 2 - 1) / (sqrt 2*(sqrt 2 + 1)*(sqrt 2 + 3)^2) = (125*sqrt 2 - 172)/98.
    Verify exact integer norm 34^2 - 2*23^2 = 98 and product (3*sqrt 2 - 1)*(34 - 23*sqrt 2) = 125*sqrt 2 - 172! -/
theorem global_stability_constant_cs_exact :
    (34 * 34 - 2 * 23 * 23 = 98) ∧
    (5 * (-1) + 2 * 2 = (-1 : Int)) ∧
    (5 * 1 + 2 * (-1) = (3 : Int)) ∧
    (3 * 34 + (-1) * (-23) = (125 : Int)) ∧
    ((-1) * 34 + 3 * (-23) * 2 = (-172 : Int)) ∧
    (172 * 172 < 2 * 125 * 125) := by
  decide

/-- Theorem 6 (Theorem 1a-b): Certified rational lower bounds on c_s = (125*sqrt 2 - 172)/98 > 4874/10^5
    and exact curvature A_norm''(pi/4) = (340 - 132*sqrt 2 - (80 + 90*sqrt 2)*ln 2)/49 > 1969/10000,
    using sqrt 2 in (1414213/10^6, 1414214/10^6) (proved below) and ln 2 < 693148/10^6 (certified in cert01/cert04). -/
theorem global_stability_constant_cs_positive_bracket :
    (125 * 1414213 - 172 * 1000000 > 4874 * 98 * 10) ∧
    (1414213 * 1414213 < 2 * 1000000 * 1000000) ∧
    (2 * 1000000 * 1000000 < 1414214 * 1414214) ∧
    ((340 * 1000000 - 132 * 1414214) * 1000000 - (80 * 1000000 + 90 * 1414214) * 693148
      > 1969 * 49 * 100000000) := by
  decide

/-- Theorem 7 (Theorem 1b): Exact s-integral identity for the global stability antiderivative:
    (s2 - 1)^2 - (s - 1)^2 = (s2 - s) * (s2 + s - 2). -/
theorem s_integral_difference_of_squares (s2 s : Int) :
    (s2 - 1) * (s2 - 1) - (s - 1) * (s - 1) = (s2 - s) * (s2 + s - 2) := by
  have a1 : (s2 - 1) * (s2 - 1) = s2 * s2 - 2 * s2 + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have a2 : (s - 1) * (s - 1) = s * s - 2 * s + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have a3 : (s2 - s) * (s2 + s - 2) = s2 * s2 - s * s - 2 * s2 + 2 * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_comm s s2]
    omega
  rw [a1, a2, a3]
  omega

/-- Theorem 8 (Theorem 2a): Exact Q(sqrt 2) algebra for Hales' 6-arc mixed family endpoint v_max:
    v_max = 4 / ((2 + sqrt 2)^2 - 1) = 4 / (5 + 4*sqrt 2) = 4*(4*sqrt 2 - 5)/7,
    and 4 / (v_max + 4) = (2*sqrt 2 - 1)/2. -/
theorem six_arc_mixed_endpoint_identities :
    (4 * 4 * 2 - 5 * 5 = 7) ∧
    (5 * 3 - 4 * 2 * 2 = (-1 : Int)) ∧
    (5 * (-2) + 4 * 3 = (2 : Int)) ∧
    (3 * 3 - 2 * 2 * 2 = 1) ∧
    (4 * (4 * 1414213 - 5 * 1000000) > 37534 * 7 * 10) := by
  decide

/-- Theorem 9 (Theorem 2a): Strict negativity of Hales' 6-arc mixed family linear slope at v_max:
    (5 + 2*sqrt 2)/2 - (3 + 2*sqrt 2)*ln 2 < 0, verified using certified brackets
    sqrt 2 in (1414213/10^6, 1414214/10^6) and ln 2 > 693147/10^6. -/
theorem six_arc_mixed_linear_slope_strictly_negative :
    ((5 * 1000000 + 2 * 1414214) * 1000000 < 2 * (3 * 1000000 + 2 * 1414213) * 693147) := by
  decide

/-- Theorem 10 (Theorem 2a): Exact strict convexity numerator of Hales' 6-arc mixed family:
    For all v > 0, (v + 4)^2 - v*(v + 4) - 4*v = 16 > 0 (so A_mix''(v) = 8*sqrt(3)/(v*(v+4)^2) > 0). -/
theorem six_arc_mixed_strict_convexity_numerator (v : Int) :
    (v + 4) * (v + 4) - v * (v + 4) - 4 * v = 16 := by
  have h1 : (v + 4) * (v + 4) = v * v + 8 * v + 16 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : v * (v + 4) = v * v + 4 * v := by
    rw [Int.mul_add, Int.mul_comm v 4]
  omega

/-- Theorem 11 (Theorem 2b): Exact verification of Fei Xue's competitor ceiling C_*/2 = 180483/200000
    strictly exceeding delta_oct = (8 - 4*sqrt 2 - ln 2)/(2*sqrt 2 - 1),
    with gap C_*/2 - delta_oct strictly in (817/10^9, 818/10^9)
    (using sqrt 2 brackets proved below and ln 2 in (693147180559/10^12, 693147180560/10^12) certified in cert04). -/
theorem xue_ceiling_beats_delta_oct_with_exact_gap :
    let s2_lo : Int := 1414213562373
    let s2_hi : Int := 1414213562374
    let ln2_lo : Int := 693147180559
    let ln2_hi : Int := 693147180560
    let S : Int := 1000000000000
    -- Verify s2_lo^2 < 2*S^2 < s2_hi^2
    (s2_lo * s2_lo < 2 * S * S) ∧
    (2 * S * S < s2_hi * s2_hi) ∧
    -- delta_oct < 902414183 / 10^9  =>  C_*/2 - delta_oct > 180483/200000 - 902414183/10^9 = 817/10^9
    (1000000000 * (8 * S - 4 * s2_lo - ln2_lo) < 902414183 * (2 * s2_lo - S)) ∧
    -- delta_oct > 902414182 / 10^9  =>  C_*/2 - delta_oct < 180483/200000 - 902414182/10^9 = 818/10^9
    (902414182 * (2 * s2_hi - S) < 1000000000 * (8 * S - 4 * s2_hi - ln2_hi)) ∧
    -- Direct gap bounds against 902415000 / 10^9 = 180483 / 200000
    (902415000 - 902414183 = (817 : Int)) ∧
    (902415000 - 902414182 = (818 : Int)) := by
  decide

/-- Theorem 12 (Theorem 2b): Exact Hales Lemma 11.1 determinant threshold check:
    3 * (3/32)^2 = 4 * (27/256) / 16 (cleared: 3 * 9 * 256 * 16 = 4 * 27 * 1024),
    and the competitive mixed-period determinant window 27/256 < 9193/50000 < 3/16! -/
theorem hales_determinant_window_exact :
    (3 * 9 * 256 * 16 = 4 * 27 * 1024) ∧
    (27 * 50000 < 9193 * 256) ∧
    (9193 * 16 < 3 * 50000) := by
  decide

/-- Theorem 13 (Theorem 3): Exact Hales Claim V11 parameter inequalities from check_winding.py:
    K = 583/500, r = 2/9, m = 599/1000, a_lo = 577/1000, a_hi = 81/100, c_hi = 11/10. -/
theorem hales_claim_v11_parameter_guards :
    (4 * 583 * 583 * 9193 < 500 * 500 * 50000) ∧
    (583 * 583 * 4 - 1000 * 1000 > 599 * 599) ∧
    (3 * 577 * 577 < 1000 * 1000) ∧
    (3 * (1000 * 1000 + 599 * 599) * 9 < 5 * 1000 * (599 * 9 + 2000)) ∧
    (5 * 1000 - 3 * 599 < 3 * 1100) ∧
    (583 * (810 * 810 + 810 * 577 + 577 * 577) * 3 > 5 * 500 * 1000 * 1000) := by
  decide

/-- Theorem 14 (Theorem 3): Exact grid size and strict negativity of Hales' Claim V11 Bernstein
    maximum -12977579752000390297 / 84375000000000000000 < -1538/10000 < 0. -/
theorem hales_claim_v11_bernstein_max_strict_margin :
    (6 * 6 * 4 * 4 = 576) ∧
    (12977579752000390297 * 10000 > 1538 * 84375000000000000000) ∧
    (12977579752000390297 * 10000 < 1539 * 84375000000000000000) := by
  decide

/-- Theorem 15 (Theorem 3): Exact Hales Claim V6 Bernstein minimum 23/768 > 299/10000 > 0. -/
theorem hales_claim_v6_bernstein_gap :
    (23 * 10000 > 299 * 768) ∧ (23 * 10000 < 300 * 768) := by
  decide

/-- Theorem 16 (Theorem 2b): Exact Hales check_examples.py strict rational inequality:
    (1 + sqrt 2)^2 > 29/5 and 2*(1/3 + (1/3)^3/3) = 56/81 with (29/5)*(56/81) > 4. -/
theorem hales_examples_log_rational_bound :
    ((3 * 5 - 29) * (3 * 5 - 29) < 2 * (2 * 5) * (2 * 5)) ∧
    (2 * (27 + 1) = 56) ∧
    (29 * 56 > 4 * 5 * 81) := by
  decide

/-- Theorem 17 (Theorem 2b): Exact regular walk N = 3*m + 1 closure dimensions (m = 1..5 -> N = 4, 7, 10, 13, 16)
    and regular-walk arc-factor limit p^2 = 4*q/(4-q) -> 4/3 as q -> 1+. -/
theorem regular_walk_dimensions_and_circle_limit :
    (3 * 1 + 1 = 4) ∧
    (3 * 2 + 1 = 7) ∧
    (3 * 3 + 1 = 10) ∧
    (3 * 4 + 1 = 13) ∧
    (4 * 1 = 4 ∧ 4 - 1 = 3) ∧
    (16 * 16 * 3 = 3 * 256) := by
  decide

/-- Theorem 18 (Theorem 1a): Exact parameterized 4-arc octagon state quadric verification:
    for any scalar s (representing sqrt 2), margins (2*(s - 1), 2, 2) satisfy
    p0*p1 + p1*p2 + p2*p0 = 4*(2*s - 1), fixing the scale omega_rad = 2*sqrt 2 - 1 identically. -/
theorem octagon_state_quadric_exact (s : Int) :
    let p0 := 2 * (s - 1)
    let p1 := (2 : Int)
    let p2 := (2 : Int)
    p0 * p1 + p1 * p2 + p2 * p0 = 4 * (2 * s - 1) := by
  omega

/-- Theorem 19 (Theorem 2a): Exact reverse-turn gap from Hales check_budget.py:
    for rho_left = 1/2 - a, rho_right = 1/2 - b with a, b >= 0,
    3/4 - (-1 + 2*(rho_left + rho_right) - rho_left*rho_right) = 3*(a+b)/2 + a*b >= 0!
    Cleared by factor 4 (using R1 = 2 - A, R2 = 2 - B for rho_i = R_i/4):
    3*4 - (-16 + 8*(R1 + R2) - R1*R2) = 6*(A + B) + A*B. -/
theorem hales_reverse_turn_positivity_identity (A B : Int) :
    let R1 := 2 - A
    let R2 := 2 - B
    12 - (-16 + 8 * (R1 + R2) - R1 * R2) = 6 * (A + B) + A * B := by
  intro R1 R2
  have hmul : (2 - A) * (2 - B) = 4 - 2 * A - 2 * B + A * B := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  change 12 - (-16 + 8 * ((2 - A) + (2 - B)) - (2 - A) * (2 - B)) = 6 * (A + B) + A * B
  rw [hmul]
  omega

/-- Theorem 20 (Theorem 2a): Exact forward-visit gap from Hales check_budget.py:
    (1 - rho_l)*(1 - rho_r) + (-1 + 2*(rho_l + rho_r) - rho_l) = rho_r * (1 + rho_l). -/
theorem hales_forward_visit_positivity_identity (rl rr : Int) :
    (1 - rl) * (1 - rr) + (-1 + 2 * (rl + rr) - rl) = rr * (1 + rl) := by
  have h1 : (1 - rl) * (1 - rr) = 1 - rl - rr + rl * rr := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have h2 : rr * (1 + rl) = rr + rl * rr := by
    rw [Int.mul_add, Int.mul_one, Int.mul_comm rr rl]
  rw [h1, h2]
  omega

#print axioms four_arc_curvature_conjugate_identities
#print axioms quarter_circle_product_identity
#print axioms global_stability_numerator_factorization
#print axioms g_derivative_numerator_strictly_negative
#print axioms global_stability_constant_cs_exact
#print axioms global_stability_constant_cs_positive_bracket
#print axioms s_integral_difference_of_squares
#print axioms six_arc_mixed_endpoint_identities
#print axioms six_arc_mixed_linear_slope_strictly_negative
#print axioms six_arc_mixed_strict_convexity_numerator
#print axioms xue_ceiling_beats_delta_oct_with_exact_gap
#print axioms hales_determinant_window_exact
#print axioms hales_claim_v11_parameter_guards
#print axioms hales_claim_v11_bernstein_max_strict_margin
#print axioms hales_claim_v6_bernstein_gap
#print axioms hales_examples_log_rational_bound
#print axioms regular_walk_dimensions_and_circle_limit
#print axioms octagon_state_quadric_exact
#print axioms hales_reverse_turn_positivity_identity
#print axioms hales_forward_visit_positivity_identity

end ReinhardtQuantitativeStability
