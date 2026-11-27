# Quantitative Stability of the Smoothed Regular Octagon, Exact Linear-vs-Quadratic Perturbation Dichotomy, and Independent Zero-Float Bernstein Certification for the Reinhardt Conjecture

**Author:** Lluis Eriksson
**Target Preprints:** Thomas Hales, *Streamlining Three Recent Proofs of the Reinhardt Conjecture* (`hexagon:2611.01057v1`, Nov 2026) and Fei Xue, *A proof of the Reinhardt conjecture* (`arXiv:2611.21470v2`, Nov 2026)
**Licenses:** MIT (code, Lean 4 proofs, certificates) / CC-BY-4.0 (manuscript, figures)

## Main Contributions

1. **Theorem 1 (Exact Curvature and Global Elementary Quantitative Stability on the Four-Arc Closure Circle):**
   - Derives the exact closed-form second derivative of the normalized 4-arc packing density $A_{\mathrm{norm}}(\cos\theta, \sin\theta)$ at the smoothed regular octagon $\theta = \pi/4$:
     $$\left.\frac{d^2}{d\theta^2}\right|_{\theta=\pi/4} A_{\mathrm{norm}}(\cos\theta, \sin\theta) \;=\; \frac{340 - 132\sqrt{2} - (80 + 90\sqrt{2})\ln 2}{49} \;\approx\; 0.19691433.$$
   - Proves a **global elementary quantitative stability law** across the entire 4-arc closure circle $\theta \in (0, \pi/2)$ via an exact $s$-antiderivative ($s = \cos\theta + \sin\theta$):
     $$A_{\mathrm{norm}}(\cos\theta, \sin\theta) - \delta_{\mathrm{oct}} \;\ge\; \frac{125\sqrt{2} - 172}{98}\bigl(\sqrt{2} - \cos\theta - \sin\theta\bigr) \;\ge\; \frac{125\sqrt{2} - 172}{98}\cdot\frac{16(\sqrt{2}-1)}{\pi^2}\Bigl(\theta - \frac{\pi}{4}\Bigr)^2,$$
     pinning every 4-arc disk below Fei Xue's competitor ceiling $C_*/2 = 180483/200000$ inside $|\theta - \pi/4| < 4.9962 \times 10^{-3}\text{ rad}$ ($< 0.2863^\circ$).
2. **Theorem 2 (Exact Linear-vs-Quadratic Perturbation Dichotomy & Regular-Walk Density/Determinant Spectrum):**
   - Proves that Hales' six-arc mixed family $A_{\mathrm{mix}}(v)$ (`Remark 8.3`, `Claim V5`) is **globally strictly convex** ($A_{\mathrm{mix}}''(v) = \frac{8\sqrt{3}}{v(v+4)^2} > 0$) with strictly nonzero first-order linear defect at $v_{\max} = \frac{4(4\sqrt{2}-5)}{7}$:
     $$A_{\mathrm{mix}}(v) - A_{\mathrm{oct}} \;\ge\; \frac{\sqrt{3}}{2}\!\left((3+2\sqrt{2})\ln 2 - \frac{5+2\sqrt{2}}{2}\right)(v_{\max} - v) \qquad \forall\, v \in (0, v_{\max}],$$
     establishing an exact **linear vs. quadratic** stability dichotomy between mixed-switch and all-forward perturbations of $K_{\mathrm{oct}}$ (confining Xue-competitive mixed disks to $v_{\max} - v < 2.5990 \times 10^{-5}$, i.e., $0.0069\%$).
   - Certifies to width $< 10^{-10}$ in pure-integer outward-rounded arithmetic $\delta_{\mathrm{oct}}$ vs.\ Fei Xue's $C_*/2$ (exact gap $8.1700 \times 10^{-7}$) and the full regular-walk spectrum $N = 3m + 1$ (`Remark 9`, $N = 4, 7, 10, 13, 16, \dots \to$ circle $\pi/(2\sqrt{3})$ and $\det S_N \to 3/16$).
3. **Theorem 3 (Independent Zero-Float Bernstein Certification & Sensitivity Audit of Hales' Core Certificates):**
   - Independently reconstructs and certifies ALL $576$ rational tensor Bernstein coefficients of Hales' flagship `Claim V11` in multidegree $(5, 5, 3, 3)$ in pure `int`/`Fraction` (zero `float`, zero `math`, zero `sympy`), confirming exact maximum $-\frac{12977579752000390297}{84375000000000000000} \approx -0.15381 < 0$, and quantifies the exact affine sensitivity margins in Hales' determinant-cap parameter $\kappa_0$ ($0.018\%$) and angle-cutoff parameter $r$ ($0.565\%$) while verifying all six auxiliary box guards remain strictly satisfied at the thresholds.
   - Independently certifies Hales' `Claim V6` (all $2{,}700$ 5D Bernstein coefficients in multidegree $(8,4,4,2,3)$, exact minimum $23/768 > 0$) and `Lemma 11.1` determinant window $\det S \in (27/256, 9193/50000)$.

## Verification & Reproduction

```bash
lean -DwarningAsError=true lean/ReinhardtQuantitativeStability.lean
python verification/verify_reinhardt_stability.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
```

## AI Disclosure
Google Antigravity assisted with the 4-arc curvature and $s$-antiderivative stability proofs, the 6-arc mixed convexity proof, independent zero-float Bernstein reconstruction, Lean 4 formalization, and manuscript drafting. All mathematical proofs, certificates, and claims were audited and verified by Lluis Eriksson.
