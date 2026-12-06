# Verification Ledger — ARR-2026-26MRFNJPNM82XVWG (v2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Audit

- **Toolchain:** `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib)
- **Command:**
  ```bash
  lean -DwarningAsError=true -o MimoFirCalibration.olean MimoFirCalibration.lean
  LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
  ```
- **Result:** Exit code `0`, `0 sorry`, `0 warnings`, `0 native_decide`, `0 custom axioms` across all **19 audited theorems** (each depends at most on standard Lean core `[propext, Classical.choice, Quot.sound]`, with 4 theorems depending on zero axioms).

## 2. AST-Audited Zero-Float Exact Rational Verifier

- **Script:** `src/verify_zero_float.py`
- **AST Gate:** Forbids float/complex literals, `float()`/`complex()`/`evalf()`/`N()` calls, and floating-point modules (`numpy`, `scipy`, `math`, `cmath`, `decimal`).
- **Verified Certificates:**
  - $d=2$ quadratic & 5-tap MIMO FIR witness: $\rho \le 25/32$ (continuum Bernstein–Sylvester), $\delta + \beta_u < 7/1920$, $[C_0, C_1]_{1,2} = 343/4608$.
  - $d=3$ quadratic & 5-tap MIMO FIR witness: $\rho < 9/10$ (6 strictly positive Bernstein–Sylvester minor polynomials), $\delta + \beta_u < 1/1880$, all 10 full-spark determinants nonzero, explicit noncommuting reducible separator $D_0, D_1$.
  - VBL-VA001 data-grounded $d=3$ witness (Table 1 rationalizations, 1-based fixed $C_2$ entries $(2,2), (2,3), (3,3)$): unique exact rational $15\times 15$ solve archived in `data/vbl_va001_exact_certificate.json`, grid-free Bernstein–Sylvester continuum bound $\rho < 19/20$ on $[-1, -929/1000]$, robustness threshold $\delta + \beta_u < 1/145500$, and certified pass-node spectral-norm bounds $(2.90, 2.91, 1.54, 1.09, 1.01)$.
  - Sharpened Theorem 2.1 ($\varepsilon_N = 2^{-9N}$, $\gamma_N \ge 2^{-27N}/(24(N+4)^6)$, $N \ge 7$) and Proposition 2.7 Chernoff–KL ($> 1/39 > 2/81$) rational envelope inequalities.

## 3. Pytest & Deterministic Diagnostics

- **Command:** `pytest -W error -v`
- **Result:** `9 passed` with zero warnings.
- **Scope Boundary:** Continuous-variable real analysis (Chebyshev $\operatorname{arcosh}$ bounds, Neumann-series inversion over $\mathbb{R}$, Hoeffding/Chernoff probability bounds, and Sylvester's real-symmetric eigenvalue characterization) is proved conventionally in the manuscript; held-out VBL-VA001 sensor residuals in Table 4 are carried over from the frozen v1 split (`https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/`).
