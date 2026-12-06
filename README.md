# Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters (v2)

[![AIRR Record](https://img.shields.io/badge/AIRR-ARR--2026--26MRFNJPNM82XVWG%20(v2)-1f5aa6)](https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/)
[![License: MIT](https://img.shields.io/badge/Code%20License-MIT-green.svg)](LICENSE)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Canonical AIRR Record:** [https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/](https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/) (`ARR-2026-26MRFNJPNM82XVWG`, Version 2)

## Overview

This repository provides the standalone zero-Mathlib Lean 4.36.0 mechanization, AST-audited zero-float exact rational SymPy verifier, deterministic seeded numerical diagnostics, vector PDF figures, and LaTeX manuscript source for **Version 2** of *Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters*.

### Core Verified Artifacts

| Artifact | Path | Description |
| :--- | :--- | :--- |
| **Lean 4.36.0 Formalization** | `lean/MimoFirCalibration.lean` | 19 audited theorems (zero Mathlib, zero `sorry`, zero warnings, zero `native_decide`, zero custom axioms) covering arbitrary-degree $\mathbb{Q}[x]$ root-count and invariant-line obstructions, arbitrary-degree Bernstein positivity, complete $d=2$ and $d=3$ continuum Bernstein–Sylvester certificates, exact 5-tap MIMO FIR identities, and Theorem 2.1 envelope inequalities. |
| **Lean Axiom Audit** | `lean/AuditAxioms.lean` | Prints `#print axioms` for all 19 theorems under `lean -DwarningAsError=true`. |
| **Zero-Float Exact Verifier** | `src/verify_zero_float.py` | Self-AST-audited exact rational SymPy verifier covering $d=2$ ($\rho \le 25/32$, $\delta < 7/1920$), new $d=3$ ($\rho < 9/10$, $\delta < 1/1880$), VBL-VA001 ($\rho < 19/20$ grid-free Bernstein–Sylvester, $\delta < 1/145500$, corrected 1-based indices $(2,2),(2,3),(3,3)$), affine precursor, and sharpened Theorem 2.1 ($\varepsilon_N = 2^{-9N}$) / Proposition 2.7 Chernoff–KL envelopes. |
| **Deterministic Diagnostics & Figures** | `src/run_diagnostics.py` | Seeded ($s=7$) 256-dim block-Krylov benchmarks ($d=2$ with corrected $\lambda_4 = 7/2$ and $d=3$), VBL-VA001 dense-grid diagnostics, $18 \times 23$ grid-graph denoising negative control, and 3 vector PDF figures. |
| **Pytest Suite** | `tests/test_all.py` | 9 automated tests run under `pytest -W error`. |
| **Manuscript & Bibliography** | `paper.tex`, `references.bib`, `paper.pdf` | Full LaTeX source, BibTeX database, and stamped canonical v2 PDF. |

## Quick Verification

```bash
# 1. Zero-float exact rational verification (AST-audited)
python src/verify_zero_float.py

# 2. Deterministic seeded benchmarks & vector PDF figures
python src/run_diagnostics.py

# 3. Full pytest suite (warnings as errors)
pytest -W error -v

# 4. Standalone zero-Mathlib Lean 4.36.0 compilation & axiom audit
cd lean
lean -DwarningAsError=true -o MimoFirCalibration.olean MimoFirCalibration.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```

## License

- Code and Lean 4 formalization: [MIT License](LICENSE)
- Manuscript (`paper.tex`, `paper.pdf`): CC-BY-4.0
- Metadata and exact certificate data (`data/`): CC0-1.0
