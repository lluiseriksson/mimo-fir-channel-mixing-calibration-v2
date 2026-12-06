"""Pytest verification suite for ARR-2026-26MRFNJPNM82XVWG v2."""
from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf  # noqa: E402
import run_diagnostics as rd  # noqa: E402


def test_zero_float_ast_audit() -> None:
    res = vzf.audit_zero_float(ROOT / "src" / "verify_zero_float.py")
    assert res["zero_float_clean"], f"AST audit violations: {res['violations']}"


def test_d2_exact_certificate() -> None:
    res = vzf.verify_d2_certificate()
    assert res["rho_certified"] == "25/32"
    assert res["delta_threshold"] == "7/1920"
    assert res["max_lagrange_sum_0"] == "8"
    assert res["commutator_C0_C1_01"] == "343/4608"


def test_d3_exact_certificate() -> None:
    res = vzf.verify_d3_certificate()
    assert res["rho_certified"] == "9/10"
    assert res["delta_threshold"] == "1/1880"
    assert res["min_det_sq_norm"] == "1/18"
    assert res["max_lagrange_sum_0"] == "17"
    assert len(res["full_spark_dets"]) == 10
    assert all(d != 0 for d in res["full_spark_dets"])


def test_affine_precursor() -> None:
    res = vzf.verify_affine_precursor()
    assert res["tr_AmB"] == "-1/5"
    assert res["det_AmB"] == "-3/5"
    assert res["rho_upper_rational"] == "882/1000"


def test_vbl_va001_exact_certificate() -> None:
    res = vzf.verify_vbl_va001_certificate()
    assert res["rho_certified"] == "19/20"
    assert res["delta_threshold"] == "1/145500"
    assert res["robust_factor_upper"] == 7275
    assert res["fixed_C2_1based"]["(2,2)"] == "-316171/1000000"
    assert res["fixed_C2_1based"]["(2,3)"] == "-537470/1000000"
    assert res["fixed_C2_1based"]["(3,3)"] == "-909040/1000000"


def test_theorem21_envelopes() -> None:
    res = vzf.verify_theorem21_envelopes()
    assert res["eps_N"] == "2^(-9N)"
    assert res["gamma_N_lb"] == "2^(-27N) / (24*(N+4)^6)"
    assert res["chernoff_rate_at_third_gt"] == "1/39"


def test_block_krylov_benchmarks() -> None:
    bk2 = rd.run_block_krylov_d2(seed=7)
    assert bk2["pass_eigenvalues"] == [0.5, 1.0, 1.5, 3.5]
    assert bk2["history"][20]["mat_sin_theta"] < 0.01
    assert bk2["history"][20]["sca_sin_theta"] > 0.95

    bk3 = rd.run_block_krylov_d3(seed=7)
    assert bk3["pass_eigenvalues"] == [0.5, 1.0, 1.5, 2.0, 3.5]
    assert bk3["history"][20]["mat_sin_theta"] < 0.12
    assert bk3["history"][20]["mat_pass_err"] < 1e-12
    assert bk3["history"][20]["sca_sin_theta"] > 0.85


def test_graph_denoising_negative_control() -> None:
    g = rd.run_graph_denoising_negative_control(seed=7)
    assert g["sym_mimo_stop_norm"] > 0.999
    assert g["scalar_cheb_stop_norm"] < 0.06
    assert g["iter2_sca_sin_theta"] < 0.03
    assert g["iter2_sym_sin_theta"] > 0.98


def test_generated_artifacts_exist() -> None:
    for fname in ("zero_float_summary.json", "vbl_va001_exact_certificate.json", "diagnostics_summary.json"):
        p = ROOT / "data" / fname
        assert p.is_file()
        json.loads(p.read_text(encoding="utf-8"))
    for fig in ("fig1_hierarchy_spectra.pdf", "fig2_calibration_exponents.pdf", "fig3_block_krylov_vbl.pdf"):
        p = ROOT / "figures" / fig
        assert p.is_file() and p.stat().st_size > 1000
