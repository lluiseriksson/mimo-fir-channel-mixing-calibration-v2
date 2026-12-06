"""Deterministic seeded numerical diagnostics and vector PDF figure generator
for ARR-2026-26MRFNJPNM82XVWG v2.

All exact proofs live in lean/MimoFirCalibration.lean and src/verify_zero_float.py.
This script reproduces the controlled block-Krylov benchmarks (Section 6.1),
the VBL-VA001 dense-grid diagnostics from frozen Table 1 (Section 6.2),
the negative grid-graph denoising control (Section 6.3), and the 3 vector PDF figures.
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def d2_coeffs():
    C0 = np.array([[61 / 96, 7 / 48], [7 / 48, 61 / 96]], dtype=float)
    C1 = np.array([[7 / 24, 7 / 48], [7 / 48, 77 / 96]], dtype=float)
    C2 = np.array([[-7 / 24, -7 / 24], [-7 / 24, -7 / 16]], dtype=float)
    return C0, C1, C2


def d3_coeffs():
    C0 = np.array([[71 / 96, 0.0, 3 / 32], [0.0, 11 / 24, -1 / 8], [3 / 32, -1 / 8, 25 / 32]], dtype=float)
    C1 = np.array([[2 / 3, 0.0, -1 / 4], [0.0, 19 / 24, 5 / 24], [-1 / 4, 5 / 24, 1 / 3]], dtype=float)
    C2 = np.array([[-7 / 24, 0.0, 1 / 8], [0.0, -1 / 4, -1 / 12], [1 / 8, -1 / 12, -1 / 8]], dtype=float)
    return C0, C1, C2


def vbl_coeffs_from_summary(summary_path: Path):
    data = json.loads(summary_path.read_text(encoding="utf-8"))["vbl_va001_certificate"]
    C0 = np.array([[float(v) for v in row] for row in data["C0_dec10"]], dtype=float)
    C1 = np.array([[float(v) for v in row] for row in data["C1_dec10"]], dtype=float)
    C2 = np.array([[float(v) for v in row] for row in data["C2_dec10"]], dtype=float)
    return C0, C1, C2


def run_block_krylov_d2(seed: int = 7) -> dict:
    C0, C1, C2 = d2_coeffs()
    rng = np.random.default_rng(seed)
    lams_pass = np.array([0.5, 1.0, 1.5, 3.5])
    lams_stop = np.linspace(-1.0, 0.0, 252)
    lams_all = np.concatenate([lams_pass, lams_stop])
    B_pass = np.array([[1.0, 2.0], [0.0, 1.0], [-1.0, 2.0], [-1.0, 1.0]])
    B_stop = rng.standard_normal((252, 2))
    B_stop *= 5.0 * np.linalg.norm(B_pass, "fro") / np.linalg.norm(B_stop, "fro")
    B0 = np.vstack([B_pass, B_stop])
    B_clean = np.vstack([B_pass, np.zeros((252, 2))])
    Q_clean, _ = np.linalg.qr(B_clean)

    def sin_theta(B):
        Q, _ = np.linalg.qr(B)
        s = np.linalg.svd(Q_clean.T @ Q, compute_uv=False)
        return math.sqrt(max(0.0, 1.0 - min(1.0, float(s[-1])) ** 2))

    def scalar_pass_err(B):
        Bp = B[:4, :]
        alpha = float(np.sum(Bp * B_pass) / np.sum(Bp * Bp))
        return float(np.linalg.norm(alpha * Bp - B_pass, "fro") / np.linalg.norm(B_pass, "fro"))

    Bm, Bs = B0.copy(), B0.copy()
    history = []
    for it in range(21):
        m_ratio = float(np.linalg.norm(Bm[4:], "fro") / np.linalg.norm(Bm[:4], "fro"))
        m_pass_err = float(np.linalg.norm(Bm[:4] - B_pass, "fro") / np.linalg.norm(B_pass, "fro"))
        history.append({
            "iter": it,
            "mat_stop_pass": m_ratio,
            "mat_sin_theta": sin_theta(Bm),
            "mat_pass_err": m_pass_err,
            "sca_pass_err": scalar_pass_err(Bs),
            "sca_sin_theta": sin_theta(Bs),
        })
        Bm_new = np.empty_like(Bm)
        for j, lam in enumerate(lams_all):
            Bm_new[j] = Bm[j] @ (C0 + lam * C1 + lam**2 * C2)
        Bm = Bm_new
        q_vals = (8.0 * lams_all**2 + 8.0 * lams_all + 1.0) / 7.0
        Bs = Bs * q_vals[:, None]
    return {"seed": seed, "pass_eigenvalues": lams_pass.tolist(), "history": history}


def run_block_krylov_d3(seed: int = 7) -> dict:
    C0, C1, C2 = d3_coeffs()
    rng = np.random.default_rng(seed)
    lams_pass = np.array([0.5, 1.0, 1.5, 2.0, 3.5])
    lams_stop = np.linspace(-1.0, 0.0, 251)
    lams_all = np.concatenate([lams_pass, lams_stop])
    B_pass = np.array([
        [1.0, 0.0, 0.0],
        [0.0, 1.0, 0.0],
        [0.0, 0.0, 1.0],
        [1.0, 1.0, 1.0],
        [1.0, -1.0, 2.0],
    ])
    B_stop = rng.standard_normal((251, 3))
    B_stop *= 5.0 * np.linalg.norm(B_pass, "fro") / np.linalg.norm(B_stop, "fro")
    B0 = np.vstack([B_pass, B_stop])
    B_clean = np.vstack([B_pass, np.zeros((251, 3))])
    Q_clean, _ = np.linalg.qr(B_clean)

    def sin_theta(B):
        Q, _ = np.linalg.qr(B)
        s = np.linalg.svd(Q_clean.T @ Q, compute_uv=False)
        return math.sqrt(max(0.0, 1.0 - min(1.0, float(s[-1])) ** 2))

    Bm, Bs = B0.copy(), B0.copy()
    history = []
    for it in range(21):
        m_ratio = float(np.linalg.norm(Bm[5:], "fro") / np.linalg.norm(Bm[:5], "fro"))
        m_pass_err = float(np.linalg.norm(Bm[:5] - B_pass, "fro") / np.linalg.norm(B_pass, "fro"))
        history.append({
            "iter": it,
            "mat_stop_pass": m_ratio,
            "mat_sin_theta": sin_theta(Bm),
            "mat_pass_err": m_pass_err,
            "sca_sin_theta": sin_theta(Bs),
        })
        Bm_new = np.empty_like(Bm)
        for j, lam in enumerate(lams_all):
            Bm_new[j] = Bm[j] @ (C0 + lam * C1 + lam**2 * C2)
        Bm = Bm_new
        q_vals = (8.0 * lams_all**2 + 8.0 * lams_all + 1.0) / 7.0
        Bs = Bs * q_vals[:, None]
    return {"seed": seed, "pass_eigenvalues": lams_pass.tolist(), "history": history}


def run_vbl_dense_diagnostics(summary_path: Path) -> dict:
    C0, C1, C2 = vbl_coeffs_from_summary(summary_path)
    xs = np.linspace(-1.0, -0.929, 4001)
    norms = np.array([np.linalg.norm(C0 + xv * C1 + xv**2 * C2, 2) for xv in xs])
    pass_xs = [0.968522, 0.876070, -0.296151, -0.524590, -0.720003]
    pass_norms = [float(np.linalg.norm(C0 + xv * C1 + xv**2 * C2, 2)) for xv in pass_xs]
    max_frob = max(
        float(np.linalg.norm(C0, "fro")),
        float(np.linalg.norm(C1, "fro")),
        float(np.linalg.norm(C2, "fro")),
    )
    return {
        "dense_grid_points": 4001,
        "stopband_sup_norm": float(np.max(norms)),
        "stopband_argmax_x": float(xs[int(np.argmax(norms))]),
        "max_coeff_frob": max_frob,
        "pass_node_norms": pass_norms,
        "xs": xs,
        "norms": norms,
    }


def run_graph_denoising_negative_control(seed: int = 7) -> dict:
    """Negative control (Section 6.3): 18x23 grid graph, 2 smooth fields, 4 low-frequency modes."""
    nx, ny = 18, 23
    n = nx * ny
    # Build 2D grid adjacency and combinatorial Laplacian
    A = np.zeros((n, n), dtype=float)
    for ix in range(nx):
        for iy in range(ny):
            u = ix * ny + iy
            if ix + 1 < nx:
                v = (ix + 1) * ny + iy
                A[u, v] = A[v, u] = 1.0
            if iy + 1 < ny:
                v = ix * ny + (iy + 1)
                A[u, v] = A[v, u] = 1.0
    deg = np.sum(A, axis=1)
    L_norm = np.eye(n) - (A / np.sqrt(np.outer(deg, deg)))
    evals, evecs = eigh(L_norm)
    # Map spectrum [0, 2] so high frequencies [0.5, 2] -> stopband [-1, 0] and low frequencies [0, 0.5) -> passband (0, 1/3]
    # Affine map: x(mu) = (1/3) - (2/3)*mu maps mu=2 -> -1, mu=0.5 -> 0, mu=0 -> 1/3.
    # More closely matching 1/17 scalar Chebyshev stop norm: T_2(2x+1) has |T_2(2x+1)| <= 1 on [-1, 0],
    # and T_2(2*x_pass + 1) = 17 => 2*x_pass + 1 = 3 => x_pass = 1!
    # So map mu in [0, 2] via x(mu) = 1 - mu: high freq mu in [1, 2] -> stopband [-1, 0], low freq mu in [0, 1) -> (0, 1].
    x_eigs = 1.0 - evals
    # Two smooth fields on the 18x23 grid
    gx, gy = np.meshgrid(np.linspace(0.0, 1.0, nx), np.linspace(0.0, 1.0, ny), indexing="ij")
    f1 = (np.cos(math.pi * gx) + 0.5 * np.cos(math.pi * gy)).ravel()
    f2 = (np.sin(math.pi * gx) * np.cos(0.5 * math.pi * gy) + 0.3 * np.cos(2 * math.pi * gy)).ravel()
    X_clean = np.column_stack([f1, f2])
    # Project onto 4 lowest-frequency nontrivial eigenmodes (indices 0, 1, 2, 3)
    pass_idx = [0, 1, 2, 3]
    lam_pass = x_eigs[pass_idx]
    V_pass = evecs[:, pass_idx].T @ X_clean  # 4 x 2 rows
    # Solve for symmetric degree-2 polynomial P(x) = C0 + x C1 + x^2 C2 minimizing stopband norm subject to P(lam_j) v_j = v_j
    # 9 symmetric vars, 8 equations -> 1-dim affine family around I_2!
    A_eq = np.zeros((8, 9))
    b_eq = np.zeros(8)
    for r, (lam, v) in enumerate(zip(lam_pass, V_pass)):
        # vars: [c0_00, c0_01, c0_11, c1_00, c1_01, c1_11, c2_00, c2_01, c2_11]
        for k, pwr in enumerate([1.0, lam, lam**2]):
            A_eq[2 * r, 3 * k + 0] = pwr * v[0]
            A_eq[2 * r, 3 * k + 1] = pwr * v[1]
            A_eq[2 * r + 1, 3 * k + 1] = pwr * v[0]
            A_eq[2 * r + 1, 3 * k + 2] = pwr * v[1]
        b_eq[2 * r] = v[0]
        b_eq[2 * r + 1] = v[1]
    p0 = np.array([1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    _, _, Vt = np.linalg.svd(A_eq)
    null_vec = Vt[-1]
    xs_stop = np.linspace(-1.0, 0.0, 201)

    def stop_obj(alpha):
        w = p0 + alpha[0] * null_vec
        C0 = np.array([[w[0], w[1]], [w[1], w[2]]])
        C1 = np.array([[w[3], w[4]], [w[4], w[5]]])
        C2 = np.array([[w[6], w[7]], [w[7], w[8]]])
        return max(np.linalg.norm(C0 + xv * C1 + xv**2 * C2, 2) for xv in xs_stop)

    res = minimize(stop_obj, [0.0], method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-10})
    w_opt = p0 + res.x[0] * null_vec
    C0g = np.array([[w_opt[0], w_opt[1]], [w_opt[1], w_opt[2]]])
    C1g = np.array([[w_opt[3], w_opt[4]], [w_opt[4], w_opt[5]]])
    C2g = np.array([[w_opt[6], w_opt[7]], [w_opt[7], w_opt[8]]])
    sym_stop_norm = float(stop_obj([res.x[0]]))

    # Scalar Chebyshev degree-2 normalized at x=1: q(x) = T_2(2x+1)/T_2(3) = (8x^2 + 8x + 1)/17
    q_stop_norm = 1.0 / 17.0
    # Add high-frequency noise (stop/pass ratio = 5) and run 2 iterations
    rng = np.random.default_rng(seed)
    X_pass_only = evecs[:, pass_idx] @ V_pass
    stop_mask = x_eigs <= 0.0
    noise_coeffs = rng.standard_normal((int(np.sum(stop_mask)), 2))
    X_noise = evecs[:, stop_mask] @ noise_coeffs
    X_noise *= 5.0 * np.linalg.norm(X_pass_only, "fro") / np.linalg.norm(X_noise, "fro")
    X0 = X_pass_only + X_noise
    Q_clean, _ = np.linalg.qr(X_pass_only)

    def sin_t(X):
        Q, _ = np.linalg.qr(X)
        s = np.linalg.svd(Q_clean.T @ Q, compute_uv=False)
        return math.sqrt(max(0.0, 1.0 - min(1.0, float(s[-1])) ** 2))

    # Spectral rows: R = evecs^T @ X
    Rm = evecs.T @ X0
    Rs = evecs.T @ X0
    q_all = (8.0 * x_eigs**2 + 8.0 * x_eigs + 1.0) / 17.0
    for _ in range(2):
        Rm_new = np.empty_like(Rm)
        for j, xv in enumerate(x_eigs):
            Rm_new[j] = Rm[j] @ (C0g + xv * C1g + xv**2 * C2g)
        Rm = Rm_new
        Rs = Rs * q_all[:, None]
    Xm2 = evecs @ Rm
    Xs2 = evecs @ Rs
    # Best globally rescaled pass error for scalar filter
    Rp_s = Rs[pass_idx, :]
    alpha_s = float(np.sum(Rp_s * V_pass) / np.sum(Rp_s * Rp_s))
    sca_pass_err = float(np.linalg.norm(alpha_s * Rp_s - V_pass, "fro") / np.linalg.norm(V_pass, "fro"))
    return {
        "grid_shape": [nx, ny],
        "pass_nodes_x": [round(float(v), 6) for v in lam_pass],
        "sym_mimo_stop_norm": sym_stop_norm,
        "scalar_cheb_stop_norm": q_stop_norm,
        "iter2_sym_sin_theta": sin_t(Xm2),
        "iter2_sca_sin_theta": sin_t(Xs2),
        "iter2_sca_pass_err": sca_pass_err,
    }


def make_figures(out_dir: Path, bk2: dict, bk3: dict, vbl: dict) -> None:
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.grid": True,
        "grid.alpha": 0.25,
    })

    # === Figure 1: Stopband spectra & 5-tap MIMO FIR gain ===
    C0_2, C1_2, C2_2 = d2_coeffs()
    C0_3, C1_3, C2_3 = d3_coeffs()
    A1 = np.array([[4 / 5, 1 / 5], [1 / 5, 3 / 10]])
    B1_aff = np.array([[2 / 5, -2 / 5], [-2 / 5, 9 / 10]])

    xs = np.linspace(-1.0, 0.0, 401)
    n_d2 = [np.linalg.norm(C0_2 + xv * C1_2 + xv**2 * C2_2, 2) for xv in xs]
    n_d3 = [np.linalg.norm(C0_3 + xv * C1_3 + xv**2 * C2_3, 2) for xv in xs]
    n_aff = [np.linalg.norm(A1 + xv * B1_aff, 2) for xv in xs]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))
    ax1.plot(xs, n_d2, color="#1f5aa6", lw=2.0, label=r"$d=2$ quadratic witness ($\rho \leq 25/32$)")
    ax1.plot(xs, n_d3, color="#c0392b", lw=2.0, label=r"$d=3$ quadratic witness ($\rho < 9/10$)")
    ax1.plot(xs, n_aff, color="#2e8b57", lw=1.6, ls="--", label=r"$d=2$ affine precursor ($\rho < 0.882$)")
    ax1.axhline(1.0, color="#333333", lw=1.4, ls=":", label=r"Exact reducible floor ($\rho \geq 1$)")
    ax1.axhline(25 / 32, color="#1f5aa6", lw=0.9, ls="-.", alpha=0.6)
    ax1.axhline(0.9, color="#c0392b", lw=0.9, ls="-.", alpha=0.6)
    ax1.set_xlabel(r"Stopband spectral coordinate $x \in [-1, 0]$")
    ax1.set_ylabel(r"Operator norm $\|P(x)\|_{\mathrm{op}}$")
    ax1.set_title("(a) Stopband leakage of exact rational witnesses")
    ax1.set_ylim(0.0, 1.12)
    ax1.legend(loc="lower left", frameon=True)

    omegas = np.linspace(0.0, math.pi, 501)
    x_om = (9.0 * np.cos(omegas) + 5.0) / 4.0
    h_d2 = [np.linalg.norm(C0_2 + xv * C1_2 + xv**2 * C2_2, 2) for xv in x_om]
    h_d3 = [np.linalg.norm(C0_3 + xv * C1_3 + xv**2 * C2_3, 2) for xv in x_om]
    om_stop = math.acos(-5.0 / 9.0)
    om_pass = math.acos(-1.0 / 9.0)
    ax2.axvspan(om_stop, math.pi, color="#f2dede", alpha=0.45, label=r"Stopband $[\arccos(-5/9), \pi]$")
    ax2.plot(omegas, h_d2, color="#1f5aa6", lw=2.0, label=r"5-tap $d=2$ MIMO FIR $\|H(e^{i\omega})\|_{\mathrm{op}}$")
    ax2.plot(omegas, h_d3, color="#c0392b", lw=2.0, label=r"5-tap $d=3$ MIMO FIR $\|H(e^{i\omega})\|_{\mathrm{op}}$")
    ax2.axhline(1.0, color="#333333", lw=1.3, ls=":", label=r"Exact reducible floor ($\geq 1$)")
    # Mark d=3 pass frequencies
    for y_c in [-1 / 3, -1 / 9, 1 / 9, 1 / 3, 1.0]:
        ax2.axvline(math.acos(y_c), color="#777777", lw=0.7, ls="--", alpha=0.5)
    ax2.set_xlabel(r"Normalized angular frequency $\omega$ (rad)")
    ax2.set_ylabel(r"Frequency-response norm $\|H(e^{i\omega})\|_{\mathrm{op}}$")
    ax2.set_title("(b) Equivalent 5-tap palindromic MIMO FIR gain")
    ax2.set_xlim(0.0, math.pi)
    ax2.set_ylim(0.0, 2.4)
    ax2.legend(loc="upper right", frameon=True)
    fig.tight_layout()
    fig.savefig(out_dir / "fig1_hierarchy_spectra.pdf")
    plt.close(fig)

    # === Figure 2: Two-sided exponential calibration scale ===
    Ns = np.arange(7, 41)
    eta0 = math.acosh(3.0)
    K = 36.0 * math.e / 5.0
    c_exp = (2.0 * eta0 - math.log(K)) / 3.0
    C0_val = 2.0 * math.exp((2.0 / 3.0) * (math.log(K) + eta0))
    # Log10 curves
    log10_base = np.array([math.log10(C0_val + 1.0) - c_exp * n / math.log(10) for n in Ns])
    log10_hoeff = np.array([-(2.0 * n / 81.0) / math.log(10) for n in Ns])
    log10_chern = np.array([-(n / 39.0) / math.log(10) for n in Ns])
    LN_log10 = np.array([n * math.log10(24.0 * math.e / 5.0) for n in Ns])
    gam_v1_log10 = np.array([-39.0 * n * math.log10(2) - math.log10(48.0 * (n + 4) ** 6) for n in Ns])
    gam_v2_log10 = np.array([-27.0 * n * math.log10(2) - math.log10(24.0 * (n + 4) ** 6) for n in Ns])
    rad_v1_log10 = gam_v1_log10 - LN_log10 - math.log10(4.0 * math.sqrt(3.0))
    rad_v2_log10 = gam_v2_log10 - LN_log10 - math.log10(4.0 * math.sqrt(3.0))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))
    ax1.plot(Ns, log10_base, color="#1f5aa6", lw=2.0, label=r"Irreducible stop leakage $(C_0+1)e^{-cN}$")
    ax1.plot(Ns, log10_hoeff, color="#2e8b57", lw=1.8, ls="--", label=r"Scalar barrier (Hoeffding $e^{-2N/81}$)")
    ax1.plot(Ns, log10_chern, color="#117a65", lw=1.8, label=r"Scalar barrier (Chernoff $< e^{-N/39}$)")
    ax1.plot(Ns, rad_v2_log10, color="#c0392b", lw=2.0, label=r"v2 admissible error $\delta+\beta_u$ ($\varepsilon_N=2^{-9N}$)")
    ax1.plot(Ns, rad_v1_log10, color="#8e44ad", lw=1.5, ls=":", label=r"v1 admissible error ($\varepsilon_N=2^{-13N}$)")
    ax1.set_xlabel(r"Filter degree $N$")
    ax1.set_ylabel(r"$\log_{10}(\mathrm{scale})$")
    ax1.set_title("(a) Two-sided exponential calibration scale")
    ax1.legend(loc="lower left", frameon=True)

    # Panel (b): Scalar binomial-tail barrier s_N(x) on [-1, 3.5]
    x_grid = np.linspace(-1.0, 3.5, 500)
    r_grid = 2.0 * (x_grid + 1.0) / 9.0
    from scipy.stats import binom
    ax2.axvspan(-1.0, 0.0, color="#f2dede", alpha=0.4, label=r"Stopband $I_- = [-1, 0]$")
    ax2.axvspan(1.0, 3.5, color="#dff0d8", alpha=0.4, label=r"Passband $[1, 7/2]$")
    for Nv, col, ls in [(15, "#8e44ad", ":"), (30, "#c0392b", "--"), (60, "#1f5aa6", "-."), (120, "#117a65", "-")]:
        kN = math.ceil(Nv / 3.0)
        s_vals = binom.sf(kN - 1, Nv, r_grid)
        ax2.plot(x_grid, s_vals, color=col, lw=1.8, ls=ls, label=rf"$s_{{{Nv}}}(x)$")
    ax2.set_xlabel(r"Spectral coordinate $x$")
    ax2.set_ylabel(r"$s_N(x)$")
    ax2.set_title("(b) Universal scalar binomial-tail barrier")
    ax2.set_ylim(-0.04, 1.05)
    ax2.legend(loc="center right", frameon=True)
    fig.tight_layout()
    fig.savefig(out_dir / "fig2_calibration_exponents.pdf")
    plt.close(fig)

    # === Figure 3: Block-Krylov trajectories & VBL-VA001 continuum certificate ===
    its = [h["iter"] for h in bk2["history"]]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))
    ax1.semilogy(its, [h["mat_sin_theta"] for h in bk2["history"]], color="#1f5aa6", lw=2.0, marker="o", ms=3.5, label=r"$d=2$ matrix witness $\sin\theta$")
    ax1.semilogy(its, [h["mat_stop_pass"] for h in bk2["history"]], color="#1f5aa6", lw=1.4, ls="--", label=r"$d=2$ stop/pass ratio")
    ax1.semilogy(its, [h["mat_sin_theta"] for h in bk3["history"]], color="#c0392b", lw=2.0, marker="s", ms=3.5, label=r"$d=3$ matrix witness $\sin\theta$")
    ax1.semilogy(its, [h["sca_sin_theta"] for h in bk2["history"]], color="#2e8b57", lw=1.8, ls="-.", label=r"Scalar Chebyshev $\sin\theta$ ($d=2$)")
    ax1.axhline(bk2["history"][0]["mat_sin_theta"], color="#555555", lw=1.2, ls=":", label=r"Exact commuting ($I_d$)")
    ax1.set_xlabel("Filter iterations")
    ax1.set_ylabel("Subspace error / stop-to-pass ratio")
    ax1.set_title("(a) Controlled 256-dim block-Krylov benchmark")
    ax1.set_ylim(2e-3, 10.0)
    ax1.legend(loc="lower left", frameon=True, fontsize=7.6)

    ax2.plot(vbl["xs"], vbl["norms"], color="#1f5aa6", lw=2.1, label=r"Exact VBL-VA001 rational $\|P(x)\|_{\mathrm{op}}$")
    ax2.axhline(0.95, color="#c0392b", lw=1.6, ls="--", label=r"v2 grid-free Bernstein bound ($19/20 = 0.95$)")
    ax2.axhline(0.96, color="#8e44ad", lw=1.3, ls="-.", label=r"v1 grid+Lipschitz bound ($24/25 = 0.96$)")
    ax2.axhline(1.00, color="#333333", lw=1.5, ls=":", label=r"Exact reducible symmetric floor ($\geq 1$)")
    ax2.set_xlabel(r"Stopband coordinate $x = \cos\omega \in [-1, -0.929]$")
    ax2.set_ylabel(r"Operator norm $\|P(x)\|_{\mathrm{op}}$")
    ax2.set_title("(b) VBL-VA001 stopband continuum certificate")
    ax2.set_ylim(0.86, 1.02)
    ax2.legend(loc="lower right", frameon=True, fontsize=7.8)
    fig.tight_layout()
    fig.savefig(out_dir / "fig3_block_krylov_vbl.pdf")
    plt.close(fig)


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    summary_path = root / "data" / "zero_float_summary.json"
    bk2 = run_block_krylov_d2(seed=7)
    bk3 = run_block_krylov_d3(seed=7)
    vbl = run_vbl_dense_diagnostics(summary_path)
    graph = run_graph_denoising_negative_control(seed=7)
    make_figures(root / "figures", bk2, bk3, vbl)

    vbl_save = {k: v for k, v in vbl.items() if k not in ("xs", "norms")}
    diag = {
        "block_krylov_d2": bk2,
        "block_krylov_d3": bk3,
        "vbl_dense_diagnostics": vbl_save,
        "graph_denoising_negative_control": graph,
    }
    (root / "data" / "diagnostics_summary.json").write_text(
        json.dumps(diag, indent=2) + "\n", encoding="utf-8"
    )
    print("DIAGNOSTICS AND 3 VECTOR PDF FIGURES GENERATED!")
    print("  d=2 Krylov it=20:", bk2["history"][20])
    print("  d=3 Krylov it=20:", bk3["history"][20])
    print("  VBL dense:", vbl_save)
    print("  Graph negative control:", graph)


if __name__ == "__main__":
    main()
