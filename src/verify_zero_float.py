"""AST-audited zero-float exact rational verification suite for
ARR-2026-26MRFNJPNM82XVWG v2:
Irreducible Channel Mixing and Exponential Calibration Laws for
Matrix-Polynomial and Linear-Phase MIMO FIR Filters.

Every computation in this module uses exact integer and rational arithmetic
(sympy.Rational / fractions.Fraction) with zero floating-point literals,
zero float() casts, and zero numerical solver calls.
"""
from __future__ import annotations

import ast
import json
from itertools import combinations
from pathlib import Path
import sympy as sp
from sympy import Rational, Matrix, Poly, binomial, symbols


def audit_zero_float(filepath: Path) -> dict:
    """Verify via Python AST that filepath contains zero float literals or float calls."""
    source = filepath.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(filepath))
    violations: list[str] = []
    forbidden_calls = {"float", "complex", "evalf", "N"}
    forbidden_modules = {"numpy", "scipy", "math", "cmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex constant {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in forbidden_modules:
                violations.append(f"line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_calls:
                violations.append(f"line {node.lineno}: forbidden method .{node.func.attr}()")
    return {"file": str(filepath.name), "zero_float_clean": len(violations) == 0, "violations": violations}


def to_bernstein(poly_expr: sp.Expr, var: sp.Symbol, deg: int) -> list[Rational]:
    """Return exact Bernstein coefficients b_0, ..., b_deg of poly_expr on [0, 1]."""
    p = Poly(sp.expand(poly_expr), var)
    assert p.total_degree() <= deg, f"Degree {p.total_degree()} exceeds {deg}"
    coeffs = [Rational(p.nth(k)) for k in range(deg + 1)]
    out: list[Rational] = []
    for j in range(deg + 1):
        val = Rational(0)
        for k in range(j + 1):
            val += coeffs[k] * Rational(int(binomial(j, k)), int(binomial(deg, k)))
        out.append(val)
    # Reconstruct and verify exact polynomial identity
    reconstructed = sum(
        out[j] * int(binomial(deg, j)) * var**j * (1 - var) ** (deg - j)
        for j in range(deg + 1)
    )
    assert sp.expand(reconstructed - poly_expr) == 0
    return out


def verify_d2_certificate() -> dict:
    """Verify Section 5.1 (d=2 quadratic witness), Prop 5.2 (robustness), and Section 5.2 (5-tap FIR)."""
    x, t, y = symbols("x t y")
    C0 = Matrix([[Rational(61, 96), Rational(7, 48)], [Rational(7, 48), Rational(61, 96)]])
    C1 = Matrix([[Rational(7, 24), Rational(7, 48)], [Rational(7, 48), Rational(77, 96)]])
    C2 = Matrix([[Rational(-7, 24), Rational(-7, 24)], [Rational(-7, 24), Rational(-7, 16)]])
    for M in (C0, C1, C2):
        assert M == M.T

    nodes = [Rational(1, 2), Rational(1, 1), Rational(3, 2), Rational(7, 2)]
    vecs = [Matrix([1, 2]), Matrix([0, 1]), Matrix([-1, 2]), Matrix([-1, 1])]

    # Full spark: all C(4,2) = 6 determinants nonzero
    dets = [int(Matrix.hstack(vecs[i], vecs[j]).det()) for i, j in combinations(range(4), 2)]
    assert all(d != 0 for d in dets)

    # Exact tangential pass constraints
    P = C0 + x * C1 + x**2 * C2
    for lam, v in zip(nodes, vecs):
        assert P.subs(x, lam) * v == v

    # Nonzero commutator
    comm = C0 * C1 - C1 * C0
    assert comm == Matrix([[0, Rational(343, 4608)], [Rational(-343, 4608), 0]])

    # Exact Bernstein-Sylvester proof of (25/32)*I_2 +/- P(t-1) >= 0 on t in [0, 1]
    rho = Rational(25, 32)
    P_sub = P.subs(x, t - 1)
    bern = {}
    for label, sgn in [("minus", -1), ("plus", 1)]:
        M_mat = rho * sp.eye(2) + sgn * P_sub
        b1 = to_bernstein(M_mat[0, 0], t, 2)
        b2 = to_bernstein(M_mat.det(), t, 4)
        assert all(c > 0 for c in b1)
        assert all(c >= 0 for c in b2)
        bern[f"{label}_m1"] = [str(c) for c in b1]
        bern[f"{label}_det"] = [str(c) for c in b2]
    assert bern["minus_det"][-1] == "0"  # Sharp attainment at x=0 (t=1)

    # Proposition 5.2 exact rational robustness constants
    max_cos_sq = Rational(0)
    for i, j in combinations(range(4), 2):
        vi, vj = vecs[i], vecs[j]
        cos_sq = Rational(int((vi.T * vj)[0]) ** 2, int((vi.T * vi)[0]) * int((vj.T * vj)[0]))
        if cos_sq > max_cos_sq:
            max_cos_sq = cos_sq
    assert max_cos_sq == Rational(9, 10)
    # 1 - |a^T b| >= (1 - |a^T b|^2)/2 >= 1/20 > 1/25
    assert Rational(1, 2) * (1 - max_cos_sq) == Rational(1, 20) > Rational(1, 25)

    # Max sum of absolute degree-2 Lagrange cardinal values at x=0 over all 4 triples
    max_L0 = Rational(0)
    for idx in combinations(range(4), 3):
        sub = [nodes[k] for k in idx]
        s = Rational(0)
        for k in range(3):
            num, den = Rational(1), Rational(1)
            for j in range(3):
                if j != k:
                    num *= -sub[j]
                    den *= sub[k] - sub[j]
            s += abs(num / den)
        if s > max_L0:
            max_L0 = s
    assert max_L0 == Rational(8)
    # 5*sqrt(2)*8 = 40*sqrt(2) < 60 since (40*sqrt(2))^2 = 3200 < 3600 = 60^2
    assert 40 * 40 * 2 < 60 * 60
    assert (1 - rho) / 60 == Rational(7, 1920)

    # Section 5.2: Exact 5-tap palindromic MIMO FIR conversion
    B0 = Matrix([[Rational(-189, 512), Rational(-189, 512)], [Rational(-189, 512), Rational(-567, 1024)]])
    B1 = Matrix([[Rational(-63, 128), Rational(-21, 32)], [Rational(-21, 32), Rational(-21, 64)]])
    B2 = Matrix([[Rational(-149, 768), Rational(-665, 768)], [Rational(-665, 768), Rational(-235, 1536)]])
    for B in (B0, B1, B2):
        assert B == B.T
    # Cosine polynomial G(y) = B2 + 2*B1*y + 2*B0*(2*y^2 - 1) == P((9*y + 5)/4)
    G_fir = B2 + 2 * B1 * y + 2 * B0 * (2 * y**2 - 1)
    P_sub_y = P.subs(x, Rational(9, 4) * y + Rational(5, 4))
    assert sp.expand(G_fir - P_sub_y) == sp.zeros(2, 2)
    assert B0 * B1 - B1 * B0 != sp.zeros(2, 2)
    # Pass cosine values: y_j = (4*lam_j - 5)/9
    cos_nodes = [(4 * lam - 5) / 9 for lam in nodes]
    assert cos_nodes == [Rational(-1, 3), Rational(-1, 9), Rational(1, 9), Rational(1, 1)]

    return {
        "d": 2,
        "N": 2,
        "M": 4,
        "rho_certified": str(rho),
        "delta_threshold": "7/1920",
        "full_spark_dets": dets,
        "max_cos_sq": str(max_cos_sq),
        "max_lagrange_sum_0": str(max_L0),
        "commutator_C0_C1_01": str(comm[0, 1]),
        "bernstein": bern,
        "fir_cos_nodes": [str(c) for c in cos_nodes],
    }


def verify_d3_certificate() -> dict:
    """Verify Section 5.3: New small-denominator d=3, N=2, M=5 certificate + 5-tap MIMO FIR."""
    x, t, y = symbols("x t y")
    C0 = Matrix([
        [Rational(71, 96), Rational(0), Rational(3, 32)],
        [Rational(0), Rational(11, 24), Rational(-1, 8)],
        [Rational(3, 32), Rational(-1, 8), Rational(25, 32)],
    ])
    C1 = Matrix([
        [Rational(2, 3), Rational(0), Rational(-1, 4)],
        [Rational(0), Rational(19, 24), Rational(5, 24)],
        [Rational(-1, 4), Rational(5, 24), Rational(1, 3)],
    ])
    C2 = Matrix([
        [Rational(-7, 24), Rational(0), Rational(1, 8)],
        [Rational(0), Rational(-1, 4), Rational(-1, 12)],
        [Rational(1, 8), Rational(-1, 12), Rational(-1, 8)],
    ])
    for M in (C0, C1, C2):
        assert M == M.T

    nodes = [Rational(1, 2), Rational(1, 1), Rational(3, 2), Rational(2, 1), Rational(7, 2)]
    vecs = [
        Matrix([1, 0, 0]),
        Matrix([0, 1, 0]),
        Matrix([0, 0, 1]),
        Matrix([1, 1, 1]),
        Matrix([1, -1, 2]),
    ]

    # Full spark: all C(5,3) = 10 determinants nonzero
    dets = [int(Matrix.hstack(vecs[i], vecs[j], vecs[k]).det()) for i, j, k in combinations(range(5), 3)]
    assert all(d != 0 for d in dets)
    assert [abs(d) for d in dets] == [1, 1, 2, 1, 1, 3, 1, 1, 1, 2]

    # Exact tangential pass constraints
    P = C0 + x * C1 + x**2 * C2
    for lam, v in zip(nodes, vecs):
        assert P.subs(x, lam) * v == v

    # Nonzero commutators
    comm01 = C0 * C1 - C1 * C0
    comm02 = C0 * C2 - C2 * C0
    assert comm01 != sp.zeros(3, 3)
    assert comm02 != sp.zeros(3, 3)

    # Exact Bernstein-Sylvester proof of (9/10)*I_3 +/- P(t-1) > 0 on t in [0, 1]
    rho = Rational(9, 10)
    P_sub = P.subs(x, t - 1)
    bern = {}
    for label, sgn in [("minus", -1), ("plus", 1)]:
        M_mat = rho * sp.eye(3) + sgn * P_sub
        b1 = to_bernstein(M_mat[0, 0], t, 2)
        b2 = to_bernstein(M_mat[:2, :2].det(), t, 4)
        b3 = to_bernstein(M_mat.det(), t, 6)
        assert all(c > 0 for c in b1)
        assert all(c > 0 for c in b2)
        assert all(c > 0 for c in b3)
        bern[f"{label}_m1"] = [str(c) for c in b1]
        bern[f"{label}_m2"] = [str(c) for c in b2]
        bern[f"{label}_m3"] = [str(c) for c in b3]

    # Exact rational robustness bound:
    # min_{|J|=3} det(V_J)^2 / prod ||v_j||^2 = 1/18
    norm_sqs = [int((v.T * v)[0]) for v in vecs]
    min_det_sq_norm = Rational(10**9)
    for i, j, k in combinations(range(5), 3):
        d_val = int(Matrix.hstack(vecs[i], vecs[j], vecs[k]).det())
        r_sq = Rational(d_val * d_val, norm_sqs[i] * norm_sqs[j] * norm_sqs[k])
        if r_sq < min_det_sq_norm:
            min_det_sq_norm = r_sq
    assert min_det_sq_norm == Rational(1, 18)

    # Max Lagrange sum at x=0 over all C(5,3) = 10 triples
    max_L0 = Rational(0)
    for idx in combinations(range(5), 3):
        sub = [nodes[k] for k in idx]
        s = Rational(0)
        for k in range(3):
            num, den = Rational(1), Rational(1)
            for j in range(3):
                if j != k:
                    num *= -sub[j]
                    den *= sub[k] - sub[j]
            s += abs(num / den)
        if s > max_L0:
            max_L0 = s
    assert max_L0 == Rational(17)
    # Using sigma_1*sigma_2 <= 3/2, gamma >= (2/3)*sqrt(1/18) = sqrt(2)/9
    # So sqrt(3)*L_0/gamma <= sqrt(3)*17*9/sqrt(2) = 153*sqrt(6)/2 < 188
    assert Rational(153 * 153 * 6, 4) < 188 * 188
    assert (1 - rho) / 188 == Rational(1, 1880)

    # Exact 5-tap 3x3 palindromic MIMO FIR conversion:
    # P((9y+5)/4) = C0 + (5/4)C1 + (25/16)C2 + ((9/4)C1 + (45/8)C2) y + (81/16)C2 y^2
    # = B2 + 2 B1 y + 2 B0 (2y^2 - 1) =>
    # 4 B0 = (81/16) C2 => B0 = (81/64) C2
    # 2 B1 = (9/4) C1 + (45/8) C2 => B1 = (9/8) C1 + (45/16) C2
    # B2 - 2 B0 = C0 + (5/4) C1 + (25/16) C2 => B2 = C0 + (5/4) C1 + (131/32) C2
    B0 = Rational(81, 64) * C2
    B1 = Rational(9, 8) * C1 + Rational(45, 16) * C2
    B2 = C0 + Rational(5, 4) * C1 + Rational(131, 32) * C2
    for B in (B0, B1, B2):
        assert B == B.T
    G_fir = B2 + 2 * B1 * y + 2 * B0 * (2 * y**2 - 1)
    assert sp.expand(G_fir - P.subs(x, Rational(9, 4) * y + Rational(5, 4))) == sp.zeros(3, 3)
    assert B0 * B1 - B1 * B0 != sp.zeros(3, 3)
    cos_nodes = [(4 * lam - 5) / 9 for lam in nodes]
    assert cos_nodes == [Rational(-1, 3), Rational(-1, 9), Rational(1, 9), Rational(1, 3), Rational(1, 1)]

    # Explicit noncommuting reducible example (strict inclusion {commuting} < {reducible})
    D0 = Matrix([[1, 0, 0], [0, 0, 0], [0, 0, 1]])
    D1 = Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]])
    assert D0 == D0.T and D1 == D1.T
    assert D0 * D1 - D1 * D0 != sp.zeros(3, 3)
    e1 = Matrix([1, 0, 0])
    assert D0 * e1 == e1 and D1 * e1 == sp.zeros(3, 1)

    return {
        "d": 3,
        "N": 2,
        "M": 5,
        "rho_certified": str(rho),
        "delta_threshold": "1/1880",
        "full_spark_dets": dets,
        "min_det_sq_norm": str(min_det_sq_norm),
        "max_lagrange_sum_0": str(max_L0),
        "C0": [[str(c) for c in row] for row in C0.tolist()],
        "C1": [[str(c) for c in row] for row in C1.tolist()],
        "C2": [[str(c) for c in row] for row in C2.tolist()],
        "B0": [[str(c) for c in row] for row in B0.tolist()],
        "B1": [[str(c) for c in row] for row in B1.tolist()],
        "B2": [[str(c) for c in row] for row in B2.tolist()],
        "commutator_C0_C1": [[str(c) for c in row] for row in comm01.tolist()],
        "bernstein": bern,
        "fir_cos_nodes": [str(c) for c in cos_nodes],
    }


def verify_affine_precursor() -> dict:
    """Verify Section 5.4 affine d=2, N=1 precursor."""
    x = symbols("x")
    A = Matrix([[Rational(4, 5), Rational(1, 5)], [Rational(1, 5), Rational(3, 10)]])
    B = Matrix([[Rational(2, 5), Rational(-2, 5)], [Rational(-2, 5), Rational(9, 10)]])
    assert A == A.T and B == B.T
    P = A + x * B
    assert P.subs(x, Rational(1, 2)) * Matrix([1, 0]) == Matrix([1, 0])
    assert P.subs(x, Rational(1, 1)) * Matrix([1, 1]) == Matrix([1, 1])
    comm = A * B - B * A
    assert comm == Matrix([[0, Rational(-1, 10)], [Rational(1, 10), 0]])
    # Endpoint characteristic polynomials:
    # A has tr = 11/10, det = 1/5 => (11 + sqrt(41))/20 < (1 + sqrt(61))/10
    # A - B = [[2/5, 3/5], [3/5, -3/5]] has tr = -1/5, det = -3/5 => max |eig| = (1 + sqrt(61))/10
    AmB = A - B
    assert AmB == Matrix([[Rational(2, 5), Rational(3, 5)], [Rational(3, 5), Rational(-3, 5)]])
    assert AmB.trace() == Rational(-1, 5) and AmB.det() == Rational(-3, 5)
    # Check (1 + sqrt(61))/10 < 882/1000 <=> sqrt(61) < 782/100 <=> 61 * 10000 < 782^2
    assert 61 * 10000 < 782 * 782
    # Also check (11 + sqrt(41))/20 < (1 + sqrt(61))/10 <=> 9 + sqrt(41) < 2*sqrt(61)
    # <=> 81 + 41 + 18*sqrt(41) < 244 <=> 18*sqrt(41) < 122 <=> 9*sqrt(41) < 61 <=> 81*41 = 3321 < 3721 = 61^2
    assert 81 * 41 < 61 * 61
    return {"tr_AmB": "-1/5", "det_AmB": "-3/5", "rho_upper_rational": "882/1000", "comm_01": "-1/10"}


def verify_vbl_va001_certificate() -> dict:
    """Verify Proposition 6.2 (VBL-VA001) exact 15x15 rational solve + grid-free Bernstein < 19/20."""
    x, t = symbols("x t")
    rows_vbl = [
        (Rational(968522, 1000000),  [Rational(-54531, 1000000), Rational(996129, 1000000), Rational(-68944, 1000000)]),
        (Rational(876070, 1000000),  [Rational(980644, 1000000), Rational(167125, 1000000), Rational(102012, 1000000)]),
        (Rational(-296151, 1000000), [Rational(152303, 1000000), Rational(986844, 1000000), Rational(-54250, 1000000)]),
        (Rational(-524590, 1000000), [Rational(869001, 1000000), Rational(-350335, 1000000), Rational(349432, 1000000)]),
        (Rational(-720003, 1000000), [Rational(606651, 1000000), Rational(716228, 1000000), Rational(-344951, 1000000)]),
    ]
    nodes = [r[0] for r in rows_vbl]
    vecs = [Matrix(r[1]) for r in rows_vbl]

    # Full spark: all 10 triples nonzero, check exact min det^2 / prod ||v||^2
    min_det_sq_norm = Rational(10**9)
    for i, j, k in combinations(range(5), 3):
        d_val = Matrix.hstack(vecs[i], vecs[j], vecs[k]).det()
        assert d_val != 0
        nprod = (vecs[i].T * vecs[i])[0] * (vecs[j].T * vecs[j])[0] * (vecs[k].T * vecs[k])[0]
        r_sq = (d_val * d_val) / nprod
        if r_sq < min_det_sq_norm:
            min_det_sq_norm = r_sq
    # Check min |det(hat V_J)| > 9489456/10^9
    assert min_det_sq_norm > Rational(9489456, 10**9) ** 2
    assert min_det_sq_norm < Rational(9489457, 10**9) ** 2

    # Fix 1-based entries (2,2), (2,3), (3,3) of C2 (0-based indices (1,1), (1,2), (2,2))
    sym_names = [
        "c0_00", "c0_01", "c0_02", "c0_11", "c0_12", "c0_22",
        "c1_00", "c1_01", "c1_02", "c1_11", "c1_12", "c1_22",
        "c2_00", "c2_01", "c2_02",
    ]
    syms = {n: symbols(n) for n in sym_names}
    syms["c2_11"] = Rational(-316171, 1000000)
    syms["c2_12"] = Rational(-537470, 1000000)
    syms["c2_22"] = Rational(-909040, 1000000)
    unknowns = [syms[n] for n in sym_names]

    def pack(prefix: str) -> Matrix:
        return Matrix([
            [syms[f"{prefix}_00"], syms[f"{prefix}_01"], syms[f"{prefix}_02"]],
            [syms[f"{prefix}_01"], syms[f"{prefix}_11"], syms[f"{prefix}_12"]],
            [syms[f"{prefix}_02"], syms[f"{prefix}_12"], syms[f"{prefix}_22"]],
        ])

    M0, M1, M2 = pack("c0"), pack("c1"), pack("c2")
    eqs = []
    for xj, v in zip(nodes, vecs):
        for r in (M0 + xj * M1 + xj**2 * M2) * v - v:
            eqs.append(r)
    A_lin, b_lin = sp.linear_eq_to_matrix(eqs, unknowns)
    sol_vec = A_lin.LUsolve(b_lin)
    sol = dict(zip(unknowns, sol_vec))

    C0 = M0.subs(sol)
    C1 = M1.subs(sol)
    C2 = M2.subs(sol)
    P = C0 + x * C1 + x**2 * C2

    # Verify exact pass interpolation and nonzero commutator
    for xj, v in zip(nodes, vecs):
        assert P.subs(x, xj) * v == v
    comm01 = C0 * C1 - C1 * C0
    assert comm01 != sp.zeros(3, 3)

    # Exact grid-free Bernstein-Sylvester continuum proof on [-1, -929/1000] for rho = 19/20 < 24/25
    rho = Rational(19, 20)
    x_sub = Rational(-1) + Rational(71, 1000) * t
    P_sub = P.subs(x, x_sub)
    bern_mins: dict[str, str] = {}
    for label, sgn in [("minus", -1), ("plus", 1)]:
        Mm = rho * sp.eye(3) + sgn * P_sub
        for mname, deg, expr in [("m1", 2, Mm[0, 0]), ("m2", 4, Mm[:2, :2].det()), ("m3", 6, Mm.det())]:
            bc = to_bernstein(expr, t, deg)
            mn = min(bc)
            assert mn > 0, f"Bernstein minor {label}_{mname} non-positive"
            # Format as exact decimal truncation to 9 places using integer arithmetic (zero float!)
            scaled = (mn.p * 10**9) // mn.q
            bern_mins[f"{label}_{mname}_ge"] = f"{scaled // 10**9}.{scaled % 10**9:09d}"

    # Exact rational robustness bound at x = -1:
    max_L_m1 = Rational(0)
    for idx in combinations(range(5), 3):
        sub = [nodes[k] for k in idx]
        s = Rational(0)
        for k in range(3):
            num, den = Rational(1), Rational(1)
            for j in range(3):
                if j != k:
                    num *= Rational(-1) - sub[j]
                    den *= sub[k] - sub[j]
            s += abs(num / den)
        if s > max_L_m1:
            max_L_m1 = s
    # Factor F = sqrt(3) * max_L_m1 / ((2/3)*sqrt(min_det_sq_norm))
    # F^2 = 27 * max_L_m1^2 / (4 * min_det_sq_norm)
    F_sq = Rational(27, 4) * (max_L_m1 ** 2) / min_det_sq_norm
    assert F_sq < 7275 * 7275
    # Gap 1 - 19/20 = 1/20 => threshold (1/20)/7275 = 1/145500
    assert Rational(1, 20) / 7275 == Rational(1, 145500)

    # Exact pass-node spectral norm upper bounds via Sylvester on (mu_j I_3 - P(x_j)^2) > 0?
    # Even simpler: (mu_j I_3 +/- P(x_j)) > 0!
    pass_upper_bounds = [Rational(290, 100), Rational(291, 100), Rational(154, 100), Rational(109, 100), Rational(101, 100)]
    for xj, mu in zip(nodes, pass_upper_bounds):
        Pj = P.subs(x, xj)
        for sgn in (-1, 1):
            Mm = mu * sp.eye(3) + sgn * Pj
            assert Mm[0, 0] > 0
            assert Mm[:2, :2].det() > 0
            assert Mm.det() > 0

    def fmt_rat_10(r: Rational) -> str:
        sgn_str = "-" if r < 0 else ""
        ar = abs(r)
        # round half up via integer arithmetic
        scaled = (ar.p * 2 * 10**10 + ar.q) // (2 * ar.q)
        return f"{sgn_str}{scaled // 10**10}.{scaled % 10**10:010d}"

    return {
        "d": 3,
        "N": 2,
        "M": 5,
        "fixed_C2_1based": {"(2,2)": "-316171/1000000", "(2,3)": "-537470/1000000", "(3,3)": "-909040/1000000"},
        "rho_certified": "19/20",
        "delta_threshold": "1/145500",
        "robust_factor_upper": 7275,
        "bernstein_min_lower_bounds": bern_mins,
        "pass_norm_upper_bounds": [str(mu) for mu in pass_upper_bounds],
        "C0_dec10": [[fmt_rat_10(C0[i, j]) for j in range(3)] for i in range(3)],
        "C1_dec10": [[fmt_rat_10(C1[i, j]) for j in range(3)] for i in range(3)],
        "C2_dec10": [[fmt_rat_10(C2[i, j]) for j in range(3)] for i in range(3)],
        "C0_exact": [[str(C0[i, j]) for j in range(3)] for i in range(3)],
        "C1_exact": [[str(C1[i, j]) for j in range(3)] for i in range(3)],
        "C2_exact": [[str(C2[i, j]) for j in range(3)] for i in range(3)],
    }


def verify_theorem21_envelopes() -> dict:
    """Verify exact rational inequalities underlying sharpened Theorem 2.1 (eps_N = 2^(-9N), N >= 7)."""
    # Use certified rational bracket for e: 27182818/10^7 < e < 27182819/10^7
    e_lo = Rational(27182818, 10**7)
    e_hi = Rational(27182819, 10**7)
    # 1. Positivity of c = (2*arcosh(3) - log(36e/5))/3 and c < (log 2)/3:
    # e^(2*arcosh(3)) = (3 + sqrt(8))^2 = 17 + 12*sqrt(2)
    # Check 36*e_hi/5 < 17 + 12*sqrt(2) <=> (36*e_hi/5 - 17)^2 < 288
    lhs1 = Rational(36, 5) * e_hi - 17
    assert lhs1 > 0 and lhs1 * lhs1 < 288
    # Check e^(3c) = (17 + 12*sqrt(2)) / (36*e/5) < 2 <=> 17 + 12*sqrt(2) < 72*e_lo/5
    rhs2 = Rational(72, 5) * e_lo - 17
    assert rhs2 > 0 and 288 < rhs2 * rhs2

    # 2. Off-diagonal right-inverse base: 216*e/25 < 24 < 2^(14/3)
    assert Rational(216, 25) * e_hi < 24
    assert 24**3 < 2**14
    # Factor 3 < 2^(15/9) <=> 3^9 < 2^15
    assert 3**9 < 2**15

    # 3. Pass-node bound B_N: 4*e < 11, e^(Delta eta) = (8 + sqrt(63))/(3 + sqrt(8)) < 11/4
    assert 4 * e_hi < 11
    # Check (8 + sqrt(63)) / (3 + sqrt(8)) < 11/4 <=> 32 + 4*sqrt(63) < 33 + 11*sqrt(8)
    # <=> 4*sqrt(63) - 1 < 11*sqrt(8)
    # Wait: even simpler! 63 < 64 => sqrt(63) < 8 => 8 + sqrt(63) < 16!
    # And sqrt(8) > 2828/1000 => 3 + sqrt(8) > 5828/1000!
    # Check 16 / (5828/1000) = 16000/5828 = 4000/1457 < 11/4 <=> 16000 < 16027!
    assert 2828 * 2828 < 8 * 1000 * 1000
    assert 16 * 4 * 1000 < 11 * 5828
    # Check (11 * (11/4)^2)^2 = (1331/16)^2 < 2^13
    assert Rational(1331, 16) ** 2 < 2**13
    # Constant 2 * (11/4) * 11^(2/3) < 2^5 = 32 <=> (11/2)^3 * 11^2 < 32^3
    assert 11**5 < (2**3) * (32**3)

    # 4. Perturbation eps_N = 2^(-9N) for N >= 7:
    # (a) Lemma 2.4 determinant dominance: 108 * (N+4)^6 * 2^(-9N) <= 1 for N >= 7
    assert 108 * (11**6) <= 2**63
    # Ratio from N to N+1: ((N+5)/(N+4))^6 / 2^9 <= (12/11)^6 / 512 < 1
    assert 12**6 < 512 * (11**6)
    # (b) Lemma 2.5 Neumann series ||E_N|| <= sqrt(3) * 2^(-9N) * 2^((28N+113)/9) < 2^((113 + 9 - 53N)/9) < 1/2
    # At N=7: 122 - 371 = -249 <= -9 => 2^(-249/9) < 1/2
    assert 113 + 9 - 53 * 7 <= -9
    # (c) Correction bound ||Delta P_N||_X / e^(-cN) <= 8 * 2^((28N+113)/9 + (13N+30)/6 - 9N + N/3)
    # Exponent numerator over 18: (56 + 39 - 162 + 6)*N + (226 + 90 + 54) = -61*N + 370
    # At N=7: -61*7 + 370 = -427 + 370 = -57 < 0!
    assert -61 * 7 + 370 == -57 < 0

    # 5. Lemma 2.6: S/N <= 4/7 for all N >= 7 (checked directly for N=7..20 and algebraically (N+5)/(3N) <= 4/7 <=> 7N+35 <= 12N <=> 5N >= 35 <=> N >= 7!)
    for N in range(7, 50):
        S = (N + 3 + 2) // 3
        assert Rational(S, N) <= Rational(4, 7)
        assert Rational(S, 2 * S - 3) <= Rational(4, 5)

    # 6. Proposition 2.7 Chernoff-KL rate at p = 1/3 exceeds 1/39 (vs Hoeffding 2/81):
    # We check rational elementary inequalities for Hoeffding 2/81 and Chernoff > 1/39:
    # (2/9)^(1/3)*(7/9)^(2/3) / ((1/3)^(1/3)*(2/3)^(2/3)) = (2/3)^(1/3)*(7/6)^(2/3) = (98/108)^(1/3) = (49/54)^(1/3)
    # Check (49/54)^(1/3) < e^(-1/31) <=> (54/49)^31 > e^3 (using e < 27182819/10^7)
    assert Rational(54, 49) ** 31 > e_hi ** 3
    # (4/9)^(1/3)*(5/9)^(2/3) / ((1/3)^(1/3)*(2/3)^(2/3)) = (4/3)^(1/3)*(5/6)^(2/3) = (100/108)^(1/3) = (25/27)^(1/3)
    # Check (27/25)^39 > e^3
    assert Rational(27, 25) ** 39 > e_hi ** 3
    assert Rational(1, 39) > Rational(2, 81)

    return {
        "eps_N": "2^(-9N)",
        "gamma_N_lb": "2^(-27N) / (24*(N+4)^6)",
        "RN_envelope": "2^((28N + 113)/9)",
        "BN_envelope": "2^((13N + 30)/6)",
        "correction_ratio_exp_at_N7": "-57/18",
        "chernoff_rate_at_third_gt": "1/39",
        "hoeffding_rate": "2/81",
        "verified_N_range_direct": "7..49",
    }


def main() -> None:
    this_file = Path(__file__).resolve()
    ast_res = audit_zero_float(this_file)
    assert ast_res["zero_float_clean"], f"AST audit failed: {ast_res['violations']}"

    results = {
        "ast_audit": ast_res,
        "d2_certificate": verify_d2_certificate(),
        "d3_certificate": verify_d3_certificate(),
        "affine_precursor": verify_affine_precursor(),
        "vbl_va001_certificate": verify_vbl_va001_certificate(),
        "theorem21_envelopes": verify_theorem21_envelopes(),
    }
    out_dir = this_file.parent.parent / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    # Save summary (without 100-digit VBL exact strings in summary, put full exact in separate file)
    vbl_exact = {
        "fixed_C2_1based": results["vbl_va001_certificate"]["fixed_C2_1based"],
        "C0_exact": results["vbl_va001_certificate"].pop("C0_exact"),
        "C1_exact": results["vbl_va001_certificate"].pop("C1_exact"),
        "C2_exact": results["vbl_va001_certificate"].pop("C2_exact"),
    }
    (out_dir / "vbl_va001_exact_certificate.json").write_text(
        json.dumps(vbl_exact, indent=2) + "\n", encoding="utf-8"
    )
    (out_dir / "zero_float_summary.json").write_text(
        json.dumps(results, indent=2) + "\n", encoding="utf-8"
    )
    print("ALL ZERO-FLOAT VERIFICATIONS PASSED!")
    print(f"  d=2 rho <= {results['d2_certificate']['rho_certified']}, delta < {results['d2_certificate']['delta_threshold']}")
    print(f"  d=3 rho <  {results['d3_certificate']['rho_certified']}, delta < {results['d3_certificate']['delta_threshold']}")
    print(f"  VBL rho <  {results['vbl_va001_certificate']['rho_certified']}, delta < {results['vbl_va001_certificate']['delta_threshold']}")
    print(f"  Thm 2.1 eps_N={results['theorem21_envelopes']['eps_N']}, gamma_N >= {results['theorem21_envelopes']['gamma_N_lb']}")


if __name__ == "__main__":
    main()
