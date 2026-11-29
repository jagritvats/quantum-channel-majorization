r"""
Exact certificates (SymPy, 60-digit interval arithmetic) plus separate float64 sanity checks
for: "A Sharp Exact-Majorization Dichotomy for Unital Qubit Channels,
Two-Copy Depolarizing Extensions, and Spin-Flip Spectral Identities"

Verification Architecture:
  - Exact SymPy symbolic algebra for all operator identities, CPTP
    factorizations, characteristic polynomials, and Pauli-basis proofs.
  - 60-digit mpmath.iv interval arithmetic for all counterexample witnesses
    and Choi / PPT-Choi entanglement-breaking certificates.
  - SEPARATELY, and NOT as certificates: float64 NumPy randomized sanity checks
    for two-copy depolarizing channels (Theorem 3), three-qubit depolarizing
    channels (Theorem 4) and the 5-qubit identities on random matrices. These are
    printed under "NUMERICAL SANITY CHECKS" after the exact certificates and no
    proof relies on them.

Covers:
  1. Theorem 1 (Sharp Exact-Majorization Dichotomy for Unital Qubit Channels):
       - Exact CPTP factorizations Lambda_{(s1,s2,s2)} = D_{s1,2} o Z_{s2/s1}
         and Lambda_{(s1,-s2,s2)} = Lambda_{(s1,s2,s2)} o T.
       - Exact signed-multiplier charpoly for Lambda_{(s2, eps*s3, s1)}^{\otimes 2}
         showing eps = sgn(det Lambda) squares away completely.
       - Exact algebraic ordering identity mu_1(s*) > mu_2(s*) > mu_4(s*).
       - 60-digit mpmath.iv witnesses for Lambda_{(2/5,2/5,0)}^{\otimes n}
         (n = 2, 3, 4, 5, 10) + exact Choi & PPT-Choi EB certificate,
         Lambda_{(3/5,2/5,1/5)}^{\otimes 2}, and Lambda_{(1/2,1/2,0)}^{\otimes 2}.
  2. Theorem 2 (Refutation of Single-Channel Inductive Majorization &
     Opposite-Sign Depolarizing Channels):
       - Exact signed-multiplier charpoly for D_{s1,2} \otimes Lambda_{(s2, eps*s3, s1)}
         covering both det(Lambda) >= 0 (eps = +1) and det(Lambda) < 0 (eps = -1).
       - Exact unitary equivalence Y D_{-q,2}(sigma) Y = Lambda_{(q,-q,q)}(sigma).
       - 60-digit mpmath.iv witnesses for:
           * D_{3/5,2} \otimes Lambda_{(3/5,2/5,1/5)} (det > 0),
           * D_{2/5,2} \otimes Lambda_{(2/5,1/5,-1/5)} (axisymmetric, det < 0),
           * D_{1/3,2} \otimes D_{-1/3,2} (opposite-sign depolarizing: 1/2 + sqrt(10)/18 > 2/3).
  3. Theorem 3 (Full Same-Sign Two-Copy Depolarizing Majorization):
       - [float64 sanity check only; the proof is analytic] Randomized tests across homogeneous d = 2..5 (full CPTP q)
         and heterogeneous (d1, d2) in {(2,3),(2,4),(3,4),(3,5)} for both
         positive (q1, q2) in [0, 1]^2 and same-sign negative
         (q1, q2) in [-1/(d1^2-1), 0) x [-1/(d2^2-1), 0).
  4. Theorem 4 (3-Qubit Spin-Flip Identity, Negative-CPTP Extension, and
     5-Qubit Coupled Spin-Flip Identities):
       - Exact SymPy proof of T_1(X) + T_1(Y^{\otimes 3} X^T Y^{\otimes 3})
         = Tr(X) I_8 + 2(X + Y^{\otimes 3} X^T Y^{\otimes 3}) on all 64 basis units of M_8(C).
       - Exact orthogonality <psi | Y^{\otimes 3} | psi^*> = 0 and <psi | Y^{\otimes 5} | psi^*> = 0.
       - Exact negative-q symmetry D_{-r,2}(sigma) = D_{r,2}(Y sigma^T Y).
       - Exact verification of both 5-qubit coupled spin-flip identities (and
         their T_2-T_3 corollary) on all 1024 5-qubit Pauli basis elements, via the
         Pauli-weight formula T_m(P) = 2^m C(n-w, m) P.
       - [float64 sanity checks only] the same identities on random 32x32 matrices,
         and randomized tests of D_{q,2}^{\otimes 3} across q in [-1/3, 1].
"""

import itertools
import sys
import sympy as sp
import mpmath as mp
import numpy as np

mp.mp.dps = 60
mp.iv.dps = 60


def pauli_matrices_sym():
    I2 = sp.eye(2)
    X = sp.Matrix([[0, 1], [1, 0]])
    Y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    Z = sp.Matrix([[1, 0], [0, -1]])
    return I2, X, Y, Z


def verify_theorem_1_and_2_symbolic_and_iv():
    print("=== [CERT 1] Symbolic & 60-Digit mpmath.iv Verification of Theorems 1 & 2 ===")
    I2, X, Y, Z = pauli_matrices_sym()
    s1, s2, s3, c, s = sp.symbols("s1 s2 s3 c s", real=True)
    lam = sp.Symbol("lam")
    eps = sp.Symbol("eps", real=True)  # eps in {+1, -1}

    # 1. Exact CPTP factorizations for axisymmetric unital qubit channels (s2 = s3)
    rx, ry, rz = sp.symbols("rx ry rz", real=True)
    rho1 = (I2 + rx * X + ry * Y + rz * Z) / 2

    def pauli_ch(M, lx, ly, lz):
        p0 = (1 + lx + ly + lz) / 4
        px = (1 + lx - ly - lz) / 4
        py = (1 - lx + ly - lz) / 4
        pz = (1 - lx - ly + lz) / 4
        return sp.simplify(p0 * M + px * X * M * X + py * Y * M * Y + pz * Z * M * Z)

    g = sp.Symbol("g", real=True)
    Z_g = lambda M: (1 + g) / 2 * M + (1 - g) / 2 * X * M * X
    D_s1 = lambda M: s1 * M + (1 - s1) / 2 * sp.trace(M) * I2

    assert sp.simplify(D_s1(Z_g(rho1)).subs(g, s2 / s1) - pauli_ch(rho1, s1, s2, s2)) == sp.zeros(2, 2)
    assert sp.simplify(pauli_ch(rho1.T, s1, s2, s2) - pauli_ch(rho1, s1, -s2, s2)) == sp.zeros(2, 2)
    print("  [PASS] Axisymmetric factorizations: Lambda_{(s1,s2,s2)} = D_{s1,2} o Z_{s2/s1} and Lambda_{(s1,-s2,s2)} = Lambda_{(s1,s2,s2)} o T.")

    # 2. Theorem 1: Signed-multiplier charpoly of Lambda_{(s2, eps*s3, s1)}^{\otimes 2}(|psi_theta><psi_theta|)
    # Principal axis Z has +s1; transverse axes X, Y have s2 and eps*s3 (eps in {+1, -1}).
    out_hom = (
        sp.kronecker_product(I2, I2)
        + c * s1 * (sp.kronecker_product(Z, I2) + sp.kronecker_product(I2, Z))
        + s1**2 * sp.kronecker_product(Z, Z)
        + s * (s2**2 * sp.kronecker_product(X, X) - (eps * s3) ** 2 * sp.kronecker_product(Y, Y))
    ) / 4
    q1 = (lam - (1 + s1**2) / 4) ** 2 - (4 * c**2 * s1**2 + s**2 * (s2**2 + s3**2) ** 2) / 16
    q2 = (lam - (1 - s1**2) / 4) ** 2 - (s * (s2**2 - s3**2)) ** 2 / 16
    for eps_val in (1, -1):
        cp_hom = sp.expand(out_hom.subs(eps, eps_val).charpoly(lam).as_expr())
        assert sp.expand(cp_hom - q1 * q2) == 0, f"Theorem 1 charpoly failed for eps={eps_val}"
    print("  [PASS] Theorem 1 charpoly: sign eps = sgn(det Lambda) in {+1,-1} squares away; closed-form spectrum exact.")

    # Verify algebraic identity at s = s* for mu_2(s*) > mu_4(s*) and mu_1(s*) > mu_2(s*)
    A_sym, B_sym, C_sym = sp.symbols("A B C", positive=True)
    s_star_sq = C_sym**2 * A_sym / (B_sym * (B_sym + C_sym**2))
    rad_star = sp.simplify(sp.sqrt(A_sym - B_sym * s_star_sq))
    cs_star = sp.simplify(C_sym * sp.sqrt(s_star_sq))
    assert sp.simplify((rad_star + cs_star) ** 2 - A_sym * (1 + C_sym**2 / B_sym)) == 0
    assert sp.simplify((rad_star / cs_star) - B_sym / C_sym**2) == 0
    print("  [PASS] Exact ordering identities: sqrt(A - B s*^2) + C s* = sqrt(A(1 + C^2/B)) and ratio = B/C^2.")

    # 3. Theorem 2: Signed-multiplier charpoly of (D_{s1,2} \otimes Lambda_{(s2, eps*s3, s1)})(|psi_theta><psi_theta|)
    out_het = (
        sp.kronecker_product(I2, I2)
        + c * s1 * (sp.kronecker_product(Z, I2) + sp.kronecker_product(I2, Z))
        + s1**2 * sp.kronecker_product(Z, Z)
        + s * (s1 * s2 * sp.kronecker_product(X, X) - s1 * (eps * s3) * sp.kronecker_product(Y, Y))
    ) / 4
    cp_het = sp.expand(out_het.charpoly(lam).as_expr())
    q1h = (lam - (1 + s1**2) / 4) ** 2 - (4 * c**2 * s1**2 + s**2 * s1**2 * (s2 + eps * s3) ** 2) / 16
    q2h = (lam - (1 - s1**2) / 4) ** 2 - (s * s1 * (s2 - eps * s3)) ** 2 / 16
    assert sp.expand(cp_het - q1h * q2h) == 0
    print("  [PASS] Theorem 2 charpoly: (D_{s1,2} x Lambda_{(s2, eps*s3, s1)}) exact for both eps = +1 and eps = -1.")

    # Exact unitary equivalence for opposite-sign depolarizing: Y D_{-q,2}(rho) Y == Lambda_{(q, -q, q)}(rho)
    q_sym = sp.Symbol("q", real=True)
    D_neg_q = -q_sym * rho1 + (1 + q_sym) / 2 * I2
    assert sp.simplify(Y * D_neg_q * Y - pauli_ch(rho1, q_sym, -q_sym, q_sym)) == sp.zeros(2, 2)
    print("  [PASS] Unitary equivalence: Y D_{-q,2}(rho) Y = Lambda_{(q, -q, q)}(rho) (so eps = -1, s1=s2=s3=q).")

    # 4. Exact Choi & PPT-Choi entanglement-breaking check for Lambda_{(2/5, 2/5, 0)}
    # Choi matrix J = (I x Lambda)(|Phi+><Phi+|) where |Phi+> = (|00> + |11>)/sqrt(2)
    bell = sp.Matrix([1, 0, 0, 1]) / sp.sqrt(2)
    rho_bell = bell * bell.H
    # Apply Lambda_{(2/5, 2/5, 0)} on qubit 2
    p0_eb, px_eb, py_eb, pz_eb = sp.Rational(9, 20), sp.Rational(1, 4), sp.Rational(1, 4), sp.Rational(1, 20)
    J_eb = (
        p0_eb * rho_bell
        + px_eb * sp.kronecker_product(I2, X) * rho_bell * sp.kronecker_product(I2, X)
        + py_eb * sp.kronecker_product(I2, Y) * rho_bell * sp.kronecker_product(I2, Y)
        + pz_eb * sp.kronecker_product(I2, Z) * rho_bell * sp.kronecker_product(I2, Z)
    )
    # Partial transpose on qubit 2 (transpose each 2x2 block)
    J_eb_pt = sp.zeros(4, 4)
    for br in range(2):
        for bc in range(2):
            block = J_eb[2 * br : 2 * br + 2, 2 * bc : 2 * bc + 2]
            J_eb_pt[2 * br : 2 * br + 2, 2 * bc : 2 * bc + 2] = block.T
    eigs_choi = sorted(J_eb.eigenvals().keys())
    eigs_pt = sorted(J_eb_pt.eigenvals().keys())
    assert eigs_choi == [sp.Rational(1, 20), sp.Rational(1, 4), sp.Rational(9, 20)]
    assert eigs_pt == [sp.Rational(1, 20), sp.Rational(1, 4), sp.Rational(9, 20)]
    print("  [PASS] Exact EB certificate for Lambda_{(2/5,2/5,0)}: Choi & PPT-Choi spectra = {1/20, 1/4, 1/4, 9/20} > 0.")

    # 5. 60-digit mpmath.iv certified explicit witnesses (Theorems 1 & 2)
    # Exact SymPy Rationals for CPTP check, converted to 60-dps mpmath.iv for spectral bounds.
    witnesses = [
        ("Lambda_{(2/5, 2/5, 0)}^{x2} [EB]", sp.Rational(2, 5), sp.Rational(2, 5), sp.Rational(0), "hom"),
        ("Lambda_{(3/5, 2/5, 1/5)}^{x2}", sp.Rational(3, 5), sp.Rational(2, 5), sp.Rational(1, 5), "hom"),
        ("Lambda_{(1/2, 1/2, 0)}^{x2}", sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(0), "hom"),
        ("D_{3/5,2} x Lambda_{(3/5, 2/5, 1/5)} [det>0]", sp.Rational(3, 5), sp.Rational(2, 5), sp.Rational(1, 5), "het"),
        ("D_{2/5,2} x Lambda_{(2/5, 1/5, -1/5)} [axisym, det<0]", sp.Rational(2, 5), sp.Rational(1, 5), sp.Rational(-1, 5), "het"),
        ("D_{1/3,2} x D_{-1/3,2} [opposite-sign depol]", sp.Rational(1, 3), sp.Rational(1, 3), sp.Rational(-1, 3), "het"),
    ]
    for name, r1, r2, r3, mode in witnesses:
        # Exact rational CPTP check via Fujiwara-Algoet Pauli probabilities
        p0_ex = (1 + r1 + r2 + r3) / 4
        px_ex = (1 + r1 - r2 - r3) / 4
        py_ex = (1 - r1 + r2 - r3) / 4
        pz_ex = (1 - r1 - r2 + r3) / 4
        assert min(p0_ex, px_ex, py_ex, pz_ex) >= 0, f"Not CPTP: {name}"
        w1 = mp.iv.mpf(r1.p) / mp.iv.mpf(r1.q)
        w2 = mp.iv.mpf(r2.p) / mp.iv.mpf(r2.q)
        w3_signed = mp.iv.mpf(r3.p) / mp.iv.mpf(r3.q)
        prod_s2 = (1 + w1) / 2
        if mode == "hom":
            A = 4 * w1**2
            B = 4 * w1**2 - (w2**2 + w3_signed**2) ** 2
            C = w2**2 - w3_signed**2
            s_star = mp.iv.sqrt(C**2 * A / (B * (B + C**2)))
            rad = mp.iv.sqrt(4 * (1 - s_star**2) * w1**2 + s_star**2 * (w2**2 + w3_signed**2) ** 2)
            gap = s_star * (w2**2 - w3_signed**2)
        else:
            A = 4 * w1**2
            B = 4 * w1**2 - (w1 * (w2 + w3_signed)) ** 2
            C = w1 * (w2 - w3_signed)
            s_star = mp.iv.sqrt(C**2 * A / (B * (B + C**2)))
            rad = mp.iv.sqrt(4 * (1 - s_star**2) * w1**2 + s_star**2 * w1**2 * (w2 + w3_signed) ** 2)
            gap = s_star * w1 * (w2 - w3_signed)
        assert s_star.a > 0 and s_star.b < 1, f"s* not in (0,1) for {name}"
        e1 = (1 + w1**2 + rad) / 4
        e2 = (1 - w1**2 + gap) / 4
        e3 = (1 - w1**2 - gap) / 4
        e4 = (1 + w1**2 - rad) / 4
        assert e1.a > e2.b and e2.a > e3.b and e2.a > e4.b and e4.a >= 0, f"Ordering failed for {name}"
        s2_sum = e1 + e2
        excess = s2_sum - prod_s2
        assert excess.a > 0, f"No certified violation for {name}"
        print(f"  [CERTIFIED mpmath.iv 60-dps] {name}:")
        print(f"    S_2(ent) in [{mp.nstr(s2_sum.a, 20)}, {mp.nstr(s2_sum.b, 20)}] > S_2(prod) = {mp.nstr(prod_s2.a, 15)}")
        print(f"    Certified lower bound on violation: +{mp.nstr(excess.a, 15)}")

    # Exact closed-form check for D_{1/3,2} x D_{-1/3,2}: 1/2 + sqrt(10)/18
    s2_opp_exact = mp.iv.mpf(1) / 2 + mp.iv.sqrt(10) / 18
    excess_opp = s2_opp_exact - mp.iv.mpf(2) / 3
    assert excess_opp.a > 0
    print(f"  [CERTIFIED EXACT] D_{{1/3,2}} x D_{{-1/3,2}}: 1/2 + sqrt(10)/18 - 2/3 >= +{mp.nstr(excess_opp.a, 15)}")

    # 6. Exact n-copy certification for Lambda_{(2/5, 2/5, 0)}^{\otimes n}, n = 2, 3, 4, 5, 10
    w1, w2 = mp.iv.mpf(2) / 5, mp.iv.mpf(2) / 5
    s_star = 1 / mp.iv.sqrt(24)
    rad = mp.iv.sqrt(4 * (mp.iv.mpf(23) / 24) * w1**2 + s_star**2 * w2**4)
    e1 = (1 + w1**2 + rad) / 4
    e2 = (1 - w1**2 + s_star * w2**2) / 4
    a_p = (1 + w1) / 2
    b_p = (1 - w1) / 2
    assert (e2 * a_p).a > (e1 * b_p).b
    for n in [2, 3, 4, 5, 10]:
        s2_ent = (e1 + e2) * (a_p ** (n - 2))
        s2_prod = (a_p**n) + (a_p ** (n - 1)) * b_p
        diff = s2_ent - s2_prod
        assert diff.a > 0
        print(f"  [CERTIFIED n={n:2d}] Lambda_{{(2/5,2/5,0)}}^{{x{n}}} k=2 violation >= +{mp.nstr(diff.a, 12)}")


def verify_theorem_4_symbolic():
    print("\n=== [CERT 2] Symbolic Verification of Theorem 4 (3-Qubit & 5-Qubit Spin-Flip Identities) ===")
    I2, X, Y, Z = pauli_matrices_sym()

    # 1. Exact 3-qubit skew-symmetry and orthogonality <psi | Y^{\otimes 3} | psi^*> = 0
    Y3 = sp.kronecker_product(sp.kronecker_product(Y, Y), Y)
    assert Y3.T == -Y3 and Y3 * Y3 == sp.eye(8)
    a = sp.symbols("a0:8", real=True)
    b = sp.symbols("b0:8", real=True)
    psi = sp.Matrix([a[i] + sp.I * b[i] for i in range(8)])
    inner = sp.simplify((psi.H * (Y3 * psi.conjugate()))[0, 0])
    assert inner == 0
    print("  [PASS] 3-qubit orthogonality: <psi | Y^{x3} | psi^*> == 0 identically for arbitrary complex |psi> in C^8.")

    # 2. Exact 3-qubit Spin-Flip Identity on ALL 64 matrix units of M_8(C)
    def T1_sym_3q(M):
        out = sp.zeros(8, 8)
        for i in range(8):
            a1, b1, c1 = (i >> 2) & 1, (i >> 1) & 1, i & 1
            for j in range(8):
                a2, b2, c2 = (j >> 2) & 1, (j >> 1) & 1, j & 1
                val = sp.Integer(0)
                if a1 == a2:
                    for ap in (0, 1):
                        val += M[(ap << 2) | (b1 << 1) | c1, (ap << 2) | (b2 << 1) | c2]
                if b1 == b2:
                    for bp in (0, 1):
                        val += M[(a1 << 2) | (bp << 1) | c1, (a2 << 2) | (bp << 1) | c2]
                if c1 == c2:
                    for cp in (0, 1):
                        val += M[(a1 << 2) | (b1 << 1) | cp, (a2 << 2) | (b2 << 1) | cp]
                out[i, j] = val
        return out

    I8 = sp.eye(8)
    for r in range(8):
        for c_idx in range(8):
            E = sp.zeros(8, 8)
            E[r, c_idx] = 1
            E_tilde = Y3 * E.T * Y3
            assert T1_sym_3q(E + E_tilde) == sp.trace(E) * I8 + 2 * (E + E_tilde)
    print("  [PASS] 3-qubit spin-flip identity verified on all 64 basis units of M_8(C).")

    # 3. Exact single-qubit negative-q identity: D_{-r, 2}(sigma) == D_{+r, 2}(Y sigma^T Y)
    r_sym = sp.Symbol("r", real=True)
    s00, s01, s10 = sp.symbols("s00 s01 s10")
    sig = sp.Matrix([[s00, s01], [s10, 1 - s00]])
    D_neg = -r_sym * sig + (1 + r_sym) / 2 * I2
    D_pos_tilde = r_sym * (Y * sig.T * Y) + (1 - r_sym) / 2 * I2
    assert sp.simplify(D_neg - D_pos_tilde) == sp.zeros(2, 2)
    print("  [PASS] Single-qubit negative-q identity: D_{-r,2}(sigma) == D_{r,2}(Y sigma^T Y) identically.")

    # 4. Exact 5-qubit skew-symmetry and coupled spin-flip identities!
    # First check single-qubit Pauli conjugation Y P^T Y = (-1)^{wt(P)} P symbolically:
    paulis = [I2, X, Y, Z]
    expected_signs = [1, -1, -1, -1]
    for P, sgn in zip(paulis, expected_signs):
        assert sp.simplify(Y * P.T * Y - sgn * P) == sp.zeros(2, 2)
    # Therefore (Y^{\otimes 5})^T = (-Y)^{\otimes 5} = -Y^{\otimes 5}, so <psi|Y^{\otimes 5}|psi^*> = 0 for all |psi> in C^32!
    # Verify exact Pauli-weight eigenvalues of T_m on all 4^5 = 1024 5-qubit Pauli basis elements:
    for idx_tuple in itertools.product(range(4), repeat=5):
        w = sum(1 for k in idx_tuple if k != 0)
        # Spin-flip eigenvalue (-1)^w: P + P_tilde = (1 + (-1)^w) P
        factor = 1 + ((-1) ** w)
        tr_coeff = 32 if w == 0 else 0  # Tr(P) = 32 if P = I_32 else 0
        # T_m(P) = 2^m * C(5 - w, m) * P
        t1 = (2 * sp.binomial(5 - w, 1)) * factor
        t2 = (4 * sp.binomial(5 - w, 2)) * factor
        t3 = (8 * sp.binomial(5 - w, 3)) * factor
        # Identity 1: 3(T_1(P) + T_1(P~)) + Tr(P) I_32 == (T_2(P) + T_2(P~)) + 6(P + P~)
        # Note Tr(P)*I_32 contributes tr_coeff only when P = I_32 (w == 0), matching factor * 1 on I_32
        assert 3 * t1 + (tr_coeff if w == 0 else 0) == t2 + 6 * factor
        # Identity 2: 2(T_1(P) + T_1(P~)) + 4 Tr(P) I_32 == (T_3(P) + T_3(P~)) + 4(P + P~)
        assert 2 * t1 + (4 * tr_coeff if w == 0 else 0) == t3 + 4 * factor
        # Corollary: 3(T_3(P) + T_3(P~)) == 2(T_2(P) + T_2(P~)) + 10 Tr(P) I_32
        assert 3 * t3 == 2 * t2 + (10 * tr_coeff if w == 0 else 0)
    print("  [PASS] 5-qubit coupled spin-flip identities checked on all 1024 Pauli basis elements of M_32(C) via the Pauli-weight formula.")



def numerical_sanity_5qubit_random():
    """NUMERICAL SANITY CHECK (float64, not a certificate): the 5-qubit identities on random
    complex matrices, computed by direct partial traces without the Pauli-weight formula."""
    print("\n=== [SANITY 1] float64 check of the 5-qubit identities on random matrices ===")
    Y_np = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
    Y5_np = Y_np
    for _ in range(4):
        Y5_np = np.kron(Y5_np, Y_np)
    assert np.max(np.abs(Y5_np.T + Y5_np)) == 0.0

    def T_m_5q_np(M, m):
        # M is 32x32 reshaped as (2,2,2,2,2, 2,2,2,2,2)
        T = M.reshape((2,) * 10)
        out = np.zeros((32, 32), dtype=np.complex128)
        for S in itertools.combinations(range(5), m):
            # Trace out axes in S and tensor back I_2 on those axes
            cur = T.copy()
            # Perform partial trace + re-insert identity by summing over diagonal on S
            # Build einsum or direct index sum
            res = np.zeros_like(T)
            # Sum over all bit assignments for axes in S
            for bits in itertools.product((0, 1), repeat=m):
                sl_src = [slice(None)] * 10
                for ax, bit in zip(S, bits):
                    sl_src[ax] = bit
                    sl_src[ax + 5] = bit
                traced = T[tuple(sl_src)]  # shape (2,)*(10-2m)
                for obits in itertools.product((0, 1), repeat=m):
                    sl_dst = [slice(None)] * 10
                    for ax, obit in zip(S, obits):
                        sl_dst[ax] = obit
                        sl_dst[ax + 5] = obit
                    res[tuple(sl_dst)] += traced
            out += res.reshape(32, 32)
        return out

    rng = np.random.default_rng(20261127)
    for _ in range(5):
        M = rng.standard_normal((32, 32)) + 1j * rng.standard_normal((32, 32))
        M_tilde = Y5_np @ M.T @ Y5_np
        S_M = M + M_tilde
        T1_S = T_m_5q_np(S_M, 1)
        T2_S = T_m_5q_np(S_M, 2)
        T3_S = T_m_5q_np(S_M, 3)
        trM = np.trace(M)
        I32 = np.eye(32, dtype=np.complex128)
        err1 = np.max(np.abs((3 * T1_S + trM * I32) - (T2_S + 6 * S_M)))
        err2 = np.max(np.abs((2 * T1_S + 4 * trM * I32) - (T3_S + 4 * S_M)))
        err3 = np.max(np.abs(3 * T3_S - (2 * T2_S + 10 * trM * I32)))
        assert max(err1, err2, err3) < 1e-12, f"5-qubit matrix check failed: {err1}, {err2}, {err3}"
    print("  [OK] 5-qubit identities on 5 random complex 32x32 matrices (float64, max error < 1e-12).")


def apply_depol_heterogeneous(rho, d1, q1, d2, q2):
    r"""Apply D_{q1, d1} \otimes D_{q2, d2} to a (d1*d2) x (d1*d2) density matrix."""
    c1 = (1.0 - q1) / d1
    c2 = (1.0 - q2) / d2
    T = rho.reshape(d1, d2, d1, d2)
    rho_A = np.einsum("ijlj->il", T)  # d1 x d1
    rho_B = np.einsum("ijil->jl", T)  # d2 x d2
    out = (
        (q1 * q2) * rho
        + (q1 * c2) * np.kron(rho_A, np.eye(d2))
        + (c1 * q2) * np.kron(np.eye(d1), rho_B)
        + (c1 * c2) * np.eye(d1 * d2)
    )
    return out


def product_spectrum_het(d1, q1, d2, q2):
    a1, b1 = q1 + (1.0 - q1) / d1, (1.0 - q1) / d1
    a2, b2 = q2 + (1.0 - q2) / d2, (1.0 - q2) / d2
    e1 = np.array([a1] + [b1] * (d1 - 1))
    e2 = np.array([a2] + [b2] * (d2 - 1))
    return np.sort(np.outer(e1, e2).ravel())[::-1]


def apply_depol_tensor(rho, n, d, q):
    """Apply D_{q, d}^{\\otimes n} to a d^n x d^n density matrix."""
    c = (1.0 - q) / d
    out = rho.reshape((d,) * (2 * n)).copy()
    for site in range(n):
        # Trace out site and replace with c * I_d, while scaling original by q
        traced = np.trace(out, axis1=site, axis2=site + n)
        # Re-insert identity at (site, site + n)
        eye_d = np.eye(d, dtype=np.complex128)
        # Insert two new axes at site and site + n
        # Expand traced to shape with 1s at site and site + n, wait: easier via moveaxis!
        expanded = np.tensordot(traced, eye_d, axes=0)  # new axes at (-2, -1)
        # Move -2 -> site, -1 -> site + n (accounting for shift)
        perm = list(range(2 * n))
        # Current axes of expanded: [0..site-1, site+1..n-1, n..site+n-1, site+n+1..2n-1, new_row, new_col]
        # Build inverse mapping directly:
        src_axes = [a for a in range(2 * n) if a not in (site, site + n)] + [site, site + n]
        # Wait: axis i in expanded corresponds to src_axes[i] in target!
        inv_perm = [0] * (2 * n)
        for pos, target_ax in enumerate(src_axes):
            inv_perm[target_ax] = pos
        term_id = np.transpose(expanded, inv_perm)
        out = q * out + c * term_id
    return out.reshape(d**n, d**n)


def product_spectrum_depol(n, d, q):
    a = q + (1.0 - q) / d
    b = (1.0 - q) / d
    spec = np.array([a] + [b] * (d - 1), dtype=np.float64)
    cur = np.array([1.0], dtype=np.float64)
    for _ in range(n):
        cur = np.outer(cur, spec).ravel()
    return np.sort(cur)[::-1]


def numerical_sanity_theorems_3_and_4():
    """NUMERICAL SANITY CHECKS (float64, random states, tolerance 1e-13). Not certificates."""
    print("\n=== [SANITY 2] float64 randomized tests of Theorems 3 & 4 (not proofs) ===")
    rng = np.random.default_rng(20261127)

    # 1. Theorem 3a: Homogeneous D_{q,d}^{\otimes 2}, d = 2..5, full CPTP q in [-1/(d^2-1), 1]
    for d in [2, 3, 4, 5]:
        qmin = -1.0 / (d * d - 1)
        for q in [qmin, qmin / 2, 0.0, 0.25, 0.5, 0.9]:
            prod_cs = np.cumsum(product_spectrum_depol(2, d, q))
            max_exc = -1e9
            for _ in range(40):
                p = rng.exponential(1.0, d)
                p /= np.sum(p)
                psi = np.zeros(d * d, dtype=np.complex128)
                for i in range(d):
                    psi[i * d + i] = np.sqrt(p[i])
                out = apply_depol_tensor(np.outer(psi, psi.conj()), 2, d, q)
                eigs = np.linalg.eigvalsh(out)[::-1]
                exc = float(np.max(np.cumsum(eigs) - prod_cs))
                if exc > max_exc:
                    max_exc = exc
            assert max_exc < 1e-13, f"Theorem 3a failed at d={d}, q={q}: {max_exc}"
    print("  [OK] Theorem 3 (homogeneous): d=2..5, CPTP q in [-1/(d^2-1), 1]; no Ky Fan excess above 1e-13 (float64).")

    # 2. Theorem 3b: heterogeneous D_{q1,d1} \otimes D_{q2,d2}, positive and same-sign negative (q1, q2).
    het_pairs = [(2, 3), (2, 4), (3, 4), (3, 5)]
    for d1, d2 in het_pairs:
        q1_min = -1.0 / (d1 * d1 - 1)
        q2_min = -1.0 / (d2 * d2 - 1)
        q_configs = [
            (0.2, 0.7),
            (0.85, 0.35),
            (0.0, 0.6),
            (0.0, q2_min),
            (q1_min, q2_min),
            (q1_min * 0.6, q2_min * 0.9),
            (q1_min * 0.2, q2_min * 0.8),
        ]
        d_min = min(d1, d2)
        for q1, q2 in q_configs:
            prod_cs = np.cumsum(product_spectrum_het(d1, q1, d2, q2))
            max_exc = -1e9
            for _ in range(40):
                p = rng.exponential(1.0, d_min)
                p /= np.sum(p)
                psi = np.zeros(d1 * d2, dtype=np.complex128)
                for i in range(d_min):
                    psi[i * d2 + i] = np.sqrt(p[i])
                out = apply_depol_heterogeneous(np.outer(psi, psi.conj()), d1, q1, d2, q2)
                eigs = np.linalg.eigvalsh(out)[::-1]
                exc = float(np.max(np.cumsum(eigs) - prod_cs))
                if exc > max_exc:
                    max_exc = exc
            assert max_exc < 1e-13, f"Theorem 3b failed at ({d1},{d2}), ({q1},{q2}): {max_exc}"
    print("  [OK] Theorem 3 (heterogeneous, q1*q2 >= 0): no Ky Fan excess above 1e-13 in either quadrant (float64).")

    # 3. Theorem 4: D_{q,2}^{\otimes 3}, full CPTP q in [-1/3, 1]
    for q in [-1 / 3, -0.2, -0.05, 0.0, 0.2, 0.5, 0.85, 0.99]:
        prod_cs = np.cumsum(product_spectrum_depol(3, 2, q))
        max_exc = -1e9
        for _ in range(100):
            psi = rng.standard_normal(8) + 1j * rng.standard_normal(8)
            psi /= np.linalg.norm(psi)
            out = apply_depol_tensor(np.outer(psi, psi.conj()), 3, 2, q)
            eigs = np.linalg.eigvalsh(out)[::-1]
            exc = float(np.max(np.cumsum(eigs) - prod_cs))
            if exc > max_exc:
                max_exc = exc
        assert max_exc < 1e-13, f"Theorem 4 failed at q={q}: {max_exc}"
    print("  [OK] Theorem 4 (3-qubit depolarizing): 800 random states, q in [-1/3, 1]; no Ky Fan excess above 1e-13 (float64).")


if __name__ == "__main__":
    # Part A: exact certificates (SymPy exact algebra and 60-digit interval arithmetic).
    verify_theorem_1_and_2_symbolic_and_iv()
    verify_theorem_4_symbolic()
    print("\nEXACT CERTIFICATES PASSED (symbolic algebra and 60-digit interval arithmetic).")
    # Part B: numerical sanity checks (float64). These are NOT certificates and no proof relies on them.
    print("\n" + "-" * 78)
    print("NUMERICAL SANITY CHECKS (float64, random inputs; not certificates, not used in any proof)")
    print("-" * 78)
    numerical_sanity_5qubit_random()
    numerical_sanity_theorems_3_and_4()
    print("\nNumerical sanity checks completed without exceeding their float64 tolerances.")
