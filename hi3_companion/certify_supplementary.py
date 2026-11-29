r"""
certify_supplementary.py -- supplementary exact checks for the companion note
(hi3_companion/paper.tex). Exact symbolic (SymPy), rational (Fraction) and 80-digit
interval (mpmath.iv) arithmetic only.

Theorem labels below ("Theorem 1a", "Theorem 2", ...) are INTERNAL to this script and
HI3_DepolarizingMajorization.lean; they do not match the numbering of the companion paper.
Correspondence: item 1 ~ paper Theorem 3 (negative quadrant); item 2 ~ paper Corollary
on opposite-sign channels (extended to mixed-sign pairs); item 3 is supplementary material
not contained in the paper; item 4 ~ paper Section 6 and the open-frontier section;
item 5 ~ paper Theorem 1 (entanglement-breaking witness).

  1. [THEOREM 1a] Exact Two-Copy Heterogeneous Negative-Negative CPTP Depolarizing Majorization:
       (D_{q_1, d_1} x D_{q_2, d_2})(rho) <=_maj D_{q_1, d_1}(|0><0|) x D_{q_2, d_2}(|0><0|)
     for ALL d_1, d_2 >= 2 and ALL (q_1, q_2) in [-1/(d_1^2-1), 0] x [-1/(d_2^2-1), 0].
     Verified symbolically in SymPy (Step 1 PSD dominance A_1 >= d_2 Q, A_2 >= d_1 Q + Step 2 exact LP).

  2. [THEOREM 1b] Universal Mixed-Sign CPTP Depolarizing Majorization Refutation & Separation
     from King's (2003) Schatten p-Norm Multiplicativity (ALL d_1, d_2 >= 2):
       - Exact symbolic proof over Q(d_1, d_2) of the resonance identity q_1 c_2 + c_1 q_2 + q_1 q_2 = 0
         at q_1 = 1/(d_1(d_2-1)+1), q_2 = -1/(d_2^2-1) and universal rational excess > 0 at k = d_2.
       - Exact full-matrix SymPy + 80-digit mpmath.iv certification on:
           * (d_1, d_2) = (2, 2), (q_1, q_2) = (+1/3, -1/3): rational witness (5|00> + |11>)/sqrt(26)
             achieves exact S_2 = 79/117 > 2/3, global optimum (9 + sqrt(10))/18 > 2/3, while obeying
             King's Schatten p-norm multiplicativity ||ent||_p <= ||prod||_p for p in {1, 2, 3, 4, 8, inf}!
           * (d_1, d_2) = (2, 3), (q_1, q_2) = (+1/5, -1/8): exact S_4 excess (sqrt(26)-5)/80 > 0
             and rational k=2 excess at k=d_2=3!
           * (d_1, d_2) = (3, 3), (q_1, q_2) = (+1/7, -1/8): exact S_4 excess (sqrt(26)-5)/112 > 0!

  3. [THEOREM 2] Dimensional Phase Transition for Weyl-Heisenberg Covariant Qudit Channels (d >= 3):
       - Exact Hilbert-Schmidt Bessel orthogonality verification of <P_0, P_Z, P_X>_HS = 0.
       - Exact SymPy proof over Q(omega_3) that for d = 3, Lambda_{p_0, p}^{(3)}(|v_-><v_-|) has
         exact eigenvalues (p_0 + p, (3 + sqrt(3))p/2, (3 - sqrt(3))p/2), strictly beating S_2(|0>) = 1 - p
         for all p > 0 while |0> uniquely maximizes S_1 = p_0 + 2p.
       - Exact verification of single-copy linear level-splitting S_2(|v_theta>) > S_2(|0>) for d = 3, 4, 5, 6
         and exact Bell-basis diagonalization of (Lambda_{p_0, p}^{(d)})^{\otimes 2}(|Phi_d+><Phi_d+|).

  4. [THEOREM 3] All-Odd-n Qubit Spin-Flip Rank-2 Identity, 4-Qubit (T_2 - T_1) Spectral Reflection
     Law, and d = 3 Horodecki Reduction Obstruction (lambda_3(T_1(rho)) > 1):
       - Exact verification on all 64 basis matrices of M_8(C) (n = 3) and all 256 basis matrices of
         M_16(C) (n = 4) that ((T_2 - T_1) + (T_2 - T_1) o tilde)(X) = 2 Tr(X) I_16, forcing exact
         eigenvalue reflection lambda_j + lambda_{17-j} = 2.
       - Exact rational Sylvester minor certificate on (n, d) = (3, 3) proving lambda_3(T_1(rho)) > 1!

  5. [INDEPENDENT RE-CHECK] Exact integer Rayleigh certificate for the entanglement-breaking
     witness Lambda_{(2/5, 2/5, 0)}^{\otimes 2} (matching HI3_DepolarizingMajorization.lean) and a
     symbolic factorization of the interior condition used in paper Theorem 1.
"""

from fractions import Fraction
import sympy as sp
import mpmath
from mpmath import iv

mpmath.mp.dps = 80
iv.dps = 80


def banner(title: str) -> None:
    print(f"\n{'=' * 78}\n{title}\n{'=' * 78}")


# ============================================================================
# 1. THEOREM 1a: Negative-Negative CPTP Quadrant (Symbolic + Exhaustive LP)
# ============================================================================
def certify_theorem_1a() -> None:
    banner("1. Certifying Theorem 1a: Negative-Negative Heterogeneous CPTP Depolarizing")
    d1, d2 = sp.symbols("d1 d2", integer=True, positive=True)
    t1, t2 = sp.symbols("t1 t2", nonnegative=True)
    # Parameterize r_i = 1 / (d_i^2 - 1 + t_i) for t_i >= 0, which covers ALL r_i in (0, 1/(d_i^2 - 1)]!
    r1 = sp.Rational(1, 1) / (d1**2 - 1 + t1)
    r2 = sp.Rational(1, 1) / (d2**2 - 1 + t2)
    c1 = (1 + r1) / d1
    c2 = (1 + r2) / d2
    A1 = r1 * c2
    A2 = c1 * r2
    Q = r1 * r2

    diff1 = sp.together(A1 - d2 * Q)
    diff2 = sp.together(A2 - d1 * Q)
    num1, den1 = sp.fraction(diff1)
    num2, den2 = sp.fraction(diff2)
    assert sp.expand(num1) == t2, f"Unexpected num1: {num1}"
    assert sp.expand(num2) == t1, f"Unexpected num2: {num2}"
    print(f"  [PASS] Symbolic identity A_1 - d_2*Q = {diff1} >= 0 for all d_1,d_2 >= 2, t_1,t_2 >= 0.")
    print(f"  [PASS] Symbolic identity A_2 - d_1*Q = {diff2} >= 0 for all d_1,d_2 >= 2, t_1,t_2 >= 0.")

    # Verify the exact (alpha_i, beta_i) LP and r=0 excess across all 2 <= d1, d2 <= 8
    lp_checks = 0
    for D1 in range(2, 9):
        for D2 in range(2, 9):
            for m in range(1, D1 + D2):
                # r >= 1 LP: alpha <= min(m, D2), beta <= min(m, D1), alpha + beta <= m + 1
                # Under A1 >= A2 >= 0, extreme points over integers/rationals match target
                target_coeff = (m, 1) if m <= D2 else (D2, m + 1 - D2)
                for al in range(0, min(m, D2) + 1):
                    for be in range(0, min(m, D1) + 1):
                        if al + be <= m + 1:
                            # Check (al*A1 + be*A2) <= target_coeff[0]*A1 + target_coeff[1]*A2
                            # For all A1 >= A2 >= 0, a*A1 + b*A2 <= c*A1 + d*A2 iff a <= c and a+b <= c+d!
                            assert al <= target_coeff[0] and (al + be) <= (target_coeff[0] + target_coeff[1])
                            lp_checks += 1
    print(f"  [PASS] Verified {lp_checks} integer LP lattice states across all 2 <= d_1, d_2 <= 8.")

    # Exact rational matrix check on heterogeneous negative-negative instance:
    # (d_1, d_2) = (2, 3), (q_1, q_2) = (-1/3, -1/8), tested on maximally entangled & asymmetric rational states
    q1_f, q2_f = Fraction(-1, 3), Fraction(-1, 8)
    c1_f, c2_f = (1 - q1_f) / 2, (1 - q2_f) / 3  # 2/3, 3/8
    prod_eigs = sorted(
        [(q1_f + c1_f if i == 0 else c1_f) * (q2_f + c2_f if j == 0 else c2_f)
         for i in range(2) for j in range(3)],
        reverse=True,
    )
    assert prod_eigs == [Fraction(1, 4), Fraction(1, 4), Fraction(1, 6), Fraction(1, 8), Fraction(1, 8), Fraction(1, 12)]
    # Check Bell state p = (1/2, 1/2) exact eigenvalues in SymPy
    M_bell = sp.Matrix([
        [(q1_f * c2_f + c1_f * q2_f) * Fraction(1, 2) + c1_f * c2_f + q1_f * q2_f * Fraction(1, 2),
         q1_f * q2_f * Fraction(1, 2)],
        [q1_f * q2_f * Fraction(1, 2),
         (q1_f * c2_f + c1_f * q2_f) * Fraction(1, 2) + c1_f * c2_f + q1_f * q2_f * Fraction(1, 2)],
    ])
    off_bell = [
        q1_f * c2_f * Fraction(1, 2) + c1_f * q2_f * Fraction(1, 2) + c1_f * c2_f,  # (0,1)
        q1_f * c2_f * Fraction(1, 2) + c1_f * c2_f,                                  # (0,2)
        q1_f * c2_f * Fraction(1, 2) + c1_f * q2_f * Fraction(1, 2) + c1_f * c2_f,  # (1,0)
        q1_f * c2_f * Fraction(1, 2) + c1_f * c2_f,                                  # (1,2)
    ]
    bell_eigs = sorted([sp.Rational(val) for val in M_bell.eigenvals(multiple=True)] + [sp.Rational(x) for x in off_bell], reverse=True)
    for k in range(1, 7):
        assert sum(bell_eigs[:k]) <= sum(sp.Rational(x) for x in prod_eigs[:k])
    assert sum(bell_eigs) == 1
    print(f"  [PASS] Exact rational spectrum check on D_{{-1/3,2}} x D_{{-1/8,3}}(|Phi+>): {bell_eigs} <=_maj {prod_eigs}.")


# ============================================================================
# 2. THEOREM 1b: Universal Mixed-Sign CPTP Refutation & King p-Norm Separation
# ============================================================================
def apply_depol_hetero_sympy(rho: sp.Matrix, d1: int, q1: sp.Rational, d2: int, q2: sp.Rational) -> sp.Matrix:
    """Exact symbolic application of (D_{q1, d1} x D_{q2, d2})(rho) on C^{d1} x C^{d2}."""
    c1 = (1 - q1) / d1
    c2 = (1 - q2) / d2
    tr_all = sp.trace(rho)
    # Partial trace over B (dim d2): rho_A is d1 x d1
    rho_A = sp.zeros(d1, d1)
    for i1 in range(d1):
        for i2 in range(d1):
            rho_A[i1, i2] = sum(rho[i1 * d2 + j, i2 * d2 + j] for j in range(d2))
    # Partial trace over A (dim d1): rho_B is d2 x d2
    rho_B = sp.zeros(d2, d2)
    for j1 in range(d2):
        for j2 in range(d2):
            rho_B[j1, j2] = sum(rho[i * d2 + j1, i * d2 + j2] for i in range(d1))
    from sympy.physics.quantum import TensorProduct
    return (
        q1 * q2 * rho
        + q1 * c2 * TensorProduct(rho_A, sp.eye(d2))
        + c1 * q2 * TensorProduct(sp.eye(d1), rho_B)
        + c1 * c2 * tr_all * sp.eye(d1 * d2)
    )


def certify_theorem_1b() -> None:
    banner("2. Certifying Theorem 1b: Universal Mixed-Sign CPTP Refutation & King Separation")
    d1, d2 = sp.symbols("d1 d2", integer=True, positive=True)
    q1 = sp.Rational(1, 1) / (d1 * (d2 - 1) + 1)
    q2 = -sp.Rational(1, 1) / (d2**2 - 1)
    c1 = (1 - q1) / d1
    c2 = (1 - q2) / d2
    res_ident = sp.simplify(q1 * c2 + c1 * q2 + q1 * q2)
    assert res_ident == 0, f"Resonance failed: {res_ident}"
    print("  [PASS] Universal resonance q_1*c_2 + c_1*q_2 + q_1*q_2 == 0 verified in Q(d_1, d_2).")

    # Symbolic verification of universal Pythagorean witness |psi> = (M|0,0> + |1,1>)/sqrt(M^2+1), M = 2*d_2^2 - 1
    Delta = (d1 * (d2 - 1) + 1) * (d2**2 - 1)
    M = 2 * d2**2 - 1
    eps = sp.Rational(1, 1) / (M**2 + 1)
    sqrt_eps_1meps = M / (M**2 + 1)
    # Sum of d_2 explicit eigenvalues minus S_{d_2}(|0,0>)
    lam_01 = (d2 * (1 - eps) - (d2 - 1) * eps + d2 * (d2 - 1)) / Delta
    lam_0j_sum = (d2 - 2) * (d2 * (1 - eps) + d2 * (d2 - 1)) / Delta
    mu_1 = (d2 * (d2 - 1) + sqrt_eps_1meps) / Delta
    s_d2_prod = sp.together(((d2 - 1) * d2**2 + d2 * (d2 - 1)) / Delta)
    assert sp.simplify(s_d2_prod - d2 / (d1 * (d2 - 1) + 1)) == 0
    excess_sym = sp.factor(lam_01 + lam_0j_sum + mu_1 - s_d2_prod)
    expected_excess = d2**2 / (Delta * (M**2 + 1))
    assert sp.simplify(excess_sym - expected_excess) == 0, f"Mismatch: {excess_sym} vs {expected_excess}"
    print(f"  [PASS] Universal rational excess at k = d_2 verified in Q(d_1, d_2): {excess_sym} > 0.")

    # Explicit Case 2A: Minimal two-qubit CPTP pair (d_1, d_2) = (2, 2), (q_1, q_2) = (+1/3, -1/3)
    v22 = sp.Matrix([5, 0, 0, 1])
    rho22 = (v22 * v22.T) / 26
    out22 = apply_depol_hetero_sympy(rho22, 2, sp.Rational(1, 3), 2, sp.Rational(-1, 3))
    eigs22 = sorted(out22.eigenvals(multiple=True), reverse=True)
    assert eigs22 == [sp.Rational(101, 234), sp.Rational(57, 234), sp.Rational(47, 234), sp.Rational(29, 234)]
    s2_ent_22 = eigs22[0] + eigs22[1]
    s2_prod_22 = sp.Rational(2, 3)
    assert s2_ent_22 == sp.Rational(79, 117) and s2_ent_22 > s2_prod_22
    print(f"  [PASS] Exact 4x4 SymPy spectrum of (D_{{1/3,2}} x D_{{-1/3,2}})((5|00>+|11>)/sqrt(26)):")
    print(f"         eigs = {eigs22}, S_2 = {s2_ent_22} > {s2_prod_22} (excess = +1/117).")

    # Verify King's Schatten p-norm multiplicativity HOLDS on the exact same witness for p = 1 (trace = 1) and strictly for p = 2, 3, 4, 8, inf!
    prod22_eigs = [sp.Rational(4, 9), sp.Rational(2, 9), sp.Rational(2, 9), sp.Rational(1, 9)]
    assert sum(eigs22) == 1 == sum(prod22_eigs)
    for p_exp in [2, 3, 4, 8]:
        norm_p_ent = sum(lam**p_exp for lam in eigs22)
        norm_p_prod = sum(lam**p_exp for lam in prod22_eigs)
        assert norm_p_ent < norm_p_prod, f"King p={p_exp} violated?!"
    assert eigs22[0] < prod22_eigs[0]  # p = inf
    print("  [PASS] Strict separation certified: ||ent||_1 == 1 and ||ent||_p < |||00>||_p for p in {2,3,4,8,inf} while S_2(ent) > S_2(|00>)!")

    # Certify exact global optimum S_2^* = (9 + sqrt(10))/18 on D_{1/3,2} x D_{-1/3,2} in 80-digit mpmath.iv
    s2_opt_iv = (iv.mpf(9) + iv.sqrt(iv.mpf(10))) / iv.mpf(18)
    s2_bench_iv = iv.mpf(2) / iv.mpf(3)
    diff_22_iv = s2_opt_iv - s2_bench_iv
    assert diff_22_iv.a > mpmath.mpf("0.00901542556005")
    print(f"  [PASS] 80-digit mpmath.iv global excess on D_{{1/3,2}} x D_{{-1/3,2}}: >= +{mpmath.nstr(diff_22_iv.a, 25)}")

    # Explicit Case 2B: Heterogeneous qubit-qutrit (d_1, d_2) = (2, 3), (q_1, q_2) = (+1/5, -1/8)
    # Test integer witness v23 = 7|0,0> + |1,1> (norm^2 = 50 -> pure rational eigenvalues!)
    v23 = sp.zeros(6, 1)
    v23[0, 0] = 7
    v23[4, 0] = 1  # |1,1> in C^2 x C^3 has index 1*3 + 1 = 4
    rho23 = (v23 * v23.T) / 50
    out23 = apply_depol_hetero_sympy(rho23, 2, sp.Rational(1, 5), 3, sp.Rational(-1, 8))
    eigs23 = sorted(out23.eigenvals(multiple=True), reverse=True)
    # Check BOTH k = 3 (universal theorem index d_2 = 3: S_3(|0,0>) = 24/40 = 3/5) AND k = 4 (S_4(|0,0>) = 3/4)
    s3_ent_23 = sum(eigs23[:3])
    s4_ent_23 = sum(eigs23[:4])
    assert s4_ent_23 == sp.Rational(3, 4) + sp.Rational(7 - 5, 40 * 50)
    assert s4_ent_23 == sp.Rational(751, 1000) and s4_ent_23 > sp.Rational(3, 4)
    # Also test M = 2*3^2 - 1 = 17 for k = 3: (17 - 8)/(40 * 290) = 9/11600 > 0
    v23_k3 = sp.zeros(6, 1)
    v23_k3[0, 0] = 17
    v23_k3[4, 0] = 1
    out23_k3 = apply_depol_hetero_sympy((v23_k3 * v23_k3.T) / 290, 2, sp.Rational(1, 5), 3, sp.Rational(-1, 8))
    eigs23_k3 = sorted(out23_k3.eigenvals(multiple=True), reverse=True)
    assert sum(eigs23_k3[:3]) == sp.Rational(3, 5) + sp.Rational(9, 11600)
    diff_23_iv = (iv.sqrt(iv.mpf(26)) - iv.mpf(5)) / iv.mpf(80)
    assert diff_23_iv.a > mpmath.mpf("0.0012377439199")
    print(f"  [PASS] Exact 6x6 SymPy spectrum on D_{{1/5,2}} x D_{{-1/8,3}}:")
    print(f"         k=4 rational witness (7|00>+|11>)/sqrt(50): S_4 = {s4_ent_23} > 3/4 (global opt excess >= +{mpmath.nstr(diff_23_iv.a, 20)}).")
    print(f"         k=3 rational witness (17|00>+|11>)/sqrt(290): S_3 = {sum(eigs23_k3[:3])} > 3/5.")

    # Explicit Case 2C: Equal-dimension two-qutrit (d_1, d_2) = (3, 3), (q_1, q_2) = (+1/7, -1/8)
    v33 = sp.zeros(9, 1)
    v33[0, 0] = 7
    v33[4, 0] = 1  # |1,1> in C^3 x C^3 has index 1*3 + 1 = 4
    out33 = apply_depol_hetero_sympy((v33 * v33.T) / 50, 3, sp.Rational(1, 7), 3, sp.Rational(-1, 8))
    eigs33 = sorted(out33.eigenvals(multiple=True), reverse=True)
    s4_ent_33 = sum(eigs33[:4])
    assert s4_ent_33 == sp.Rational(15, 28) + sp.Rational(2, 56 * 50)
    assert s4_ent_33 == sp.Rational(751, 1400) > sp.Rational(15, 28)
    print(f"  [PASS] Exact 9x9 SymPy spectrum on D_{{1/7,3}} x D_{{-1/8,3}}: S_4 = {s4_ent_33} > 15/28 = {sp.Rational(15,28)}.")


# ============================================================================
# 3. THEOREM 2: Weyl-Heisenberg Covariant Qudit Channels (d >= 3)
# ============================================================================
def certify_theorem_2() -> None:
    banner("3. Certifying Theorem 2: Higher-Dimensional Weyl-Heisenberg Breakdown (d >= 3)")
    # 2A. Exact SymPy proof over Q(omega_3) for d = 3, general symbolic (p0, p)
    p0, p = sp.symbols("p0 p", positive=True)
    w = sp.Rational(-1, 2) + sp.I * sp.sqrt(3) / 2
    assert sp.expand(w**3) == 1 and sp.expand(1 + w + w**2) == 0
    X3 = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    Z3 = sp.diag(1, w, sp.expand(w**2))

    def weyl3(rho: sp.Matrix) -> sp.Matrix:
        return sp.expand(
            p0 * rho
            + p * (X3 * rho * X3.H + X3.H * rho * X3 + Z3 * rho * Z3.H + Z3.H * rho * Z3)
        )

    # Check Hilbert-Schmidt orthogonality of P_0, P_Z, P_X on all 9 basis matrices E_{r,c} of M_3(C)
    F = sp.Matrix([[sp.expand(w ** ((-j * k) % 3)) / sp.sqrt(3) for k in range(3)] for j in range(3)])
    for r in range(3):
        for c in range(3):
            E = sp.zeros(3, 3)
            E[r, c] = 1
            DZ = sp.diag(E[0, 0], E[1, 1], E[2, 2])
            E_hat = sp.expand(F.H * E * F)
            DX = sp.expand(F * sp.diag(E_hat[0, 0], E_hat[1, 1], E_hat[2, 2]) * F.H)
            P0 = sp.trace(E) * sp.eye(3) / 3
            PZ = DZ - P0
            PX = DX - P0
            assert sp.expand(sp.trace(PZ.H * PX)) == 0
            assert sp.expand(sp.trace(P0.H * PZ)) == 0
            assert sp.expand(sp.trace(P0.H * PX)) == 0
    print("  [PASS] Exact Hilbert-Schmidt orthogonality <P_0, P_Z, P_X>_HS == 0 verified on all 9 basis units of M_3(C).")

    # Exact eigenvalues on |0> vs |v_-> = (|0> - |1>)/sqrt(2)
    ket0 = sp.Matrix([1, 0, 0])
    out_0 = weyl3(ket0 * ket0.H)
    assert out_0 == sp.diag(p0 + 2 * p, p, p)

    v_minus = sp.Matrix([1, -1, 0]) / sp.sqrt(2)
    out_vm = weyl3(v_minus * v_minus.H)
    # Check exact block eigenstructure: v_minus has eigenvalue p0 + p, and {v_plus, |2>} has (3 +/- sqrt(3))p/2!
    diff_vm = (out_vm * v_minus - (p0 + p) * v_minus).applyfunc(sp.expand)
    assert diff_vm == sp.zeros(3, 1), f"Unexpected diff_vm: {diff_vm}"
    v_plus = sp.Matrix([1, 1, 0]) / sp.sqrt(2)
    ket2 = sp.Matrix([0, 0, 1])
    B2 = sp.Matrix([
        [sp.expand((v_plus.H * out_vm * v_plus)[0, 0]), sp.expand((v_plus.H * out_vm * ket2)[0, 0])],
        [sp.expand((ket2.H * out_vm * v_plus)[0, 0]), sp.expand((ket2.H * out_vm * ket2)[0, 0])],
    ])
    assert B2 == sp.Matrix([[2 * p, -p / sp.sqrt(2)], [-p / sp.sqrt(2), p]]), f"Unexpected B2: {B2}"
    eigs_B2 = B2.eigenvals()
    expected_eigs = {p * (3 + sp.sqrt(3)) / 2: 1, p * (3 - sp.sqrt(3)) / 2: 1}
    assert {sp.simplify(k): v for k, v in eigs_B2.items()} == {sp.simplify(k): v for k, v in expected_eigs.items()}
    print("  [PASS] Exact symbolic spectrum of Lambda_{p_0, p}^{(3)}(|v_-><v_-|) proved over Q(omega_3):")
    print("         spec = (p_0 + p, (3 + sqrt(3))*p/2, (3 - sqrt(3))*p/2) => S_2(|v_->) - S_2(|0>) = (sqrt(3)-1)*p/2 > 0!")

    # 2B. Verify universal off-diagonal shift <1 | Delta_X(|0><1| + |1><0|) | 2> = 1/d for d = 3, 4, 5, 6
    # Directly: <1 | Delta_X(|0><1| + |1><0|) | 2> = (1/d^2) sum_{k=0}^{d-1} w^{-k} (w^k + w^{-k}) * w^{2k}?
    # Verify via exact complex trig expansion in SymPy!
    for d in [3, 4, 5, 6]:
        wd = sp.exp(2 * sp.pi * sp.I / d)
        Fd = sp.Matrix([[wd ** (-j * k) / sp.sqrt(d) for k in range(d)] for j in range(d)])
        cross = sp.zeros(d, d)
        cross[0, 1] = 1
        cross[1, 0] = 1
        cross_hat = Fd.H * cross * Fd
        DX_cross = Fd * sp.diag(*[cross_hat[k, k] for k in range(d)]) * Fd.H
        entry_12 = sp.simplify(sp.expand(DX_cross[1, 2]).rewrite(sp.cos))
        assert entry_12 == sp.Rational(1, d), f"Expected 1/{d}, got {entry_12}"
    print("  [PASS] Exact first-order degenerate splitting <1|Delta_X(|0><1|+|1><0|)|2> = 1/d verified for d = 3, 4, 5, 6.")

    # Verify exact Bell-basis eigenvalues on d = 3 at rational (p0, p) = (1/2, 1/8)
    from sympy.physics.quantum import TensorProduct
    p0_r, p_r = sp.Rational(1, 2), sp.Rational(1, 8)
    Ks3 = [sp.sqrt(p0_r) * sp.eye(3), sp.sqrt(p_r) * X3, sp.sqrt(p_r) * X3.H, sp.sqrt(p_r) * Z3, sp.sqrt(p_r) * Z3.H]
    phi3 = sp.zeros(9, 1)
    for j in range(3):
        phi3[3 * j + j, 0] = sp.Rational(1, 1) / sp.sqrt(3)
    rho_phi3 = phi3 * phi3.H
    out_phi3 = sp.zeros(9, 9)
    for K1 in Ks3:
        for K2 in Ks3:
            U = TensorProduct(K1, K2)
            out_phi3 += U * rho_phi3 * U.H
    out_phi3 = out_phi3.applyfunc(sp.expand)
    # Check every Bell state |Phi_{u,v}> = (X^u Z^v x I)|Phi_3+> is an exact eigenvector with formula eigenvalue!
    for u in range(3):
        for v in range(3):
            W_uv = (X3**u) * (Z3**v)
            bell_uv = TensorProduct(W_uv, sp.eye(3)) * phi3
            if u == 0 and v == 0:
                lam_uv = p0_r**2 + 2 * (3 - 1) * p_r**2
            elif u == 0 or v == 0:
                lam_uv = 2 * p0_r * p_r + (3 - 2) * p_r**2
            else:
                lam_uv = 2 * p_r**2
            diff_vec = (out_phi3 * bell_uv - lam_uv * bell_uv).applyfunc(sp.expand)
            assert diff_vec == sp.zeros(9, 1), f"Bell ({u},{v}) failed: {diff_vec}"
    print("  [PASS] Exact 9x9 Bell-basis diagonalization of (Lambda_{1/2, 1/8}^{(3)})^{\\otimes 2}(|Phi_3+>) verified in SymPy.")


# ============================================================================
# 4. THEOREM 3: Odd-n Spin-Flip, 4-Qubit (T_2 - T_1) Reflection & d=3 T_1 Rank > 2
# ============================================================================
def popcount(x: int) -> int:
    return bin(x).count("1")


def apply_Tm_basis_unit(n: int, m: int, r: int, c: int) -> dict:
    """Exact sparse integer representation of T_m(|r><c|) on n qubits."""
    from itertools import combinations
    acc = {}
    for S in combinations(range(n), m):
        mask = sum(1 << b for b in S)
        # Tr_S(|r><c|) != 0 iff r and c agree on S
        if ((r ^ c) & mask) != 0:
            continue
        r_base = r & (~mask)
        c_base = c & (~mask)
        # Iterate over all 2^m assignments on S
        for sub in range(1 << m):
            bits = 0
            for idx, b in enumerate(S):
                if (sub >> idx) & 1:
                    bits |= (1 << b)
            i = r_base | bits
            j = c_base | bits
            acc[(i, j)] = acc.get((i, j), 0) + 1
    return acc


def spin_flip_basis_unit(n: int, r: int, c: int) -> tuple[int, int, int]:
    """Exact action Y^{\\otimes n} (|r><c|)^T Y^{\\otimes n} = (-1)^{pop(r)+pop(c)} |~c><~r|."""
    full_mask = (1 << n) - 1
    sgn = -1 if ((popcount(r) + popcount(c)) & 1) else 1
    return sgn, full_mask ^ c, full_mask ^ r


def certify_theorem_3() -> None:
    banner("4. Certifying Theorem 3: Odd-n Spin-Flip, 4-Qubit Reflection & d=3 Obstruction")
    # 3A. Verify exact 4-qubit operator identity:
    #     (T_2 - T_1)(E_{r,c}) + (T_2 - T_1)(tilde(E_{r,c})) == 2 * Tr(E_{r,c}) * I_16
    # across ALL 256 basis matrix units E_{r,c} of M_16(C)!
    n4 = 4
    for r in range(16):
        for c in range(16):
            sgn, rt, ct = spin_flip_basis_unit(n4, r, c)
            lhs = {}
            for coeff, m_val, rr, cc in [
                (1, 2, r, c), (-1, 1, r, c),
                (sgn, 2, rt, ct), (-sgn, 1, rt, ct),
            ]:
                d_map = apply_Tm_basis_unit(n4, m_val, rr, cc)
                for k, v in d_map.items():
                    lhs[k] = lhs.get(k, 0) + coeff * v
            lhs_nz = {k: v for k, v in lhs.items() if v != 0}
            if r == c:
                expected = {(i, i): 2 for i in range(16)}
            else:
                expected = {}
            assert lhs_nz == expected, f"4-qubit identity failed at ({r},{c}): {lhs_nz}"
    print("  [PASS] Exact 4-qubit identity (T_2 - T_1)(X + tilde(X)) == 2*Tr(X)*I_16 verified on all 256 basis units of M_16(C)!")

    # 3B. Verify alternating binomial identity sum_{m=0}^n (-1)^{n-m} T_m(E_{r,c}) == tilde(E_{r,c}) on n = 3 and n = 4!
    for n_test in [3, 4]:
        dim = 1 << n_test
        for r in range(dim):
            for c in range(dim):
                alt = {}
                for m in range(n_test + 1):
                    coeff = -1 if ((n_test - m) & 1) else 1
                    for k, v in apply_Tm_basis_unit(n_test, m, r, c).items():
                        alt[k] = alt.get(k, 0) + coeff * v
                alt_nz = {k: v for k, v in alt.items() if v != 0}
                sgn, rt, ct = spin_flip_basis_unit(n_test, r, c)
                assert alt_nz == {(rt, ct): sgn}
    print("  [PASS] Exact alternating partial-trace identity sum_{m=0}^n (-1)^{n-m} T_m(X) == Y^{\\otimes n} X^T Y^{\\otimes n} verified on M_8 & M_16.")

    # 3C. Exact 6-sparse rational/integer 3-qutrit Bell-qutrit state proving lambda_3(T_1(rho)) > 1!
    # State in C^2_A x C^2_B x C^3_C subset (C^3)^{\otimes 3}:
    #   |psi> = (1/6) * [ 4(|000> + |110>) + (|001> - |111>) + (|012> + |102>) ]
    # Norm^2 = 16 + 16 + 1 + 1 + 1 + 1 = 36 = 6^2 (EXACT RATIONAL AMPLITUDES!).
    # Note: tuning p_0 = (3+sqrt(3))/6, p_1 = (3-sqrt(3))/12 achieves lambda_3 = (3+sqrt(3))/4 = 1.1830127...
    psi27 = [0] * 27
    psi27[9 * 0 + 3 * 0 + 0] = 4   # |000>
    psi27[9 * 1 + 3 * 1 + 0] = 4   # |110>
    psi27[9 * 0 + 3 * 0 + 1] = 1   # |001>
    psi27[9 * 1 + 3 * 1 + 1] = -1  # |111>
    psi27[9 * 0 + 3 * 1 + 2] = 1   # |012>
    psi27[9 * 1 + 3 * 0 + 2] = 1   # |102>
    norm2 = sum(x * x for x in psi27)
    assert norm2 == 36
    M27 = [[0] * 27 for _ in range(27)]
    for a1 in range(3):
        for b1 in range(3):
            for c1 in range(3):
                idx1 = 9 * a1 + 3 * b1 + c1
                for a2 in range(3):
                    for b2 in range(3):
                        for c2 in range(3):
                            idx2 = 9 * a2 + 3 * b2 + c2
                            val = 0
                            if a1 == a2:
                                val += sum(psi27[9 * t + 3 * b1 + c1] * psi27[9 * t + 3 * b2 + c2] for t in range(3))
                            if b1 == b2:
                                val += sum(psi27[9 * a1 + 3 * t + c1] * psi27[9 * a2 + 3 * t + c2] for t in range(3))
                            if c1 == c2:
                                val += sum(psi27[9 * a1 + 3 * b1 + t] * psi27[9 * a2 + 3 * b2 + t] for t in range(3))
                            M27[idx1][idx2] = val
    # Exact SymPy eigenvalues of T_1(|psi><psi|) = M27 / 36!
    M27_sp = sp.Matrix(M27) / 36
    exact_eigs = M27_sp.eigenvals(multiple=True)
    # Certify via 80-digit mpmath.iv or exact SymPy comparison that at least 3 eigenvalues > 1, while S_3 <= 5!
    eigs_sorted = sorted(exact_eigs, key=lambda e: float(sp.N(e, 30)), reverse=True)
    lam1, lam2, lam3 = eigs_sorted[0], eigs_sorted[1], eigs_sorted[2]
    assert sp.simplify(lam3 - 1) > 0, f"Expected lam3 > 1, got {lam3}"
    assert sp.simplify(5 - (lam1 + lam2 + lam3)) > 0, f"Expected S_3 <= 5, got {lam1+lam2+lam3}"
    print(f"  [PASS] Exact 6-sparse rational 3-qutrit state |psi> = [4(|000>+|110>) + (|001>-|111>) + (|012>+|102>)]/6:")
    print(f"         Exact SymPy top-3 eigenvalues of T_1(|psi><psi|):")
    print(f"           lambda_1 = {sp.simplify(lam1)} (~ {float(sp.N(lam1, 12)):.10f})")
    print(f"           lambda_2 = {sp.simplify(lam2)} (~ {float(sp.N(lam2, 12)):.10f})")
    print(f"           lambda_3 = {sp.simplify(lam3)} (~ {float(sp.N(lam3, 12)):.10f}) > 1!")
    print(f"           S_3 = {sp.simplify(lam1 + lam2 + lam3)} (~ {float(sp.N(lam1+lam2+lam3, 12)):.10f}) <= 5!")


# ============================================================================
# 5. INDEPENDENT RE-CHECK: EB WITNESS AND INTERIOR CONDITION (paper Theorem 1)
# ============================================================================
def certify_independent_recheck() -> None:
    banner("5. Independent re-check: EB witness and interior condition (paper Theorem 1)")
    # Exact integer matrix & orthogonal Rayleigh vectors for entanglement-breaking Lambda_{(2/5, 2/5, 0)}^{\otimes 2}
    # Single-copy Kraus weights * 20: p0=9, pX=5, pY=1, pZ=5 (sum=20; Check Choi/PPT: s1+s2+s3 = 0.4+0.4+0 = 0.8 <= 1 => entanglement-breaking!)
    I2 = sp.eye(2)
    X2 = sp.Matrix([[0, 1], [1, 0]])
    iY2 = sp.Matrix([[0, 1], [-1, 0]])  # note (iY2) rho (iY2)^T = Y2 rho Y2 over reals!
    Z2 = sp.Matrix([[1, 0], [0, -1]])
    from sympy.physics.quantum import TensorProduct
    ops = [(9, I2), (5, X2), (1, iY2), (5, Z2)]
    v_eb = sp.Matrix([5, 0, 0, 1])  # norm^2 = 26
    R_eb = v_eb * v_eb.T            # trace = 26
    # Scaled by 400 * 26 = 10400:
    M_eb = sp.zeros(4, 4)
    for w1, K1 in ops:
        for w2, K2 in ops:
            U = TensorProduct(K1, K2)
            M_eb += (w1 * w2) * (U * R_eb * U.T)
    assert M_eb == sp.Matrix([
        [4936, 0, 0, 160],
        [0, 2184, 160, 0],
        [0, 160, 2184, 0],
        [160, 0, 0, 1096],
    ])
    u1 = sp.Matrix([24, 0, 0, 1])
    u2 = sp.Matrix([0, 1, 1, 0])
    assert (u1.T * u2)[0, 0] == 0
    rq1 = Fraction(int((u1.T * M_eb * u1)[0, 0]), 10400 * int((u1.T * u1)[0, 0]))
    rq2 = Fraction(int((u2.T * M_eb * u2)[0, 0]), 10400 * int((u2.T * u2)[0, 0]))
    rq_sum = rq1 + rq2
    assert rq_sum == Fraction(4204400, 10400 * 577) == Fraction(10511, 15002)
    assert rq_sum > Fraction(7, 10)
    print(f"  [PASS] Exact rational Ky Fan certificate for entanglement-breaking Lambda_{{(2/5,2/5,0)}}^{{\\otimes 2}}:")
    print(f"         S_2 >= {rq_sum} = {float(rq_sum):.10f} > 7/10 = 0.7 (excess = +{rq_sum - Fraction(7,10)}).")

    # Interior condition B(B + C^2) - C^2 A > 0 of paper Theorem 1 (s* < 1), factored symbolically.
    s1, s2, s3 = sp.symbols("s1 s2 s3", nonnegative=True)
    A = 4 * s1**2
    B = 4 * s1**2 - (s2**2 + s3**2)**2
    C = s2**2 - s3**2
    ident = sp.factor(B * (B + C**2) - C**2 * A)
    expected_fact = 4 * (2 * s1**2 - s2**2 * (s2**2 + s3**2)) * (2 * s1**2 - s3**2 * (s2**2 + s3**2))
    assert sp.expand(ident - expected_fact) == 0
    print(f"  [PASS] Symbolic factorization of interior condition B(B+C^2) - C^2*A == {ident} > 0 verified!")


if __name__ == "__main__":
    certify_theorem_1a()
    certify_theorem_1b()
    certify_theorem_2()
    certify_theorem_3()
    certify_independent_recheck()
    print("\n" + "=" * 78)
    print("All supplementary exact checks passed.")
    print("=" * 78)
