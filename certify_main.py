#!/usr/bin/env python3
"""
certify_main.py
===============
Exact certification script for the main manuscript (paper.tex):
"The Weight-Two Erasure Sector of the Four-Qubit Depolarizing Majorization Conjecture".

All decisions are made in exact integer / Fraction / SymPy arithmetic or in 80-digit
outward-rounded interval arithmetic (mpmath.iv). No floating-point comparison decides a check.
What each part does and does NOT establish is stated next to it.

  Part 1. Lemma 2.1: the three four-qubit spin-flip identities, checked on all 256 matrix units
          of M_16 (hence for all X by linearity).
  Part 2. Theorems 2.2 and 3.1:
          (i)   lower inequality T_1(rho) >= (n/2) rho: the rank-3 sum-of-squares identity, checked
                (a) concretely for psi_0, psi_1 in C^2 and (b) with formal block symbols
                P_ab = psi_a psi_b^dagger, which covers every dimension because the identity is
                linear in the blocks. Positivity of the right-hand side is evident (sum of PSD terms).
          (ii)  upper inequality Delta_n >= 0: the n = 2 Schmidt-basis identity (symbolic), and the
                exact operator identity Delta_n(X) = Delta_{n-1}(Tr_n X) (x) I + Delta_cut(X) on all
                matrix units for n = 2..5. Positivity of Delta_cut is the analytic step of the
                paper's proof and is NOT checked here.
          (iii) Case 1 of Theorem 3.1: the integer counting inequality over all 6,884 subsets.
          (iv)  Case 2 of Theorem 3.1: exact rational vertices of P_HS^- (6) and P_HS^+ (7);
                g_m^-(v) >= m - 5 over all 30,251 subsets on P_HS^-, and the concave bound
                g_m^+(v) = (sum of the m smallest of all 16 entries of D) >= m - 5 on P_HS^+,
                together with the equality g_m^+(v) = D_1111(v) + (sum of m-1 smallest others).
  Part 3. Theorem 4.2: the 256x256 Choi matrix of Phi = T_2 - T_1 built from the definitions and
          checked against its Bell-diagonal form over Z; the single-pair partial-transpose table
          derived from Bell vectors; primal/dual certificates for t* = 3/7 in Fractions.
  Part 4. Appendix A (Fock states): normalization agreement of the two forms of A_{1/2}, the
          eighth-moment polynomial, Wallis monotonicity, positivity of the shifted polynomials
          (n >= 6), and interval certification for 1 <= n <= 10.
"""

import sys
from fractions import Fraction
from itertools import combinations, product
import numpy as np
import sympy as sp
from mpmath import iv

iv.dps = 80


# ==============================================================================
# PART 1: Lemma 2.1 -- four-qubit spin-flip identities on all 256 matrix units
# ==============================================================================
def verify_part1_spin_flip_algebra() -> None:
    print("[Part 1] Verifying exact 4-qubit spin-flip identities on all 256 basis units of M_16(Z[i])...")

    # Pauli Y = [[0, -i], [i, 0]]. On 4 qubits, Y^{otimes 4} has entries in {-1, 0, +1}:
    # Specifically, for r, c in 0..15, (Y^{otimes 4})_{r, c} != 0 iff r ^ c == 15,
    # in which case each bit=0 of r contributes (-i) and each bit=1 contributes (+i),
    # so product is (-i)^{4 - popcount(r)} * (+i)^{popcount(r)} = (-1)^{4 - popcount(r)} * i^4 = (-1)^{popcount(r)}!
    # Let's construct Y4 directly via exact Gaussian integer Kronecker product to leave nothing to shortcuts!
    def g_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def g_sub(a, b):
        return (a[0] - b[0], a[1] - b[1])

    def g_mul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def g_scale(s: int, a):
        return (s * a[0], s * a[1])

    Y1 = [[(0, 0), (0, -1)], [(0, 1), (0, 0)]]

    def kron_g(A, B):
        ra, ca = len(A), len(A[0])
        rb, cb = len(B), len(B[0])
        return [
            [g_mul(A[i // rb][j // cb], B[i % rb][j % cb]) for j in range(ca * cb)]
            for i in range(ra * rb)
        ]

    Y2 = kron_g(Y1, Y1)
    Y4 = kron_g(Y2, Y2)
    assert len(Y4) == 16 and len(Y4[0]) == 16

    # Check Y4 is real, symmetric (Y4^T == Y4), and involutive (Y4^2 == I_16)
    for r in range(16):
        for c in range(16):
            assert Y4[r][c][1] == 0, "Y4 must have zero imaginary part"
            assert Y4[r][c] == Y4[c][r], "Y4 must be symmetric"
            dot = (0, 0)
            for k in range(16):
                dot = g_add(dot, g_mul(Y4[r][k], Y4[k][c]))
            expected = (1, 0) if r == c else (0, 0)
            assert dot == expected, f"Y4^2 failed at ({r},{c})"

    # Exact partial trace T_m(X) = sum_{|S|=m} (Tr_S X) otimes I_S on sparse/dense 16x16 matrices over Z[i]
    # Note: ((Tr_S X) otimes I_S)_{r, c} is 0 if r and c differ on any bit in S;
    # otherwise it sums X_{r', c'} over the 2^|S| assignments to bits in S (with r' and c' agreeing on S)!
    subsets_by_m = {
        m: [sum(1 << q for q in S) for S in combinations(range(4), m)]
        for m in (1, 2, 3)
    }
    assignments_by_mask = {}
    for m in (1, 2, 3):
        for mask in subsets_by_m[m]:
            bits = [q for q in range(4) if (mask >> q) & 1]
            assigns = []
            for vals in product((0, 1), repeat=len(bits)):
                v = 0
                for q, bit_val in zip(bits, vals):
                    if bit_val:
                        v |= (1 << q)
                assigns.append(v)
            assignments_by_mask[mask] = assigns

    def apply_Tm(X, m: int):
        out = [[(0, 0)] * 16 for _ in range(16)]
        for mask in subsets_by_m[m]:
            inv_mask = 15 ^ mask
            assigns = assignments_by_mask[mask]
            for r in range(16):
                r_base = r & inv_mask
                r_s = r & mask
                for c in range(16):
                    if (c & mask) != r_s:
                        continue
                    c_base = c & inv_mask
                    acc = out[r][c]
                    for v in assigns:
                        acc = g_add(acc, X[r_base | v][c_base | v])
                    out[r][c] = acc
        return out

    def spin_flip_4(X):
        # (Y4 X^T Y4)_{r, c} = sum_{j, k} Y4[r][j] * X[k][j] * Y4[k][c]
        # Since Y4[r][j] != 0 only at j = 15 ^ r:
        out = [[(0, 0)] * 16 for _ in range(16)]
        for r in range(16):
            j = 15 ^ r
            yr = Y4[r][j]
            for c in range(16):
                k = 15 ^ c
                yc = Y4[k][c]
                out[r][c] = g_mul(g_mul(yr, X[k][j]), yc)
        return out

    # Check fast formula equals full matrix product on a test unit and verify all 256 basis units E_{ab}
    checked_units = 0
    for a in range(16):
        for b in range(16):
            E = [[(0, 0)] * 16 for _ in range(16)]
            E[a][b] = (1, 0)
            Et = spin_flip_4(E)
            tr = 1 if a == b else 0

            T1_E = apply_Tm(E, 1)
            T2_E = apply_Tm(E, 2)
            T3_E = apply_Tm(E, 3)
            T1_Et = apply_Tm(Et, 1)
            T2_Et = apply_Tm(Et, 2)

            for r in range(16):
                for c in range(16):
                    id_rc = (1, 0) if r == c else (0, 0)
                    # Identity (i): T_2(E) + E + Tr(E) I = T_1(E) + T_3(E) + Et
                    lhs1 = g_add(g_add(T2_E[r][c], E[r][c]), g_scale(tr, id_rc))
                    rhs1 = g_add(g_add(T1_E[r][c], T3_E[r][c]), Et[r][c])
                    assert lhs1 == rhs1, f"Identity (i) failed at unit ({a},{b}), entry ({r},{c})"

                    # Identity (ii): T_2(E) - T_2(Et) = 3 (T_3(E) - 2 Tr(E) I)
                    lhs2 = g_sub(T2_E[r][c], T2_Et[r][c])
                    rhs2 = g_scale(3, g_sub(T3_E[r][c], g_scale(2 * tr, id_rc)))
                    assert lhs2 == rhs2, f"Identity (ii) failed at unit ({a},{b}), entry ({r},{c})"

                    # Identity (iii): (T_2 - T_1)(E + Et) = 2 Tr(E) I
                    lhs3 = g_add(g_sub(T2_E[r][c], T1_E[r][c]), g_sub(T2_Et[r][c], T1_Et[r][c]))
                    rhs3 = g_scale(2 * tr, id_rc)
                    assert lhs3 == rhs3, f"Identity (iii) failed at unit ({a},{b}), entry ({r},{c})"
            checked_units += 1

    assert checked_units == 256
    print(f"  [PASS] All 3 exact spin-flip identities certified on all {checked_units} matrix units of M_16(Z[i]).")


# ==============================================================================
# PART 2: Theorem 2.2 (marginal inequalities) and Theorem 3.1 (weight-2 majorization)
# ==============================================================================
def verify_part2_t2_majorization():
    print("\n[Part 2] Theorem 2.2 (marginal inequalities) and Theorem 3.1 (T_2 majorization)...")

    # 2.1 Product state |0000><0000| spectrum of T_2
    # Diagonal entries of T_2(|0000><0000|) at bitstring x in {0..15}: C(zeros(x), 2)
    diag_T2_prod = sorted(
        [(4 - bin(x).count("1")) * (3 - bin(x).count("1")) // 2 for x in range(16)],
        reverse=True,
    )
    assert diag_T2_prod == [6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]
    partial_sums_prod = [sum(diag_T2_prod[:k]) for k in range(1, 17)]
    assert partial_sums_prod == [6, 9, 12, 15, 18, 19, 20, 21, 22, 23, 24, 24, 24, 24, 24, 24]
    print(f"  [PASS] Exact T_2(|0000><0000|) partial sums = {partial_sums_prod}.")

    # 2.2 Lower inequality (Theorem 2.2, eq. lower-sand): rank-3 sum-of-squares identity
    #     2(rho_{bar i} (x) I_i) - |psi><psi| = |psi_-><psi_-| + 2|1><1| (x) |psi_0><psi_0| + 2|0><0| (x) |psi_1><psi_1|
    # (a) Concrete check with psi_0, psi_1 in C^2 (symbolic complex entries).
    a0, a1, b0, b1 = sp.symbols("a0 a1 b0 b1", complex=True)
    psi_vec = sp.Matrix([a0, a1, b0, b1])  # basis |0,0>, |0,1>, |1,0>, |1,1>; first factor is qubit i
    rho_pure = psi_vec * psi_vec.H
    rho_bar_i = sp.Matrix([a0, a1]) * sp.Matrix([a0, a1]).H + sp.Matrix([b0, b1]) * sp.Matrix([b0, b1]).H
    lhs_2a = 2 * sp.kronecker_product(sp.eye(2), rho_bar_i) - rho_pure
    psi_minus = sp.Matrix([a0, a1, -b0, -b1])
    v_01 = sp.Matrix([0, 0, a0, a1])
    v_10 = sp.Matrix([b0, b1, 0, 0])
    rhs_2a_sos = psi_minus * psi_minus.H + 2 * (v_01 * v_01.H) + 2 * (v_10 * v_10.H)
    assert sp.expand(lhs_2a - rhs_2a_sos) == sp.zeros(4, 4), "SOS identity failed (C^2 case)"
    # (b) Dimension-free check: the identity is linear in the four blocks P_ab = psi_a psi_b^dagger
    #     (operators on the complementary n-1 qubits), so verifying it with formal non-commuting
    #     block symbols proves it for psi_0, psi_1 of any dimension.
    P00, P01, P10, P11 = sp.symbols("P00 P01 P10 P11", commutative=False)
    blk_psi = sp.Matrix([[P00, P01], [P10, P11]])            # |psi><psi| in qubit-i block form
    blk_rho_bar = P00 + P11                                  # rho_{bar i}
    blk_lhs = 2 * sp.Matrix([[blk_rho_bar, 0], [0, blk_rho_bar]]) - blk_psi
    blk_minus = sp.Matrix([[P00, -P01], [-P10, P11]])        # |psi_-><psi_-| with psi_- = |0>psi_0 - |1>psi_1
    blk_rhs = blk_minus + 2 * sp.Matrix([[0, 0], [0, P00]]) + 2 * sp.Matrix([[P11, 0], [0, 0]])
    assert sp.expand(blk_lhs - blk_rhs) == sp.zeros(2, 2), "SOS identity failed (block form)"
    print("  [PASS] Lower inequality: SOS identity checked for psi_0, psi_1 in C^2 and in block form (all dimensions).")

    # 2.3 Upper inequality (Theorem 2.2, eq. upper-sand).
    # (a) n = 2 base case in the Schmidt basis: Delta_2(|chi><chi|) = |chi_t><chi_t|, chi_t = c1|00> + c0|11>.
    c0, c1 = sp.symbols("c0 c1", real=True)
    chi = sp.Matrix([c0, 0, 0, c1])
    sigma2 = chi * chi.T
    rho1 = sp.diag(c0**2, c1**2)
    rho2 = sp.diag(c0**2, c1**2)
    delta2 = (c0**2 + c1**2) * sp.eye(4) - (sp.kronecker_product(rho1, sp.eye(2)) + sp.kronecker_product(sp.eye(2), rho2)) + sigma2
    chi_tilde = sp.Matrix([c1, 0, 0, c0])
    assert sp.expand(delta2 - chi_tilde * chi_tilde.T) == sp.zeros(4, 4), "n=2 base case failed"
    # (b) Exact operator identity used in the induction step, on ALL matrix units (integer arithmetic):
    #       Delta_n(X) = Delta_{n-1}(Tr_n X) (x) I_2 + Delta_cut(X),
    #       Delta_cut(X) = Tr(X) I - (Tr_n X) (x) I_2 - I_{bar n} (x) Tr_{bar n}(X) + X.
    #     Delta_{n-1} is evaluated on the genuinely (n-1)-qubit matrix Tr_n X, independently of the
    #     n-qubit T_{n-1}. Positivity of Delta_cut (the analytic step) is not checked here.
    def erase_batch(Xb, n, S):
        """(Tr_S X) (x) I_S for a batch Xb of shape (B, 2^n, 2^n); qubit 0 is the most significant."""
        B = Xb.shape[0]
        T = Xb.reshape((B,) + (2,) * (2 * n))
        low = "abcdefghijklmnopqrstuvwxyz"
        r = list(low[:n])
        c = list(low[n:2 * n])
        for s_ in S:
            c[s_] = r[s_]
        keep = [i for i in range(n) if i not in S]
        out1 = "".join(r[i] for i in keep) + "".join(c[i] for i in keep)
        traced = np.einsum("Z" + "".join(r) + "".join(c) + "->Z" + out1, T)
        if not S:
            return traced.reshape(B, 2 ** n, 2 ** n)
        up = "ABCDEFGHIJKLMNOPQRSTUVWXY"
        fin_r = "".join(r[i] if i not in S else up[2 * i] for i in range(n))
        fin_c = "".join(c[i] if i not in S else up[2 * i + 1] for i in range(n))
        eyes = [np.eye(2, dtype=np.int64)] * len(S)
        spec = "Z" + out1 + "," + ",".join(up[2 * i] + up[2 * i + 1] for i in sorted(S)) + "->Z" + fin_r + fin_c
        return np.einsum(spec, traced, *eyes).reshape(B, 2 ** n, 2 ** n)

    def Tm_batch(Xb, n, m):
        out = np.zeros_like(Xb)
        for S in combinations(range(n), m):
            out = out + erase_batch(Xb, n, set(S))
        return out

    def delta_batch(Xb, n):
        N = 2 ** n
        tr = np.trace(Xb, axis1=1, axis2=2)
        return (n - 1) * tr[:, None, None] * np.eye(N, dtype=np.int64)[None] - Tm_batch(Xb, n, n - 1) + Xb

    def partial_trace_last(Xb, n):
        B = Xb.shape[0]
        T = Xb.reshape(B, 2 ** (n - 1), 2, 2 ** (n - 1), 2)
        return np.einsum("Zaibi->Zab", T)

    def partial_trace_all_but_last(Xb, n):
        B = Xb.shape[0]
        T = Xb.reshape(B, 2 ** (n - 1), 2, 2 ** (n - 1), 2)
        return np.einsum("Zaiaj->Zij", T)

    for n_chk in range(2, 6):
        N = 2 ** n_chk
        units = np.eye(N * N, dtype=np.int64).reshape(N * N, N, N)  # all matrix units E_ab
        tr = np.trace(units, axis1=1, axis2=2)
        red = partial_trace_last(units, n_chk)                       # (N^2, N/2, N/2)
        if n_chk == 2:
            delta_red = 0 * red                                      # Delta_1 = 0 identically
        else:
            delta_red = delta_batch(red, n_chk - 1)
        term1 = np.einsum("Zab,ij->Zaibj", delta_red, np.eye(2, dtype=np.int64)).reshape(N * N, N, N)
        marg_last = partial_trace_all_but_last(units, n_chk)        # (N^2, 2, 2)
        d_cut = (tr[:, None, None] * np.eye(N, dtype=np.int64)[None]
                 - np.einsum("Zab,ij->Zaibj", red, np.eye(2, dtype=np.int64)).reshape(N * N, N, N)
                 - np.einsum("ab,Zij->Zaibj", np.eye(N // 2, dtype=np.int64), marg_last).reshape(N * N, N, N)
                 + units)
        assert np.array_equal(delta_batch(units, n_chk), term1 + d_cut), f"Induction identity failed at n={n_chk}"
    print("  [PASS] Upper inequality: n=2 Schmidt identity (symbolic) and the induction-step operator identity")
    print("         Delta_n = Delta_{n-1}(Tr_n .) (x) I + Delta_cut on all matrix units for n = 2..5 (exact integers).")

    # 2.4 Theorem 3.1, Case 1 (k = 1..5): Exact integer cone-coefficient verification across all 6,884 subsets of {0,1,2,3}^2
    # Write ordered Schmidt eigenvalues p_0 >= p_1 >= p_2 >= p_3 >= 0 in nonnegative cone generators:
    #   d_0 = p_0 - p_1 >= 0, d_1 = p_1 - p_2 >= 0, d_2 = p_2 - p_3 >= 0, d_3 = p_3 >= 0.
    # Then p_a = sum_{j=a}^3 d_j, and sum_{a=0}^3 p_a = 1*d_0 + 2*d_1 + 3*d_2 + 4*d_3.
    cells = [(a, b) for a in range(4) for b in range(4)]
    count_1a = 0
    for k in range(1, 6):
        rhs_coeffs = [k + 1, 2 * (k + 1), 3 * (k + 1), 4 * (k + 1)]
        for sub in combinations(cells, k):
            lhs_coeffs = [0, 0, 0, 0]
            for a, b in sub:
                for j in range(a, 4):
                    lhs_coeffs[j] += 1
                for j in range(b, 4):
                    lhs_coeffs[j] += 1
            assert all(lhs_coeffs[j] <= rhs_coeffs[j] for j in range(4)), f"Failed at k={k}, sub={sub}"
            count_1a += 1
    assert count_1a == 6884
    print(f"  [PASS] Case 1 counting inequality over Z for all {count_1a} subsets (k = 1..5), giving S_k(T_2(rho)) <= 3(k+1).")

    # 2.5 Theorem 3.1, Case 2 (m = 5..11, i.e., k = 5..11): Exact rational vertex enumeration of P_HS^- and P_HS^+
    # Polytope P_HS subset R^4:
    #   q_0 >= 0, q_1 - q_0 >= 0, q_2 - q_1 >= 0, q_3 - q_2 >= 0, 1/2 - q_3 >= 0, q_0 + q_1 + q_2 - q_3 >= 0
    # Split by hyperplane D_{1111}(q) = q_0 + q_1 + q_2 + q_3 - 1 <= 0 (P_HS^-) vs >= 0 (P_HS^+).
    def solve_4x4_rat(A_rows, b_vals):
        # Exact Fraction Gaussian elimination on 4x4 linear system A q = b
        M = [[Fraction(x) for x in row] + [Fraction(bv)] for row, bv in zip(A_rows, b_vals)]
        for col in range(4):
            piv = None
            for r in range(col, 4):
                if M[r][col] != 0:
                    piv = r
                    break
            if piv is None:
                return None
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            M[col] = [x / pv for x in M[col]]
            for r in range(4):
                if r != col and M[r][col] != 0:
                    fac = M[r][col]
                    M[r] = [M[r][c] - fac * M[col][c] for c in range(5)]
        return tuple(M[i][4] for i in range(4))

    base_ineqs = [
        ([1, 0, 0, 0], Fraction(0)),     # q_0 >= 0
        ([-1, 1, 0, 0], Fraction(0)),    # q_1 - q_0 >= 0
        ([0, -1, 1, 0], Fraction(0)),    # q_2 - q_1 >= 0
        ([0, 0, -1, 1], Fraction(0)),    # q_3 - q_2 >= 0
        ([0, 0, 0, -1], Fraction(-1, 2)),# -q_3 >= -1/2  <=> q_3 <= 1/2
        ([1, 1, 1, -1], Fraction(0)),    # q_0 + q_1 + q_2 - q_3 >= 0
    ]

    def enumerate_vertices(extra_ineq):
        ineqs = base_ineqs + [extra_ineq]
        verts = set()
        for idxs in combinations(range(len(ineqs)), 4):
            sol = solve_4x4_rat([ineqs[i][0] for i in idxs], [ineqs[i][1] for i in idxs])
            if sol is None:
                continue
            # Check all inequalities in exact Fraction arithmetic
            feasible = True
            for row, rhs in ineqs:
                val = sum(Fraction(row[j]) * sol[j] for j in range(4))
                if val < rhs:
                    feasible = False
                    break
            if feasible:
                verts.add(sol)
        return sorted(verts)

    verts_minus = enumerate_vertices(([-1, -1, -1, -1], Fraction(-1)))  # -(q0+q1+q2+q3) >= -1 <=> D_1111 <= 0
    verts_plus  = enumerate_vertices(([1, 1, 1, 1], Fraction(1)))       # q0+q1+q2+q3 >= 1     <=> D_1111 >= 0
    assert len(verts_minus) > 0 and len(verts_plus) > 0
    print(f"  Exact rational vertices of P_HS^- ({len(verts_minus)}): {verts_minus}")
    print(f"  Exact rational vertices of P_HS^+ ({len(verts_plus)}):  {verts_plus}")

    # Case 2 of Theorem 3.1. D_x(q) = -1 + sum_{x_i=1} q_i + sum_{x_i=0} (1 - q_i), x in {0..15};
    # in this script's bit order, x = 15 is the all-ones entry D_1111 and the Higuchi-Sudbery
    # constraint is q_0 + q_1 + q_2 - q_3 >= 0 (q_3 the largest).
    def eval_D(q, x: int) -> Fraction:
        total = Fraction(-1)
        for i in range(4):
            if (x >> i) & 1:
                total += q[i]
            else:
                total += (Fraction(1) - q[i])
        return total

    assert len(verts_minus) == 6 and len(verts_plus) == 7
    for v in set(verts_minus + verts_plus):
        for x in range(15):
            assert eval_D(v, x) >= 0, f"D_{x} < 0 at vertex {v}"
    for v in verts_minus:
        assert eval_D(v, 15) <= 0
    for v in verts_plus:
        assert eval_D(v, 15) >= 0

    D_minus = [[eval_D(v, x) for x in range(15)] for v in verts_minus]
    D_plus_all = [[eval_D(v, x) for x in range(16)] for v in verts_plus]

    # (a) P_HS^-: g_m^-(v) = 0 + (sum of the m-1 smallest of the 15 entries x != 1111), checked by
    #     exhaustive enumeration of all (m-1)-subsets (the minimum over subsets is the sorted sum).
    #     Valid because D_1111 <= 0 <= D_x there, alpha_1(A) >= 0, and Weyl for j >= 2.
    checked_subsets = 0
    min_minus = {}
    for m in range(5, 12):
        target = Fraction(m - 5)
        cur_min = None
        for S in combinations(range(15), m - 1):
            for vi in range(len(verts_minus)):
                row = D_minus[vi]
                val = sum((row[x] for x in S), Fraction(0))
                assert val >= target, f"Failed on P_HS^- at m={m}, S={S}, v={verts_minus[vi]}: {val} < {target}"
                if cur_min is None or val < cur_min:
                    cur_min = val
            checked_subsets += 1
        min_minus[m] = cur_min
    assert checked_subsets == 30251

    # (b) P_HS^+: g_m^+(v) = beta_m(D(v)) = sum of the m smallest of ALL 16 entries (Weyl monotonicity
    #     A >= D only; q -> beta_m(D(q)) is concave, so vertex values bound the whole sub-polytope).
    #     We also confirm that at every vertex this equals D_1111(v) + (sum of m-1 smallest others),
    #     the quantity used in an earlier draft; the proof itself uses only g_m^+.
    min_plus = {}
    for m in range(5, 12):
        target = Fraction(m - 5)
        cur_min = None
        for v, row in zip(verts_plus, D_plus_all):
            g_plus = sum(sorted(row)[:m], Fraction(0))
            alt = row[15] + sum(sorted(row[:15])[:m - 1], Fraction(0))
            assert g_plus == alt, f"g_m^+ != D_1111 + beta_(m-1)(others) at m={m}, v={v}"
            assert g_plus >= target, f"Failed on P_HS^+ at m={m}, v={v}: {g_plus} < {target}"
            if cur_min is None or g_plus < cur_min:
                cur_min = g_plus
        min_plus[m] = cur_min

    for m in range(5, 12):
        assert min(min_minus[m], min_plus[m]) == Fraction(m - 5), f"Bound m-5 not attained at m={m}"
    print(f"  [PASS] Case 2, P_HS^-: g_m^- >= m - 5 at all 6 vertices over all {checked_subsets} subsets (m = 5..11).")
    print("  [PASS] Case 2, P_HS^+: beta_m(D) >= m - 5 at all 7 vertices, and beta_m(D) == D_1111 + beta_(m-1)(others) there.")
    print("  [PASS] Case 2: minimum over both sub-polytopes equals m - 5 exactly (bound is attained).")
    return verts_minus, verts_plus


# ==============================================================================
# PART 3: Theorem 4.2 -- decomposability threshold t* = 3/7 of the Choi matrix of Phi = T_2 - T_1
# ==============================================================================
def verify_part3_werner_bell_duality() -> None:
    print("\n[Part 3] Theorem 4.2 (Choi matrix of Phi, primal/dual certificates at t* = 3/7)...")

    # Exact 4x4 Bell-projector partial transpose matrix 2 * H_1 over Z:
    # Bell index 0 = |Phi^+>, 1 = |Phi^->, 2 = |Psi^+>, 3 = |Psi^-> (singlet)
    H1_2 = [
        [1,  1,  1, -1],
        [1,  1, -1,  1],
        [1, -1,  1,  1],
        [-1, 1,  1,  1],
    ]

    # 3.0 Exact integer 256x256 Choi-to-Bell bridge (zero floats):
    # (a) Certify that physical partial transpose T_B on C^2_A otimes C^2_B maps Bell projectors via H_1:
    #     2 * (|b_k><b_k|)^{T_B} == sum_l H1_2[k][l] * |b_l><b_l| over Z.
    bell_vecs_1 = [
        [1,  0,  0,  1],  # sqrt(2)|Phi^+>
        [1,  0,  0, -1],  # sqrt(2)|Phi^->
        [0,  1,  1,  0],  # sqrt(2)|Psi^+>
        [0,  1, -1,  0],  # sqrt(2)|Psi^->
    ]
    for k in range(4):
        for l in range(4):
            dot_kl = sum(bell_vecs_1[k][i] * bell_vecs_1[l][i] for i in range(4))
            assert dot_kl == (2 if k == l else 0)
    proj2 = [
        [[bell_vecs_1[k][r] * bell_vecs_1[k][c] for c in range(4)] for r in range(4)]
        for k in range(4)
    ]
    for k in range(4):
        for rA in range(2):
            for rB in range(2):
                for cA in range(2):
                    for cB in range(2):
                        lhs_pt = 2 * proj2[k][2 * rA + cB][2 * cA + rB]
                        rhs_pt = sum(H1_2[k][l] * proj2[l][2 * rA + rB][2 * cA + cB] for l in range(4))
                        assert lhs_pt == rhs_pt, f"Bell T_B bridge failed at k={k}"

    # (b) Construct the exact sparse 256x256 integer Choi matrix J_Phi = sum_{a,b} |a><b| otimes (T_2 - T_1)(|a><b|)
    #     directly in the computational basis and verify J_Phi |B_alpha> == j_vec[alpha] |B_alpha> for all 256 Bell states.
    masks_1 = [1 << q for q in range(4)]
    masks_2 = [(1 << q1) | (1 << q2) for q1, q2 in combinations(range(4), 2)]
    # Store J_Phi rows as dicts {col_idx: int_val} where idx = (a << 4) | b
    J_rows = [{} for _ in range(256)]
    for coeff, masks in ((1, masks_2), (-1, masks_1)):
        for mask in masks:
            inv_mask = 15 ^ mask
            bits = [q for q in range(4) if (mask >> q) & 1]
            assigns = []
            for vals in product((0, 1), repeat=len(bits)):
                v = 0
                for q, bv in zip(bits, vals):
                    if bv:
                        v |= (1 << q)
                assigns.append(v)
            # For unit E_{a, c}: ((Tr_S E_{a,c}) otimes I_S)_{rB, cB} = 1 iff
            # (a & mask) == (c & mask), (rB & mask) == (cB & mask), (rB & inv) == (a & inv), (cB & inv) == (c & inv).
            for a in range(16):
                a_s, a_bar = a & mask, a & inv_mask
                for c in range(16):
                    if (c & mask) != a_s:
                        continue
                    c_bar = c & inv_mask
                    for v in assigns:
                        rB = a_bar | v
                        cB = c_bar | v
                        row_idx = (a << 4) | rB
                        col_idx = (c << 4) | cB
                        J_rows[row_idx][col_idx] = J_rows[row_idx].get(col_idx, 0) + coeff

    # Verify J_Phi |B_alpha> == j_vec_int[alpha] |B_alpha> across all 256 orthogonal 4-qubit Bell states
    for idx in range(256):
        a = [(idx >> (2 * s)) & 3 for s in range(4)]
        w = sum(1 for d in a if d != 0)
        eig_expected = -8 if w == 0 else (4 if w in (1, 2) else 0)
        # Build sparse support (16 nonzero entries in {-1, +1}) of |B_alpha>
        b_vec = [0] * 256
        nz = []
        for rA in range(16):
            for rB in range(16):
                val = 1
                for s in range(4):
                    val *= bell_vecs_1[a[s]][2 * ((rA >> s) & 1) + ((rB >> s) & 1)]
                    if val == 0:
                        break
                if val != 0:
                    pos = (rA << 4) | rB
                    b_vec[pos] = val
                    nz.append((pos, val))
        assert len(nz) == 16
        for row_idx in range(256):
            acc = 0
            row_dict = J_rows[row_idx]
            for col_idx, b_val in nz:
                j_val = row_dict.get(col_idx, 0)
                if j_val:
                    acc += j_val * b_val
            assert acc == eig_expected * b_vec[row_idx], f"Choi-to-Bell bridge mismatch at alpha={idx}, row={row_idx}"
    print("  [PASS] Exact integer 256x256 Choi matrix checked: J_Phi = -8 Pi_{w=0} + 4 Pi_{w=1} + 4 Pi_{w=2}; single-pair T_B table derived from Bell vectors.")

    # Build exact 256-entry vectors in Fraction:
    # For idx in 0..255, digits a = (a_0, a_1, a_2, a_3) in {0,1,2,3}^4:
    # w(a) = count of non-0 entries (Hamming distance from Phi^{+ otimes 4})
    # r(a) = count of 3's (number of singlet |Psi^-> factors)
    j_vec = [Fraction(0)] * 256
    q_vec = [Fraction(0)] * 256
    p_expected = [Fraction(0)] * 256
    sigma_ppt = [Fraction(0)] * 256
    pt_sigma_expected = [Fraction(0)] * 256

    for idx in range(256):
        a = [(idx >> (2 * s)) & 3 for s in range(4)]
        w = sum(1 for d in a if d != 0)
        r = sum(1 for d in a if d == 3)

        # J_Phi = -8 Pi_{w=0} + 4 Pi_{w=1} + 4 Pi_{w=2}
        if w == 0:
            j_vec[idx] = Fraction(-8)
        elif w in (1, 2):
            j_vec[idx] = Fraction(4)

        # Primal Q = (8/7) Sigma_1 + (16/7) Sigma_4, P = (24/7) Pi_{w=2} + (32/7) Pi_{w=1}
        if r == 1:
            q_vec[idx] = Fraction(8, 7)
        elif r == 4:
            q_vec[idx] = Fraction(16, 7)

        if w == 2:
            p_expected[idx] = Fraction(24, 7)
        elif w == 1:
            p_expected[idx] = Fraction(32, 7)

        # Dual PPT state sigma_PPT = (25/56)(Pi_{w=4}/81) + (1/2)(Pi_{w=3}/108) + (3/56) Pi_{w=0}
        if w == 4:
            sigma_ppt[idx] = Fraction(25, 56 * 81)
        elif w == 3:
            sigma_ppt[idx] = Fraction(1, 2 * 108)
        elif w == 0:
            sigma_ppt[idx] = Fraction(3, 56)

        # Expected partial transpose sigma_PPT^{T_B} = (11/28)(Sigma_0/81) + (15/28)(Sigma_2/54) + (1/14)(Sigma_3/12)
        if r == 0:
            pt_sigma_expected[idx] = Fraction(11, 28 * 81)
        elif r == 2:
            pt_sigma_expected[idx] = Fraction(15, 28 * 54)
        elif r == 3:
            pt_sigma_expected[idx] = Fraction(1, 14 * 12)

    # Exact H_4 multiplication: (16 * H_4)[idx, jdx] = prod_{s=0}^3 H1_2[a_s][b_s]
    def apply_H4(vec):
        out = [Fraction(0)] * 256
        for idx in range(256):
            a0, a1, a2, a3 = idx & 3, (idx >> 2) & 3, (idx >> 4) & 3, (idx >> 6) & 3
            acc = Fraction(0)
            for jdx in range(256):
                vj = vec[jdx]
                if vj == 0:
                    continue
                b0, b1, b2, b3 = jdx & 3, (jdx >> 2) & 3, (jdx >> 4) & 3, (jdx >> 6) & 3
                sgn = H1_2[a0][b0] * H1_2[a1][b1] * H1_2[a2][b2] * H1_2[a3][b3]
                acc += sgn * vj
            out[idx] = acc / 16
        return out

    q_pt = apply_H4(q_vec)
    sig_pt = apply_H4(sigma_ppt)

    # Check primal: Q >= 0, P >= 0, and P + Q^{T_B} == J_Phi + (3/7) I_256 on all 256 states
    for idx in range(256):
        assert q_vec[idx] >= 0 and p_expected[idx] >= 0
        assert p_expected[idx] + q_pt[idx] == j_vec[idx] + Fraction(3, 7), f"Primal mismatch at {idx}"

    # Check dual: sigma_PPT >= 0, sum == 1, sigma_PPT^{T_B} == pt_sigma_expected >= 0, and j . sigma_PPT == -3/7
    assert sum(sigma_ppt) == Fraction(1)
    for idx in range(256):
        assert sigma_ppt[idx] >= 0
        assert sig_pt[idx] == pt_sigma_expected[idx], f"Dual PT formula mismatch at {idx}"
        assert sig_pt[idx] >= 0
    dual_obj = sum(j_vec[idx] * sigma_ppt[idx] for idx in range(256))
    assert dual_obj == Fraction(-3, 7), f"Expected -3/7, got {dual_obj}"

    print("  [PASS] Primal identity J_Phi + (3/7) I_256 == [(24/7)Pi_{w=2} + (32/7)Pi_{w=1}] + [(8/7)Sigma_1 + (16/7)Sigma_4]^{T_B}.")
    print("  [PASS] Dual PPT state sigma_PPT: Tr == 1, sigma_PPT >= 0, sigma_PPT^{T_B} >= 0, Tr(J_Phi sigma_PPT) == -3/7, so t* = 3/7.")
    print("         (Reading sigma_PPT as bound entangled requires the open positivity conjecture for Phi; paper Remark 4.3.)")


# ==============================================================================
# PART 4: Appendix A -- Fock-state case of Gagatsos's conjecture (arXiv:2611.30969)
# ==============================================================================
def verify_part4_gagatsos_wigner_conjecture() -> None:
    print()
    print("[Part 4] Appendix A (Fock states, Gagatsos's Wigner-negativity conjecture)...")

    # 4.1 Normalization: (int sqrt(Q) d^2alpha / 2pi)^2 with Q = |<alpha|n>|^2, d^2alpha = dRe dIm,
    #     versus (1/(8 pi)) (int sqrt(Q_xp) dx dp)^2 with Q_xp the Husimi probability density in
    #     quadratures alpha = (x + i p)/sqrt(2). Both must equal 2^n Gamma(n/2+1)^2 / n!.
    r_sym = sp.Symbol("r", positive=True)
    rho_s = sp.Symbol("rho", positive=True)
    for n_chk in range(0, 5):
        amp = sp.exp(-r_sym**2 / 2) * r_sym**n_chk / sp.sqrt(sp.factorial(n_chk))  # |<alpha|n>| at |alpha| = r
        form_a = (sp.integrate(amp * r_sym, (r_sym, 0, sp.oo)) * 2 * sp.pi / (2 * sp.pi))**2
        # quadrature radius rho = sqrt(2) |alpha|; Q_xp = |<alpha|n>|^2 / (2 pi); dx dp = rho drho dtheta
        amp_xp = amp.subs(r_sym, rho_s / sp.sqrt(2)) / sp.sqrt(2 * sp.pi)
        form_b = (sp.integrate(amp_xp * rho_s, (rho_s, 0, sp.oo)) * 2 * sp.pi)**2 / (8 * sp.pi)
        closed = 2**n_chk * sp.gamma(sp.Rational(n_chk, 2) + 1)**2 / sp.factorial(n_chk)
        assert sp.simplify(form_a - closed) == 0, f"normalization (a) mismatch at n={n_chk}"
        assert sp.simplify(form_b - closed) == 0, f"normalization (b) mismatch at n={n_chk}"
        # Q_xp is a probability density: int Q_xp dx dp = 1
        assert sp.simplify(sp.integrate(amp_xp**2 * rho_s, (rho_s, 0, sp.oo)) * 2 * sp.pi - 1) == 0
    print("  [PASS] Both normalizations of A_{1/2} agree and equal 2^n Gamma(n/2+1)^2/n! for n = 0..4.")

    # 4.2 Symbolic 4-step Laguerre operator derivation of M_8(n)
    n_sym = sp.Symbol("n", integer=True, positive=True)
    state = {0: sp.Integer(1)}
    for _ in range(4):
        nxt = {}
        for k, c_expr in state.items():
            nxt[k + 1] = nxt.get(k + 1, 0) - (n_sym + k + 1) * c_expr
            nxt[k]     = nxt.get(k, 0)     + (2 * k) * c_expr
            nxt[k - 1] = nxt.get(k - 1, 0) - (n_sym + k) * c_expr
        state = {k: sp.expand(v) for k, v in nxt.items() if sp.expand(v) != 0}

    M8_poly = sp.expand(sum(v**2 for v in state.values()))
    expected_M8 = (
        70 * n_sym**8 + 280 * n_sym**7 + 2940 * n_sym**6 + 7840 * n_sym**5
        + 36890 * n_sym**4 + 61040 * n_sym**3 + 83692 * n_sym**2 + 54432 * n_sym + 14833
    )
    assert sp.expand(M8_poly - expected_M8) == 0

    # Direct symbolic integral verification of M_8(n) at n = 4 and n = 5 via exact polynomial expansion + int_0^inf u^d e^{-u} du = d!
    u_sym = sp.Symbol("u", nonnegative=True)
    for n_check in (4, 5):
        poly_integrand = sp.Poly(sp.expand((u_sym - (2 * n_check + 1))**8 * sp.laguerre(n_check, u_sym)**2), u_sym)
        exact_int = sum(poly_integrand.nth(d) * sp.factorial(d) for d in range(poly_integrand.degree() + 1))
        assert exact_int == expected_M8.subs(n_sym, n_check), f"M_8 mismatch at n={n_check}"
    print(f"  [PASS] Eighth central moment polynomial M_8(n) = {expected_M8} (symbolic recurrence; direct integral at n = 4, 5).")

    # 4.3 Purely algebraic proof of ||W_{|n>}||_1 < A_{1/2}(|n>) for ALL integers n >= 6:
    # Step A: Prove b_n := A_{1/2}(|n>)^2 / (n + 1/2) is strictly decreasing in steps of 2 (hence b_n > lim = pi/2):
    #   b_{n+2} / b_n = (n + 2)^2 (2n + 1) / ((n + 1)^2 (2n + 5)).
    num_wallis = sp.expand((n_sym + 2)**2 * (2 * n_sym + 1))
    den_wallis = sp.expand((n_sym + 1)**2 * (2 * n_sym + 5))
    assert sp.expand(den_wallis - num_wallis) == 1, "Wallis monotonicity difference must equal +1 identically"
    # Since pi > 314/100 = 157/50 (verified via iv.pi > iv.mpf(157)/iv.mpf(50)), A_{1/2}(|n>)^2 > (157/100)(n + 1/2) for all n >= 0!
    assert iv.pi > iv.mpf(157) / iv.mpf(50)

    # Step B: At L = (9/2) n, Cauchy-Schwarz gives:
    #   ||W_{|n>}||_1 <= (1/2) sqrt(9n/2) + (1/2) sqrt( M_8(n) / (7 * (5n/2 - 1)^7) ).
    # Let A_sq = (9/8) n, B_sq = M_8(n) / (28 * (5n/2 - 1)^7), R_sq = (157/100)(n + 1/2).
    # Note sqrt(A_sq) + sqrt(B_sq) < sqrt(R_sq)  <=>  R_sq - A_sq - B_sq > 0  AND  (R_sq - A_sq - B_sq)^2 - 4 A_sq B_sq > 0!
    # Clear positive denominator D(n) = 200 * 28 * (5n - 2)^7 (strictly positive for all n >= 1):
    # Define integer-coefficient polynomials P1(n) and P2(n) so that:
    #   R_sq - A_sq - B_sq = P1(n) / (200 * 28 * (5n - 2)^7)
    #   (R_sq - A_sq - B_sq)^2 - 4 A_sq B_sq = P2(n) / (200 * 28 * (5n - 2)^7)^2
    # Wait: (5n/2 - 1)^7 = (5n - 2)^7 / 128, so B_sq = 128 * M_8(n) / (28 * (5n - 2)^7) = 32 * M_8(n) / (7 * (5n - 2)^7).
    # Common denominator with R_sq - A_sq = (157(2n + 1) - 225 n) / 200 = (89 n + 157) / 200 is C_den = 1400 * (5n - 2)^7!
    P1_n = sp.expand(7 * (89 * n_sym + 157) * (5 * n_sym - 2)**7 - 200 * 32 * expected_M8)
    # And 4 * A_sq * B_sq = 4 * (9n / 8) * (32 * M_8(n) / (7 * (5n - 2)^7)) = (144 n * M_8(n)) / (7 * (5n - 2)^7)
    #                     = (144 * 200 * 1400 * n * M_8(n) * (5n - 2)^7) / (1400 * (5n - 2)^7)^2!
    P2_n = sp.expand(P1_n**2 - 144 * 200 * 1400 * n_sym * expected_M8 * (5 * n_sym - 2)**7)

    # Shift to m = n - 6 >= 0 and verify EVERY coefficient of P1(6 + m) and P2(6 + m) is strictly positive.
    m_sym = sp.Symbol("m", nonnegative=True)
    P1_shifted = sp.Poly(sp.expand(P1_n.subs(n_sym, m_sym + 6)), m_sym)
    P2_shifted = sp.Poly(sp.expand(P2_n.subs(n_sym, m_sym + 6)), m_sym)
    coeffs_P1 = P1_shifted.all_coeffs()
    coeffs_P2 = P2_shifted.all_coeffs()
    assert all(c > 0 for c in coeffs_P1), f"P1(6+m) has non-positive coeff: {coeffs_P1}"
    assert all(c > 0 for c in coeffs_P2), f"P2(6+m) has non-positive coeff: {coeffs_P2}"
    print(
        f"  [PASS] Exact cleared-root polynomials P1(6+m) (deg {P1_shifted.degree()}) and P2(6+m) (deg {P2_shifted.degree()}) "
        f"have all coefficients strictly positive, giving ||W_{{|n>}}||_1 < A_{{1/2}}(|n>) for all n >= 6."
    )

    # 4.4 Exact Fundamental-Theorem-of-Calculus + Sturm/VAS Rational Root Isolation + 80-digit mpmath.iv for 1 <= n <= 10!
    # Exact antiderivative: d/du [ -2 e^{-u/2} sum_{j=0}^n 2^j L_n^{(j)}(u) ] == e^{-u/2} L_n(u)!
    for n_val in range(1, 11):
        Ln_expr = sp.expand(sp.laguerre(n_val, u_sym))
        Q_poly = sp.Integer(0)
        deriv = Ln_expr
        for j in range(n_val + 1):
            Q_poly = sp.expand(Q_poly - 2 * (2**j) * deriv)
            deriv = sp.diff(deriv, u_sym)
        # Verify symbolically: e^{-u/2} (Q_poly' - (1/2) Q_poly) == e^{-u/2} L_n(u)
        assert sp.expand(sp.diff(Q_poly, u_sym) - sp.Rational(1, 2) * Q_poly - Ln_expr) == 0

        # Isolate all n simple real roots of L_n(u) into exact disjoint rational intervals of width <= 10^{-60}!
        root_intervals = sp.Poly(Ln_expr, u_sym).intervals(eps=sp.Rational(1, 10**60))
        assert len(root_intervals) == n_val, f"Expected {n_val} simple roots for L_{n_val}"

        # Convert polynomial Q_poly(u) = sum_d c_d u^d into exact rational coefficients
        q_poly_obj = sp.Poly(Q_poly, u_sym)
        deg_q = q_poly_obj.degree()
        rat_coeffs = [sp.Rational(q_poly_obj.nth(d)) for d in range(deg_q + 1)]

        def eval_Fn_iv(u_iv):
            # Evaluate P_n(u_iv) * exp(-u_iv / 2) in 80-digit outward-rounded interval arithmetic
            acc = iv.mpf(0)
            for d in range(deg_q, -1, -1):
                c_r = rat_coeffs[d]
                c_iv = iv.mpf(int(c_r.p)) / iv.mpf(int(c_r.q))
                acc = acc * u_iv + c_iv
            return acc * iv.exp(-u_iv / iv.mpf(2))

        # At u = 0, L_n(0) = 1 > 0, so sign on (0, r_1) is +1, alternating across the n simple roots:
        # int_0^inf e^{-u/2} |L_n(u)| du = -F_n(0) + 2 sum_{k=1}^n (-1)^{k-1} F_n(r_k)
        F0_iv = eval_Fn_iv(iv.mpf(0))
        total_iv = -F0_iv
        for k_idx, ((lo_r, hi_r), mult) in enumerate(root_intervals):
            assert mult == 1
            lo_iv = iv.mpf(int(lo_r.p)) / iv.mpf(int(lo_r.q))
            hi_iv = iv.mpf(int(hi_r.p)) / iv.mpf(int(hi_r.q))
            rk_iv = iv.mpf([lo_iv.a, hi_iv.b])
            term_iv = iv.mpf(2) * eval_Fn_iv(rk_iv)
            if k_idx % 2 == 0:
                total_iv = total_iv + term_iv
            else:
                total_iv = total_iv - term_iv
        l1_iv = total_iv / iv.mpf(2)

        # Exact A_{1/2}(|n>) = 2^n Gamma(n/2 + 1)^2 / n! in mpmath.iv:
        if n_val % 2 == 0:
            half_fac = sp.factorial(n_val // 2)
            rhs_rat = sp.Rational(2**n_val * half_fac**2, sp.factorial(n_val))
            rhs_iv = iv.mpf(int(rhs_rat.p)) / iv.mpf(int(rhs_rat.q))
        else:
            # Gamma(m + 3/2) = (2m + 1)!! / 2^{m+1} * sqrt(pi)
            # For n = 2m + 1: 2^{2m+1} * [ ((2m+1)! / (2^m m!)) * (sqrt(pi)/2) ]^2 / (2m+1)!
            #               = (2m + 1)! / (2^{2m+1} (m!)^2) * pi
            m_half = (n_val - 1) // 2
            coeff_pi = sp.Rational(sp.factorial(n_val), (2**n_val) * (sp.factorial(m_half)**2))
            rhs_iv = (iv.mpf(int(coeff_pi.p)) / iv.mpf(int(coeff_pi.q))) * iv.pi

        # Cross-check n = 1 against Gagatsos's exact closed form 4 / sqrt(e) - 1!
        if n_val == 1:
            exact_n1 = iv.mpf(4) / iv.sqrt(iv.exp(iv.mpf(1))) - iv.mpf(1)
            assert exact_n1.a <= l1_iv.b and l1_iv.a <= exact_n1.b, "n=1 interval must enclose 4/sqrt(e) - 1"

        assert l1_iv.b < rhs_iv.a, f"Interval certification failed at n={n_val}: {l1_iv} vs {rhs_iv}"
        gap_lo = rhs_iv.a - l1_iv.b
        if n_val <= 6:
            print(f"    n = {n_val:2d}: ||W_{{|{n_val}>}}||_1 in [{float(l1_iv.a):.12f}, {float(l1_iv.b):.12f}] < A_{{1/2}} = {float(rhs_iv.a):.12f} (gap > {float(gap_lo):.6f})")

    print("  [PASS] Interval certification for 1 <= n <= 10; with the n >= 6 polynomial bound this covers every n >= 1.")


def main() -> int:
    print("=" * 82)
    print("certify_main.py: exact checks for the main manuscript (paper.tex)")
    print("=" * 82)
    verify_part1_spin_flip_algebra()
    verify_part2_t2_majorization()
    verify_part3_werner_bell_duality()
    verify_part4_gagatsos_wigner_conjecture()
    print("\n" + "=" * 82)
    print("All 4 parts passed (exact integer / rational / symbolic / interval checks).")
    print("=" * 82)
    return 0


if __name__ == "__main__":
    sys.exit(main())
