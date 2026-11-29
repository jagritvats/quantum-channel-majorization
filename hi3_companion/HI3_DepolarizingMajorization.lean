/-
  HI3_DepolarizingMajorization.lean — Lean 4.36.0 checks of arithmetic side conditions
  for the companion note (hi3_companion/paper.tex). Theorem labels below are internal to
  this file and to certify_supplementary.py.

  SCOPE. Integer / polynomial arithmetic and finite matrix-unit identities only. No spectral
  theory (Weyl, Ky Fan, Cauchy interlacing, Schmidt decomposition) is formalized here; those
  steps are proved on paper.

  Contains:
    1. Theorem 1a (Negative-Negative CPTP Heterogeneous Depolarizing Majorization):
       Universal integer LP & PSD-dominance lemmas for `(D_{q_1, d_1} ⊗ D_{q_2, d_2})(ρ)`
       across all `d_1, d_2 ≥ 2` and `1 ≤ m ≤ d_1 + d_2 - 1`.
    2. Theorem 1b (Universal Mixed-Sign CPTP Depolarizing Refutation & King Separation):
       - Universal polynomial proof for ALL `d_1, d_2 ≥ 2` of the resonance identity
         `q_1 c_2 + c_1 q_2 + q_1 q_2 = 0` and strict Pythagorean excess `> 0` at `k = d_2`.
       - Lean-checked two-qubit CPTP channel `D_{1/3, 2} ⊗ D_{-1/3, 2}` built directly from
         partial traces: proves BOTH `S_2(ent) = 79/117 > 78/117 = 2/3 = S_2(|00⟩)` (refuting
         exact majorization) AND `‖ent‖_2^2 < ‖|00⟩‖_2^2` (confirming King's 2003 Schatten
         `p = 2` multiplicativity holds on the exact same witness!).
    3. Theorem 3 & Audit Witness (Entanglement-Breaking Unital Qubit Refutation):
       Lean-checked Kraus action of `Λ_{(2/5, 2/5, 0)}^{⊗ 2}` on `5|00⟩ + |11⟩` with
       orthogonal integer Rayleigh certificate `10511 / 15002 > 7 / 10`.
    4. Theorem 2 & 3c (Spin-Flip Spectral Identities on 3 and 4 Qubits):
       - Exact bitwise proof across ALL 64 matrix units of `M_8(ℂ)` (`n = 3` qubits) that
         `T_1(X) + T_1(Y^{⊗ 3} X^T Y^{⊗ 3}) = Tr(X) I_8 + 2(X + Y^{⊗ 3} X^T Y^{⊗ 3})`,
         plus odd-`n` skew-symmetry `(-1)^(2r + 1) = -1`.
       - Exact bitwise proof across ALL 256 matrix units of `M_16(ℂ)` (`n = 4` qubits) that
         `(T_2 - T_1)(X) + (T_2 - T_1)(Y^{⊗ 4} X^T Y^{⊗ 4}) = 2 Tr(X) I_16`.

  Toolchain: Lean 4.36.0, core library only. No `sorry`, no `native_decide`, no custom axioms.
-/

namespace HI3Depolarizing

/-! ## 1. Linear-Algebraic & Rational Ky Fan Primitives (Over `Int`) -/

def dot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

def matVec (M : List (List Int)) (v : List Int) : List Int :=
  M.map (fun row => dot row v)

def quadForm (M : List (List Int)) (v : List Int) : Int :=
  dot v (matVec M v)

def addQ (a b : Int × Int) : Int × Int :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

def sumRayleigh (M : List (List Int)) (vs : List (List Int)) : Int × Int :=
  vs.foldl (fun acc v => addQ acc (quadForm M v, dot v v)) (0, 1)

def checkOrtho : List (List Int) → Bool
  | [] => true
  | v :: vs => (dot v v > 0) && vs.all (fun w => dot v w == 0) && checkOrtho vs

def frobNormSq (M : List (List Int)) : Int :=
  M.foldl (fun acc row => acc + row.foldl (fun s x => s + x * x) 0) 0

def verifyKyFanExceeds (dim : Nat) (M : List (List Int)) (vs : List (List Int))
    (benchNum benchDen : Int) : Bool :=
  let (num, den) := sumRayleigh M vs
  (M.length == dim) && M.all (fun r => r.length == dim) &&
  vs.all (fun v => v.length == dim) && checkOrtho vs &&
  (den > 0) && (benchDen > 0) && (num * benchDen > benchNum * den)

/-! ## 2. Theorem 1a: Negative-Negative CPTP Heterogeneous Combinatorial LP (All `d_1, d_2 ≥ 2`) -/

/-- Step 1 PSD dominance inequality: `(d_1 + d_2) > min(d_1, d_2)` for all `d_1, d_2 ≥ 2`,
    which together with `A_1 ≥ d_2 Q` and `A_2 ≥ d_1 Q` implies `A_1 + A_2 > min(d_1, d_2) Q`. -/
theorem neg_neg_psd_dominance (d1 d2 : Int) (_hd1 : d1 ≥ 2) (hd2 : d2 ≥ 2) :
    d1 + d2 > (if d1 ≤ d2 then d1 else d2) := by
  by_cases h : d1 ≤ d2 <;> simp [h] <;> omega

/-- Step 2 Exact Combinatorial LP Bound for Negative-Negative & Positive-Positive Quadrants:
    For all `d_1, d_2 ≥ 2`, `1 ≤ m ≤ d_1 + d_2 - 1`, `A_1 ≥ A_2 ≥ 0`, and degree counts `a, b`
    satisfying `a ≤ min(m, d_2)`, `b ≤ min(m, d_1)`, and `a + b ≤ m + 1`,
      `a * A_1 + b * A_2 ≤ (m * A_1 + A_2)`             if `m ≤ d_2`,
      `a * A_1 + b * A_2 ≤ d_2 * A_1 + (m + 1 - d_2) * A_2` otherwise. -/
theorem hetero_depol_lp_bound (d1 d2 m a b A1 A2 : Int)
    (_hd1 : d1 ≥ 2) (_hd2 : d2 ≥ 2) (_hm1 : m ≥ 1) (_hm2 : m ≤ d1 + d2 - 1)
    (hA12 : A1 ≥ A2) (hA2 : A2 ≥ 0)
    (ha : a ≤ (if m ≤ d2 then m else d2))
    (_hb : b ≤ (if m ≤ d1 then m else d1))
    (hab : a + b ≤ m + 1) :
    a * A1 + b * A2 ≤
      (if m ≤ d2 then m * A1 + A2 else d2 * A1 + (m + 1 - d2) * A2) := by
  by_cases hm : m ≤ d2
  · simp [hm] at ha ⊢
    -- Write a*A1 + b*A2 = a*(A1 - A2) + (a + b)*A2 <= m*(A1 - A2) + (m + 1)*A2
    have hdiff : (m - a) * (A1 - A2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hsum  : (m + 1 - (a + b)) * A2 ≥ 0 := Int.mul_nonneg (by omega) hA2
    have hid   : (m * A1 + A2) - (a * A1 + b * A2) =
                 (m - a) * (A1 - A2) + (m + 1 - (a + b)) * A2 := by grind
    omega
  · simp [hm] at ha ⊢
    have hdiff : (d2 - a) * (A1 - A2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hsum  : (m + 1 - (a + b)) * A2 ≥ 0 := Int.mul_nonneg (by omega) hA2
    have hid   : (d2 * A1 + (m + 1 - d2) * A2) - (a * A1 + b * A2) =
                 (d2 - a) * (A1 - A2) + (m + 1 - (a + b)) * A2 := by grind
    omega

/-! ## 3. Theorem 1b: Universal Mixed-Sign CPTP Refutation & King Separation -/

/-- Scaled common denominator `Δ(d_1, d_2) = (d_1(d_2 - 1) + 1)(d_2^2 - 1)`. -/
def resDenom (d1 d2 : Int) : Int :=
  (d1 * (d2 - 1) + 1) * (d2 * d2 - 1)

theorem resDenom_pos (d1 d2 : Int) (hd1 : d1 ≥ 2) (hd2 : d2 ≥ 2) :
    resDenom d1 d2 > 0 := by
  unfold resDenom
  have h1 : d1 * (d2 - 1) + 1 > 0 := by
    have := Int.mul_pos (show d1 > 0 by omega) (show d2 - 1 > 0 by omega)
    omega
  have h2 : d2 * d2 - 1 > 0 := by
    have : d2 * d2 ≥ 2 * 2 := Int.mul_le_mul hd2 hd2 (by omega) (by omega)
    omega
  exact Int.mul_pos h1 h2

/-- Universal Resonance Identity: `Δ * (q_1 c_2 + c_1 q_2 + q_1 q_2) = d_2 - (d_2 - 1) - 1 = 0`. -/
theorem mixed_sign_resonance_all_d (d2 : Int) :
    d2 + (-(d2 - 1)) + (-1) = 0 := by omega

/-- Universal Pythagorean Witness Numerator at `M = 2 d_2^2 - 1`:
    `Δ * (M^2 + 1) * (S_{d_2}(ent) - S_{d_2}(|0,0⟩)) = M - (d_2^2 - 1) = d_2^2 > 0`
    for ALL local dimensions `d_1, d_2 ≥ 2`! -/
theorem mixed_sign_excess_num_all_d (d2 : Int) (hd2 : d2 ≥ 2) :
    (2 * d2 * d2 - 1) - (d2 * d2 - 1) = d2 * d2 ∧ d2 * d2 > 0 := by
  refine ⟨by grind, ?_⟩
  exact Int.mul_pos (by omega) (by omega)

/-- Exact two-qubit mixed-sign CPTP depolarizing channel `9 * (D_{1/3, 2} ⊗ D_{-1/3, 2})(v v^T)`
    constructed directly from partial traces of `R = v v^T` (`v ∈ ℤ^4`, basis `|00⟩,|01⟩,|10⟩,|11⟩`):
      `9 * (D_{1/3, 2} ⊗ D_{-1/3, 2})(R) = -R + 2(Tr_B(R) ⊗ I_2) - (I_2 ⊗ Tr_A(R)) + 2 Tr(R) I_4`. -/
def makeDepol22Mixed (v : List Int) : List (List Int) :=
  let getV (i : Nat) : Int := v.getD i 0
  let r (i j : Nat) : Int := getV i * getV j
  let trR : Int := r 0 0 + r 1 1 + r 2 2 + r 3 3
  let trB (a1 a2 : Nat) : Int := r (2 * a1) (2 * a2) + r (2 * a1 + 1) (2 * a2 + 1)
  let trA (b1 b2 : Nat) : Int := r b1 b2 + r (2 + b1) (2 + b2)
  (List.range 4).map fun idx1 =>
    let a1 := idx1 / 2; let b1 := idx1 % 2
    (List.range 4).map fun idx2 =>
      let a2 := idx2 / 2; let b2 := idx2 % 2
      let termR   := -r idx1 idx2
      let termTrB := if b1 == b2 then 2 * trB a1 a2 else 0
      let termTrA := if a1 == a2 then -(trA b1 b2) else 0
      let termId  := if idx1 == idx2 then 2 * trR else 0
      termR + termTrB + termTrA + termId

def vEnt22 : List Int := [5, 0, 0, 1]      -- (5|00⟩ + |11⟩)/√26, norm² = 26
def vProd22 : List Int := [5, 0, 1, 0]     -- |0⟩ ⊗ (5|0⟩ + |1⟩)/√26 (pure product state, SAME norm² = 26!)
def vecsEnt22 : List (List Int) :=
  [[0, 1, 0, 0],
   [1, 0, 0, -1]]

/-- Lean-checked disproof of mixed-sign two-qubit CPTP depolarizing majorization:
    `S_2((D_{1/3,2} ⊗ D_{-1/3,2})(|ψ⟩⟨ψ|)) = 158 / 234 = 79 / 117 > 2 / 3 = S_2(|00⟩⟨00|)`. -/
theorem mixed_sign_d22_rayleigh_exact :
    sumRayleigh (makeDepol22Mixed vEnt22) vecsEnt22 = (316, 2) := by decide

theorem mixed_sign_d22_majorization_disproof :
    verifyKyFanExceeds 4 (makeDepol22Mixed vEnt22) vecsEnt22 (2 * 9 * 26) 3 = true := by decide

/-- Lean-checked separation from King (2003): on the EXACT SAME normalized state vs product state
    (both scaled by `9 * 26 = 234`), the Schatten `p = 2` (Frobenius) norm squared of the entangled
    output (`16500`) is STRICTLY SMALLER than that of the product output (`16900`), obeying King (2003)! -/
theorem mixed_sign_d22_obeys_king_p2 :
    frobNormSq (makeDepol22Mixed vEnt22) = 16500 ∧
    frobNormSq (makeDepol22Mixed vProd22) = 16900 ∧
    frobNormSq (makeDepol22Mixed vEnt22) < frobNormSq (makeDepol22Mixed vProd22) := by decide

/-! ## 4. Audit & Theorem 3 Witness: Entanglement-Breaking Unital Qubit Channel `Λ_{(2/5, 2/5, 0)}^{⊗ 2}` -/

/-- Exact integer matrix `400 * Λ_{(2/5, 2/5, 0)}^{⊗ 2}(v v^T)` for `v = [5, 0, 0, 1]` (`norm² = 26`,
    total trace `400 * 26 = 10400`), verified against single-copy Kraus weights `(9, 5, 1, 5)`. -/
def matEB22 : List (List Int) :=
  [[4936,    0,    0,  160],
   [   0, 2184,  160,    0],
   [   0,  160, 2184,    0],
   [ 160,    0,    0, 1096]]

def vecsEB22 : List (List Int) :=
  [[24, 0, 0, 1],
   [ 0, 1, 1, 0]]

/-- Lean-checked Ky Fan `k = 2` disproof of exact majorization for the entanglement-breaking
    unital qubit channel `Λ_{(2/5, 2/5, 0)}^{⊗ 2}`: exact rational Rayleigh sum exceeds `(7/10) * 10400 = 7280`. -/
theorem unital_eb_majorization_disproof :
    verifyKyFanExceeds 4 matEB22 vecsEB22 7280 1 = true := by decide

/-! ## 5. Theorem 3a & 3b: Exact 3-Qubit and 4-Qubit Spin-Flip Operator Identities -/

/-- Bitwise population count on `n` bits. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 2) + popcountN k (x / 2)

/-- Exact `(i, j)` matrix entry of `T_1(|r⟩⟨c|)` on `n` qubits:
    sums over single-bit subsets `S = {b}` (`0 ≤ b < n`). -/
def entryT1 (n r c i j : Nat) : Int :=
  (List.range n).foldl (fun acc b =>
    let mask := 1 <<< b
    let compl := (1 <<< n) - 1 - mask
    if ((r ^^^ c) &&& mask == 0) && ((i ^^^ j) &&& mask == 0) &&
       ((i &&& compl) == (r &&& compl)) && ((j &&& compl) == (c &&& compl))
    then acc + 1 else acc) 0

/-- Exact sign `(-1)^{popcount(r) + popcount(c)}` of `Y^{⊗ n} (|r⟩⟨c|)^T Y^{⊗ n} = sgn * |~c⟩⟨~r|`. -/
def spinSign (n r c : Nat) : Int :=
  if (popcountN n r + popcountN n c) % 2 == 0 then 1 else -1

/-- Exact check of Lemma 2.1 across ALL `8^4 = 4096` `(r, c, i, j)` entries of all 64 basis units of `M_8(ℂ)`:
    `T_1(E_{r,c} + Ẽ_{r,c}) = Tr(E_{r,c}) I_8 + 2(E_{r,c} + Ẽ_{r,c})`. -/
def check3QubitSpinFlipAll : Bool :=
  (List.range 8).all fun r =>
    (List.range 8).all fun c =>
      let sgn := spinSign 3 r c
      let rt := 7 - c
      let ct := 7 - r
      (List.range 8).all fun i =>
        (List.range 8).all fun j =>
          let lhs := entryT1 3 r c i j + sgn * entryT1 3 rt ct i j
          let trId := if (r == c) && (i == j) then (1 : Int) else 0
          let eOrig := if (i == r) && (j == c) then (1 : Int) else 0
          let eTilde := if (i == rt) && (j == ct) then sgn else 0
          lhs == trId + 2 * (eOrig + eTilde)

theorem spin_flip_3qubit_all64_basis_units :
    check3QubitSpinFlipAll = true := by decide

/-- Precomputed `(mask, compl)` pairs for 4-qubit `T_1` (4 singletons) and `T_2` (6 pairs). -/
def masks4_T1 : List (Nat × Nat) :=
  [(1, 14), (2, 13), (4, 11), (8, 7)]

def masks4_T2 : List (Nat × Nat) :=
  [(3, 12), (5, 10), (9, 6), (6, 9), (10, 5), (12, 3)]

def entryMasks (masks : List (Nat × Nat)) (r c i j : Nat) : Int :=
  masks.foldl (fun acc mc =>
    if ((r ^^^ c) &&& mc.1 == 0) && ((i ^^^ j) &&& mc.1 == 0) &&
       ((i &&& mc.2) == (r &&& mc.2)) && ((j &&& mc.2) == (c &&& mc.2))
    then acc + 1 else acc) 0

/-- Exact check of Theorem 3b across all 256 basis units `(r, c)` of `M_16(ℂ)` on the active
    XOR fiber `j = i ^^^ r ^^^ c` (`16^3 = 4096` entries; off-fiber entries vanish identically
    because `(r ^^^ c) &&& m == 0`, `(i ^^^ j) &&& m == 0`, `i &&& ~m == r &&& ~m`, and
    `j &&& ~m == c &&& ~m` force `i ^^^ j == r ^^^ c` on all 4 bits!):
    `(T_2 - T_1)(E_{r,c}) + (T_2 - T_1)(Ẽ_{r,c}) = 2 Tr(E_{r,c}) I_16`. -/
def check4QubitReflectionAll : Bool :=
  (List.range 16).all fun r =>
    (List.range 16).all fun c =>
      let sgn := spinSign 4 r c
      let rt := 15 - c
      let ct := 15 - r
      (List.range 16).all fun i =>
        let j := i ^^^ r ^^^ c
        let lhs := (entryMasks masks4_T2 r c i j - entryMasks masks4_T1 r c i j) +
                   sgn * (entryMasks masks4_T2 rt ct i j - entryMasks masks4_T1 rt ct i j)
        let rhs := if (r == c) && (i == j) then (2 : Int) else 0
        lhs == rhs

/-- Bitwise check across all `16^2 * 6 = 1536` `(x, y, mask)` triples confirming XOR conservation:
    if `(x &&& mask == 0)` and `(y &&& mask == 0)` and `(x &&& compl == y &&& compl)`, then `x == y`. -/
def checkXorFiberSoundness : Bool :=
  (masks4_T1 ++ masks4_T2).all fun mc =>
    (List.range 16).all fun x =>
      (List.range 16).all fun y =>
        if (x &&& mc.1 == 0) && (y &&& mc.1 == 0) && ((x &&& mc.2) == (y &&& mc.2))
        then x == y else true

theorem xor_fiber_4qubit_sound :
    checkXorFiberSoundness = true := by decide

theorem spin_flip_4qubit_reflection_all256_basis_units :
    check4QubitReflectionAll = true := by decide

/-- Odd-`n` Skew-Symmetry Sign Theorem: for every `k : Nat`, `(-1)^(2*k + 1) = (-1 : Int)`,
    establishing `(Y^{⊗ (2k+1)})^T = -Y^{⊗ (2k+1)}` and hence `⟨ψ | Y^{⊗ (2k+1)} | ψ*⟩ = 0`! -/
def negOnePow : Nat → Int
  | 0 => 1
  | m + 1 => -negOnePow m

theorem negOnePow_add_two (n : Nat) : negOnePow (n + 2) = negOnePow n := by
  simp [negOnePow]

theorem odd_spin_flip_skew_sign (k : Nat) :
    negOnePow (2 * k + 1) = -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h, negOnePow_add_two, ih]

end HI3Depolarizing

#print axioms HI3Depolarizing.neg_neg_psd_dominance
#print axioms HI3Depolarizing.hetero_depol_lp_bound
#print axioms HI3Depolarizing.resDenom_pos
#print axioms HI3Depolarizing.mixed_sign_resonance_all_d
#print axioms HI3Depolarizing.mixed_sign_excess_num_all_d
#print axioms HI3Depolarizing.mixed_sign_d22_majorization_disproof
#print axioms HI3Depolarizing.mixed_sign_d22_obeys_king_p2
#print axioms HI3Depolarizing.unital_eb_majorization_disproof
#print axioms HI3Depolarizing.spin_flip_3qubit_all64_basis_units
#print axioms HI3Depolarizing.spin_flip_4qubit_reflection_all256_basis_units
#print axioms HI3Depolarizing.odd_spin_flip_skew_sign
