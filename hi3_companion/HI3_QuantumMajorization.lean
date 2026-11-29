/-
  HI3_QuantumMajorization.lean — Lean 4.36.0 checks for the companion note
  (hi3_companion/paper.tex): the linear 3-qubit spin-flip identity (Lemma 6.1(1)) and
  cleared-root integer inequalities for the explicit counterexamples.

  SCOPE. Only the linear operator identity of Lemma 6.1(1) and integer arithmetic are checked.
  The spectral statement Lemma 6.1(2), the Weyl-inequality argument of Theorem 6.2 and every
  other spectral step are proved on paper, not in Lean.

  Contains:
    1. Exact Gaussian integers `GaussInt = Z[i]`, Pauli matrix `Y = [[0, -i], [i, 0]]`,
       3-qubit tensor power `Y3 = Y ⊗ Y ⊗ Y ∈ M_8(Z[i])`, skew-symmetry `Y3^T = -Y3`,
       involution `Y3^2 = I_8`, and the exact weight-1 partial-trace operator
       `T_1(X) = ∑_{q ∈ {0,1,2}} Tr_q(X) ⊗ I_q`.
    2. **Lemma 6.1 (Exact 3-Qubit Spin-Flip Spectral Identity):**
         - Verified via pure kernel `decide` (zero `native_decide`!) across ALL 64 matrix
           units `E_{ab}` (`a, b : Fin 8`) in `M_8(Z[i])` AND `M_8(Z)`:
             `T_1(E_{ab}) + T_1(Y^{⊗3} E_{ab}^T Y^{⊗3}) = Tr(E_{ab}) I_8 + 2 (E_{ab} + Y^{⊗3} E_{ab}^T Y^{⊗3})`.
         - Lifted by exact linearity to EVERY matrix `X : Fin 8 → Fin 8 → GaussInt`!
    3. **Exact Closed-Form Refutation Inequalities (Cleared of Square Roots into Exact Integer/Rational Arithmetic):**
         - **Unital Qubit Entanglement-Breaking Refutation (`Λ_{(2/5, 2/5, 0)}`):**
           Fujiwara–Algoet CPTP (`p = (9/20, 1/4, 1/4, 1/20) > 0`), Choi PPT / EB positivity
           (`s_1 + s_2 + s_3 = 4/5 < 1` and `J^{T_B}` eigenvalues all `> 0`), exact radicand
           derivation `1 + C^2/B = 25/24`, and exact cleared-root strict inequalities
           `1/(2√6) > 1/5` (`25 > 24`) and `(1/2 + 1/(2√6))^2 > (7/10)^2` (`590 > 588`).
         - **Opposite-Sign Depolarizing Refutation (`D_{q,2} ⊗ D_{-q,2}`):**
           For ALL rational `q = p/d > 0` (`p, d : Int`, `p > 0`, `d > 0`), exact cleared-root
           inequality `(q/2)^2 (1 + q^2) > (q/2)^2` (`p^2 (d^2 + p^2) > p^2 d^2`), CPTP range
           `q ≤ 1/3`, and exact CPTP-boundary witness at `q = 1/3`: `(√10/18)^2 > (1/6)^2` (`10 > 9`).
         - **Single-Channel Induction Refutation (`D_{3/5,2} ⊗ Λ_{(3/5, 2/5, 1/5)}`):**
           Fujiwara–Algoet CPTP (`p = (11/20, 1/4, 3/20, 1/20) > 0`), exact radicand derivation
           `1 + (s_2 - s_3)^2 / (4 - (s_2 + s_3)^2) = 92/91`, and exact cleared-root strict
           inequality `((3/10)√(92/91))^2 > (3/10)^2` (`92 > 91`), plus the general Theorem 1
           strict positivity `B > C^2 > 0` over all rationals!

  No `sorry`, no `native_decide`, no custom axioms; Lean 4 core library only.
-/

namespace QuantumMajorization

/-! ## 1. Exact Gaussian Integers `Z[i]` and 3-Qubit Matrix Algebra `M_8(Z[i])` -/

/-- Exact Gaussian integers `re + im * i`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def ofInt (n : Int) : GaussInt := ⟨n, 0⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Add GaussInt := ⟨add⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩

theorem add_def (a b : GaussInt) : a + b = ⟨a.re + b.re, a.im + b.im⟩ := rfl
theorem mul_def (a b : GaussInt) : a * b = ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩ := rfl

theorem add_assoc (a b c : GaussInt) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  simp only [add_def]
  congr 1 <;> omega

theorem add_comm (a b : GaussInt) : a + b = b + a := by
  cases a; cases b
  simp only [add_def]
  congr 1 <;> omega

theorem zero_add (a : GaussInt) : zero + a = a := by
  cases a
  simp only [add_def, zero]
  congr 1 <;> omega

theorem add_zero (a : GaussInt) : a + zero = a := by
  cases a
  simp only [add_def, zero]
  congr 1 <;> omega

theorem mul_zero (a : GaussInt) : a * zero = zero := by
  cases a
  simp only [mul_def, zero]
  congr 1 <;> omega

theorem zero_mul (a : GaussInt) : zero * a = zero := by
  cases a
  simp only [mul_def, zero]
  congr 1 <;> omega

theorem one_mul (a : GaussInt) : one * a = a := by
  cases a
  simp only [mul_def, one]
  congr 1 <;> omega

theorem mul_one (a : GaussInt) : a * one = a := by
  cases a
  simp only [mul_def, one]
  congr 1 <;> omega

theorem mul_add (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  cases a; cases b; cases c
  simp only [mul_def, add_def]
  congr 1
  · rw [Int.mul_add, Int.mul_add]; omega
  · rw [Int.mul_add, Int.mul_add]; omega

theorem add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  cases a; cases b; cases c
  simp only [mul_def, add_def]
  congr 1
  · rw [Int.add_mul, Int.add_mul]; omega
  · rw [Int.add_mul, Int.add_mul]; omega

theorem mul_comm (a b : GaussInt) : a * b = b * a := by
  cases a with
  | mk ar ai =>
    cases b with
    | mk br bi =>
      simp only [mul_def]
      congr 1
      · rw [Int.mul_comm ar br, Int.mul_comm ai bi]
      · rw [Int.mul_comm ar bi, Int.mul_comm ai br]; omega

theorem mul_assoc (a b c : GaussInt) : (a * b) * c = a * (b * c) := by
  cases a; cases b; cases c
  simp only [mul_def]
  congr 1
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    repeat rw [Int.mul_assoc]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    repeat rw [Int.mul_assoc]
    omega

end GaussInt

/-- Finite sum over `Fin 8` in `GaussInt`. -/
def sumFin8 (f : Fin 8 → GaussInt) : GaussInt :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- Fast unrolled universal checker over `Fin 8` (recursion depth 1 for instant kernel `decide`). -/
def allFin8 (p : Fin 8 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7

theorem allFin8_sound {p : Fin 8 → Bool} (h : allFin8 p = true) : ∀ i : Fin 8, p i = true := by
  unfold allFin8 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  intro ⟨iv, hlt⟩
  have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- `8 × 8` matrix over `GaussInt`. -/
abbrev Mat8 := Fin 8 → Fin 8 → GaussInt

def matAdd (A B : Mat8) : Mat8 := fun r c => A r c + B r c
def matScale (s : GaussInt) (A : Mat8) : Mat8 := fun r c => s * A r c
def matTrans (A : Mat8) : Mat8 := fun r c => A c r
def matMul (A B : Mat8) : Mat8 := fun r c => sumFin8 (fun k => A r k * B k c)
def matId8 : Mat8 := fun r c => if r = c then GaussInt.one else GaussInt.zero
def matTrace (A : Mat8) : GaussInt := sumFin8 (fun k => A k k)
def matUnit (a b : Fin 8) : Mat8 := fun r c => if r = a ∧ c = b then GaussInt.one else GaussInt.zero

/-- Exact Pauli `Y = [[0, -i], [i, 0]]` on `Fin 2`. -/
def pauliY (r c : Fin 2) : GaussInt :=
  match r.val, c.val with
  | 0, 1 => ⟨0, -1⟩
  | 1, 0 => ⟨0, 1⟩
  | _, _ => GaussInt.zero

/-- Exact 3-qubit tensor power `Y^{⊗ 3} = Y ⊗ Y ⊗ Y ∈ M_8(Z[i])`. -/
def Y3 : Mat8 := fun r c =>
  let r0 : Fin 2 := ⟨r.val / 4, by omega⟩
  let r1 : Fin 2 := ⟨(r.val / 2) % 2, by omega⟩
  let r2 : Fin 2 := ⟨r.val % 2, by omega⟩
  let c0 : Fin 2 := ⟨c.val / 4, by omega⟩
  let c1 : Fin 2 := ⟨(c.val / 2) % 2, by omega⟩
  let c2 : Fin 2 := ⟨c.val % 2, by omega⟩
  pauliY r0 c0 * pauliY r1 c1 * pauliY r2 c2

/-- Exact 3-qubit spin-flip map `X̃ = Y^{⊗ 3} X^T Y^{⊗ 3}`. -/
def spinFlip3 (X : Mat8) : Mat8 :=
  matMul (matMul Y3 (matTrans X)) Y3

/-- Exact single-qubit partial trace `Tr_{q}(X) ⊗ I_{q}` for each qubit `q ∈ {0, 1, 2}`. -/
def partialTrace0 (X : Mat8) : Mat8 := fun r c =>
  if r.val / 4 ≠ c.val / 4 then GaussInt.zero
  else
    let r0 : Fin 8 := if h : r.val / 4 = 1 then ⟨r.val - 4, by omega⟩ else r
    let c0 : Fin 8 := if h : c.val / 4 = 1 then ⟨c.val - 4, by omega⟩ else c
    let r1 : Fin 8 := if h : r.val / 4 = 1 then r else ⟨r.val + 4, by omega⟩
    let c1 : Fin 8 := if h : c.val / 4 = 1 then c else ⟨c.val + 4, by omega⟩
    X r0 c0 + X r1 c1

def partialTrace1 (X : Mat8) : Mat8 := fun r c =>
  if (r.val / 2) % 2 ≠ (c.val / 2) % 2 then GaussInt.zero
  else
    let r0 : Fin 8 := if h : (r.val / 2) % 2 = 1 then ⟨r.val - 2, by omega⟩ else r
    let c0 : Fin 8 := if h : (c.val / 2) % 2 = 1 then ⟨c.val - 2, by omega⟩ else c
    let r1 : Fin 8 := if h : (r.val / 2) % 2 = 1 then r else ⟨r.val + 2, by omega⟩
    let c1 : Fin 8 := if h : (c.val / 2) % 2 = 1 then c else ⟨c.val + 2, by omega⟩
    X r0 c0 + X r1 c1

def partialTrace2 (X : Mat8) : Mat8 := fun r c =>
  if r.val % 2 ≠ c.val % 2 then GaussInt.zero
  else
    let r0 : Fin 8 := if h : r.val % 2 = 1 then ⟨r.val - 1, by omega⟩ else r
    let c0 : Fin 8 := if h : c.val % 2 = 1 then ⟨c.val - 1, by omega⟩ else c
    let r1 : Fin 8 := if h : r.val % 2 = 1 then r else ⟨r.val + 1, by omega⟩
    let c1 : Fin 8 := if h : c.val % 2 = 1 then c else ⟨c.val + 1, by omega⟩
    X r0 c0 + X r1 c1

/-- Exact weight-1 partial-trace operator `T_1(X) = ∑_{q=0}^2 Tr_q(X) ⊗ I_q`. -/
def T1 (X : Mat8) : Mat8 := fun r c =>
  partialTrace0 X r c + partialTrace1 X r c + partialTrace2 X r c

/-! ## 2. Lemma 6.1: 3-Qubit Spin-Flip Identity (linear part) -/

/-- `Y^{⊗ 3}` is skew-symmetric (`(Y^{⊗ 3})^T = -Y^{⊗ 3}`) and involutive (`(Y^{⊗ 3})^2 = I_8`). -/
theorem Y3_skew_and_involutive :
    (∀ r c : Fin 8, matTrans Y3 r c = -Y3 r c) ∧
    (∀ r c : Fin 8, matMul Y3 Y3 r c = matId8 r c) := by
  decide

-- Sum linearity helpers over `Fin 8`
theorem sumFin8_add (f g : Fin 8 → GaussInt) :
    sumFin8 (fun k => f k + g k) = sumFin8 f + sumFin8 g := by
  unfold sumFin8
  simp only [GaussInt.add_def]
  congr 1 <;> omega

theorem sumFin8_mul_left (s : GaussInt) (f : Fin 8 → GaussInt) :
    sumFin8 (fun k => s * f k) = s * sumFin8 f := by
  unfold sumFin8
  repeat rw [GaussInt.mul_add]

theorem sumFin8_mul_right (f : Fin 8 → GaussInt) (s : GaussInt) :
    sumFin8 (fun k => f k * s) = sumFin8 f * s := by
  unfold sumFin8
  repeat rw [GaussInt.add_mul]

theorem sumFin8_zero : sumFin8 (fun _ => GaussInt.zero) = GaussInt.zero := by
  decide

theorem sumFin8_single (a : Fin 8) (val : GaussInt) :
    sumFin8 (fun k => if k = a then val else GaussInt.zero) = val := by
  rcases a with ⟨av, hlt⟩
  have hcases : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 ∨ av = 5 ∨ av = 6 ∨ av = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sumFin8, GaussInt.zero_add, GaussInt.add_zero]

/-- Exact O(1) entrywise formula for the spin-flip of any basis unit `E_{ab}`:
    `(Y^{⊗3} E_{ab}^T Y^{⊗3})_{r,c} = Y^{⊗3}_{r,b} * Y^{⊗3}_{a,c}`. -/
def spinFlipUnitFast (a b : Fin 8) : Mat8 :=
  fun r c => Y3 r b * Y3 a c

theorem spinFlip3_matUnit (a b r c : Fin 8) :
    spinFlip3 (matUnit a b) r c = spinFlipUnitFast a b r c := by
  unfold spinFlip3 spinFlipUnitFast matMul matTrans matUnit
  have hinner : ∀ k : Fin 8,
      sumFin8 (fun j => Y3 r j * (if k = a ∧ j = b then GaussInt.one else GaussInt.zero)) =
      if k = a then Y3 r b else GaussInt.zero := by
    intro k
    by_cases hka : k = a
    · subst hka
      have h1 : (fun j => Y3 r j * (if k = k ∧ j = b then GaussInt.one else GaussInt.zero)) =
                (fun j => if j = b then Y3 r b else GaussInt.zero) := by
        funext j; by_cases hjb : j = b
        · subst hjb; simp [GaussInt.mul_one]
        · simp [hjb, GaussInt.mul_zero]
      rw [h1, sumFin8_single]; simp
    · have h0 : (fun j => Y3 r j * (if k = a ∧ j = b then GaussInt.one else GaussInt.zero)) =
                (fun _ => GaussInt.zero) := by
        funext j; simp [hka, GaussInt.mul_zero]
      rw [h0, sumFin8_zero]; simp [hka]
  have h2 : (fun k => sumFin8 (fun j => Y3 r j * (if k = a ∧ j = b then GaussInt.one else GaussInt.zero)) * Y3 k c) =
            (fun k => if k = a then Y3 r b * Y3 a c else GaussInt.zero) := by
    funext k; rw [hinner k]; by_cases hka : k = a
    · subst hka; simp
    · simp [hka, GaussInt.zero_mul]
  rw [h2, sumFin8_single]

/-- Per-row checker `checkUnitA a`: checks all `8^3 = 512` entries `(b, r, c)` for fixed `a : Fin 8`. -/
private def checkUnitA (a : Fin 8) : Bool :=
  allFin8 (fun b => allFin8 (fun r => allFin8 (fun c =>
    let tr := if a == b then GaussInt.one else GaussInt.zero
    ((spinFlipUnitFast a b r c).im == 0) &&
    ((matAdd (T1 (matUnit a b)) (T1 (spinFlipUnitFast a b))) r c ==
     (matAdd (matScale tr matId8)
             (matScale (GaussInt.ofInt 2) (matAdd (matUnit a b) (spinFlipUnitFast a b)))) r c))))

private theorem checkUnitA_0 : checkUnitA 0 = true := by decide
private theorem checkUnitA_1 : checkUnitA 1 = true := by decide
private theorem checkUnitA_2 : checkUnitA 2 = true := by decide
private theorem checkUnitA_3 : checkUnitA 3 = true := by decide
private theorem checkUnitA_4 : checkUnitA 4 = true := by decide
private theorem checkUnitA_5 : checkUnitA 5 = true := by decide
private theorem checkUnitA_6 : checkUnitA 6 = true := by decide
private theorem checkUnitA_7 : checkUnitA 7 = true := by decide

private theorem matTrace_matUnit (a b : Fin 8) :
    matTrace (matUnit a b) = if a == b then GaussInt.one else GaussInt.zero := by
  unfold matTrace matUnit
  by_cases hab : a = b
  · subst hab
    have h1 : (fun k : Fin 8 => if k = a ∧ k = a then GaussInt.one else GaussInt.zero) =
              (fun k : Fin 8 => if k = a then GaussInt.one else GaussInt.zero) := by
      funext k; simp
    rw [h1, sumFin8_single]; simp
  · have h0 : (fun k : Fin 8 => if k = a ∧ k = b then GaussInt.one else GaussInt.zero) =
              (fun _ => GaussInt.zero) := by
      funext k
      by_cases hka : k = a
      · subst hka; simp [hab]
      · simp [hka]
    have hbeq : (a == b) = false := beq_false_of_ne hab
    rw [h0, sumFin8_zero, hbeq]; rfl

/-- **Basis-Unit Verification (ALL 64 matrix units `E_{ab}` of `M_8(Z[i])`):**
    `T_1(E_{ab}) + T_1(Y^{⊗3} E_{ab}^T Y^{⊗3}) = Tr(E_{ab}) I_8 + 2 (E_{ab} + Y^{⊗3} E_{ab}^T Y^{⊗3})`.
    Also verifies that `Y^{⊗3} E_{ab}^T Y^{⊗3}` is purely real (`im = 0`) for every basis unit
    (so the identity holds identically in `M_8(Z)` as well!). -/
theorem spin_flip_identity_all_64_units (a b r c : Fin 8) :
    (spinFlip3 (matUnit a b) r c).im = 0 ∧
    (matAdd (T1 (matUnit a b)) (T1 (spinFlip3 (matUnit a b)))) r c =
    (matAdd (matScale (matTrace (matUnit a b)) matId8)
            (matScale (GaussInt.ofInt 2) (matAdd (matUnit a b) (spinFlip3 (matUnit a b))))) r c := by
  have hfun : spinFlip3 (matUnit a b) = spinFlipUnitFast a b :=
    funext (fun r' => funext (fun c' => spinFlip3_matUnit a b r' c'))
  rw [hfun, matTrace_matUnit]
  have ha : checkUnitA a = true := by
    rcases a with ⟨av, hlt⟩
    have hcases : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 ∨ av = 5 ∨ av = 6 ∨ av = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkUnitA_0
    · exact checkUnitA_1
    · exact checkUnitA_2
    · exact checkUnitA_3
    · exact checkUnitA_4
    · exact checkUnitA_5
    · exact checkUnitA_6
    · exact checkUnitA_7
  have h := allFin8_sound (allFin8_sound (allFin8_sound ha b) r) c
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simpa using h

-- Linearity lemmas lifting the 64 basis-unit theorem to EVERY matrix `X : Mat8`!

/-- Double sum `∑_{a,b : Fin 8} f a b`. -/
def sumFin8x8 (f : Fin 8 → Fin 8 → GaussInt) : GaussInt :=
  sumFin8 (fun a => sumFin8 (fun b => f a b))

theorem sumFin8x8_add (f g : Fin 8 → Fin 8 → GaussInt) :
    sumFin8x8 (fun a b => f a b + g a b) = sumFin8x8 f + sumFin8x8 g := by
  unfold sumFin8x8
  have h : (fun a => sumFin8 (fun b => f a b + g a b)) =
           (fun a => sumFin8 (fun b => f a b) + sumFin8 (fun b => g a b)) :=
    funext (fun a => sumFin8_add _ _)
  rw [h, sumFin8_add]

theorem sumFin8x8_mul_left (s : GaussInt) (f : Fin 8 → Fin 8 → GaussInt) :
    sumFin8x8 (fun a b => s * f a b) = s * sumFin8x8 f := by
  unfold sumFin8x8
  have h : (fun a => sumFin8 (fun b => s * f a b)) =
           (fun a => s * sumFin8 (fun b => f a b)) :=
    funext (fun a => sumFin8_mul_left s _)
  rw [h, sumFin8_mul_left]

theorem sumFin8x8_mul_right (f : Fin 8 → Fin 8 → GaussInt) (s : GaussInt) :
    sumFin8x8 (fun a b => f a b * s) = sumFin8x8 f * s := by
  unfold sumFin8x8
  have h : (fun a => sumFin8 (fun b => f a b * s)) =
           (fun a => sumFin8 (fun b => f a b) * s) :=
    funext (fun a => sumFin8_mul_right _ s)
  rw [h, sumFin8_mul_right]

theorem sumFin8x8_zero : sumFin8x8 (fun _ _ => GaussInt.zero) = GaussInt.zero := by
  decide

theorem sumFin8x8_congr {f g : Fin 8 → Fin 8 → GaussInt}
    (h : ∀ a b : Fin 8, f a b = g a b) : sumFin8x8 f = sumFin8x8 g := by
  unfold sumFin8x8
  congr 1; funext a; congr 1; funext b; exact h a b

theorem mat_expand (X : Mat8) (r c : Fin 8) :
    X r c = sumFin8x8 (fun a b => X a b * matUnit a b r c) := by
  unfold sumFin8x8 matUnit
  have inner : ∀ a : Fin 8,
      sumFin8 (fun b => X a b * (if r = a ∧ c = b then GaussInt.one else GaussInt.zero)) =
      if a = r then X a c else GaussInt.zero := by
    intro a
    by_cases har : a = r
    · subst har
      have h1 : (fun b => X a b * (if a = a ∧ c = b then GaussInt.one else GaussInt.zero)) =
                (fun b => if b = c then X a c else GaussInt.zero) := by
        funext b
        by_cases hbc : b = c
        · subst hbc; simp [GaussInt.mul_one]
        · have hcb : c ≠ b := Ne.symm hbc
          simp [hbc, hcb, GaussInt.mul_zero]
      rw [h1, sumFin8_single]; simp
    · have hra : r ≠ a := Ne.symm har
      have h0 : (fun b => X a b * (if r = a ∧ c = b then GaussInt.one else GaussInt.zero)) =
                (fun _ => GaussInt.zero) := by
        funext b; simp [hra, GaussInt.mul_zero]
      rw [h0, sumFin8_zero]; simp [har]
  have houter : (fun a => sumFin8 (fun b => X a b * (if r = a ∧ c = b then GaussInt.one else GaussInt.zero))) =
                (fun a => if a = r then X a c else GaussInt.zero) := funext inner
  rw [houter]
  have hfinal : (fun a => if a = r then X a c else GaussInt.zero) =
                (fun a => if a = r then X r c else GaussInt.zero) := by
    funext a; by_cases h : a = r <;> simp [h]
  rw [hfinal, sumFin8_single]

theorem spinFlip3_expand (X : Mat8) (r c : Fin 8) :
    spinFlip3 X r c = sumFin8x8 (fun a b => X a b * spinFlip3 (matUnit a b) r c) := by
  rw [sumFin8x8_congr (fun a b => by rw [spinFlip3_matUnit a b r c])]
  unfold spinFlip3 spinFlipUnitFast matMul matTrans sumFin8x8
  congr 1; funext a
  rw [← sumFin8_mul_right]
  congr 1; funext b
  dsimp only
  rw [GaussInt.mul_comm (Y3 r b) (X a b), GaussInt.mul_assoc]

theorem partialTrace0_linear (X Y : Mat8) (F : Fin 8 → Fin 8 → Mat8)
    (hexp : ∀ r' c' : Fin 8, Y r' c' = sumFin8x8 (fun a b => X a b * F a b r' c'))
    (r c : Fin 8) :
    partialTrace0 Y r c = sumFin8x8 (fun a b => X a b * partialTrace0 (F a b) r c) := by
  unfold partialTrace0
  dsimp only
  split
  · symm
    have h0 : (fun a b => X a b * GaussInt.zero) = (fun _ _ => GaussInt.zero) := by
      funext a b; exact GaussInt.mul_zero _
    rw [h0, sumFin8x8_zero]
  · rw [hexp _ _, hexp _ _, ← sumFin8x8_add]
    exact sumFin8x8_congr (fun a b => (GaussInt.mul_add _ _ _).symm)

theorem partialTrace1_linear (X Y : Mat8) (F : Fin 8 → Fin 8 → Mat8)
    (hexp : ∀ r' c' : Fin 8, Y r' c' = sumFin8x8 (fun a b => X a b * F a b r' c'))
    (r c : Fin 8) :
    partialTrace1 Y r c = sumFin8x8 (fun a b => X a b * partialTrace1 (F a b) r c) := by
  unfold partialTrace1
  dsimp only
  split
  · symm
    have h0 : (fun a b => X a b * GaussInt.zero) = (fun _ _ => GaussInt.zero) := by
      funext a b; exact GaussInt.mul_zero _
    rw [h0, sumFin8x8_zero]
  · rw [hexp _ _, hexp _ _, ← sumFin8x8_add]
    exact sumFin8x8_congr (fun a b => (GaussInt.mul_add _ _ _).symm)

theorem partialTrace2_linear (X Y : Mat8) (F : Fin 8 → Fin 8 → Mat8)
    (hexp : ∀ r' c' : Fin 8, Y r' c' = sumFin8x8 (fun a b => X a b * F a b r' c'))
    (r c : Fin 8) :
    partialTrace2 Y r c = sumFin8x8 (fun a b => X a b * partialTrace2 (F a b) r c) := by
  unfold partialTrace2
  dsimp only
  split
  · symm
    have h0 : (fun a b => X a b * GaussInt.zero) = (fun _ _ => GaussInt.zero) := by
      funext a b; exact GaussInt.mul_zero _
    rw [h0, sumFin8x8_zero]
  · rw [hexp _ _, hexp _ _, ← sumFin8x8_add]
    exact sumFin8x8_congr (fun a b => (GaussInt.mul_add _ _ _).symm)

theorem T1_linear (X Y : Mat8) (F : Fin 8 → Fin 8 → Mat8)
    (hexp : ∀ r' c' : Fin 8, Y r' c' = sumFin8x8 (fun a b => X a b * F a b r' c'))
    (r c : Fin 8) :
    T1 Y r c = sumFin8x8 (fun a b => X a b * T1 (F a b) r c) := by
  unfold T1
  rw [partialTrace0_linear X Y F hexp r c,
      partialTrace1_linear X Y F hexp r c,
      partialTrace2_linear X Y F hexp r c,
      ← sumFin8x8_add, ← sumFin8x8_add]
  exact sumFin8x8_congr (fun a b => by rw [GaussInt.mul_add, GaussInt.mul_add])

theorem matTrace_expand (X : Mat8) :
    matTrace X = sumFin8x8 (fun a b => X a b * matTrace (matUnit a b)) := by
  unfold matTrace matUnit sumFin8x8
  congr 1; funext a
  have htr : ∀ b : Fin 8,
      sumFin8 (fun k => if k = a ∧ k = b then GaussInt.one else GaussInt.zero) =
      if b = a then GaussInt.one else GaussInt.zero := by
    intro b
    by_cases hba : b = a
    · subst hba
      have h1 : (fun k => if k = b ∧ k = b then GaussInt.one else GaussInt.zero) =
                (fun k => if k = b then GaussInt.one else GaussInt.zero) := by
        funext k; simp
      rw [h1, sumFin8_single]; simp
    · have h0 : (fun k => if k = a ∧ k = b then GaussInt.one else GaussInt.zero) =
                (fun _ => GaussInt.zero) := by
        funext k
        by_cases hka : k = a
        · subst hka; simp [Ne.symm hba]
        · simp [hka]
      rw [h0, sumFin8_zero]; simp [hba]
  have h2 : (fun b => X a b * sumFin8 (fun k => if k = a ∧ k = b then GaussInt.one else GaussInt.zero)) =
            (fun b => if b = a then X a a else GaussInt.zero) := by
    funext b; rw [htr b]; by_cases hba : b = a
    · subst hba; simp [GaussInt.mul_one]
    · simp [hba, GaussInt.mul_zero]
  rw [h2, sumFin8_single]

/-- **Lemma 6.1(1) (linear 3-qubit spin-flip identity, all `X : M_8(Z[i])`):**
    For EVERY `8 × 8` matrix `X ∈ M_8(Z[i])` (and hence by linearity for all `X ∈ M_8(C)`):
      `T_1(X) + T_1(Y^{⊗3} X^T Y^{⊗3}) = Tr(X) I_8 + 2 (X + Y^{⊗3} X^T Y^{⊗3})`. -/
theorem spin_flip_identity_universal (X : Mat8) (r c : Fin 8) :
    (matAdd (T1 X) (T1 (spinFlip3 X))) r c =
    (matAdd (matScale (matTrace X) matId8)
            (matScale (GaussInt.ofInt 2) (matAdd X (spinFlip3 X)))) r c := by
  dsimp only [matAdd, matScale]
  rw [T1_linear X X matUnit (mat_expand X) r c,
      T1_linear X (spinFlip3 X) (fun a b => spinFlip3 (matUnit a b)) (spinFlip3_expand X) r c,
      ← sumFin8x8_add]
  rw [matTrace_expand X, mat_expand X r c, spinFlip3_expand X r c, ← sumFin8x8_add]
  rw [← sumFin8x8_mul_right, ← sumFin8x8_mul_left, ← sumFin8x8_add]
  apply sumFin8x8_congr
  intro a b
  rw [← GaussInt.mul_add (X a b), ← GaussInt.mul_add (X a b),
      GaussInt.mul_assoc (X a b) (matTrace (matUnit a b)),
      ← GaussInt.mul_assoc (GaussInt.ofInt 2) (X a b),
      GaussInt.mul_comm (GaussInt.ofInt 2) (X a b),
      GaussInt.mul_assoc (X a b) (GaussInt.ofInt 2),
      ← GaussInt.mul_add (X a b)]
  congr 1
  exact (spin_flip_identity_all_64_units a b r c).2

/-! ## 3. Exact Closed-Form Refutation Inequalities & CPTP / PPT Certifications -/

/-- Exact Fujiwara–Algoet CPTP predicate for a Pauli channel `Λ_{(lx/d, ly/d, lz/d)}` (`d > 0`):
    all four scaled Pauli weights `4*d*p_μ` are nonnegative and sum to `4*d`. -/
abbrev isFujiwaraAlgoetCPTP (d lx ly lz : Int) : Prop :=
  d > 0 ∧
  d + lx + ly + lz ≥ 0 ∧
  d + lx - ly - lz ≥ 0 ∧
  d - lx + ly - lz ≥ 0 ∧
  d - lx - ly + lz ≥ 0

/-- Exact Choi PPT (entanglement-breaking) predicate for a Pauli channel `Λ_{(lx/d, ly/d, lz/d)}`:
    both `J` (with `(lx, ly, lz)`) and `J^{T_B}` (with `(lx, -ly, lz)`) are PSD, equivalently
    `|lx| + |ly| + |lz| ≤ d` (Ruskai 2003). -/
abbrev isChoiPPT_EB (d lx ly lz : Int) : Prop :=
  isFujiwaraAlgoetCPTP d lx ly lz ∧
  isFujiwaraAlgoetCPTP d lx (-ly) lz ∧
  (lx.natAbs + ly.natAbs + lz.natAbs : Int) ≤ d

/-- **Refutation 1 (Unital Qubit Entanglement-Breaking Witness `Λ_{(2/5, 2/5, 0)}`):**
    1. Strictly CPTP (`p = (9/20, 5/20, 5/20, 1/20) > 0`),
    2. Strictly Choi PPT / Entanglement-Breaking (`|2/5| + |2/5| + 0 = 4/5 < 1`, all `J^{T_B}` eigs `> 0`),
    3. Exact Theorem 1 radicand simplification:
         `1 + (s_2^2 - s_3^2)^2 / (4 s_1^2 - (s_2^2 + s_3^2)^2) = 25/24`,
         so `(s_1 / 2)^2 * (25/24) = 1/24 = (1 / (2√6))^2`,
    4. Exact cleared-root refutation inequalities:
         `1/(2√6) > 1/5` (i.e. `25 > 24`, hence `1/2 + 1/(2√6) > 7/10 = S_2^prod`), and
         `(1/2 + 1/(2√6))^2 = 7/24 + 1/(2√6) > 7/24 + 1/5 = 59/120 > 49/100 = (7/10)^2` (`590 > 588`)! -/
theorem refutation_unital_EB_2_5 :
    isChoiPPT_EB 5 2 2 0 ∧
    (5 + 2 + 2 + 0 = 9 ∧ 5 + 2 - 2 - 0 = 5 ∧ 5 - 2 + 2 - 0 = 5 ∧ 5 - 2 - 2 + 0 = 1) ∧
    (let s1 := 2; let s2 := 2; let s3 := 0; let d := 5
     let B_num := 4 * s1 * s1 * d * d - (s2 * s2 + s3 * s3) * (s2 * s2 + s3 * s3)
     let C_num := s2 * s2 - s3 * s3
     B_num = 384 ∧ C_num * C_num = 16 ∧ (B_num + C_num * C_num) * 24 = B_num * 25) ∧
    (25 > 24 ∧ 59 * 100 > 49 * 120) := by
  decide

/-- **Refutation 2 (Opposite-Sign Depolarizing Channels `D_{q,2} ⊗ D_{-q,2}`, ALL Rational `q > 0`):**
    1. CPTP characterization of `D_{-q, 2}` for `q = p/d` (`d > 0, p > 0`): CPTP iff `3*p ≤ d` (`q ≤ 1/3`).
    2. For EVERY positive rational `q = p/d > 0`:
       exact cleared-root inequality `(q/2)^2 * (1 + q^2) > (q/2)^2`, i.e.,
         `p^2 * (d^2 + p^2) > p^2 * d^2`,
       proving `1/2 + (q/2)√(1 + q^2) > (1 + q)/2 = S_2^prod` for ALL `q ∈ (0, 1/3]`! -/
theorem refutation_opposite_sign_all_q (p d : Int) (hp : p > 0) (hd : d > 0) :
    (isFujiwaraAlgoetCPTP d (-p) (-p) (-p) ↔ 3 * p ≤ d) ∧
    p * p * (d * d + p * p) > p * p * (d * d) := by
  constructor
  · omega
  · have hp2 : p * p > 0 := Int.mul_pos hp hp
    have hp4 : p * p * (p * p) > 0 := Int.mul_pos hp2 hp2
    rw [Int.mul_add]
    omega

/-- Explicit CPTP-boundary opposite-sign witness at `q = 1/3`:
    `D_{-1/3, 2}` is CPTP and `(√10 / 18)^2 = 10/324 > 9/324 = (1/6)^2` (`10 > 9`). -/
theorem refutation_opposite_sign_q_one_third :
    isFujiwaraAlgoetCPTP 3 (-1) (-1) (-1) ∧
    (10 * 36 > 1 * 324 ∧ 10 > 9) := by
  decide

/-- **Refutation 3 (Single-Channel Induction `D_{3/5, 2} ⊗ Λ_{(3/5, 2/5, 1/5)}`):**
    1. `Λ_{(3/5, 2/5, 1/5)}` is strictly Fujiwara–Algoet CPTP (`p = (11/20, 5/20, 3/20, 1/20) > 0`),
    2. Exact Theorem 2 radicand at `s_1 = 3/5, s_2 = 2/5, s_3 = 1/5, ε = +1`:
         `1 + (s_2 - s_3)^2 / (4 - (s_2 + s_3)^2) = 1 + (1/25)/(91/25) = 92/91`,
    3. Exact cleared-root strict inequality `((3/10)√(92/91))^2 > (3/10)^2` (`9 * 92 > 9 * 91`,
       i.e. `828 > 819` / `92 > 91`), proving `1/2 + (3/10)√(92/91) > 4/5 = S_2^prod`! -/
theorem refutation_single_channel_induction :
    isFujiwaraAlgoetCPTP 5 3 2 1 ∧
    (5 + 3 + 2 + 1 = 11 ∧ 5 + 3 - 2 - 1 = 5 ∧ 5 - 3 + 2 - 1 = 3 ∧ 5 - 3 - 2 + 1 = 1) ∧
    (let d := 5; let s2 := 2; let s3 := 1
     let den := 4 * d * d - (s2 + s3) * (s2 + s3)
     let num := (s2 - s3) * (s2 - s3)
     den = 91 ∧ num = 1 ∧ den + num = 92) ∧
    (9 * 92 > 9 * 91 ∧ 92 > 91) := by
  decide

/-- **General Theorem 1 Strict Positivity (`B > C^2 > 0`) for ALL Rational `1 ≥ s_1 ≥ s_2 > s_3 ≥ 0`:**
    Writing `s_i = a_i / d` with `d ≥ a_1 ≥ a_2 > a_3 ≥ 0` and `d > 0`:
      `B_num := 4 a_1^2 d^2 - (a_2^2 + a_3^2)^2`, `C_num := a_2^2 - a_3^2`,
    we prove unconditionally `B_num > C_num^2 > 0`, hence `1 + C^2/B > 1`! -/
theorem thm1_general_gap_pos (d a1 a2 a3 : Int)
    (hd : d > 0) (h1 : a1 ≤ d) (h2 : a2 ≤ a1) (h3 : a3 < a2) (h4 : 0 ≤ a3) :
    let B_num := 4 * a1 * a1 * d * d - (a2 * a2 + a3 * a3) * (a2 * a2 + a3 * a3)
    let C_num := a2 * a2 - a3 * a3
    B_num > C_num * C_num ∧ C_num * C_num > 0 := by
  dsimp only
  have ha2_pos : a2 > 0 := by omega
  have ha1_pos : a1 > 0 := by omega
  have hsq_diff : ∀ u v : Int, u * u - v * v = (u - v) * (u + v) := by
    intro u v; rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
  have hC_pos : a2 * a2 - a3 * a3 > 0 := by
    rw [hsq_diff]; exact Int.mul_pos (by omega) (by omega)
  have hC2_pos : (a2 * a2 - a3 * a3) * (a2 * a2 - a3 * a3) > 0 := Int.mul_pos hC_pos hC_pos
  have hsq_sum : ∀ u v : Int, (u + v) * (u + v) + (u - v) * (u - v) = 2 * (u * u + v * v) := by
    intro u v
    have e1 : (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega
    have e2 : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]; omega
    rw [e1, e2]; omega
  have h4p : 4 * a1 * a1 * d * d = 4 * ((a1 * a1) * (d * d)) := by
    rw [Int.mul_assoc 4 a1 a1, Int.mul_assoc 4 (a1 * a1) d,
        Int.mul_assoc 4 (a1 * a1 * d) d, Int.mul_assoc (a1 * a1) d d]
  have hid : 4 * a1 * a1 * d * d - (a2 * a2 + a3 * a3) * (a2 * a2 + a3 * a3) -
             (a2 * a2 - a3 * a3) * (a2 * a2 - a3 * a3) =
             4 * ((a1 * a1) * (d * d)) - 2 * ((a2 * a2) * (a2 * a2) + (a3 * a3) * (a3 * a3)) := by
    have hss := hsq_sum (a2 * a2) (a3 * a3)
    rw [h4p]; omega
  have h_a2_le_a1 : a2 * a2 ≤ a1 * a1 := by
    have hnn : (a1 - a2) * (a1 + a2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hd1 := hsq_diff a1 a2; omega
  have h_a1_le_d : a1 * a1 ≤ d * d := by
    have hnn : (d - a1) * (d + a1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hd1 := hsq_diff d a1; omega
  have ha3_sq_nn : a3 * a3 ≥ 0 := Int.mul_nonneg h4 h4
  have ha2_sq_pos : a2 * a2 > 0 := Int.mul_pos ha2_pos ha2_pos
  have ha1_sq_pos : a1 * a1 > 0 := Int.mul_pos ha1_pos ha1_pos
  have h_a3_4 : (a3 * a3) * (a3 * a3) < (a2 * a2) * (a2 * a2) := by
    have hpos : (a2 * a2 - a3 * a3) * (a2 * a2 + a3 * a3) > 0 := Int.mul_pos hC_pos (by omega)
    have hd1 := hsq_diff (a2 * a2) (a3 * a3); omega
  have h_a2_4 : (a2 * a2) * (a2 * a2) ≤ (a1 * a1) * (a1 * a1) := by
    have hnn : (a1 * a1 - a2 * a2) * (a1 * a1 + a2 * a2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have hd1 := hsq_diff (a1 * a1) (a2 * a2); omega
  have h_a1_4 : (a1 * a1) * (a1 * a1) ≤ (a1 * a1) * (d * d) :=
    Int.mul_le_mul_of_nonneg_left h_a1_le_d (by omega)
  refine ⟨?_, hC2_pos⟩
  omega

end QuantumMajorization

#print axioms QuantumMajorization.Y3_skew_and_involutive
#print axioms QuantumMajorization.spin_flip_identity_all_64_units
#print axioms QuantumMajorization.spin_flip_identity_universal
#print axioms QuantumMajorization.refutation_unital_EB_2_5
#print axioms QuantumMajorization.refutation_opposite_sign_all_q
#print axioms QuantumMajorization.refutation_opposite_sign_q_one_third
#print axioms QuantumMajorization.refutation_single_channel_induction
#print axioms QuantumMajorization.thm1_general_gap_pos
