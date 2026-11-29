/-
  GC2_FourQubitMajorization.lean
  ==============================
  Lean 4.36.0, core library only (no Mathlib). Companion to paper.tex, Table 1.

  SCOPE. This file checks arithmetic side conditions used in the paper. It does not formalize
  the spectral-theoretic parts of the proofs (Weyl / Ky Fan inequalities, Schmidt decompositions,
  the polygon inequality, concavity, Theorem 2.2, Case 2 of Theorem 3.1). Precisely:

    1. The three identities of Lemma 2.1 for every X in M_16(Z[i]), with the Gaussian
       integers, Y^{⊗4}, and the erasure maps T1, T2, T3 (T_m(X) = ∑_{|S|=m} (Tr_S X) ⊗ I_S)
       all defined from scratch in this file:
         `four_qubit_reconstruction_universal`, `four_qubit_T2_antisymmetry_universal`,
         `four_qubit_Phi_reflection_universal`.
    2. The integer counting inequality of Case 1 of Theorem 3.1 (`bipartite_matching_ky_fan_bound`):
       for integer weights p0 ≥ p1 ≥ p2 ≥ p3 ≥ 0 and every subset `sel` of the 16 cells of size k ≥ 1,
         ∑_{cell ∈ sel} (p_{a(cell)} + p_{b(cell)}) ≤ (k + 1)(p0 + p1 + p2 + p3).
       Case 2 of Theorem 3.1 is not in this file.
    3. The Bell-diagonal arithmetic of Theorem 4.2 on all 256 Bell labels
       (`werner_bell_primal_3_div_7`, `werner_bell_dual_ppt_witness_3_div_7`).
       IMPORTANT: the Choi eigenvalues `jBell4` and the single-pair partial-transpose table `h1Bell`
       are hard-coded inputs here; their derivation from T1, T2 and the Bell vectors is done only
       in certify_main.py (Part 3).
    4. The one-line polynomial identity (n+1)^2(2n+5) - (n+2)^2(2n+1) = 1
       (`wallis_fock_monotonicity_identity`) used in Appendix A.

  No `sorry`, no `native_decide`, no custom axioms; `#print axioms` at the end should report
  only `propext`, `Classical.choice`, `Quot.sound` (or a subset).
-/

namespace GC2FourQubit

/-! ## 1. Exact Gaussian Integers `Z[i]` and 4-Qubit Matrix Algebra `M_16(Z[i])` -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one  : GaussInt := ⟨1, 0⟩
def ofInt (n : Int) : GaussInt := ⟨n, 0⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GaussInt)   : GaussInt := ⟨-a.re, -a.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Add GaussInt := ⟨add⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Mul GaussInt := ⟨mul⟩

theorem add_def (a b : GaussInt) : a + b = ⟨a.re + b.re, a.im + b.im⟩ := rfl
theorem sub_def (a b : GaussInt) : a - b = ⟨a.re - b.re, a.im - b.im⟩ := rfl
theorem mul_def (a b : GaussInt) : a * b = ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩ := rfl

theorem zero_add (a : GaussInt) : zero + a = a := by
  cases a; simp only [add_def, zero]; congr 1 <;> omega

theorem add_zero (a : GaussInt) : a + zero = a := by
  cases a; simp only [add_def, zero]; congr 1 <;> omega

theorem mul_zero (a : GaussInt) : a * zero = zero := by
  cases a; simp only [mul_def, zero]; congr 1 <;> omega

theorem zero_mul (a : GaussInt) : zero * a = zero := by
  cases a; simp only [mul_def, zero]; congr 1 <;> omega

theorem one_mul (a : GaussInt) : one * a = a := by
  cases a; simp only [mul_def, one]; congr 1 <;> omega

theorem mul_one (a : GaussInt) : a * one = a := by
  cases a; simp only [mul_def, one]; congr 1 <;> omega

theorem mul_add (a b c : GaussInt) : a * (b + c) = a * b + a * c := by
  cases a; cases b; cases c
  simp only [mul_def, add_def]
  congr 1 <;> (rw [Int.mul_add, Int.mul_add]; omega)

theorem mul_sub (a b c : GaussInt) : a * (b - c) = a * b - a * c := by
  cases a; cases b; cases c
  simp only [mul_def, sub_def]
  congr 1 <;> (rw [Int.mul_sub, Int.mul_sub]; omega)

theorem add_mul (a b c : GaussInt) : (a + b) * c = a * c + b * c := by
  cases a; cases b; cases c
  simp only [mul_def, add_def]
  congr 1 <;> (rw [Int.add_mul, Int.add_mul]; omega)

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

def sumFin16 (f : Fin 16 → GaussInt) : GaussInt :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

def allFin16 (p : Fin 16 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 &&
  p 8 && p 9 && p 10 && p 11 && p 12 && p 13 && p 14 && p 15

theorem allFin16_sound {p : Fin 16 → Bool} (h : allFin16 p = true) : ∀ i : Fin 16, p i = true := by
  unfold allFin16 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  intro ⟨iv, hlt⟩
  have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7 ∨
            iv = 8 ∨ iv = 9 ∨ iv = 10 ∨ iv = 11 ∨ iv = 12 ∨ iv = 13 ∨ iv = 14 ∨ iv = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

abbrev Mat16 := Fin 16 → Fin 16 → GaussInt

def matAdd (A B : Mat16) : Mat16 := fun r c => A r c + B r c
def matSub (A B : Mat16) : Mat16 := fun r c => A r c - B r c
def matScale (s : GaussInt) (A : Mat16) : Mat16 := fun r c => s * A r c
def matTrans (A : Mat16) : Mat16 := fun r c => A c r
def matMul (A B : Mat16) : Mat16 := fun r c => sumFin16 (fun k => A r k * B k c)
def matId16 : Mat16 := fun r c => if r = c then GaussInt.one else GaussInt.zero
def matTrace (A : Mat16) : GaussInt := sumFin16 (fun k => A k k)
def matUnit (a b : Fin 16) : Mat16 := fun r c => if r = a ∧ c = b then GaussInt.one else GaussInt.zero

def pauliYBit (rb cb : Nat) : GaussInt :=
  if rb == 0 && cb == 1 then ⟨0, -1⟩
  else if rb == 1 && cb == 0 then ⟨0, 1⟩
  else GaussInt.zero

def Y4 : Mat16 := fun r c =>
  pauliYBit (r.val / 8) (c.val / 8) *
  pauliYBit ((r.val / 4) % 2) ((c.val / 4) % 2) *
  pauliYBit ((r.val / 2) % 2) ((c.val / 2) % 2) *
  pauliYBit (r.val % 2) (c.val % 2)

def spinFlip4 (X : Mat16) : Mat16 :=
  matMul (matMul Y4 (matTrans X)) Y4

def pt0 (X : Mat16) : Mat16 := fun r c =>
  if r.val / 8 ≠ c.val / 8 then GaussInt.zero
  else
    let r0 : Fin 16 := ⟨r.val % 8, by omega⟩
    let c0 : Fin 16 := ⟨c.val % 8, by omega⟩
    let r1 : Fin 16 := ⟨r.val % 8 + 8, by omega⟩
    let c1 : Fin 16 := ⟨c.val % 8 + 8, by omega⟩
    X r0 c0 + X r1 c1

def pt1 (X : Mat16) : Mat16 := fun r c =>
  if (r.val / 4) % 2 ≠ (c.val / 4) % 2 then GaussInt.zero
  else
    let rb := (r.val / 8) * 8 + (r.val % 4)
    let cb := (c.val / 8) * 8 + (c.val % 4)
    let r0 : Fin 16 := ⟨rb, by omega⟩
    let c0 : Fin 16 := ⟨cb, by omega⟩
    let r1 : Fin 16 := ⟨rb + 4, by omega⟩
    let c1 : Fin 16 := ⟨cb + 4, by omega⟩
    X r0 c0 + X r1 c1

def pt2 (X : Mat16) : Mat16 := fun r c =>
  if (r.val / 2) % 2 ≠ (c.val / 2) % 2 then GaussInt.zero
  else
    let rb := (r.val / 4) * 4 + (r.val % 2)
    let cb := (c.val / 4) * 4 + (c.val % 2)
    let r0 : Fin 16 := ⟨rb, by omega⟩
    let c0 : Fin 16 := ⟨cb, by omega⟩
    let r1 : Fin 16 := ⟨rb + 2, by omega⟩
    let c1 : Fin 16 := ⟨cb + 2, by omega⟩
    X r0 c0 + X r1 c1

def pt3 (X : Mat16) : Mat16 := fun r c =>
  if r.val % 2 ≠ c.val % 2 then GaussInt.zero
  else
    let rb := (r.val / 2) * 2
    let cb := (c.val / 2) * 2
    let r0 : Fin 16 := ⟨rb, by omega⟩
    let c0 : Fin 16 := ⟨cb, by omega⟩
    let r1 : Fin 16 := ⟨rb + 1, by omega⟩
    let c1 : Fin 16 := ⟨cb + 1, by omega⟩
    X r0 c0 + X r1 c1

def T1 (X : Mat16) : Mat16 := fun r c =>
  pt0 X r c + pt1 X r c + pt2 X r c + pt3 X r c

def T2 (X : Mat16) : Mat16 := fun r c =>
  pt0 (pt1 X) r c + pt0 (pt2 X) r c + pt0 (pt3 X) r c +
  pt1 (pt2 X) r c + pt1 (pt3 X) r c + pt2 (pt3 X) r c

def T3 (X : Mat16) : Mat16 := fun r c =>
  pt0 (pt1 (pt2 X)) r c + pt0 (pt1 (pt3 X)) r c +
  pt0 (pt2 (pt3 X)) r c + pt1 (pt2 (pt3 X)) r c

/-! ## 2. Exact Kronecker Factorization & All-256-Basis-Unit Spin-Flip Theorems -/

theorem Y4_real_symmetric_involutive :
    (∀ r c : Fin 16, (Y4 r c).im = 0) ∧
    (∀ r c : Fin 16, matTrans Y4 r c = Y4 r c) ∧
    (∀ r c : Fin 16, matMul Y4 Y4 r c = matId16 r c) := by
  have h : allFin16 (fun r => allFin16 (fun c =>
      ((Y4 r c).im == 0) &&
      (matTrans Y4 r c == Y4 r c) &&
      (matMul Y4 Y4 r c == matId16 r c))) = true := by decide
  refine ⟨fun r c => ?_, fun r c => ?_, fun r c => ?_⟩
  · have hrc := allFin16_sound (allFin16_sound h r) c
    simp only [Bool.and_eq_true, beq_iff_eq] at hrc; exact hrc.1.1
  · have hrc := allFin16_sound (allFin16_sound h r) c
    simp only [Bool.and_eq_true, beq_iff_eq] at hrc; exact hrc.1.2
  · have hrc := allFin16_sound (allFin16_sound h r) c
    simp only [Bool.and_eq_true, beq_iff_eq] at hrc; exact hrc.2

theorem sumFin16_add (f g : Fin 16 → GaussInt) :
    sumFin16 (fun k => f k + g k) = sumFin16 f + sumFin16 g := by
  unfold sumFin16; simp only [GaussInt.add_def]; congr 1 <;> omega

theorem sumFin16_sub (f g : Fin 16 → GaussInt) :
    sumFin16 (fun k => f k - g k) = sumFin16 f - sumFin16 g := by
  unfold sumFin16; dsimp only; simp only [GaussInt.add_def, GaussInt.sub_def]; congr 1 <;> omega

theorem sumFin16_congr {f g : Fin 16 → GaussInt} (h : ∀ k : Fin 16, f k = g k) :
    sumFin16 f = sumFin16 g := by
  congr 1; funext k; exact h k

theorem sumFin16_mul_left (s : GaussInt) (f : Fin 16 → GaussInt) :
    sumFin16 (fun k => s * f k) = s * sumFin16 f := by
  unfold sumFin16; repeat rw [GaussInt.mul_add]

theorem sumFin16_mul_right (f : Fin 16 → GaussInt) (s : GaussInt) :
    sumFin16 (fun k => f k * s) = sumFin16 f * s := by
  unfold sumFin16; repeat rw [GaussInt.add_mul]

theorem sumFin16_zero : sumFin16 (fun _ => GaussInt.zero) = GaussInt.zero := by
  decide

theorem sumFin16_single (a : Fin 16) (val : GaussInt) :
    sumFin16 (fun k => if k = a then val else GaussInt.zero) = val := by
  rcases a with ⟨av, hlt⟩
  have hc : av = 0 ∨ av = 1 ∨ av = 2 ∨ av = 3 ∨ av = 4 ∨ av = 5 ∨ av = 6 ∨ av = 7 ∨
            av = 8 ∨ av = 9 ∨ av = 10 ∨ av = 11 ∨ av = 12 ∨ av = 13 ∨ av = 14 ∨ av = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sumFin16, GaussInt.zero_add, GaussInt.add_zero]

def spinFlip4UnitFast (a b : Fin 16) : Mat16 :=
  fun r c => Y4 r b * Y4 a c

theorem spinFlip4_matUnit (a b r c : Fin 16) :
    spinFlip4 (matUnit a b) r c = spinFlip4UnitFast a b r c := by
  unfold spinFlip4 spinFlip4UnitFast matMul matTrans matUnit
  have hinner : ∀ k : Fin 16,
      sumFin16 (fun j => Y4 r j * (if k = a ∧ j = b then GaussInt.one else GaussInt.zero)) =
      if k = a then Y4 r b else GaussInt.zero := by
    intro k; by_cases hka : k = a
    · subst hka
      have h1 : (fun j => Y4 r j * (if k = k ∧ j = b then GaussInt.one else GaussInt.zero)) =
                (fun j => if j = b then Y4 r b else GaussInt.zero) := by
        funext j; by_cases hjb : j = b
        · subst hjb; simp [GaussInt.mul_one]
        · simp [hjb, GaussInt.mul_zero]
      rw [h1, sumFin16_single]; simp
    · have h0 : (fun j => Y4 r j * (if k = a ∧ j = b then GaussInt.one else GaussInt.zero)) =
                (fun _ => GaussInt.zero) := by
        funext j; simp [hka, GaussInt.mul_zero]
      rw [h0, sumFin16_zero]; simp [hka]
  have h2 : (fun k => sumFin16 (fun j => Y4 r j * (if k = a ∧ j = b then GaussInt.one else GaussInt.zero)) * Y4 k c) =
            (fun k => if k = a then Y4 r b * Y4 a c else GaussInt.zero) := by
    funext k; rw [hinner k]; by_cases hka : k = a
    · subst hka; simp
    · simp [hka, GaussInt.zero_mul]
  rw [h2, sumFin16_single]

def kron4 (f0 f1 f2 f3 : Nat → Nat → GaussInt) : Mat16 := fun r c =>
  f0 (r.val / 8) (c.val / 8) *
  f1 ((r.val / 4) % 2) ((c.val / 4) % 2) *
  f2 ((r.val / 2) % 2) ((c.val / 2) % 2) *
  f3 (r.val % 2) (c.val % 2)

def er1 (f : Nat → Nat → GaussInt) (rb cb : Nat) : GaussInt :=
  if rb ≠ cb then GaussInt.zero else f 0 0 + f 1 1

def u1 (ab bb rb cb : Nat) : GaussInt :=
  if rb == ab && cb == bb then GaussInt.one else GaussInt.zero

def sf1 (ab bb rb cb : Nat) : GaussInt :=
  pauliYBit rb bb * pauliYBit ab cb

private theorem pt0_kron4 (f0 f1 f2 f3 : Nat → Nat → GaussInt) :
    pt0 (kron4 f0 f1 f2 f3) = kron4 (er1 f0) f1 f2 f3 := by
  funext r c; unfold pt0 kron4 er1; dsimp only
  by_cases h : r.val / 8 ≠ c.val / 8
  · simp [h, GaussInt.zero_mul]
  · simp only [h, ↓reduceIte]
    have hr0 : (r.val % 8) / 8 = 0 := by omega
    have hc0 : (c.val % 8) / 8 = 0 := by omega
    have hr1 : (r.val % 8 + 8) / 8 = 1 := by omega
    have hc1 : (c.val % 8 + 8) / 8 = 1 := by omega
    have hb1r : ((r.val % 8) / 4) % 2 = (r.val / 4) % 2 ∧ ((r.val % 8 + 8) / 4) % 2 = (r.val / 4) % 2 := by omega
    have hb1c : ((c.val % 8) / 4) % 2 = (c.val / 4) % 2 ∧ ((c.val % 8 + 8) / 4) % 2 = (c.val / 4) % 2 := by omega
    have hb2r : ((r.val % 8) / 2) % 2 = (r.val / 2) % 2 ∧ ((r.val % 8 + 8) / 2) % 2 = (r.val / 2) % 2 := by omega
    have hb2c : ((c.val % 8) / 2) % 2 = (c.val / 2) % 2 ∧ ((c.val % 8 + 8) / 2) % 2 = (c.val / 2) % 2 := by omega
    have hb3r : (r.val % 8) % 2 = r.val % 2 ∧ (r.val % 8 + 8) % 2 = r.val % 2 := by omega
    have hb3c : (c.val % 8) % 2 = c.val % 2 ∧ (c.val % 8 + 8) % 2 = c.val % 2 := by omega
    rw [hr0, hc0, hr1, hc1, hb1r.1, hb1r.2, hb1c.1, hb1c.2,
        hb2r.1, hb2r.2, hb2c.1, hb2c.2, hb3r.1, hb3r.2, hb3c.1, hb3c.2]
    repeat rw [← GaussInt.add_mul]

private theorem pt1_kron4 (f0 f1 f2 f3 : Nat → Nat → GaussInt) :
    pt1 (kron4 f0 f1 f2 f3) = kron4 f0 (er1 f1) f2 f3 := by
  funext r c; unfold pt1 kron4 er1; dsimp only
  by_cases h : (r.val / 4) % 2 ≠ (c.val / 4) % 2
  · simp [h, GaussInt.mul_zero, GaussInt.zero_mul]
  · simp only [h, ↓reduceIte]
    have hr0 : (((r.val / 8) * 8 + r.val % 4) / 4) % 2 = 0 := by omega
    have hc0 : (((c.val / 8) * 8 + c.val % 4) / 4) % 2 = 0 := by omega
    have hr1 : (((r.val / 8) * 8 + r.val % 4 + 4) / 4) % 2 = 1 := by omega
    have hc1 : (((c.val / 8) * 8 + c.val % 4 + 4) / 4) % 2 = 1 := by omega
    have hb0r : ((r.val / 8) * 8 + r.val % 4) / 8 = r.val / 8 ∧ ((r.val / 8) * 8 + r.val % 4 + 4) / 8 = r.val / 8 := by omega
    have hb0c : ((c.val / 8) * 8 + c.val % 4) / 8 = c.val / 8 ∧ ((c.val / 8) * 8 + c.val % 4 + 4) / 8 = c.val / 8 := by omega
    have hb2r : (((r.val / 8) * 8 + r.val % 4) / 2) % 2 = (r.val / 2) % 2 ∧ (((r.val / 8) * 8 + r.val % 4 + 4) / 2) % 2 = (r.val / 2) % 2 := by omega
    have hb2c : (((c.val / 8) * 8 + c.val % 4) / 2) % 2 = (c.val / 2) % 2 ∧ (((c.val / 8) * 8 + c.val % 4 + 4) / 2) % 2 = (c.val / 2) % 2 := by omega
    have hb3r : ((r.val / 8) * 8 + r.val % 4) % 2 = r.val % 2 ∧ ((r.val / 8) * 8 + r.val % 4 + 4) % 2 = r.val % 2 := by omega
    have hb3c : ((c.val / 8) * 8 + c.val % 4) % 2 = c.val % 2 ∧ ((c.val / 8) * 8 + c.val % 4 + 4) % 2 = c.val % 2 := by omega
    rw [hr0, hc0, hr1, hc1, hb0r.1, hb0r.2, hb0c.1, hb0c.2,
        hb2r.1, hb2r.2, hb2c.1, hb2c.2, hb3r.1, hb3r.2, hb3c.1, hb3c.2]
    rw [← GaussInt.add_mul, ← GaussInt.add_mul, ← GaussInt.mul_add]

private theorem pt2_kron4 (f0 f1 f2 f3 : Nat → Nat → GaussInt) :
    pt2 (kron4 f0 f1 f2 f3) = kron4 f0 f1 (er1 f2) f3 := by
  funext r c; unfold pt2 kron4 er1; dsimp only
  by_cases h : (r.val / 2) % 2 ≠ (c.val / 2) % 2
  · simp [h, GaussInt.mul_zero, GaussInt.zero_mul]
  · simp only [h, ↓reduceIte]
    have hr0 : (((r.val / 4) * 4 + r.val % 2) / 2) % 2 = 0 := by omega
    have hc0 : (((c.val / 4) * 4 + c.val % 2) / 2) % 2 = 0 := by omega
    have hr1 : (((r.val / 4) * 4 + r.val % 2 + 2) / 2) % 2 = 1 := by omega
    have hc1 : (((c.val / 4) * 4 + c.val % 2 + 2) / 2) % 2 = 1 := by omega
    have hb0r : ((r.val / 4) * 4 + r.val % 2) / 8 = r.val / 8 ∧ ((r.val / 4) * 4 + r.val % 2 + 2) / 8 = r.val / 8 := by omega
    have hb0c : ((c.val / 4) * 4 + c.val % 2) / 8 = c.val / 8 ∧ ((c.val / 4) * 4 + c.val % 2 + 2) / 8 = c.val / 8 := by omega
    have hb1r : (((r.val / 4) * 4 + r.val % 2) / 4) % 2 = (r.val / 4) % 2 ∧ (((r.val / 4) * 4 + r.val % 2 + 2) / 4) % 2 = (r.val / 4) % 2 := by omega
    have hb1c : (((c.val / 4) * 4 + c.val % 2) / 4) % 2 = (c.val / 4) % 2 ∧ (((c.val / 4) * 4 + c.val % 2 + 2) / 4) % 2 = (c.val / 4) % 2 := by omega
    have hb3r : ((r.val / 4) * 4 + r.val % 2) % 2 = r.val % 2 ∧ ((r.val / 4) * 4 + r.val % 2 + 2) % 2 = r.val % 2 := by omega
    have hb3c : ((c.val / 4) * 4 + c.val % 2) % 2 = c.val % 2 ∧ ((c.val / 4) * 4 + c.val % 2 + 2) % 2 = c.val % 2 := by omega
    rw [hr0, hc0, hr1, hc1, hb0r.1, hb0r.2, hb0c.1, hb0c.2,
        hb1r.1, hb1r.2, hb1c.1, hb1c.2, hb3r.1, hb3r.2, hb3c.1, hb3c.2]
    rw [← GaussInt.add_mul, ← GaussInt.mul_add]

private theorem pt3_kron4 (f0 f1 f2 f3 : Nat → Nat → GaussInt) :
    pt3 (kron4 f0 f1 f2 f3) = kron4 f0 f1 f2 (er1 f3) := by
  funext r c; unfold pt3 kron4 er1; dsimp only
  by_cases h : r.val % 2 ≠ c.val % 2
  · simp [h, GaussInt.mul_zero]
  · simp only [h, ↓reduceIte]
    have hr0 : ((r.val / 2) * 2) % 2 = 0 := by omega
    have hc0 : ((c.val / 2) * 2) % 2 = 0 := by omega
    have hr1 : ((r.val / 2) * 2 + 1) % 2 = 1 := by omega
    have hc1 : ((c.val / 2) * 2 + 1) % 2 = 1 := by omega
    have hb0r : ((r.val / 2) * 2) / 8 = r.val / 8 ∧ ((r.val / 2) * 2 + 1) / 8 = r.val / 8 := by omega
    have hb0c : ((c.val / 2) * 2) / 8 = c.val / 8 ∧ ((c.val / 2) * 2 + 1) / 8 = c.val / 8 := by omega
    have hb1r : (((r.val / 2) * 2) / 4) % 2 = (r.val / 4) % 2 ∧ (((r.val / 2) * 2 + 1) / 4) % 2 = (r.val / 4) % 2 := by omega
    have hb1c : (((c.val / 2) * 2) / 4) % 2 = (c.val / 4) % 2 ∧ (((c.val / 2) * 2 + 1) / 4) % 2 = (c.val / 4) % 2 := by omega
    have hb2r : (((r.val / 2) * 2) / 2) % 2 = (r.val / 2) % 2 ∧ (((r.val / 2) * 2 + 1) / 2) % 2 = (r.val / 2) % 2 := by omega
    have hb2c : (((c.val / 2) * 2) / 2) % 2 = (c.val / 2) % 2 ∧ (((c.val / 2) * 2 + 1) / 2) % 2 = (c.val / 2) % 2 := by omega
    rw [hr0, hc0, hr1, hc1, hb0r.1, hb0r.2, hb0c.1, hb0c.2,
        hb1r.1, hb1r.2, hb1c.1, hb1c.2, hb2r.1, hb2r.2, hb2c.1, hb2c.2]
    rw [← GaussInt.mul_add]

private theorem pair_last (A y B w : GaussInt) :
    (A * y) * (B * w) = (A * B) * (y * w) := by
  rw [← GaussInt.mul_assoc (A * y) B w,
      GaussInt.mul_assoc A y B,
      GaussInt.mul_comm y B,
      ← GaussInt.mul_assoc A B y,
      GaussInt.mul_assoc (A * B) y w]

private theorem spinFlip4UnitFast_eq_kron4 (a b : Fin 16) :
    spinFlip4UnitFast a b = kron4 (sf1 (a.val / 8) (b.val / 8))
                                  (sf1 ((a.val / 4) % 2) ((b.val / 4) % 2))
                                  (sf1 ((a.val / 2) % 2) ((b.val / 2) % 2))
                                  (sf1 (a.val % 2) (b.val % 2)) := by
  funext r c
  unfold spinFlip4UnitFast Y4 kron4 sf1
  rw [pair_last]
  congr 1; rw [pair_last]
  congr 1; exact pair_last _ _ _ _

private theorem matUnit_eq_kron4 (a b : Fin 16) :
    matUnit a b = kron4 (u1 (a.val / 8) (b.val / 8))
                        (u1 ((a.val / 4) % 2) ((b.val / 4) % 2))
                        (u1 ((a.val / 2) % 2) ((b.val / 2) % 2))
                        (u1 (a.val % 2) (b.val % 2)) := by
  funext r c; unfold matUnit kron4 u1
  by_cases hab : r = a ∧ c = b
  · rcases hab with ⟨rfl, rfl⟩; simp [GaussInt.one_mul]
  · simp only [hab, ↓reduceIte]
    have hneq : ¬(r.val / 8 = a.val / 8 ∧ (r.val / 4) % 2 = (a.val / 4) % 2 ∧
                  (r.val / 2) % 2 = (a.val / 2) % 2 ∧ r.val % 2 = a.val % 2 ∧
                  c.val / 8 = b.val / 8 ∧ (c.val / 4) % 2 = (b.val / 4) % 2 ∧
                  (c.val / 2) % 2 = (b.val / 2) % 2 ∧ c.val % 2 = b.val % 2) := by
      intro hall; apply hab; constructor <;> (apply Fin.ext; omega)
    by_cases h0 : (r.val / 8 == a.val / 8 && c.val / 8 == b.val / 8) = true
    · by_cases h1 : ((r.val / 4) % 2 == (a.val / 4) % 2 && (c.val / 4) % 2 == (b.val / 4) % 2) = true
      · by_cases h2 : ((r.val / 2) % 2 == (a.val / 2) % 2 && (c.val / 2) % 2 == (b.val / 2) % 2) = true
        · have h3 : (r.val % 2 == a.val % 2 && c.val % 2 == b.val % 2) = false := by
            cases h3b : (r.val % 2 == a.val % 2 && c.val % 2 == b.val % 2)
            · rfl
            · exfalso; apply hneq
              simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1 h2 h3b
              exact ⟨h0.1, h1.1, h2.1, h3b.1, h0.2, h1.2, h2.2, h3b.2⟩
          simp [h3, GaussInt.mul_zero]
        · simp [h2, GaussInt.mul_zero, GaussInt.zero_mul]
      · simp [h1, GaussInt.mul_zero, GaussInt.zero_mul]
    · simp [h0, GaussInt.zero_mul]

private theorem matTrace_matUnit (a b : Fin 16) :
    matTrace (matUnit a b) = if a = b then GaussInt.one else GaussInt.zero := by
  unfold matTrace matUnit
  by_cases hab : a = b
  · subst hab
    have h1 : (fun k : Fin 16 => if k = a ∧ k = a then GaussInt.one else GaussInt.zero) =
              (fun k : Fin 16 => if k = a then GaussInt.one else GaussInt.zero) := by
      funext k; simp
    rw [h1, sumFin16_single]; simp
  · have h0 : (fun k : Fin 16 => if k = a ∧ k = b then GaussInt.one else GaussInt.zero) =
              (fun _ => GaussInt.zero) := by
      funext k; by_cases hka : k = a
      · subst hka; simp [hab]
      · simp [hka]
    rw [h0, sumFin16_zero]; simp [hab]

private theorem traceId_eq_kron4_er1 (a b r c : Fin 16) :
    matScale (matTrace (matUnit a b)) matId16 r c =
    kron4 (er1 (u1 (a.val / 8) (b.val / 8)))
          (er1 (u1 ((a.val / 4) % 2) ((b.val / 4) % 2)))
          (er1 (u1 ((a.val / 2) % 2) ((b.val / 2) % 2)))
          (er1 (u1 (a.val % 2) (b.val % 2))) r c := by
  rw [matTrace_matUnit]
  unfold matScale matId16 kron4 er1 u1
  have h1bit : ∀ (x y : Nat), x < 2 → y < 2 →
      ((if 0 == x && 0 == y then GaussInt.one else GaussInt.zero) +
       (if 1 == x && 1 == y then GaussInt.one else GaussInt.zero)) =
      if x = y then GaussInt.one else GaussInt.zero := by
    intro x y hx hy
    have hxc : x = 0 ∨ x = 1 := by omega
    have hyc : y = 0 ∨ y = 1 := by omega
    rcases hxc with rfl | rfl <;> rcases hyc with rfl | rfl <;> decide
  rw [h1bit (a.val / 8) (b.val / 8) (by omega) (by omega),
      h1bit ((a.val / 4) % 2) ((b.val / 4) % 2) (by omega) (by omega),
      h1bit ((a.val / 2) % 2) ((b.val / 2) % 2) (by omega) (by omega),
      h1bit (a.val % 2) (b.val % 2) (by omega) (by omega)]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte, GaussInt.mul_one, Ne, not_true_eq_false]
    by_cases hab : a = b
    · subst hab; simp [GaussInt.one_mul]
    · simp only [hab, ↓reduceIte]
      have hneq : ¬(a.val / 8 = b.val / 8 ∧ (a.val / 4) % 2 = (b.val / 4) % 2 ∧
                    (a.val / 2) % 2 = (b.val / 2) % 2 ∧ a.val % 2 = b.val % 2) := by
        intro hall; apply hab; apply Fin.ext; omega
      by_cases e0 : a.val / 8 = b.val / 8
      · by_cases e1 : (a.val / 4) % 2 = (b.val / 4) % 2
        · by_cases e2 : (a.val / 2) % 2 = (b.val / 2) % 2
          · have e3 : a.val % 2 ≠ b.val % 2 := fun h3 => hneq ⟨e0, e1, e2, h3⟩
            simp [e0, e1, e2, e3, GaussInt.mul_zero]
          · simp [e2, GaussInt.mul_zero, GaussInt.zero_mul]
        · simp [e1, GaussInt.mul_zero, GaussInt.zero_mul]
      · simp [e0, GaussInt.zero_mul]
  · simp only [hrc, ↓reduceIte, GaussInt.mul_zero]
    have hneq : ¬(r.val / 8 = c.val / 8 ∧ (r.val / 4) % 2 = (c.val / 4) % 2 ∧
                  (r.val / 2) % 2 = (c.val / 2) % 2 ∧ r.val % 2 = c.val % 2) := by
      intro hall; apply hrc; apply Fin.ext; omega
    by_cases e0 : r.val / 8 ≠ c.val / 8
    · simp [e0, GaussInt.zero_mul]
    · by_cases e1 : (r.val / 4) % 2 ≠ (c.val / 4) % 2
      · simp [e1, GaussInt.mul_zero, GaussInt.zero_mul]
      · by_cases e2 : (r.val / 2) % 2 ≠ (c.val / 2) % 2
        · simp [e2, GaussInt.mul_zero, GaussInt.zero_mul]
        · have e3 : r.val % 2 ≠ c.val % 2 := by omega
          simp [e3, GaussInt.mul_zero]

/-- **Fundamental Single-Qubit Spin-Flip Lemma (`16` bit tuples, `0.001s`):**
    On one qubit (`a, b, r, c ∈ {0, 1}`):
      - `u_q ∈ {0, 1}`, `e_q ∈ {0, 1}` (purely real booleans),
      - `Y E_{ab}^T Y = (Tr E_{ab}) I_2 - E_{ab}` (`sf1 = er1 u1 - u1`), and
      - `Tr(Y E_{ab}^T Y) I_2 = (Tr E_{ab}) I_2` (`er1 sf1 = er1 u1`). -/
private def uBit (a b r c : Nat) : Bool := (r == a) && (c == b)
private def eBit (a b r c : Nat) : Bool := (a == b) && (r == c)
private def bInt (x : Bool) : GaussInt := if x then GaussInt.one else GaussInt.zero

private theorem single_qubit_spinflip_identities (a b r c : Nat)
    (ha : a < 2) (hb : b < 2) (hr : r < 2) (hc : c < 2) :
    u1 a b r c = bInt (uBit a b r c) ∧
    er1 (u1 a b) r c = bInt (eBit a b r c) ∧
    sf1 a b r c = bInt (eBit a b r c) - bInt (uBit a b r c) ∧
    er1 (sf1 a b) r c = bInt (eBit a b r c) := by
  have ca : a = 0 ∨ a = 1 := by omega
  have cb : b = 0 ∨ b = 1 := by omega
  have cr : r = 0 ∨ r = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases ca with rfl | rfl <;> rcases cb with rfl | rfl <;>
  rcases cr with rfl | rfl <;> rcases cc with rfl | rfl <;> decide

private def allBool (p : Bool → Bool) : Bool := p false && p true

private theorem allBool_sound {p : Bool → Bool} (h : allBool p = true) (b : Bool) : p b = true := by
  unfold allBool at h
  simp only [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def polyT1 (U0 U1 U2 U3 E0 E1 E2 E3 : GaussInt) : GaussInt :=
  E0 * U1 * U2 * U3 + U0 * E1 * U2 * U3 + U0 * U1 * E2 * U3 + U0 * U1 * U2 * E3

private def polyT2 (U0 U1 U2 U3 E0 E1 E2 E3 : GaussInt) : GaussInt :=
  E0 * E1 * U2 * U3 + E0 * U1 * E2 * U3 + E0 * U1 * U2 * E3 +
  U0 * E1 * E2 * U3 + U0 * E1 * U2 * E3 + U0 * U1 * E2 * E3

private def polyT3 (U0 U1 U2 U3 E0 E1 E2 E3 : GaussInt) : GaussInt :=
  E0 * E1 * E2 * U3 + E0 * E1 * U2 * E3 + E0 * U1 * E2 * E3 + U0 * E1 * E2 * E3

private def checkPolyBool (u0 u1b u2 u3 e0 e1 e2 e3 : Bool) : Bool :=
  let U0 := bInt u0;  let U1 := bInt u1b; let U2 := bInt u2;  let U3 := bInt u3
  let E0 := bInt e0;  let E1 := bInt e1;  let E2 := bInt e2;  let E3 := bInt e3
  let S0 := E0 - U0;  let S1 := E1 - U1;  let S2 := E2 - U2;  let S3 := E3 - U3
  let x   := U0 * U1 * U2 * U3
  let xt  := S0 * S1 * S2 * S3
  let id4 := E0 * E1 * E2 * E3
  let t1  := polyT1 U0 U1 U2 U3 E0 E1 E2 E3
  let t2  := polyT2 U0 U1 U2 U3 E0 E1 E2 E3
  let t3  := polyT3 U0 U1 U2 U3 E0 E1 E2 E3
  let t1t := polyT1 S0 S1 S2 S3 E0 E1 E2 E3
  let t2t := polyT2 S0 S1 S2 S3 E0 E1 E2 E3
  (t2 + x + id4 == t1 + t3 + xt) &&
  (t2 - t2t == GaussInt.ofInt 3 * (t3 - GaussInt.ofInt 2 * id4)) &&
  ((t2 - t1) + (t2t - t1t) == GaussInt.ofInt 2 * id4)

set_option maxHeartbeats 1000000 in
private theorem checkPolyBool_all :
    allBool (fun b0 => allBool (fun b1 => allBool (fun b2 => allBool (fun b3 =>
    allBool (fun c0 => allBool (fun c1 => allBool (fun c2 => allBool (fun c3 =>
      checkPolyBool b0 b1 b2 b3 c0 c1 c2 c3)))))))) = true := by decide

private theorem poly_spinflip_256_bools (u0 u1b u2 u3 e0 e1 e2 e3 : Bool) :
    (polyT2 (bInt u0) (bInt u1b) (bInt u2) (bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3) +
     (bInt u0 * bInt u1b * bInt u2 * bInt u3) +
     (bInt e0 * bInt e1 * bInt e2 * bInt e3) =
     polyT1 (bInt u0) (bInt u1b) (bInt u2) (bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3) +
     polyT3 (bInt u0) (bInt u1b) (bInt u2) (bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3) +
     ((bInt e0 - bInt u0) * (bInt e1 - bInt u1b) * (bInt e2 - bInt u2) * (bInt e3 - bInt u3))) ∧
    (polyT2 (bInt u0) (bInt u1b) (bInt u2) (bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3) -
     polyT2 (bInt e0 - bInt u0) (bInt e1 - bInt u1b) (bInt e2 - bInt u2) (bInt e3 - bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3) =
     GaussInt.ofInt 3 * (polyT3 (bInt u0) (bInt u1b) (bInt u2) (bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3) -
       GaussInt.ofInt 2 * (bInt e0 * bInt e1 * bInt e2 * bInt e3))) ∧
    ((polyT2 (bInt u0) (bInt u1b) (bInt u2) (bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3) -
      polyT1 (bInt u0) (bInt u1b) (bInt u2) (bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3)) +
     (polyT2 (bInt e0 - bInt u0) (bInt e1 - bInt u1b) (bInt e2 - bInt u2) (bInt e3 - bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3) -
      polyT1 (bInt e0 - bInt u0) (bInt e1 - bInt u1b) (bInt e2 - bInt u2) (bInt e3 - bInt u3) (bInt e0) (bInt e1) (bInt e2) (bInt e3)) =
     GaussInt.ofInt 2 * (bInt e0 * bInt e1 * bInt e2 * bInt e3)) := by
  have h := allBool_sound (allBool_sound (allBool_sound (allBool_sound
            (allBool_sound (allBool_sound (allBool_sound (allBool_sound checkPolyBool_all u0) u1b) u2) u3)
            e0) e1) e2) e3
  unfold checkPolyBool at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **All-256-Basis-Unit Theorem:** All three 4-qubit spin-flip identities hold on every `E_{ab}`. -/
theorem spin_flip_4qubit_all_256_units (a b r c : Fin 16) :
    (T2 (matUnit a b) r c + matUnit a b r c + matScale (matTrace (matUnit a b)) matId16 r c =
      T1 (matUnit a b) r c + T3 (matUnit a b) r c + spinFlip4 (matUnit a b) r c) ∧
    (T2 (matUnit a b) r c - T2 (spinFlip4 (matUnit a b)) r c =
      GaussInt.ofInt 3 * (T3 (matUnit a b) r c - GaussInt.ofInt 2 * matScale (matTrace (matUnit a b)) matId16 r c)) ∧
    ((T2 (matUnit a b) r c - T1 (matUnit a b) r c) +
     (T2 (spinFlip4 (matUnit a b)) r c - T1 (spinFlip4 (matUnit a b)) r c) =
      GaussInt.ofInt 2 * matScale (matTrace (matUnit a b)) matId16 r c) := by
  have hsf : spinFlip4 (matUnit a b) = spinFlip4UnitFast a b :=
    funext (fun r' => funext (fun c' => spinFlip4_matUnit a b r' c'))
  rw [hsf, traceId_eq_kron4_er1 a b r c, matUnit_eq_kron4 a b, spinFlip4UnitFast_eq_kron4 a b]
  unfold T1 T2 T3
  repeat rw [pt3_kron4]
  repeat rw [pt2_kron4]
  repeat rw [pt1_kron4]
  repeat rw [pt0_kron4]
  unfold kron4
  have q0 := single_qubit_spinflip_identities (a.val / 8) (b.val / 8) (r.val / 8) (c.val / 8)
               (by omega) (by omega) (by omega) (by omega)
  have q1 := single_qubit_spinflip_identities ((a.val / 4) % 2) ((b.val / 4) % 2) ((r.val / 4) % 2) ((c.val / 4) % 2)
               (by omega) (by omega) (by omega) (by omega)
  have q2 := single_qubit_spinflip_identities ((a.val / 2) % 2) ((b.val / 2) % 2) ((r.val / 2) % 2) ((c.val / 2) % 2)
               (by omega) (by omega) (by omega) (by omega)
  have q3 := single_qubit_spinflip_identities (a.val % 2) (b.val % 2) (r.val % 2) (c.val % 2)
               (by omega) (by omega) (by omega) (by omega)
  rw [q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2,
      q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1,
      q0.2.1,   q1.2.1,   q2.2.1,   q3.2.1,
      q0.1,     q1.1,     q2.1,     q3.1]
  exact poly_spinflip_256_bools _ _ _ _ _ _ _ _

-- Linearity infrastructure lifting all 256 basis units to EVERY `X : Mat16`

def sumFin16x16 (f : Fin 16 → Fin 16 → GaussInt) : GaussInt :=
  sumFin16 (fun a => sumFin16 (fun b => f a b))

theorem sumFin16x16_add (f g : Fin 16 → Fin 16 → GaussInt) :
    sumFin16x16 (fun a b => f a b + g a b) = sumFin16x16 f + sumFin16x16 g := by
  unfold sumFin16x16
  have h : (fun a => sumFin16 (fun b => f a b + g a b)) =
           (fun a => sumFin16 (fun b => f a b) + sumFin16 (fun b => g a b)) :=
    funext (fun _ => sumFin16_add _ _)
  rw [h, sumFin16_add]

theorem sumFin16x16_sub (f g : Fin 16 → Fin 16 → GaussInt) :
    sumFin16x16 (fun a b => f a b - g a b) = sumFin16x16 f - sumFin16x16 g := by
  unfold sumFin16x16
  have h : (fun a => sumFin16 (fun b => f a b - g a b)) =
           (fun a => sumFin16 (fun b => f a b) - sumFin16 (fun b => g a b)) :=
    funext (fun _ => sumFin16_sub _ _)
  rw [h, sumFin16_sub]

theorem sumFin16x16_mul_left (s : GaussInt) (f : Fin 16 → Fin 16 → GaussInt) :
    sumFin16x16 (fun a b => s * f a b) = s * sumFin16x16 f := by
  unfold sumFin16x16
  have h : (fun a => sumFin16 (fun b => s * f a b)) =
           (fun a => s * sumFin16 (fun b => f a b)) :=
    funext (fun _ => sumFin16_mul_left s _)
  rw [h, sumFin16_mul_left]

theorem sumFin16x16_mul_right (f : Fin 16 → Fin 16 → GaussInt) (s : GaussInt) :
    sumFin16x16 (fun a b => f a b * s) = sumFin16x16 f * s := by
  unfold sumFin16x16
  have h : (fun a => sumFin16 (fun b => f a b * s)) =
           (fun a => sumFin16 (fun b => f a b) * s) :=
    funext (fun _ => sumFin16_mul_right _ s)
  rw [h, sumFin16_mul_right]

theorem sumFin16x16_zero : sumFin16x16 (fun _ _ => GaussInt.zero) = GaussInt.zero := by
  decide

theorem sumFin16x16_congr {f g : Fin 16 → Fin 16 → GaussInt}
    (h : ∀ a b : Fin 16, f a b = g a b) : sumFin16x16 f = sumFin16x16 g := by
  unfold sumFin16x16; congr 1; funext a; congr 1; funext b; exact h a b

theorem mat16_expand (X : Mat16) (r c : Fin 16) :
    X r c = sumFin16x16 (fun a b => X a b * matUnit a b r c) := by
  unfold sumFin16x16 matUnit
  have inner : ∀ a : Fin 16,
      sumFin16 (fun b => X a b * (if r = a ∧ c = b then GaussInt.one else GaussInt.zero)) =
      if a = r then X a c else GaussInt.zero := by
    intro a; by_cases har : a = r
    · subst har
      have h1 : (fun b => X a b * (if a = a ∧ c = b then GaussInt.one else GaussInt.zero)) =
                (fun b => if b = c then X a c else GaussInt.zero) := by
        funext b; by_cases hbc : b = c
        · subst hbc; simp [GaussInt.mul_one]
        · simp [hbc, Ne.symm hbc, GaussInt.mul_zero]
      rw [h1, sumFin16_single]; simp
    · have h0 : (fun b => X a b * (if r = a ∧ c = b then GaussInt.one else GaussInt.zero)) =
                (fun _ => GaussInt.zero) := by
        funext b; simp [Ne.symm har, GaussInt.mul_zero]
      rw [h0, sumFin16_zero]; simp [har]
  have houter : (fun a => sumFin16 (fun b => X a b * (if r = a ∧ c = b then GaussInt.one else GaussInt.zero))) =
                (fun a => if a = r then X a c else GaussInt.zero) := funext inner
  rw [houter]
  have hfinal : (fun a => if a = r then X a c else GaussInt.zero) =
                (fun a => if a = r then X r c else GaussInt.zero) := by
    funext a; by_cases h : a = r <;> simp [h]
  rw [hfinal, sumFin16_single]

theorem spinFlip4_expand (X : Mat16) (r c : Fin 16) :
    spinFlip4 X r c = sumFin16x16 (fun a b => X a b * spinFlip4 (matUnit a b) r c) := by
  rw [sumFin16x16_congr (fun a b => by rw [spinFlip4_matUnit a b r c])]
  unfold spinFlip4 spinFlip4UnitFast matMul matTrans sumFin16x16
  apply sumFin16_congr; intro a
  rw [← sumFin16_mul_right]
  apply sumFin16_congr; intro b
  dsimp only
  rw [GaussInt.mul_comm (Y4 r b) (X a b), GaussInt.mul_assoc]

theorem pt0_linear (X Y : Mat16) (F : Fin 16 → Fin 16 → Mat16)
    (hexp : ∀ r' c' : Fin 16, Y r' c' = sumFin16x16 (fun a b => X a b * F a b r' c'))
    (r c : Fin 16) :
    pt0 Y r c = sumFin16x16 (fun a b => X a b * pt0 (F a b) r c) := by
  unfold pt0; dsimp only; split
  · symm
    have h0 : (fun a b => X a b * GaussInt.zero) = (fun _ _ => GaussInt.zero) :=
      funext (fun _ => funext (fun _ => GaussInt.mul_zero _))
    rw [h0, sumFin16x16_zero]
  · rw [hexp _ _, hexp _ _, ← sumFin16x16_add]
    exact sumFin16x16_congr (fun _ _ => (GaussInt.mul_add _ _ _).symm)

theorem pt1_linear (X Y : Mat16) (F : Fin 16 → Fin 16 → Mat16)
    (hexp : ∀ r' c' : Fin 16, Y r' c' = sumFin16x16 (fun a b => X a b * F a b r' c'))
    (r c : Fin 16) :
    pt1 Y r c = sumFin16x16 (fun a b => X a b * pt1 (F a b) r c) := by
  unfold pt1; dsimp only; split
  · symm
    have h0 : (fun a b => X a b * GaussInt.zero) = (fun _ _ => GaussInt.zero) :=
      funext (fun _ => funext (fun _ => GaussInt.mul_zero _))
    rw [h0, sumFin16x16_zero]
  · rw [hexp _ _, hexp _ _, ← sumFin16x16_add]
    exact sumFin16x16_congr (fun _ _ => (GaussInt.mul_add _ _ _).symm)

theorem pt2_linear (X Y : Mat16) (F : Fin 16 → Fin 16 → Mat16)
    (hexp : ∀ r' c' : Fin 16, Y r' c' = sumFin16x16 (fun a b => X a b * F a b r' c'))
    (r c : Fin 16) :
    pt2 Y r c = sumFin16x16 (fun a b => X a b * pt2 (F a b) r c) := by
  unfold pt2; dsimp only; split
  · symm
    have h0 : (fun a b => X a b * GaussInt.zero) = (fun _ _ => GaussInt.zero) :=
      funext (fun _ => funext (fun _ => GaussInt.mul_zero _))
    rw [h0, sumFin16x16_zero]
  · rw [hexp _ _, hexp _ _, ← sumFin16x16_add]
    exact sumFin16x16_congr (fun _ _ => (GaussInt.mul_add _ _ _).symm)

theorem pt3_linear (X Y : Mat16) (F : Fin 16 → Fin 16 → Mat16)
    (hexp : ∀ r' c' : Fin 16, Y r' c' = sumFin16x16 (fun a b => X a b * F a b r' c'))
    (r c : Fin 16) :
    pt3 Y r c = sumFin16x16 (fun a b => X a b * pt3 (F a b) r c) := by
  unfold pt3; dsimp only; split
  · symm
    have h0 : (fun a b => X a b * GaussInt.zero) = (fun _ _ => GaussInt.zero) :=
      funext (fun _ => funext (fun _ => GaussInt.mul_zero _))
    rw [h0, sumFin16x16_zero]
  · rw [hexp _ _, hexp _ _, ← sumFin16x16_add]
    exact sumFin16x16_congr (fun _ _ => (GaussInt.mul_add _ _ _).symm)

theorem T1_linear (X Y : Mat16) (F : Fin 16 → Fin 16 → Mat16)
    (hexp : ∀ r' c' : Fin 16, Y r' c' = sumFin16x16 (fun a b => X a b * F a b r' c'))
    (r c : Fin 16) :
    T1 Y r c = sumFin16x16 (fun a b => X a b * T1 (F a b) r c) := by
  unfold T1
  rw [pt0_linear X Y F hexp r c, pt1_linear X Y F hexp r c,
      pt2_linear X Y F hexp r c, pt3_linear X Y F hexp r c]
  repeat rw [← sumFin16x16_add]
  exact sumFin16x16_congr (fun _ _ => by repeat rw [GaussInt.mul_add])

theorem T2_linear (X Y : Mat16) (F : Fin 16 → Fin 16 → Mat16)
    (hexp : ∀ r' c' : Fin 16, Y r' c' = sumFin16x16 (fun a b => X a b * F a b r' c'))
    (r c : Fin 16) :
    T2 Y r c = sumFin16x16 (fun a b => X a b * T2 (F a b) r c) := by
  unfold T2
  rw [pt0_linear X (pt1 Y) (fun a b => pt1 (F a b)) (pt1_linear X Y F hexp) r c,
      pt0_linear X (pt2 Y) (fun a b => pt2 (F a b)) (pt2_linear X Y F hexp) r c,
      pt0_linear X (pt3 Y) (fun a b => pt3 (F a b)) (pt3_linear X Y F hexp) r c,
      pt1_linear X (pt2 Y) (fun a b => pt2 (F a b)) (pt2_linear X Y F hexp) r c,
      pt1_linear X (pt3 Y) (fun a b => pt3 (F a b)) (pt3_linear X Y F hexp) r c,
      pt2_linear X (pt3 Y) (fun a b => pt3 (F a b)) (pt3_linear X Y F hexp) r c]
  repeat rw [← sumFin16x16_add]
  exact sumFin16x16_congr (fun _ _ => by repeat rw [GaussInt.mul_add])

theorem T3_linear (X Y : Mat16) (F : Fin 16 → Fin 16 → Mat16)
    (hexp : ∀ r' c' : Fin 16, Y r' c' = sumFin16x16 (fun a b => X a b * F a b r' c'))
    (r c : Fin 16) :
    T3 Y r c = sumFin16x16 (fun a b => X a b * T3 (F a b) r c) := by
  unfold T3
  rw [pt0_linear X _ (fun a b => pt1 (pt2 (F a b))) (pt1_linear X _ _ (pt2_linear X Y F hexp)) r c,
      pt0_linear X _ (fun a b => pt1 (pt3 (F a b))) (pt1_linear X _ _ (pt3_linear X Y F hexp)) r c,
      pt0_linear X _ (fun a b => pt2 (pt3 (F a b))) (pt2_linear X _ _ (pt3_linear X Y F hexp)) r c,
      pt1_linear X _ (fun a b => pt2 (pt3 (F a b))) (pt2_linear X _ _ (pt3_linear X Y F hexp)) r c]
  repeat rw [← sumFin16x16_add]
  exact sumFin16x16_congr (fun _ _ => by repeat rw [GaussInt.mul_add])

theorem matTrace16_expand (X : Mat16) :
    matTrace X = sumFin16x16 (fun a b => X a b * matTrace (matUnit a b)) := by
  unfold matTrace matUnit sumFin16x16
  congr 1; funext a
  have htr : ∀ b : Fin 16,
      sumFin16 (fun k => if k = a ∧ k = b then GaussInt.one else GaussInt.zero) =
      if b = a then GaussInt.one else GaussInt.zero := by
    intro b; by_cases hba : b = a
    · subst hba
      have h1 : (fun k : Fin 16 => if k = b ∧ k = b then GaussInt.one else GaussInt.zero) =
                (fun k : Fin 16 => if k = b then GaussInt.one else GaussInt.zero) := by
        funext k; simp
      rw [h1, sumFin16_single]; simp
    · have h0 : (fun k : Fin 16 => if k = a ∧ k = b then GaussInt.one else GaussInt.zero) =
                (fun _ => GaussInt.zero) := by
        funext k; by_cases hka : k = a
        · subst hka; simp [Ne.symm hba]
        · simp [hka]
      rw [h0, sumFin16_zero]; simp [hba]
  have h2 : (fun b => X a b * sumFin16 (fun k => if k = a ∧ k = b then GaussInt.one else GaussInt.zero)) =
            (fun b => if b = a then X a a else GaussInt.zero) := by
    funext b; rw [htr b]; by_cases hba : b = a
    · subst hba; simp [GaussInt.mul_one]
    · simp [hba, GaussInt.mul_zero]
  rw [h2, sumFin16_single]

theorem scale_trace_id_expand (X : Mat16) (r c : Fin 16) :
    matScale (matTrace X) matId16 r c =
    sumFin16x16 (fun a b => X a b * matScale (matTrace (matUnit a b)) matId16 r c) := by
  unfold matScale
  rw [matTrace16_expand X, ← sumFin16x16_mul_right]
  exact sumFin16x16_congr (fun _ _ => GaussInt.mul_assoc _ _ _)

/-- **Lemma 2.1, first identity (reconstruction):**
    `T_2(X) + X + Tr(X) I_16 = T_1(X) + T_3(X) + Y^{⊗4} X^T Y^{⊗4}` for EVERY `X ∈ M_16(Z[i])`. -/
theorem four_qubit_reconstruction_universal (X : Mat16) (r c : Fin 16) :
    T2 X r c + X r c + matScale (matTrace X) matId16 r c =
    T1 X r c + T3 X r c + spinFlip4 X r c := by
  rw [T2_linear X X matUnit (mat16_expand X) r c,
      T1_linear X X matUnit (mat16_expand X) r c,
      T3_linear X X matUnit (mat16_expand X) r c,
      scale_trace_id_expand X r c,
      spinFlip4_expand X r c]
  conv => lhs; arg 1; arg 2; rw [mat16_expand X r c]
  rw [← sumFin16x16_add, ← sumFin16x16_add, ← sumFin16x16_add, ← sumFin16x16_add]
  refine sumFin16x16_congr (fun a b => ?_)
  rw [← GaussInt.mul_add, ← GaussInt.mul_add, ← GaussInt.mul_add, ← GaussInt.mul_add]
  rw [(spin_flip_4qubit_all_256_units a b r c).1]

/-- **Lemma 2.1, second identity (`T_2` spin-flip antisymmetry):**
    `T_2(X) - T_2(X̃) = 3 (T_3(X) - 2 Tr(X) I_16)` for EVERY `X ∈ M_16(Z[i])`. -/
theorem four_qubit_T2_antisymmetry_universal (X : Mat16) (r c : Fin 16) :
    T2 X r c - T2 (spinFlip4 X) r c =
    GaussInt.ofInt 3 * (T3 X r c - GaussInt.ofInt 2 * matScale (matTrace X) matId16 r c) := by
  rw [T2_linear X X matUnit (mat16_expand X) r c,
      T2_linear X (spinFlip4 X) (fun a b => spinFlip4 (matUnit a b)) (spinFlip4_expand X) r c,
      T3_linear X X matUnit (mat16_expand X) r c,
      scale_trace_id_expand X r c,
      ← sumFin16x16_sub, ← sumFin16x16_mul_left, ← sumFin16x16_sub, ← sumFin16x16_mul_left]
  refine sumFin16x16_congr (fun a b => ?_)
  rw [← GaussInt.mul_sub]
  rw [(spin_flip_4qubit_all_256_units a b r c).2.1]
  have hcomm3 : ∀ y : GaussInt, GaussInt.ofInt 3 * (X a b * y) = X a b * (GaussInt.ofInt 3 * y) := by
    intro y; rw [← GaussInt.mul_assoc, GaussInt.mul_comm (GaussInt.ofInt 3) (X a b), GaussInt.mul_assoc]
  have hcomm2 : ∀ y : GaussInt, GaussInt.ofInt 2 * (X a b * y) = X a b * (GaussInt.ofInt 2 * y) := by
    intro y; rw [← GaussInt.mul_assoc, GaussInt.mul_comm (GaussInt.ofInt 2) (X a b), GaussInt.mul_assoc]
  rw [hcomm2, ← GaussInt.mul_sub, hcomm3]

/-- **Lemma 2.1, third identity (`Φ = T_2 - T_1` reflection):**
    `(T_2 - T_1)(X + X̃) = 2 Tr(X) I_16` for EVERY `X ∈ M_16(Z[i])`. -/
theorem four_qubit_Phi_reflection_universal (X : Mat16) (r c : Fin 16) :
    (T2 X r c - T1 X r c) + (T2 (spinFlip4 X) r c - T1 (spinFlip4 X) r c) =
    GaussInt.ofInt 2 * matScale (matTrace X) matId16 r c := by
  rw [T2_linear X X matUnit (mat16_expand X) r c,
      T1_linear X X matUnit (mat16_expand X) r c,
      T2_linear X (spinFlip4 X) (fun a b => spinFlip4 (matUnit a b)) (spinFlip4_expand X) r c,
      T1_linear X (spinFlip4 X) (fun a b => spinFlip4 (matUnit a b)) (spinFlip4_expand X) r c,
      scale_trace_id_expand X r c,
      ← sumFin16x16_sub, ← sumFin16x16_sub, ← sumFin16x16_add, ← sumFin16x16_mul_left]
  refine sumFin16x16_congr (fun a b => ?_)
  rw [← GaussInt.mul_sub, ← GaussInt.mul_sub, ← GaussInt.mul_add]
  rw [(spin_flip_4qubit_all_256_units a b r c).2.2]
  rw [← GaussInt.mul_assoc, GaussInt.mul_comm (X a b) (GaussInt.ofInt 2), GaussInt.mul_assoc]

/-! ## 3. Theorem 3.1, Case 1: integer counting inequality (k ≥ 1) -/

def schmidtAt (p0 p1 p2 p3 : Int) (idx : Nat) : Int :=
  match idx with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | _ => p3

def pairEigenval (p0 p1 p2 p3 : Int) (cell : Fin 16) : Int :=
  schmidtAt p0 p1 p2 p3 (cell.val / 4) + schmidtAt p0 p1 p2 p3 (cell.val % 4)

def sumIntFin16 (f : Fin 16 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

def subsetSize16 (sel : Fin 16 → Bool) : Int :=
  sumIntFin16 (fun c => if sel c then 1 else 0)

def pairConeCoeff (j : Nat) (cell : Fin 16) : Int :=
  (if cell.val / 4 ≤ j then 1 else 0) + (if cell.val % 4 ≤ j then 1 else 0)

private theorem pairEigenval_cone_decomp (p0 p1 p2 p3 : Int) (cell : Fin 16) :
    pairEigenval p0 p1 p2 p3 cell =
      pairConeCoeff 0 cell * (p0 - p1) +
      pairConeCoeff 1 cell * (p1 - p2) +
      pairConeCoeff 2 cell * (p2 - p3) +
      pairConeCoeff 3 cell * p3 := by
  rcases cell with ⟨cv, hlt⟩
  have hc : cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 ∨ cv = 4 ∨ cv = 5 ∨ cv = 6 ∨ cv = 7 ∨
            cv = 8 ∨ cv = 9 ∨ cv = 10 ∨ cv = 11 ∨ cv = 12 ∨ cv = 13 ∨ cv = 14 ∨ cv = 15 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [pairEigenval, schmidtAt, pairConeCoeff]; omega)

private theorem cell_cone0_le (b : Bool) (c : Fin 16) :
    (if b then pairConeCoeff 0 c else 0) ≤ (if b then 1 else 0) + (if c == 0 then 1 else 0) := by
  have hall : allFin16 (fun x => allBool (fun bv =>
      decide ((if bv then pairConeCoeff 0 x else 0) ≤ (if bv then 1 else 0) + (if x == 0 then 1 else 0)))) = true := by
    decide
  have h := allBool_sound (allFin16_sound hall c) b
  exact of_decide_eq_true h

private theorem cell_coneJ_le (j : Nat) (b : Bool) (c : Fin 16) :
    (if b then pairConeCoeff j c else 0) ≤ 2 * (if b then 1 else 0) := by
  unfold pairConeCoeff; cases b <;> simp <;> omega

private theorem subset_cone_bounds (sel : Fin 16 → Bool) :
    sumIntFin16 (fun c => if sel c then pairConeCoeff 0 c else 0) ≤ subsetSize16 sel + 1 ∧
    sumIntFin16 (fun c => if sel c then pairConeCoeff 1 c else 0) ≤ 2 * subsetSize16 sel ∧
    sumIntFin16 (fun c => if sel c then pairConeCoeff 2 c else 0) ≤ 2 * subsetSize16 sel ∧
    sumIntFin16 (fun c => if sel c then pairConeCoeff 3 c else 0) ≤ 2 * subsetSize16 sel := by
  have h0_0  := cell_cone0_le (sel 0)  0;  have h0_1  := cell_cone0_le (sel 1)  1
  have h0_2  := cell_cone0_le (sel 2)  2;  have h0_3  := cell_cone0_le (sel 3)  3
  have h0_4  := cell_cone0_le (sel 4)  4;  have h0_5  := cell_cone0_le (sel 5)  5
  have h0_6  := cell_cone0_le (sel 6)  6;  have h0_7  := cell_cone0_le (sel 7)  7
  have h0_8  := cell_cone0_le (sel 8)  8;  have h0_9  := cell_cone0_le (sel 9)  9
  have h0_10 := cell_cone0_le (sel 10) 10; have h0_11 := cell_cone0_le (sel 11) 11
  have h0_12 := cell_cone0_le (sel 12) 12; have h0_13 := cell_cone0_le (sel 13) 13
  have h0_14 := cell_cone0_le (sel 14) 14; have h0_15 := cell_cone0_le (sel 15) 15
  have hj : ∀ j : Nat, sumIntFin16 (fun c => if sel c then pairConeCoeff j c else 0) ≤ 2 * subsetSize16 sel := by
    intro j
    have c0  := cell_coneJ_le j (sel 0)  0;  have c1  := cell_coneJ_le j (sel 1)  1
    have c2  := cell_coneJ_le j (sel 2)  2;  have c3  := cell_coneJ_le j (sel 3)  3
    have c4  := cell_coneJ_le j (sel 4)  4;  have c5  := cell_coneJ_le j (sel 5)  5
    have c6  := cell_coneJ_le j (sel 6)  6;  have c7  := cell_coneJ_le j (sel 7)  7
    have c8  := cell_coneJ_le j (sel 8)  8;  have c9  := cell_coneJ_le j (sel 9)  9
    have c10 := cell_coneJ_le j (sel 10) 10; have c11 := cell_coneJ_le j (sel 11) 11
    have c12 := cell_coneJ_le j (sel 12) 12; have c13 := cell_coneJ_le j (sel 13) 13
    have c14 := cell_coneJ_le j (sel 14) 14; have c15 := cell_coneJ_le j (sel 15) 15
    unfold subsetSize16 sumIntFin16; dsimp only; omega
  refine ⟨?_, hj 1, hj 2, hj 3⟩
  have z0  : ((0  : Fin 16) == 0) = true  := rfl
  have z1  : ((1  : Fin 16) == 0) = false := rfl
  have z2  : ((2  : Fin 16) == 0) = false := rfl
  have z3  : ((3  : Fin 16) == 0) = false := rfl
  have z4  : ((4  : Fin 16) == 0) = false := rfl
  have z5  : ((5  : Fin 16) == 0) = false := rfl
  have z6  : ((6  : Fin 16) == 0) = false := rfl
  have z7  : ((7  : Fin 16) == 0) = false := rfl
  have z8  : ((8  : Fin 16) == 0) = false := rfl
  have z9  : ((9  : Fin 16) == 0) = false := rfl
  have z10 : ((10 : Fin 16) == 0) = false := rfl
  have z11 : ((11 : Fin 16) == 0) = false := rfl
  have z12 : ((12 : Fin 16) == 0) = false := rfl
  have z13 : ((13 : Fin 16) == 0) = false := rfl
  have z14 : ((14 : Fin 16) == 0) = false := rfl
  have z15 : ((15 : Fin 16) == 0) = false := rfl
  rw [z0]  at h0_0;  rw [z1]  at h0_1;  rw [z2]  at h0_2;  rw [z3]  at h0_3
  rw [z4]  at h0_4;  rw [z5]  at h0_5;  rw [z6]  at h0_6;  rw [z7]  at h0_7
  rw [z8]  at h0_8;  rw [z9]  at h0_9;  rw [z10] at h0_10; rw [z11] at h0_11
  rw [z12] at h0_12; rw [z13] at h0_13; rw [z14] at h0_14; rw [z15] at h0_15
  simp only [Bool.false_eq_true, ↓reduceIte] at h0_0 h0_1 h0_2 h0_3 h0_4 h0_5 h0_6 h0_7 h0_8 h0_9 h0_10 h0_11 h0_12 h0_13 h0_14 h0_15
  unfold subsetSize16 sumIntFin16; dsimp only
  omega

private theorem sumIntFin16_add (f g : Fin 16 → Int) :
    sumIntFin16 (fun c => f c + g c) = sumIntFin16 f + sumIntFin16 g := by
  unfold sumIntFin16; dsimp only; omega

private theorem sumIntFin16_mul_right (f : Fin 16 → Int) (s : Int) :
    sumIntFin16 (fun c => f c * s) = sumIntFin16 f * s := by
  unfold sumIntFin16; dsimp only; repeat rw [Int.add_mul]

private theorem sumIntFin16_cone_ident (p0 p1 p2 p3 : Int) (sel : Fin 16 → Bool) :
    sumIntFin16 (fun c => if sel c then pairEigenval p0 p1 p2 p3 c else 0) =
      sumIntFin16 (fun c => if sel c then pairConeCoeff 0 c else 0) * (p0 - p1) +
      sumIntFin16 (fun c => if sel c then pairConeCoeff 1 c else 0) * (p1 - p2) +
      sumIntFin16 (fun c => if sel c then pairConeCoeff 2 c else 0) * (p2 - p3) +
      sumIntFin16 (fun c => if sel c then pairConeCoeff 3 c else 0) * p3 := by
  have hfn : (fun c => if sel c then pairEigenval p0 p1 p2 p3 c else 0) =
             (fun c =>
               ((if sel c then pairConeCoeff 0 c else 0) * (p0 - p1) +
                (if sel c then pairConeCoeff 1 c else 0) * (p1 - p2)) +
               ((if sel c then pairConeCoeff 2 c else 0) * (p2 - p3) +
                (if sel c then pairConeCoeff 3 c else 0) * p3)) := by
    funext c; cases sel c
    · simp
    · simp only [↓reduceIte, pairEigenval_cone_decomp]; omega
  rw [hfn, sumIntFin16_add, sumIntFin16_add, sumIntFin16_add,
      sumIntFin16_mul_right, sumIntFin16_mul_right, sumIntFin16_mul_right, sumIntFin16_mul_right]
  omega

/-- **Theorem 3.1, Case 1 (integer counting inequality, `k ≥ 1`):**
    For ALL ordered weights `p0 ≥ p1 ≥ p2 ≥ p3 ≥ 0` and EVERY subset `sel : Fin 16 → Bool`
    of cardinality `k = subsetSize16 sel ≥ 1`:
      `∑_{c : sel c} (p_{a(c)} + p_{b(c)}) ≤ (k + 1) * (p0 + p1 + p2 + p3)`. -/
theorem bipartite_matching_ky_fan_bound
    (p0 p1 p2 p3 : Int) (hp01 : p1 ≤ p0) (hp12 : p2 ≤ p1) (hp23 : p3 ≤ p2) (hp3 : 0 ≤ p3)
    (sel : Fin 16 → Bool) (hk : 1 ≤ subsetSize16 sel) :
    sumIntFin16 (fun c => if sel c then pairEigenval p0 p1 p2 p3 c else 0) ≤
      (subsetSize16 sel + 1) * (p0 + p1 + p2 + p3) := by
  rw [sumIntFin16_cone_ident]
  obtain ⟨hb0, hb1, hb2, hb3⟩ := subset_cone_bounds sel
  have hd0 : 0 ≤ p0 - p1 := by omega
  have hd1 : 0 ≤ p1 - p2 := by omega
  have hd2 : 0 ≤ p2 - p3 := by omega
  have hm0 : sumIntFin16 (fun c => if sel c then pairConeCoeff 0 c else 0) * (p0 - p1) ≤
             (subsetSize16 sel + 1) * (p0 - p1) := Int.mul_le_mul_of_nonneg_right hb0 hd0
  have hm1 : sumIntFin16 (fun c => if sel c then pairConeCoeff 1 c else 0) * (p1 - p2) ≤
             (2 * (subsetSize16 sel + 1)) * (p1 - p2) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hd1
  have hm2 : sumIntFin16 (fun c => if sel c then pairConeCoeff 2 c else 0) * (p2 - p3) ≤
             (3 * (subsetSize16 sel + 1)) * (p2 - p3) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hd2
  have hm3 : sumIntFin16 (fun c => if sel c then pairConeCoeff 3 c else 0) * p3 ≤
             (4 * (subsetSize16 sel + 1)) * p3 :=
    Int.mul_le_mul_of_nonneg_right (by omega) hp3
  have hrhs : (subsetSize16 sel + 1) * (p0 - p1) +
              (2 * (subsetSize16 sel + 1)) * (p1 - p2) +
              (3 * (subsetSize16 sel + 1)) * (p2 - p3) +
              (4 * (subsetSize16 sel + 1)) * p3 =
              (subsetSize16 sel + 1) * (p0 + p1 + p2 + p3) := by
    have k_eq : ∀ k : Int,
        k * (p0 - p1) + (2 * k) * (p1 - p2) + (3 * k) * (p2 - p3) + (4 * k) * p3 =
        k * (p0 + p1 + p2 + p3) := by
      intro k
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_add]
      repeat rw [Int.mul_assoc]
      omega
    exact k_eq (subsetSize16 sel + 1)
  omega

/-! ## 4. Theorem 4.2: Bell-diagonal arithmetic for the threshold `t* = 3/7` (Choi data supplied as input) -/

def sumFin4 (f : Fin 4 → Int) : Int := f 0 + f 1 + f 2 + f 3

def allFin4 (p : Fin 4 → Bool) : Bool := p 0 && p 1 && p 2 && p 3

theorem allFin4_sound {p : Fin 4 → Bool} (h : allFin4 p = true) : ∀ i : Fin 4, p i = true := by
  unfold allFin4 at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  intro ⟨iv, hlt⟩
  have hc : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

def sumFin4_4 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Int) : Int :=
  sumFin4 (fun b0 => sumFin4 (fun b1 => sumFin4 (fun b2 => sumFin4 (fun b3 => f b0 b1 b2 b3))))

private theorem sumFin4_add (f g : Fin 4 → Int) :
    sumFin4 (fun x => f x + g x) = sumFin4 f + sumFin4 g := by
  unfold sumFin4; dsimp only; omega

private theorem sumFin4_mul_left (s : Int) (f : Fin 4 → Int) :
    sumFin4 (fun x => s * f x) = s * sumFin4 f := by
  unfold sumFin4; dsimp only; repeat rw [Int.mul_add]

private theorem sumFin4_mul_right (f : Fin 4 → Int) (s : Int) :
    sumFin4 (fun x => f x * s) = sumFin4 f * s := by
  unfold sumFin4; dsimp only; repeat rw [Int.add_mul]

private theorem sumFin4_4_add (f g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Int) :
    sumFin4_4 (fun b0 b1 b2 b3 => f b0 b1 b2 b3 + g b0 b1 b2 b3) = sumFin4_4 f + sumFin4_4 g := by
  unfold sumFin4_4
  simp only [sumFin4_add]

private theorem sumFin4_4_scale (s : Int) (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Int) :
    sumFin4_4 (fun b0 b1 b2 b3 => s * f b0 b1 b2 b3) = s * sumFin4_4 f := by
  unfold sumFin4_4
  simp only [sumFin4_mul_left]

private theorem sumFin4_4_kron (f0 f1 f2 f3 : Fin 4 → Int) :
    sumFin4_4 (fun b0 b1 b2 b3 => f0 b0 * f1 b1 * f2 b2 * f3 b3) =
    sumFin4 f0 * sumFin4 f1 * sumFin4 f2 * sumFin4 f3 := by
  unfold sumFin4_4
  simp only [Int.mul_assoc, sumFin4_mul_left, sumFin4_mul_right]

/-- Scaled single-pair partial-transpose table `2 * H_1 ∈ {-1, +1}` on Bell projectors.
    Hard-coded input (derived from the Bell vectors in certify_main.py, Part 3). -/
def h1Bell (a b : Fin 4) : Int :=
  if (a == 0 && b == 3) || (a == 3 && b == 0) || (a == 1 && b == 2) || (a == 2 && b == 1) then -1
  else 1

/-- Exact `256 × 256` scaled 4-qubit Bell partial transpose `16 * H_4 = (2 H_1)^{⊗ 4}`. -/
def h4Bell (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 4) : Int :=
  h1Bell a0 b0 * h1Bell a1 b1 * h1Bell a2 b2 * h1Bell a3 b3

def bellWeight4 (a0 a1 a2 a3 : Fin 4) : Nat :=
  (if a0 != 0 then 1 else 0) + (if a1 != 0 then 1 else 0) +
  (if a2 != 0 then 1 else 0) + (if a3 != 0 then 1 else 0)

def singletCount4 (a0 a1 a2 a3 : Fin 4) : Nat :=
  (if a0 == 3 then 1 else 0) + (if a1 == 3 then 1 else 0) +
  (if a2 == 3 then 1 else 0) + (if a3 == 3 then 1 else 0)

/-- Bell-diagonal eigenvalues of the Choi matrix of `Φ = T2 - T1` (paper, Theorem 4.2).
    Hard-coded input (derived from T1, T2 in certify_main.py, Part 3). -/
def jBell4 (a0 a1 a2 a3 : Fin 4) : Int :=
  let w := bellWeight4 a0 a1 a2 a3
  if w == 0 then -8 else if w == 1 || w == 2 then 4 else 0

def p7Bell4 (a0 a1 a2 a3 : Fin 4) : Int :=
  let w := bellWeight4 a0 a1 a2 a3
  if w == 2 then 24 else if w == 1 then 32 else 0

def q7Bell4 (a0 a1 a2 a3 : Fin 4) : Int :=
  let r := singletCount4 a0 a1 a2 a3
  if r == 1 then 8 else if r == 4 then 16 else 0

def sig4536Bell4 (a0 a1 a2 a3 : Fin 4) : Int :=
  let w := bellWeight4 a0 a1 a2 a3
  if w == 4 then 25 else if w == 3 then 21 else if w == 0 then 243 else 0

-- Single-site indicator factors for fast tensor contraction (`256 × 16` instead of `256 × 256`!)
private def isS (b : Fin 4) : Int := if b == 3 then 1 else 0
private def isT (b : Fin 4) : Int := if b != 3 then 1 else 0
private def isP (b : Fin 4) : Int := if b == 0 then 1 else 0
private def isN (b : Fin 4) : Int := if b != 0 then 1 else 0

private theorem q7Bell4_tensor_eq (b0 b1 b2 b3 : Fin 4) :
    q7Bell4 b0 b1 b2 b3 =
      8 * (isS b0 * isT b1 * isT b2 * isT b3) +
      8 * (isT b0 * isS b1 * isT b2 * isT b3) +
      8 * (isT b0 * isT b1 * isS b2 * isT b3) +
      8 * (isT b0 * isT b1 * isT b2 * isS b3) +
      16 * (isS b0 * isS b1 * isS b2 * isS b3) := by
  have h : allFin4 (fun x0 => allFin4 (fun x1 => allFin4 (fun x2 => allFin4 (fun x3 =>
    q7Bell4 x0 x1 x2 x3 ==
      8 * (isS x0 * isT x1 * isT x2 * isT x3) +
      8 * (isT x0 * isS x1 * isT x2 * isT x3) +
      8 * (isT x0 * isT x1 * isS x2 * isT x3) +
      8 * (isT x0 * isT x1 * isT x2 * isS x3) +
      16 * (isS x0 * isS x1 * isS x2 * isS x3))))) = true := by decide
  have hx := allFin4_sound (allFin4_sound (allFin4_sound (allFin4_sound h b0) b1) b2) b3
  exact of_decide_eq_true (by simpa [beq_iff_eq] using hx)

private theorem sig4536Bell4_tensor_eq (b0 b1 b2 b3 : Fin 4) :
    sig4536Bell4 b0 b1 b2 b3 =
      25 * (isN b0 * isN b1 * isN b2 * isN b3) +
      21 * (isP b0 * isN b1 * isN b2 * isN b3) +
      21 * (isN b0 * isP b1 * isN b2 * isN b3) +
      21 * (isN b0 * isN b1 * isP b2 * isN b3) +
      21 * (isN b0 * isN b1 * isN b2 * isP b3) +
      243 * (isP b0 * isP b1 * isP b2 * isP b3) := by
  have h : allFin4 (fun x0 => allFin4 (fun x1 => allFin4 (fun x2 => allFin4 (fun x3 =>
    sig4536Bell4 x0 x1 x2 x3 ==
      25 * (isN x0 * isN x1 * isN x2 * isN x3) +
      21 * (isP x0 * isN x1 * isN x2 * isN x3) +
      21 * (isN x0 * isP x1 * isN x2 * isN x3) +
      21 * (isN x0 * isN x1 * isP x2 * isN x3) +
      21 * (isN x0 * isN x1 * isN x2 * isP x3) +
      243 * (isP x0 * isP x1 * isP x2 * isP x3))))) = true := by decide
  have hx := allFin4_sound (allFin4_sound (allFin4_sound (allFin4_sound h b0) b1) b2) b3
  exact of_decide_eq_true (by simpa [beq_iff_eq] using hx)

private theorem h4_mul_kron (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 4) (f0 f1 f2 f3 : Fin 4 → Int) :
    h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (f0 b0 * f1 b1 * f2 b2 * f3 b3) =
    (h1Bell a0 b0 * f0 b0) * (h1Bell a1 b1 * f1 b1) * (h1Bell a2 b2 * f2 b2) * (h1Bell a3 b3 * f3 b3) := by
  unfold h4Bell
  have pl : ∀ (A y B w : Int), (A * y) * (B * w) = (A * B) * (y * w) := by
    intro A y B w
    rw [← Int.mul_assoc (A * y) B w, Int.mul_assoc A y B, Int.mul_comm y B,
        ← Int.mul_assoc A B y, Int.mul_assoc (A * B) y w]
  rw [pl]
  congr 1; rw [pl]
  congr 1; exact pl _ _ _ _

private def ptQ7Fast (a0 a1 a2 a3 : Fin 4) : Int :=
  let s0 := sumFin4 (fun b => h1Bell a0 b * isS b)
  let s1 := sumFin4 (fun b => h1Bell a1 b * isS b)
  let s2 := sumFin4 (fun b => h1Bell a2 b * isS b)
  let s3 := sumFin4 (fun b => h1Bell a3 b * isS b)
  let t0 := sumFin4 (fun b => h1Bell a0 b * isT b)
  let t1 := sumFin4 (fun b => h1Bell a1 b * isT b)
  let t2 := sumFin4 (fun b => h1Bell a2 b * isT b)
  let t3 := sumFin4 (fun b => h1Bell a3 b * isT b)
  8 * (s0 * t1 * t2 * t3) + 8 * (t0 * s1 * t2 * t3) +
  8 * (t0 * t1 * s2 * t3) + 8 * (t0 * t1 * t2 * s3) +
  16 * (s0 * s1 * s2 * s3)

private theorem sum_h4_q7_eq_fast (a0 a1 a2 a3 : Fin 4) :
    sumFin4_4 (fun b0 b1 b2 b3 => h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * q7Bell4 b0 b1 b2 b3) =
    ptQ7Fast a0 a1 a2 a3 := by
  have hfn : (fun b0 b1 b2 b3 => h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * q7Bell4 b0 b1 b2 b3) =
             (fun b0 b1 b2 b3 =>
               8 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isS b0 * isT b1 * isT b2 * isT b3)) +
               8 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isT b0 * isS b1 * isT b2 * isT b3)) +
               8 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isT b0 * isT b1 * isS b2 * isT b3)) +
               8 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isT b0 * isT b1 * isT b2 * isS b3)) +
               16 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isS b0 * isS b1 * isS b2 * isS b3))) := by
    funext b0 b1 b2 b3
    rw [q7Bell4_tensor_eq]
    repeat rw [Int.mul_add]
    repeat rw [← Int.mul_assoc]
    repeat rw [Int.mul_comm (h4Bell a0 a1 a2 a3 b0 b1 b2 b3)]
    repeat rw [Int.mul_assoc]
  rw [hfn]
  simp only [h4_mul_kron, sumFin4_4_add, sumFin4_4_scale, sumFin4_4_kron]
  rfl

private def ptSigFast (a0 a1 a2 a3 : Fin 4) : Int :=
  let p0 := sumFin4 (fun b => h1Bell a0 b * isP b)
  let p1 := sumFin4 (fun b => h1Bell a1 b * isP b)
  let p2 := sumFin4 (fun b => h1Bell a2 b * isP b)
  let p3 := sumFin4 (fun b => h1Bell a3 b * isP b)
  let n0 := sumFin4 (fun b => h1Bell a0 b * isN b)
  let n1 := sumFin4 (fun b => h1Bell a1 b * isN b)
  let n2 := sumFin4 (fun b => h1Bell a2 b * isN b)
  let n3 := sumFin4 (fun b => h1Bell a3 b * isN b)
  25 * (n0 * n1 * n2 * n3) + 21 * (p0 * n1 * n2 * n3) +
  21 * (n0 * p1 * n2 * n3) + 21 * (n0 * n1 * p2 * n3) +
  21 * (n0 * n1 * n2 * p3) + 243 * (p0 * p1 * p2 * p3)

private theorem sum_h4_sig_eq_fast (a0 a1 a2 a3 : Fin 4) :
    sumFin4_4 (fun b0 b1 b2 b3 => h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * sig4536Bell4 b0 b1 b2 b3) =
    ptSigFast a0 a1 a2 a3 := by
  have hfn : (fun b0 b1 b2 b3 => h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * sig4536Bell4 b0 b1 b2 b3) =
             (fun b0 b1 b2 b3 =>
               25 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isN b0 * isN b1 * isN b2 * isN b3)) +
               21 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isP b0 * isN b1 * isN b2 * isN b3)) +
               21 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isN b0 * isP b1 * isN b2 * isN b3)) +
               21 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isN b0 * isN b1 * isP b2 * isN b3)) +
               21 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isN b0 * isN b1 * isN b2 * isP b3)) +
               243 * (h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * (isP b0 * isP b1 * isP b2 * isP b3))) := by
    funext b0 b1 b2 b3
    rw [sig4536Bell4_tensor_eq]
    repeat rw [Int.mul_add]
    repeat rw [← Int.mul_assoc]
    repeat rw [Int.mul_comm (h4Bell a0 a1 a2 a3 b0 b1 b2 b3)]
    repeat rw [Int.mul_assoc]
  rw [hfn]
  simp only [h4_mul_kron, sumFin4_4_add, sumFin4_4_scale, sumFin4_4_kron]
  rfl

/-- **Theorem 4.2, primal part (Bell-diagonal arithmetic of `J_Φ + (3/7) I_256 = P + Q^{T_B}`):**
    Across all `256` 4-qubit Bell states `(a0, a1, a2, a3) ∈ Fin 4^4`:
      `7 P ≥ 0`, `7 Q ≥ 0`, and `16 * (7 P) + (16 H_4)(7 Q) = 16 * (7 J_Φ + 3 I_256)`. -/
theorem werner_bell_primal_3_div_7 (a0 a1 a2 a3 : Fin 4) :
    0 ≤ p7Bell4 a0 a1 a2 a3 ∧
    0 ≤ q7Bell4 a0 a1 a2 a3 ∧
    16 * p7Bell4 a0 a1 a2 a3 +
      sumFin4_4 (fun b0 b1 b2 b3 => h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * q7Bell4 b0 b1 b2 b3) =
      16 * (7 * jBell4 a0 a1 a2 a3 + 3) := by
  rw [sum_h4_q7_eq_fast]
  have h : allFin4 (fun x0 => allFin4 (fun x1 => allFin4 (fun x2 => allFin4 (fun x3 =>
    decide (0 ≤ p7Bell4 x0 x1 x2 x3) &&
    decide (0 ≤ q7Bell4 x0 x1 x2 x3) &&
    (16 * p7Bell4 x0 x1 x2 x3 + ptQ7Fast x0 x1 x2 x3 == 16 * (7 * jBell4 x0 x1 x2 x3 + 3)))))) = true := by
    decide
  have hx := allFin4_sound (allFin4_sound (allFin4_sound (allFin4_sound h a0) a1) a2) a3
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

/-- **Theorem 4.2, dual part (Bell-diagonal arithmetic for the PPT state `σ_PPT`, `t* ≥ 3/7`):**
    Across all `256` 4-qubit Bell states:
      - `4536 * σ_PPT ≥ 0` and `∑ (4536 * σ_PPT) = 4536` (`Tr(σ_PPT) = 1`),
      - `(16 H_4)(4536 * σ_PPT) ≥ 0` (`σ_PPT^{T_B} ≥ 0`, i.e., `σ_PPT` is PPT),
      - `7 * ∑ J_Φ * (4536 * σ_PPT) = -3 * 4536` (`Tr(J_Φ σ_PPT) = -3/7 < 0`). -/
theorem werner_bell_dual_ppt_witness_3_div_7 :
    sumFin4_4 sig4536Bell4 = 4536 ∧
    7 * sumFin4_4 (fun b0 b1 b2 b3 => jBell4 b0 b1 b2 b3 * sig4536Bell4 b0 b1 b2 b3) = -3 * 4536 ∧
    (∀ a0 a1 a2 a3 : Fin 4,
      0 ≤ sig4536Bell4 a0 a1 a2 a3 ∧
      0 ≤ sumFin4_4 (fun b0 b1 b2 b3 => h4Bell a0 a1 a2 a3 b0 b1 b2 b3 * sig4536Bell4 b0 b1 b2 b3)) := by
  have hsum : sumFin4_4 sig4536Bell4 = 4536 := by decide
  have hobj : 7 * sumFin4_4 (fun b0 b1 b2 b3 => jBell4 b0 b1 b2 b3 * sig4536Bell4 b0 b1 b2 b3) = -3 * 4536 := by decide
  have hpos : allFin4 (fun x0 => allFin4 (fun x1 => allFin4 (fun x2 => allFin4 (fun x3 =>
    decide (0 ≤ sig4536Bell4 x0 x1 x2 x3) &&
    decide (0 ≤ ptSigFast x0 x1 x2 x3))))) = true := by decide
  refine ⟨hsum, hobj, fun a0 a1 a2 a3 => ?_⟩
  rw [sum_h4_sig_eq_fast]
  have hx := allFin4_sound (allFin4_sound (allFin4_sound (allFin4_sound hpos a0) a1) a2) a3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  exact hx

/-! ## 5. Exact Algebraic Wallis Monotonicity Identity (Appendix A helper) -/

theorem wallis_fock_monotonicity_identity (n : Int) :
    (n + 1) * (n + 1) * (2 * n + 5) - (n + 2) * (n + 2) * (2 * n + 1) = 1 := by
  have hsq1 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  have hsq2 : (n + 2) * (n + 2) = (n + 1) * (n + 1) + (2 * n + 3) := by
    rw [hsq1, Int.add_mul, Int.mul_add]; omega
  have h2n : 2 * n * (2 * n) = 4 * (n * n) := by
    rw [Int.mul_assoc 2 n (2 * n), Int.mul_comm n (2 * n), Int.mul_assoc 2 n n, ← Int.mul_assoc 2 2 (n * n)]
    rfl
  have hprod : (2 * n + 3) * (2 * n + 1) = 4 * (n * n) + 8 * n + 3 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, h2n, Int.mul_one]; omega
  have hlhs : (n + 1) * (n + 1) * (2 * n + 5) = (n + 1) * (n + 1) * (2 * n + 1) + 4 * ((n + 1) * (n + 1)) := by
    have h5 : 2 * n + 5 = (2 * n + 1) + 4 := by omega
    rw [h5, Int.mul_add, Int.mul_comm ((n + 1) * (n + 1)) 4]
  have hrhs : (n + 2) * (n + 2) * (2 * n + 1) = (n + 1) * (n + 1) * (2 * n + 1) + (2 * n + 3) * (2 * n + 1) := by
    rw [hsq2, Int.add_mul]
  rw [hlhs, hrhs, hprod, hsq1, Int.mul_add, Int.mul_add]
  omega

-- Axiom audit: expected output is a subset of {propext, Classical.choice, Quot.sound}.
#print axioms four_qubit_reconstruction_universal
#print axioms four_qubit_T2_antisymmetry_universal
#print axioms four_qubit_Phi_reflection_universal
#print axioms bipartite_matching_ky_fan_bound
#print axioms werner_bell_primal_3_div_7
#print axioms werner_bell_dual_ppt_witness_3_div_7
#print axioms wallis_fock_monotonicity_identity

end GC2FourQubit
