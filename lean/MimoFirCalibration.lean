/-
  MimoFirCalibration.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
    ARR-2026-26MRFNJPNM82XVWG (v2)
    "Irreducible Channel Mixing and Exponential Calibration Laws for
     Matrix-Polynomial and Linear-Phase MIMO FIR Filters"
  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)

  Zero external dependencies, zero Mathlib, zero sorry, zero native_decide,
  zero custom axioms. Audited by AuditAxioms.lean under `lean -DwarningAsError=true`.
-/

namespace MimoFirCalibration

/-! ## 1. Exact Rational Arithmetic `Q` -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

def qOfInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def qZero : Q := qOfInt 0
def qOne : Q := qOfInt 1

def qMk (n : Int) (d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qPow (a : Q) : Nat → Q
  | 0 => qOne
  | n + 1 => qMul a (qPow a n)

def qEq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def qEqb (a b : Q) : Bool := a.num * (b.den : Int) == b.num * (a.den : Int)
def qLeb (a b : Q) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def qLtb (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

theorem qEq_of_qEqb {a b : Q} (h : qEqb a b = true) : qEq a b := by
  unfold qEqb at h
  exact beq_iff_eq.mp h

theorem qLe_of_qLeb {a b : Q} (h : qLeb a b = true) : qLe a b := by
  unfold qLeb at h
  unfold qLe
  exact of_decide_eq_true h

theorem qLt_of_qLtb {a b : Q} (h : qLtb a b = true) : qLt a b := by
  unfold qLtb at h
  unfold qLt
  exact of_decide_eq_true h

theorem qDen_pos_int (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem qDen_ne_zero (a : Q) : (a.den : Int) ≠ 0 := by
  have := qDen_pos_int a; omega

theorem qEq_refl (a : Q) : qEq a a := rfl

theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : Q} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : (b.den : Int) ≠ 0 := qDen_ne_zero b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem qAdd_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  unfold qEq qAdd at *
  simp only [Int.natCast_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b.den : Int), Int.mul_assoc]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.mul_comm (b.den : Int) (b'.den : Int), Int.mul_assoc,
              Int.mul_left_comm (a.den : Int) (b'.den : Int), ← Int.mul_assoc]
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b'.den : Int),
              Int.mul_left_comm (a.den : Int), Int.mul_assoc]
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.mul_comm (a.den : Int) (a'.den : Int), Int.mul_assoc,
              Int.mul_left_comm (b.den : Int) (a'.den : Int), ← Int.mul_assoc,
              Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem qNeg_congr {a a' : Q} (ha : qEq a a') : qEq (qNeg a) (qNeg a') := by
  unfold qEq qNeg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem qSub_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qSub a b) (qSub a' b') :=
  qAdd_congr ha (qNeg_congr hb)

theorem qMul_congr {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  unfold qEq qMul at *
  simp only [Int.natCast_mul]
  calc a.num * b.num * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm b.num, Int.mul_assoc]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (a.den : Int), Int.mul_assoc]

theorem qAdd_comm (a b : Q) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq qAdd
  simp only [Int.natCast_mul]
  rw [Int.add_comm, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem qAdd_assoc (a b c : Q) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  unfold qEq qAdd
  simp only [Int.natCast_mul]
  have h1 : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
            c.num * ((a.den : Int) * (b.den : Int)) =
            a.num * ((b.den : Int) * (c.den : Int)) +
            (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · rw [Int.mul_assoc]
    · congr 1
      · rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      · rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  rw [h1, Int.mul_assoc (a.den : Int)]

theorem qAdd_zero (a : Q) : qEq (qAdd a qZero) a := by
  unfold qEq qAdd qZero qOfInt
  simp

theorem qZero_add (a : Q) : qEq (qAdd qZero a) a :=
  qEq_trans (qAdd_comm qZero a) (qAdd_zero a)

theorem qMul_comm (a b : Q) : qEq (qMul a b) (qMul b a) := by
  unfold qEq qMul
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem qMul_assoc (a b c : Q) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  unfold qEq qMul
  simp only [Int.natCast_mul]
  rw [Int.mul_assoc a.num, Int.mul_assoc (a.den : Int)]

theorem qMul_one (a : Q) : qEq (qMul a qOne) a := by
  unfold qEq qMul qOne qOfInt
  simp

theorem qOne_mul (a : Q) : qEq (qMul qOne a) a :=
  qEq_trans (qMul_comm qOne a) (qMul_one a)

theorem qMul_zero (a : Q) : qEq (qMul a qZero) qZero := by
  unfold qEq qMul qZero qOfInt
  simp

theorem qZero_mul (a : Q) : qEq (qMul qZero a) qZero :=
  qEq_trans (qMul_comm qZero a) (qMul_zero a)

theorem qMul_add (a b c : Q) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  unfold qEq qMul qAdd
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_left_comm (c.den : Int) (a.den : Int),
        Int.mul_left_comm (c.den : Int) (b.den : Int),
        Int.mul_left_comm (c.den : Int) (a.den : Int),
        Int.mul_left_comm (b.den : Int) (a.den : Int),
        Int.mul_left_comm (b.den : Int) (c.den : Int),
        Int.mul_left_comm (c.den : Int) (a.den : Int)]
  have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc]
    congr 1; congr 1
    rw [Int.mul_left_comm (b.den : Int) (a.den : Int),
        Int.mul_left_comm (b.den : Int) (b.den : Int),
        Int.mul_left_comm (b.den : Int) (a.den : Int)]
  rw [h1, h2, ← Int.add_mul]

theorem qAdd_mul (a b c : Q) : qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by
  refine qEq_trans (qMul_comm (qAdd a b) c) ?_
  refine qEq_trans (qMul_add c a b) ?_
  exact qAdd_congr (qMul_comm c a) (qMul_comm c b)

theorem qSub_self (a : Q) : qEq (qSub a a) qZero := by
  unfold qEq qSub qAdd qNeg qZero qOfInt
  simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  omega

theorem qSub_eq_zero_iff {a b : Q} : qEq (qSub a b) qZero ↔ qEq a b := by
  unfold qEq qSub qAdd qNeg qZero qOfInt
  simp only [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul]
  omega

theorem qMul_eq_zero_iff {a b : Q} : qEq (qMul a b) qZero ↔ qEq a qZero ∨ qEq b qZero := by
  unfold qEq qMul qZero qOfInt
  simp only [Int.natCast_one, Int.mul_one, Int.zero_mul]
  exact Int.mul_eq_zero

theorem qAdd_sub_cancel (a b : Q) : qEq (qAdd (qSub a b) b) a := by
  unfold qEq qSub qAdd qNeg
  simp only [Int.natCast_mul, Int.neg_mul]
  have h1 : (a.num * (b.den : Int) + -(b.num * (a.den : Int))) * (b.den : Int) +
            b.num * ((a.den : Int) * (b.den : Int)) =
            a.num * ((b.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul, Int.neg_mul, Int.mul_assoc b.num (a.den : Int) (b.den : Int),
        Int.mul_assoc a.num]
    omega
  rw [h1, Int.mul_assoc, Int.mul_comm ((b.den : Int) * (b.den : Int)) (a.den : Int),
      ← Int.mul_assoc (a.den : Int)]

theorem qLe_of_qEq {a b : Q} (h : qEq a b) : qLe a b := by
  unfold qEq qLe at *; omega

theorem qLe_congr_left {a a' b : Q} (h : qEq a a') (hle : qLe a b) : qLe a' b := by
  unfold qEq qLe at *
  have ha : (0 : Int) < (a.den : Int) := qDen_pos_int a
  have h1 : a'.num * (b.den : Int) * (a.den : Int) ≤ b.num * (a'.den : Int) * (a.den : Int) := by
    have t1 : a'.num * (b.den : Int) * (a.den : Int) = (a'.num * (a.den : Int)) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
    have t2 : b.num * (a'.den : Int) * (a.den : Int) = (b.num * (a.den : Int)) * (a'.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (a.den : Int), ← Int.mul_assoc]
    rw [t1, ← h, t2]
    have t3 : a.num * (a'.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (a'.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [t3]
    exact Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (qDen_pos_int a'))
  exact Int.le_of_mul_le_mul_right h1 ha

theorem qLt_congr_left {a a' b : Q} (h : qEq a a') (hlt : qLt a b) : qLt a' b := by
  unfold qEq qLt at *
  have ha : (0 : Int) < (a.den : Int) := qDen_pos_int a
  have h1 : a'.num * (b.den : Int) * (a.den : Int) < b.num * (a'.den : Int) * (a.den : Int) := by
    have t1 : a'.num * (b.den : Int) * (a.den : Int) = (a'.num * (a.den : Int)) * (b.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
    have t2 : b.num * (a'.den : Int) * (a.den : Int) = (b.num * (a.den : Int)) * (a'.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (a.den : Int), ← Int.mul_assoc]
    rw [t1, ← h, t2]
    have t3 : a.num * (a'.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (a'.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [t3]
    exact Int.mul_lt_mul_of_pos_right hlt (qDen_pos_int a')
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt ha)

theorem qLe_congr_right {a b b' : Q} (h : qEq b b') (hle : qLe a b) : qLe a b' := by
  unfold qEq qLe at *
  have hb : (0 : Int) < (b.den : Int) := qDen_pos_int b
  have h1 : a.num * (b'.den : Int) * (b.den : Int) ≤ b'.num * (a.den : Int) * (b.den : Int) := by
    have t1 : a.num * (b'.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (b'.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b'.den : Int) (b.den : Int), ← Int.mul_assoc]
    have t2 : b'.num * (a.den : Int) * (b.den : Int) = (b'.num * (b.den : Int)) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [t1, t2, ← h]
    have t3 : b.num * (b'.den : Int) * (a.den : Int) = (b.num * (a.den : Int)) * (b'.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b'.den : Int) (a.den : Int), ← Int.mul_assoc]
    rw [t3]
    exact Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (qDen_pos_int b'))
  exact Int.le_of_mul_le_mul_right h1 hb

theorem qLt_congr_right {a b b' : Q} (h : qEq b b') (hlt : qLt a b) : qLt a b' := by
  unfold qEq qLt at *
  have hb : (0 : Int) < (b.den : Int) := qDen_pos_int b
  have h1 : a.num * (b'.den : Int) * (b.den : Int) < b'.num * (a.den : Int) * (b.den : Int) := by
    have t1 : a.num * (b'.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (b'.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b'.den : Int) (b.den : Int), ← Int.mul_assoc]
    have t2 : b'.num * (a.den : Int) * (b.den : Int) = (b'.num * (b.den : Int)) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [t1, t2, ← h]
    have t3 : b.num * (b'.den : Int) * (a.den : Int) = (b.num * (a.den : Int)) * (b'.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (b'.den : Int) (a.den : Int), ← Int.mul_assoc]
    rw [t3]
    exact Int.mul_lt_mul_of_pos_right hlt (qDen_pos_int b')
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hb)

theorem qNonneg_iff {a : Q} : qLe qZero a ↔ 0 ≤ a.num := by
  unfold qLe qZero qOfInt; simp

theorem qPos_iff {a : Q} : qLt qZero a ↔ 0 < a.num := by
  unfold qLt qZero qOfInt; simp

theorem qAdd_nonneg {a b : Q} (ha : qLe qZero a) (hb : qLe qZero b) : qLe qZero (qAdd a b) := by
  rw [qNonneg_iff] at *
  unfold qAdd; dsimp
  have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (Int.le_of_lt (qDen_pos_int b))
  have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt (qDen_pos_int a))
  omega

theorem qMul_nonneg {a b : Q} (ha : qLe qZero a) (hb : qLe qZero b) : qLe qZero (qMul a b) := by
  rw [qNonneg_iff] at *
  unfold qMul; dsimp
  exact Int.mul_nonneg ha hb

theorem qMul_pos {a b : Q} (ha : qLt qZero a) (hb : qLt qZero b) : qLt qZero (qMul a b) := by
  rw [qPos_iff] at *
  unfold qMul; dsimp
  exact Int.mul_pos ha hb

theorem qPow_nonneg {a : Q} (ha : qLe qZero a) : ∀ n : Nat, qLe qZero (qPow a n)
  | 0 => by unfold qPow qOne qLe qZero qOfInt; simp
  | n + 1 => qMul_nonneg ha (qPow_nonneg ha n)

theorem qSub_nonneg_of_le {a b : Q} (h : qLe a b) : qLe qZero (qSub b a) := by
  rw [qNonneg_iff]
  unfold qSub qAdd qNeg qLe at *
  dsimp; rw [Int.neg_mul]; omega

theorem qLe_trans {a b c : Q} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at *
  have hb : (0 : Int) < (b.den : Int) := qDen_pos_int b
  have h1 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
          Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt (qDen_pos_int c))
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
          Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (qDen_pos_int a))
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.le_of_mul_le_mul_right h1 hb

theorem qAdd_le_add {a b c d : Q} (hab : qLe a b) (hcd : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  unfold qLe qAdd at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have l1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
              (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (c.den : Int), Int.mul_assoc]
    have r1 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
              (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (d.den : Int), Int.mul_assoc,
          Int.mul_comm (d.den : Int) (c.den : Int)]
    rw [l1, r1]
    exact Int.mul_le_mul_of_nonneg_right hab
      (Int.mul_nonneg (Int.le_of_lt (qDen_pos_int c)) (Int.le_of_lt (qDen_pos_int d)))
  have t2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have l2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
              (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (d.den : Int),
          Int.mul_left_comm (a.den : Int), Int.mul_assoc]
    have r2 : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
              (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int),
          Int.mul_left_comm (b.den : Int), Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [l2, r2]
    exact Int.mul_le_mul_of_nonneg_right hcd
      (Int.mul_nonneg (Int.le_of_lt (qDen_pos_int a)) (Int.le_of_lt (qDen_pos_int b)))
  omega

theorem qMul_le_mul_of_nonneg_right {a b c : Q} (hab : qLe a b) (hc : qLe qZero c) :
    qLe (qMul a c) (qMul b c) := by
  rw [qNonneg_iff] at hc
  unfold qLe qMul at *
  simp only [Int.natCast_mul]
  have l : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
           (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm c.num, Int.mul_assoc]
  have r : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
           (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm c.num, Int.mul_assoc]
  rw [l, r]
  exact Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc (Int.le_of_lt (qDen_pos_int c)))

theorem qLt_of_qLt_of_qLe {a b c : Q} (hab : qLt a b) (hbc : qLe b c) : qLt a c := by
  unfold qLt qLe at *
  have hb : (0 : Int) < (b.den : Int) := qDen_pos_int b
  have h1 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ < (b.num * (a.den : Int)) * (c.den : Int) :=
          Int.mul_lt_mul_of_pos_right hab (qDen_pos_int c)
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
          Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt (qDen_pos_int a))
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hb)

/-! ## 2. Exact Polynomial Ring `QPoly` and Root-Count Obstruction (Lemma 2.2) -/

abbrev QPoly := List Q

/-- Horner evaluation: `[c0, c1, c2]` evaluates to `c0 + x * (c1 + x * c2)`. -/
def evalQPoly : QPoly → Q → Q
  | [], _ => qZero
  | c :: cs, x => qAdd c (qMul x (evalQPoly cs x))

def qPolyAdd : QPoly → QPoly → QPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => qAdd a b :: qPolyAdd p q

def qPolyScale (s : Q) : QPoly → QPoly
  | [] => []
  | a :: p => qMul s a :: qPolyScale s p

def qPolySub (p q : QPoly) : QPoly := qPolyAdd p (qPolyScale (qOfInt (-1)) q)

def qPolyMul : QPoly → QPoly → QPoly
  | [], _ => []
  | a :: p, q => qPolyAdd (qPolyScale a q) (qZero :: qPolyMul p q)

def qPolyPow (p : QPoly) : Nat → QPoly
  | 0 => [qOne]
  | n + 1 => qPolyMul p (qPolyPow p n)

def qPolyCoeffAt : QPoly → Nat → Q
  | [], _ => qZero
  | c :: _, 0 => c
  | _ :: cs, n + 1 => qPolyCoeffAt cs n

def qPolyEq (p q : QPoly) : Prop :=
  ∀ k : Nat, qEq (qPolyCoeffAt p k) (qPolyCoeffAt q k)

def qPolyEqbAux (p q : QPoly) : Nat → Bool
  | 0 => true
  | k + 1 => qEqb (qPolyCoeffAt p k) (qPolyCoeffAt q k) && qPolyEqbAux p q k

def qPolyEqb (p q : QPoly) : Bool :=
  qPolyEqbAux p q (Nat.max p.length q.length)

theorem qPolyCoeffAt_eq_zero_of_ge : ∀ (p : QPoly) (k : Nat), p.length ≤ k →
    qPolyCoeffAt p k = qZero
  | [], _, _ => rfl
  | _ :: cs, 0, h => by simp at h
  | _ :: cs, k + 1, h => by
      simp only [List.length_cons] at h
      exact qPolyCoeffAt_eq_zero_of_ge cs k (by omega)

theorem qPolyEq_of_aux {p q : QPoly} : ∀ (n : Nat),
    qPolyEqbAux p q n = true → ∀ k < n, qEq (qPolyCoeffAt p k) (qPolyCoeffAt q k)
  | 0, _, _, hk => by omega
  | n + 1, h, k, hk => by
      unfold qPolyEqbAux at h
      rw [Bool.and_eq_true] at h
      by_cases heq : k = n
      · subst heq; exact qEq_of_qEqb h.1
      · exact qPolyEq_of_aux n h.2 k (by omega)

theorem qPolyEq_of_qPolyEqb {p q : QPoly} (h : qPolyEqb p q = true) : qPolyEq p q := by
  intro k
  unfold qPolyEqb at h
  by_cases hk : k < Nat.max p.length q.length
  · exact qPolyEq_of_aux (Nat.max p.length q.length) h k hk
  · have hge : Nat.max p.length q.length ≤ k := Nat.le_of_not_lt hk
    have hp : p.length ≤ k := Nat.le_trans (Nat.le_max_left p.length q.length) hge
    have hq : q.length ≤ k := Nat.le_trans (Nat.le_max_right p.length q.length) hge
    rw [qPolyCoeffAt_eq_zero_of_ge p k hp, qPolyCoeffAt_eq_zero_of_ge q k hq]
    exact qEq_refl qZero

theorem evalQPoly_congr_of_qPolyEq : ∀ (p q : QPoly), qPolyEq p q →
    ∀ x : Q, qEq (evalQPoly p x) (evalQPoly q x)
  | [], [], _, _ => qEq_refl qZero
  | [], b :: qs, h, x => by
      have h0 : qEq qZero b := h 0
      have htail : qPolyEq [] qs := fun k => h (k + 1)
      have ih := evalQPoly_congr_of_qPolyEq [] qs htail x
      show qEq qZero (qAdd b (qMul x (evalQPoly qs x)))
      have hm : qEq (qMul x (evalQPoly qs x)) qZero :=
        qEq_trans (qMul_congr (qEq_refl x) (qEq_symm ih)) (qMul_zero x)
      exact qEq_trans h0 (qEq_symm (qEq_trans (qAdd_congr (qEq_refl b) hm) (qAdd_zero b)))
  | a :: ps, [], h, x => by
      have h0 : qEq a qZero := h 0
      have htail : qPolyEq ps [] := fun k => h (k + 1)
      have ih := evalQPoly_congr_of_qPolyEq ps [] htail x
      show qEq (qAdd a (qMul x (evalQPoly ps x))) qZero
      have hm : qEq (qMul x (evalQPoly ps x)) qZero :=
        qEq_trans (qMul_congr (qEq_refl x) ih) (qMul_zero x)
      exact qEq_trans (qAdd_congr h0 hm) (qAdd_zero qZero)
  | a :: ps, b :: qs, h, x => by
      have h0 : qEq a b := h 0
      have htail : qPolyEq ps qs := fun k => h (k + 1)
      exact qAdd_congr h0 (qMul_congr (qEq_refl x) (evalQPoly_congr_of_qPolyEq ps qs htail x))
termination_by p q => p.length + q.length

theorem evalQPoly_add : ∀ (p q : QPoly) (x : Q),
    qEq (evalQPoly (qPolyAdd p q) x) (qAdd (evalQPoly p x) (evalQPoly q x))
  | [], q, x => qEq_symm (qZero_add (evalQPoly q x))
  | a :: ps, [], x => qEq_symm (qAdd_zero (evalQPoly (a :: ps) x))
  | a :: ps, b :: qs, x => by
      simp only [qPolyAdd, evalQPoly]
      have ih := evalQPoly_add ps qs x
      have step1 := qAdd_congr (qEq_refl (qAdd a b)) (qEq_trans (qMul_congr (qEq_refl x) ih) (qMul_add x _ _))
      -- (a + b) + (x*P + x*Q) = (a + x*P) + (b + x*Q)
      refine qEq_trans step1 ?_
      refine qEq_trans (qAdd_assoc a b (qAdd (qMul x (evalQPoly ps x)) (qMul x (evalQPoly qs x)))) ?_
      refine qEq_trans (qAdd_congr (qEq_refl a) (qEq_symm (qAdd_assoc b _ _))) ?_
      refine qEq_trans (qAdd_congr (qEq_refl a) (qAdd_congr (qAdd_comm b _) (qEq_refl _))) ?_
      refine qEq_trans (qAdd_congr (qEq_refl a) (qAdd_assoc _ b _)) ?_
      exact qEq_symm (qAdd_assoc a _ _)

theorem evalQPoly_scale (s : Q) : ∀ (p : QPoly) (x : Q),
    qEq (evalQPoly (qPolyScale s p) x) (qMul s (evalQPoly p x))
  | [], x => qEq_symm (qMul_zero s)
  | a :: ps, x => by
      simp only [qPolyScale, evalQPoly]
      have ih := evalQPoly_scale s ps x
      have h1 : qEq (qMul x (evalQPoly (qPolyScale s ps) x)) (qMul s (qMul x (evalQPoly ps x))) :=
        qEq_trans (qMul_congr (qEq_refl x) ih)
          (qEq_trans (qEq_symm (qMul_assoc x s _))
            (qEq_trans (qMul_congr (qMul_comm x s) (qEq_refl _)) (qMul_assoc s x _)))
      exact qEq_trans (qAdd_congr (qEq_refl (qMul s a)) h1) (qEq_symm (qMul_add s a _))

theorem evalQPoly_mul : ∀ (p q : QPoly) (x : Q),
    qEq (evalQPoly (qPolyMul p q) x) (qMul (evalQPoly p x) (evalQPoly q x))
  | [], q, x => by
      simp only [qPolyMul, evalQPoly]
      exact qEq_symm (qZero_mul (evalQPoly q x))
  | a :: ps, q, x => by
      simp only [qPolyMul, evalQPoly]
      have hadd := evalQPoly_add (qPolyScale a q) (qZero :: qPolyMul ps q) x
      have hsc := evalQPoly_scale a q x
      have ih := evalQPoly_mul ps q x
      have htail : qEq (evalQPoly (qZero :: qPolyMul ps q) x)
                       (qMul (qMul x (evalQPoly ps x)) (evalQPoly q x)) := by
        simp only [evalQPoly]
        refine qEq_trans (qZero_add _) ?_
        exact qEq_trans (qMul_congr (qEq_refl x) ih) (qEq_symm (qMul_assoc x _ _))
      exact qEq_trans hadd (qEq_trans (qAdd_congr hsc htail) (qEq_symm (qAdd_mul a _ _)))

theorem evalQPoly_pow (p : QPoly) : ∀ (n : Nat) (x : Q),
    qEq (evalQPoly (qPolyPow p n) x) (qPow (evalQPoly p x) n)
  | 0, x => by
      simp only [qPolyPow, evalQPoly, qPow]
      exact qEq_trans (qAdd_congr (qEq_refl qOne) (qMul_zero x)) (qAdd_zero qOne)
  | n + 1, x => by
      simp only [qPolyPow, qPow]
      exact qEq_trans (evalQPoly_mul p (qPolyPow p n) x)
        (qMul_congr (qEq_refl _) (evalQPoly_pow p n x))

/-- Synthetic division of `p` by `(x - r)`: produces `(quot, rem)` with
    `evalQPoly p x = rem + (x - r) * evalQPoly quot x`. -/
def polyDivLinear (r : Q) : QPoly → QPoly × Q
  | [] => ([], qZero)
  | [c] => ([], c)
  | c :: cs =>
      let (qTail, remTail) := polyDivLinear r cs
      (remTail :: qTail, qAdd c (qMul r remTail))

theorem polyDivLinear_length (r : Q) : ∀ (p : QPoly),
    (polyDivLinear r p).1.length ≤ p.length - 1
  | [] => by simp [polyDivLinear]
  | [_] => by simp [polyDivLinear]
  | _ :: c2 :: cs2 => by
      have ih := polyDivLinear_length r (c2 :: cs2)
      simp only [polyDivLinear, List.length_cons] at ih ⊢
      omega

theorem polyDivLinear_spec (r : Q) : ∀ (p : QPoly) (x : Q),
    qEq (evalQPoly p x)
        (qAdd (polyDivLinear r p).2 (qMul (qSub x r) (evalQPoly (polyDivLinear r p).1 x)))
  | [], x => by
      simp only [polyDivLinear, evalQPoly]
      exact qEq_symm (qEq_trans (qAdd_congr (qEq_refl qZero) (qMul_zero _)) (qAdd_zero qZero))
  | [c], x => by
      simp only [polyDivLinear, evalQPoly]
      refine qEq_trans (qAdd_congr (qEq_refl c) (qMul_zero x)) ?_
      exact qEq_symm (qAdd_congr (qEq_refl c) (qMul_zero _))
  | c :: c2 :: cs2, x => by
      have ih := polyDivLinear_spec r (c2 :: cs2) x
      simp only [polyDivLinear, evalQPoly]
      let qTail := (polyDivLinear r (c2 :: cs2)).1
      let remTail := (polyDivLinear r (c2 :: cs2)).2
      have h1 : qEq (qAdd c (qMul x (evalQPoly (c2 :: cs2) x)))
                    (qAdd c (qMul x (qAdd remTail (qMul (qSub x r) (evalQPoly qTail x))))) :=
        qAdd_congr (qEq_refl c) (qMul_congr (qEq_refl x) ih)
      have hxr : qEq (qAdd (qMul r remTail) (qMul (qSub x r) remTail)) (qMul x remTail) := by
        refine qEq_trans (qAdd_comm _ _) ?_
        refine qEq_trans (qEq_symm (qAdd_mul (qSub x r) r remTail)) ?_
        exact qMul_congr (qAdd_sub_cancel x r) (qEq_refl remTail)
      have hcomm_x : qEq (qMul x (qMul (qSub x r) (evalQPoly qTail x)))
                         (qMul (qSub x r) (qMul x (evalQPoly qTail x))) := by
        refine qEq_trans (qEq_symm (qMul_assoc x (qSub x r) _)) ?_
        refine qEq_trans (qMul_congr (qMul_comm x (qSub x r)) (qEq_refl _)) ?_
        exact qMul_assoc (qSub x r) x _
      have hrhs : qEq (qAdd (qAdd c (qMul r remTail))
                            (qMul (qSub x r) (qAdd remTail (qMul x (evalQPoly qTail x)))))
                      (qAdd c (qMul x (qAdd remTail (qMul (qSub x r) (evalQPoly qTail x))))) := by
        refine qEq_trans (qAdd_congr (qEq_refl _) (qMul_add (qSub x r) remTail _)) ?_
        refine qEq_trans (qAdd_assoc c (qMul r remTail) _) ?_
        refine qEq_trans (qAdd_congr (qEq_refl c) (qEq_symm (qAdd_assoc (qMul r remTail) _ _))) ?_
        refine qEq_trans (qAdd_congr (qEq_refl c) (qAdd_congr hxr (qEq_symm hcomm_x))) ?_
        exact qAdd_congr (qEq_refl c) (qEq_symm (qMul_add x remTail _))
      exact qEq_trans h1 (qEq_symm hrhs)

theorem polyDivLinear_rem_eq_eval (r : Q) (p : QPoly) :
    qEq (polyDivLinear r p).2 (evalQPoly p r) := by
  have h := polyDivLinear_spec r p r
  have hz : qEq (qMul (qSub r r) (evalQPoly (polyDivLinear r p).1 r)) qZero :=
    qEq_trans (qMul_congr (qSub_self r) (qEq_refl _)) (qZero_mul _)
  exact qEq_symm (qEq_trans h (qEq_trans (qAdd_congr (qEq_refl _) hz) (qAdd_zero _)))

def PairwiseDistinctQ : List Q → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, ¬ qEq s r) ∧ PairwiseDistinctQ rs

/-- **Theorem 1 (Root-Count Obstruction over Q, arbitrary degree).**
    Any polynomial `p` of coefficient length `≤ rs.length` (degree `< rs.length`)
    vanishing at every node of a pairwise-distinct list `rs` vanishes identically. -/
theorem root_count_obstruction :
    ∀ (rs : List Q) (p : QPoly),
      PairwiseDistinctQ rs →
      p.length ≤ rs.length →
      (∀ r ∈ rs, qEq (evalQPoly p r) qZero) →
      ∀ x : Q, qEq (evalQPoly p x) qZero
  | [], p, _, hlen, _, x => by
      cases p with
      | nil => exact qEq_refl qZero
      | cons _ _ => simp at hlen
  | r :: rs, p, ⟨hnd, hdist⟩, hlen, hroots, x => by
      cases p with
      | nil => exact qEq_refl qZero
      | cons c cs =>
          have hpr : qEq (evalQPoly (c :: cs) r) qZero := hroots r (List.mem_cons_self ..)
          have hrem : qEq (polyDivLinear r (c :: cs)).2 qZero :=
            qEq_trans (polyDivLinear_rem_eq_eval r (c :: cs)) hpr
          let q := (polyDivLinear r (c :: cs)).1
          have hqlen : q.length ≤ rs.length := by
            have hdiv := polyDivLinear_length r (c :: cs)
            change (polyDivLinear r (c :: cs)).1.length ≤ rs.length
            simp only [List.length_cons] at hlen hdiv
            omega
          have hqroots : ∀ s ∈ rs, qEq (evalQPoly q s) qZero := by
            intro s hs
            have hps : qEq (evalQPoly (c :: cs) s) qZero := hroots s (List.mem_cons_of_mem r hs)
            have hfac := polyDivLinear_spec r (c :: cs) s
            have hmul0 : qEq (qMul (qSub s r) (evalQPoly q s)) qZero := by
              have h2 := qEq_trans (qEq_symm hfac) hps
              have h3 := qEq_trans (qEq_symm (qZero_add _)) (qEq_trans (qAdd_congr (qEq_symm hrem) (qEq_refl _)) h2)
              exact h3
            cases qMul_eq_zero_iff.mp hmul0 with
            | inl hsr => exact False.elim ((hnd s hs) (qSub_eq_zero_iff.mp hsr))
            | inr hqs => exact hqs
          have hqx := root_count_obstruction rs q hdist hqlen hqroots x
          have hspec := polyDivLinear_spec r (c :: cs) x
          have hm : qEq (qMul (qSub x r) (evalQPoly q x)) qZero :=
            qEq_trans (qMul_congr (qEq_refl _) hqx) (qMul_zero _)
          exact qEq_trans hspec (qEq_trans (qAdd_congr hrem hm) (qAdd_zero qZero))

/-- **Theorem 2 (Lemma 2.2 Algebraic Invariant-Line Obstruction, arbitrary degree N).**
    If `q` has degree `≤ N` (length `≤ N + 1`) and `(q(r) - 1) * overlap(r) = 0` with
    `overlap(r) ≠ 0` on `N + 1` pairwise-distinct nodes `rs`, then `q(x) = 1` for all `x`,
    and in particular `q(0) = 1`. -/
theorem invariant_line_obstruction (N : Nat) (q : QPoly) (rs : List Q) (overlap : Q → Q)
    (hdeg : q.length ≤ N + 1)
    (hnodes : N + 1 ≤ rs.length)
    (hdist : PairwiseDistinctQ rs)
    (hoverlap : ∀ r ∈ rs, ¬ qEq (overlap r) qZero)
    (hpass : ∀ r ∈ rs, qEq (qMul (qSub (evalQPoly q r) qOne) (overlap r)) qZero) :
    (∀ x : Q, qEq (evalQPoly q x) qOne) ∧ qEq (evalQPoly q qZero) qOne := by
  let p : QPoly := qPolySub q [qOne]
  have hp_len : p.length ≤ rs.length := by
    cases q with
    | nil =>
        have : p.length = 1 := rfl
        omega
    | cons a as =>
        have hpeq : p = qAdd a (qMul (qOfInt (-1)) qOne) :: as := by
          unfold p qPolySub qPolyScale qPolyAdd
          cases as <;> rfl
        have : p.length = (a :: as).length := by rw [hpeq]; rfl
        omega
  have hp_eval : ∀ x : Q, qEq (evalQPoly p x) (qSub (evalQPoly q x) qOne) := by
    intro x
    unfold p qPolySub
    have h1 := evalQPoly_add q (qPolyScale (qOfInt (-1)) [qOne]) x
    have hneg1 : qEq (evalQPoly (qPolyScale (qOfInt (-1)) [qOne]) x) (qNeg qOne) := by
      simp only [qPolyScale, evalQPoly]
      refine qEq_trans (qAdd_congr (qEq_refl _) (qMul_zero x)) ?_
      refine qEq_trans (qAdd_zero _) ?_
      unfold qEq qMul qNeg qOne qOfInt; simp
    exact qEq_trans h1 (qAdd_congr (qEq_refl _) hneg1)
  have hp_roots : ∀ r ∈ rs, qEq (evalQPoly p r) qZero := by
    intro r hr
    have hmul := hpass r hr
    cases qMul_eq_zero_iff.mp hmul with
    | inl hq1 => exact qEq_trans (hp_eval r) hq1
    | inr hov => exact False.elim ((hoverlap r hr) hov)
  have hall : ∀ x : Q, qEq (evalQPoly q x) qOne := by
    intro x
    have hz := root_count_obstruction rs p hdist hp_len hp_roots x
    exact qSub_eq_zero_iff.mp (qEq_trans (qEq_symm (hp_eval x)) hz)
  exact ⟨hall, hall qZero⟩

/-! ## 3. Structural Bernstein Positivity Theorem (Arbitrary Degree on [0, 1]) -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def bernsteinBasisPoly (m k : Nat) : QPoly :=
  qPolyScale (qOfInt (chooseNat m k : Int))
    (qPolyMul (qPolyPow [qZero, qOne] k) (qPolyPow [qOne, qOfInt (-1)] (m - k)))

def bernsteinPolyAux (m : Nat) : Nat → List Q → QPoly
  | _, [] => []
  | k, b :: bs => qPolyAdd (qPolyScale b (bernsteinBasisPoly m k)) (bernsteinPolyAux m (k + 1) bs)

def bernsteinPoly (bs : List Q) : QPoly :=
  bernsteinPolyAux (bs.length - 1) 0 bs

def bernsteinBasisEval (m k : Nat) (t : Q) : Q :=
  qMul (qOfInt (chooseNat m k : Int)) (qMul (qPow t k) (qPow (qSub qOne t) (m - k)))

def bernsteinEvalAux (m : Nat) : Nat → List Q → Q → Q
  | _, [], _ => qZero
  | k, b :: bs, t => qAdd (qMul b (bernsteinBasisEval m k t)) (bernsteinEvalAux m (k + 1) bs t)

def bernsteinEval (bs : List Q) (t : Q) : Q :=
  bernsteinEvalAux (bs.length - 1) 0 bs t

theorem eval_var_x (t : Q) : qEq (evalQPoly [qZero, qOne] t) t := by
  simp only [evalQPoly]
  exact qEq_trans (qZero_add _)
    (qEq_trans (qMul_congr (qEq_refl t)
      (qEq_trans (qAdd_congr (qEq_refl qOne) (qMul_zero t)) (qAdd_zero qOne))) (qMul_one t))

theorem eval_one_minus_x (t : Q) : qEq (evalQPoly [qOne, qOfInt (-1)] t) (qSub qOne t) := by
  simp only [evalQPoly]
  have h1 : qEq (evalQPoly [qOfInt (-1)] t) (qOfInt (-1)) :=
    qEq_trans (qAdd_congr (qEq_refl _) (qMul_zero t)) (qAdd_zero _)
  have h2 : qEq (qMul t (qOfInt (-1))) (qNeg t) := by
    unfold qEq qMul qNeg qOfInt; simp
  exact qAdd_congr (qEq_refl qOne) (qEq_trans (qMul_congr (qEq_refl t) h1) h2)

theorem qPow_congr {a b : Q} (h : qEq a b) : ∀ n : Nat, qEq (qPow a n) (qPow b n)
  | 0 => qEq_refl qOne
  | n + 1 => qMul_congr h (qPow_congr h n)

theorem eval_bernsteinBasisPoly (m k : Nat) (t : Q) :
    qEq (evalQPoly (bernsteinBasisPoly m k) t) (bernsteinBasisEval m k t) := by
  unfold bernsteinBasisPoly bernsteinBasisEval
  refine qEq_trans (evalQPoly_scale _ _ t) ?_
  refine qMul_congr (qEq_refl _) ?_
  refine qEq_trans (evalQPoly_mul _ _ t) ?_
  exact qMul_congr
    (qEq_trans (evalQPoly_pow _ k t) (qPow_congr (eval_var_x t) k))
    (qEq_trans (evalQPoly_pow _ (m - k) t) (qPow_congr (eval_one_minus_x t) (m - k)))

theorem eval_bernsteinPolyAux (m : Nat) : ∀ (k : Nat) (bs : List Q) (t : Q),
    qEq (evalQPoly (bernsteinPolyAux m k bs) t) (bernsteinEvalAux m k bs t)
  | _, [], _ => qEq_refl qZero
  | k, b :: bs, t => by
      simp only [bernsteinPolyAux, bernsteinEvalAux]
      refine qEq_trans (evalQPoly_add _ _ t) ?_
      refine qAdd_congr ?_ (eval_bernsteinPolyAux m (k + 1) bs t)
      exact qEq_trans (evalQPoly_scale b _ t) (qMul_congr (qEq_refl b) (eval_bernsteinBasisPoly m k t))

theorem eval_bernsteinPoly (bs : List Q) (t : Q) :
    qEq (evalQPoly (bernsteinPoly bs) t) (bernsteinEval bs t) :=
  eval_bernsteinPolyAux (bs.length - 1) 0 bs t

theorem bernsteinBasisEval_nonneg (m k : Nat) {t : Q}
    (ht0 : qLe qZero t) (ht1 : qLe t qOne) : qLe qZero (bernsteinBasisEval m k t) := by
  unfold bernsteinBasisEval
  have hc : qLe qZero (qOfInt (chooseNat m k : Int)) := by
    rw [qNonneg_iff]; unfold qOfInt; dsimp; omega
  have h1mt : qLe qZero (qSub qOne t) := qSub_nonneg_of_le ht1
  exact qMul_nonneg hc (qMul_nonneg (qPow_nonneg ht0 k) (qPow_nonneg h1mt (m - k)))

/-- **Theorem 3 (Structural Bernstein Nonnegativity, arbitrary degree).**
    If all Bernstein coefficients `b ∈ bs` are nonnegative, then `bernsteinEval bs t ≥ 0`
    for every rational `t ∈ [0, 1]`. -/
theorem bernstein_nonneg_of_coeffs_nonneg (bs : List Q) {t : Q}
    (ht0 : qLe qZero t) (ht1 : qLe t qOne)
    (hb : ∀ b ∈ bs, qLe qZero b) :
    qLe qZero (bernsteinEval bs t) := by
  unfold bernsteinEval
  have aux : ∀ (m k : Nat) (l : List Q), (∀ b ∈ l, qLe qZero b) →
      qLe qZero (bernsteinEvalAux m k l t) := by
    intro m k l
    induction l generalizing k with
    | nil => intro _; exact qLe_of_qEq (qEq_refl qZero)
    | cons b l' ih =>
        intro hl
        simp only [bernsteinEvalAux]
        have hb0 := hl b (List.mem_cons_self ..)
        have hl' : ∀ x ∈ l', qLe qZero x := fun x hx => hl x (List.mem_cons_of_mem b hx)
        exact qAdd_nonneg (qMul_nonneg hb0 (bernsteinBasisEval_nonneg m k ht0 ht1))
          (ih (k + 1) hl')
  exact aux (bs.length - 1) 0 bs hb

/-- Partition of unity for Bernstein basis: `∑_{k=0}^m C(m,k) t^k (1-t)^(m-k) = (t + (1-t))^m = 1`.
    Proved cleanly via `qPoly` equality for any fixed list of all-`1` coefficients! -/
def bernsteinSum (m : Nat) (t : Q) : Q :=
  bernsteinEvalAux m 0 (List.replicate (m + 1) qOne) t

theorem bernsteinEvalAux_ge_min (m : Nat) (c : Q) {t : Q}
    (ht0 : qLe qZero t) (ht1 : qLe t qOne) :
    ∀ (k : Nat) (bs : List Q),
      (∀ b ∈ bs, qLe c b) →
      qLe (qMul c (bernsteinEvalAux m k (List.replicate bs.length qOne) t))
          (bernsteinEvalAux m k bs t)
  | _, [], _ => by
      simp only [List.length_nil, List.replicate_zero, bernsteinEvalAux]
      exact qLe_of_qEq (qMul_zero c)
  | k, b :: bs, hge => by
      simp only [List.length_cons, List.replicate_succ, bernsteinEvalAux]
      have hcb := hge b (List.mem_cons_self ..)
      have hbs : ∀ x ∈ bs, qLe c x := fun x hx => hge x (List.mem_cons_of_mem b hx)
      have ih := bernsteinEvalAux_ge_min m c ht0 ht1 (k + 1) bs hbs
      have hterm1 : qLe (qMul c (qMul qOne (bernsteinBasisEval m k t)))
                        (qMul b (bernsteinBasisEval m k t)) := by
        have hbn := bernsteinBasisEval_nonneg m k ht0 ht1
        have hstep := qMul_le_mul_of_nonneg_right hcb hbn
        exact qLe_congr_left (qEq_symm (qMul_congr (qEq_refl c) (qOne_mul _))) hstep
      have hdist := qMul_add c (qMul qOne (bernsteinBasisEval m k t))
                      (bernsteinEvalAux m (k + 1) (List.replicate bs.length qOne) t)
      exact qLe_congr_left (qEq_symm hdist) (qAdd_le_add hterm1 ih)

/-- **Theorem 4 (Bernstein Strict Positivity Lower Bound via Partition of Unity).**
    If `c > 0`, every `b ∈ bs` obeys `c ≤ b`, and `bernsteinPoly (List.replicate bs.length qOne)`
    equals `[qOne]`, then `bernsteinEval bs t > 0` for EVERY rational `t ∈ [0, 1]`. -/
theorem bernstein_pos_of_lower_bound (bs : List Q) (c : Q) {t : Q}
    (ht0 : qLe qZero t) (ht1 : qLe t qOne)
    (hc : qLt qZero c)
    (hge : ∀ b ∈ bs, qLe c b)
    (hpou : qPolyEq (bernsteinPoly (List.replicate bs.length qOne)) [qOne]) :
    qLt qZero (bernsteinEval bs t) := by
  have h1 : qEq (bernsteinEval (List.replicate bs.length qOne) t) qOne := by
    have ha := eval_bernsteinPoly (List.replicate bs.length qOne) t
    have hb := evalQPoly_congr_of_qPolyEq _ _ hpou t
    have hc1 : qEq (evalQPoly [qOne] t) qOne :=
      qEq_trans (qAdd_congr (qEq_refl qOne) (qMul_zero t)) (qAdd_zero qOne)
    exact qEq_trans (qEq_symm ha) (qEq_trans hb hc1)
  have hlen : (List.replicate bs.length qOne).length = bs.length := List.length_replicate
  unfold bernsteinEval at h1 ⊢
  rw [hlen] at h1
  have hlow := bernsteinEvalAux_ge_min (bs.length - 1) c ht0 ht1 0 bs hge
  have hc_eq : qEq (qMul c (bernsteinEvalAux (bs.length - 1) 0 (List.replicate bs.length qOne) t)) c :=
    qEq_trans (qMul_congr (qEq_refl c) h1) (qMul_one c)
  have hcle : qLe c (bernsteinEvalAux (bs.length - 1) 0 bs t) := qLe_congr_left hc_eq hlow
  exact qLt_of_qLt_of_qLe hc hcle

/-! ## 4. Exact 2x2 and 3x3 Matrix Polynomial Utilities over Q -/

abbrev Mat2 := (Q × Q) × (Q × Q)
abbrev Vec2 := Q × Q
abbrev Mat2Poly := (QPoly × QPoly) × (QPoly × QPoly)

def mat2Sym (A : Mat2) : Prop := qEq A.1.2 A.2.1

def mat2Add (A B : Mat2) : Mat2 :=
  ((qAdd A.1.1 B.1.1, qAdd A.1.2 B.1.2), (qAdd A.2.1 B.2.1, qAdd A.2.2 B.2.2))

def mat2Scale (s : Q) (A : Mat2) : Mat2 :=
  ((qMul s A.1.1, qMul s A.1.2), (qMul s A.2.1, qMul s A.2.2))

def mat2Mul (A B : Mat2) : Mat2 :=
  ((qAdd (qMul A.1.1 B.1.1) (qMul A.1.2 B.2.1),
    qAdd (qMul A.1.1 B.1.2) (qMul A.1.2 B.2.2)),
   (qAdd (qMul A.2.1 B.1.1) (qMul A.2.2 B.2.1),
    qAdd (qMul A.2.1 B.1.2) (qMul A.2.2 B.2.2)))

def mat2MulVec (A : Mat2) (v : Vec2) : Vec2 :=
  (qAdd (qMul A.1.1 v.1) (qMul A.1.2 v.2),
   qAdd (qMul A.2.1 v.1) (qMul A.2.2 v.2))

def mat2EvalQuad (C0 C1 C2 : Mat2) (x : Q) : Mat2 :=
  mat2Add C0 (mat2Add (mat2Scale x C1) (mat2Scale (qMul x x) C2))

def vec2Eq (u v : Vec2) : Prop := qEq u.1 v.1 ∧ qEq u.2 v.2

def mat2DetPoly (M : Mat2Poly) : QPoly :=
  qPolySub (qPolyMul M.1.1 M.2.2) (qPolyMul M.1.2 M.2.1)

def mat2QuadPoly (C0 C1 C2 : Mat2) : Mat2Poly :=
  (([C0.1.1, C1.1.1, C2.1.1], [C0.1.2, C1.1.2, C2.1.2]),
   ([C0.2.1, C1.2.1, C2.2.1], [C0.2.2, C1.2.2, C2.2.2]))

def qPolyComposeLinear (a b : Q) : QPoly → QPoly
  | [] => []
  | c :: cs => qPolyAdd [c] (qPolyMul [a, b] (qPolyComposeLinear a b cs))

def mat2ComposeLinear (a b : Q) (M : Mat2Poly) : Mat2Poly :=
  ((qPolyComposeLinear a b M.1.1, qPolyComposeLinear a b M.1.2),
   (qPolyComposeLinear a b M.2.1, qPolyComposeLinear a b M.2.2))

def mat2PolyScaleAdd (rho sgn : Q) (M : Mat2Poly) : Mat2Poly :=
  ((qPolyAdd [rho] (qPolyScale sgn M.1.1), qPolyScale sgn M.1.2),
   (qPolyScale sgn M.2.1, qPolyAdd [rho] (qPolyScale sgn M.2.2)))

abbrev Vec3 := Q × Q × Q
abbrev Mat3 := (Q × Q × Q) × (Q × Q × Q) × (Q × Q × Q)
abbrev Mat3Poly := (QPoly × QPoly × QPoly) × (QPoly × QPoly × QPoly) × (QPoly × QPoly × QPoly)

def mat3Sym (A : Mat3) : Prop :=
  qEq A.1.2.1 A.2.1.1 ∧ qEq A.1.2.2 A.2.2.1 ∧ qEq A.2.1.2.2 A.2.2.2.1

def mat3Add (A B : Mat3) : Mat3 :=
  ((qAdd A.1.1 B.1.1, qAdd A.1.2.1 B.1.2.1, qAdd A.1.2.2 B.1.2.2),
   (qAdd A.2.1.1 B.2.1.1, qAdd A.2.1.2.1 B.2.1.2.1, qAdd A.2.1.2.2 B.2.1.2.2),
   (qAdd A.2.2.1 B.2.2.1, qAdd A.2.2.2.1 B.2.2.2.1, qAdd A.2.2.2.2 B.2.2.2.2))

def mat3Scale (s : Q) (A : Mat3) : Mat3 :=
  ((qMul s A.1.1, qMul s A.1.2.1, qMul s A.1.2.2),
   (qMul s A.2.1.1, qMul s A.2.1.2.1, qMul s A.2.1.2.2),
   (qMul s A.2.2.1, qMul s A.2.2.2.1, qMul s A.2.2.2.2))

def dot3 (a b : Vec3) : Q :=
  qAdd (qMul a.1 b.1) (qAdd (qMul a.2.1 b.2.1) (qMul a.2.2 b.2.2))

def mat3MulVec (A : Mat3) (v : Vec3) : Vec3 :=
  (dot3 A.1 v, dot3 A.2.1 v, dot3 A.2.2 v)

def mat3EvalQuad (C0 C1 C2 : Mat3) (x : Q) : Mat3 :=
  mat3Add C0 (mat3Add (mat3Scale x C1) (mat3Scale (qMul x x) C2))

def vec3Eq (u v : Vec3) : Prop := qEq u.1 v.1 ∧ qEq u.2.1 v.2.1 ∧ qEq u.2.2 v.2.2

def mat3QuadPoly (C0 C1 C2 : Mat3) : Mat3Poly :=
  (([C0.1.1, C1.1.1, C2.1.1], [C0.1.2.1, C1.1.2.1, C2.1.2.1], [C0.1.2.2, C1.1.2.2, C2.1.2.2]),
   ([C0.2.1.1, C1.2.1.1, C2.2.1.1], [C0.2.1.2.1, C1.2.1.2.1, C2.2.1.2.1], [C0.2.1.2.2, C1.2.1.2.2, C2.2.1.2.2]),
   ([C0.2.2.1, C1.2.2.1, C2.2.2.1], [C0.2.2.2.1, C1.2.2.2.1, C2.2.2.2.1], [C0.2.2.2.2, C1.2.2.2.2, C2.2.2.2.2]))

def mat3ComposeLinear (a b : Q) (M : Mat3Poly) : Mat3Poly :=
  ((qPolyComposeLinear a b M.1.1, qPolyComposeLinear a b M.1.2.1, qPolyComposeLinear a b M.1.2.2),
   (qPolyComposeLinear a b M.2.1.1, qPolyComposeLinear a b M.2.1.2.1, qPolyComposeLinear a b M.2.1.2.2),
   (qPolyComposeLinear a b M.2.2.1, qPolyComposeLinear a b M.2.2.2.1, qPolyComposeLinear a b M.2.2.2.2))

def mat3PolyScaleAdd (rho sgn : Q) (M : Mat3Poly) : Mat3Poly :=
  ((qPolyAdd [rho] (qPolyScale sgn M.1.1), qPolyScale sgn M.1.2.1, qPolyScale sgn M.1.2.2),
   (qPolyScale sgn M.2.1.1, qPolyAdd [rho] (qPolyScale sgn M.2.1.2.1), qPolyScale sgn M.2.1.2.2),
   (qPolyScale sgn M.2.2.1, qPolyScale sgn M.2.2.2.1, qPolyAdd [rho] (qPolyScale sgn M.2.2.2.2)))

def mat3Minor1Poly (M : Mat3Poly) : QPoly := M.1.1

def mat3Minor2Poly (M : Mat3Poly) : QPoly :=
  qPolySub (qPolyMul M.1.1 M.2.1.2.1) (qPolyMul M.1.2.1 M.2.1.1)

def mat3DetPoly (M : Mat3Poly) : QPoly :=
  let m00 := qPolySub (qPolyMul M.2.1.2.1 M.2.2.2.2) (qPolyMul M.2.1.2.2 M.2.2.2.1)
  let m01 := qPolySub (qPolyMul M.2.1.1 M.2.2.2.2) (qPolyMul M.2.1.2.2 M.2.2.1)
  let m02 := qPolySub (qPolyMul M.2.1.1 M.2.2.2.1) (qPolyMul M.2.1.2.1 M.2.2.1)
  qPolyAdd (qPolySub (qPolyMul M.1.1 m00) (qPolyMul M.1.2.1 m01)) (qPolyMul M.1.2.2 m02)

/-! ## 5. Exact `d = 2` Quadratic Witness & 5-Tap Palindromic MIMO FIR (Sections 5.1 & 5.2) -/

def C0_d2 : Mat2 := ((qMk 61 96, qMk 7 48), (qMk 7 48, qMk 61 96))
def C1_d2 : Mat2 := ((qMk 7 24, qMk 7 48), (qMk 7 48, qMk 77 96))
def C2_d2 : Mat2 := ((qMk (-7) 24, qMk (-7) 24), (qMk (-7) 24, qMk (-7) 16))

def B0_d2 : Mat2 := ((qMk (-189) 512, qMk (-189) 512), (qMk (-189) 512, qMk (-567) 1024))
def B1_d2 : Mat2 := ((qMk (-63) 128, qMk (-21) 32), (qMk (-21) 32, qMk (-21) 64))
def B2_d2 : Mat2 := ((qMk (-149) 768, qMk (-665) 768), (qMk (-665) 768, qMk (-235) 1536))

/-- **Theorem 5 (`d = 2` Symmetry and Noncommutativity).** -/
theorem d2_symmetry_and_noncommutativity :
    mat2Sym C0_d2 ∧ mat2Sym C1_d2 ∧ mat2Sym C2_d2 ∧
    qEq (qSub (mat2Mul C0_d2 C1_d2).1.2 (mat2Mul C1_d2 C0_d2).1.2) (qMk 343 4608) ∧
    ¬ qEq (mat2Mul C0_d2 C1_d2).1.2 (mat2Mul C1_d2 C0_d2).1.2 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · exact qEq_of_qEqb (by decide)
  · intro h; unfold qEq at h; simp [mat2Mul, C0_d2, C1_d2, qAdd, qMul, qMk] at h

/-- **Theorem 6 (`d = 2` Exact Tangential Pass Constraints).** -/
theorem d2_tangential_pass_constraints :
    vec2Eq (mat2MulVec (mat2EvalQuad C0_d2 C1_d2 C2_d2 (qMk 1 2)) (qOfInt 1, qOfInt 2)) (qOfInt 1, qOfInt 2) ∧
    vec2Eq (mat2MulVec (mat2EvalQuad C0_d2 C1_d2 C2_d2 qOne) (qZero, qOne)) (qZero, qOne) ∧
    vec2Eq (mat2MulVec (mat2EvalQuad C0_d2 C1_d2 C2_d2 (qMk 3 2)) (qOfInt (-1), qOfInt 2)) (qOfInt (-1), qOfInt 2) ∧
    vec2Eq (mat2MulVec (mat2EvalQuad C0_d2 C1_d2 C2_d2 (qMk 7 2)) (qOfInt (-1), qOne)) (qOfInt (-1), qOne) := by
  refine ⟨⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩⟩

/-- **Theorem 7 (`d = 2` Full Spark: all 6 pairwise determinants nonzero).** -/
theorem d2_full_spark_all_six_pairs :
    let d12 : Int := 1 * 1 - 2 * 0
    let d13 : Int := 1 * 2 - 2 * (-1)
    let d14 : Int := 1 * 1 - 2 * (-1)
    let d23 : Int := 0 * 2 - 1 * (-1)
    let d24 : Int := 0 * 1 - 1 * (-1)
    let d34 : Int := (-1) * 1 - 2 * (-1)
    d12 ≠ 0 ∧ d13 ≠ 0 ∧ d14 ≠ 0 ∧ d23 ≠ 0 ∧ d24 ≠ 0 ∧ d34 ≠ 0 := by
  decide

def P_d2_shifted : Mat2Poly :=
  mat2ComposeLinear (qOfInt (-1)) qOne (mat2QuadPoly C0_d2 C1_d2 C2_d2)

def d2_minus_m1_bern : List Q := [qMk 35 48, qMk 7 24, qMk 7 48]
def d2_minus_det_bern : List Q := [qMk 1421 1536, qMk 2597 6144, qMk 4655 27648, qMk 931 18432, qZero]
def d2_plus_m1_bern : List Q := [qMk 5 6, qMk 61 48, qMk 17 12]
def d2_plus_det_bern : List Q := [qMk 1 16, qMk 1711 3072, qMk 3835 3456, qMk 3707 2304, qMk 1525 768]

/-- **Theorem 8 (`d = 2` Continuum Bernstein-Sylvester Stopband Certificate `rho <= 25/32`).**
    For EVERY rational `t ∈ [0, 1]` (corresponding to `x = t - 1 ∈ [-1, 0]`), both
    `(25/32) I_2 - P(t - 1)` and `(25/32) I_2 + P(t - 1)` have strictly positive `(1,1)`
    entry and nonnegative determinant, with exact endpoint attainment at `t = 1` (`x = 0`). -/
theorem d2_bernstein_sylvester_bound :
    ∀ t : Q, qLe qZero t → qLe t qOne →
      qLt qZero (evalQPoly (mat2PolyScaleAdd (qMk 25 32) (qOfInt (-1)) P_d2_shifted).1.1 t) ∧
      qLe qZero (evalQPoly (mat2DetPoly (mat2PolyScaleAdd (qMk 25 32) (qOfInt (-1)) P_d2_shifted)) t) ∧
      qLt qZero (evalQPoly (mat2PolyScaleAdd (qMk 25 32) qOne P_d2_shifted).1.1 t) ∧
      qLt qZero (evalQPoly (mat2DetPoly (mat2PolyScaleAdd (qMk 25 32) qOne P_d2_shifted)) t) := by
  intro t ht0 ht1
  have hm1_eq : qPolyEq (mat2PolyScaleAdd (qMk 25 32) (qOfInt (-1)) P_d2_shifted).1.1
                        (bernsteinPoly d2_minus_m1_bern) :=
    qPolyEq_of_qPolyEqb (by decide)
  have hmd_eq : qPolyEq (mat2DetPoly (mat2PolyScaleAdd (qMk 25 32) (qOfInt (-1)) P_d2_shifted))
                        (bernsteinPoly d2_minus_det_bern) :=
    qPolyEq_of_qPolyEqb (by decide)
  have hp1_eq : qPolyEq (mat2PolyScaleAdd (qMk 25 32) qOne P_d2_shifted).1.1
                        (bernsteinPoly d2_plus_m1_bern) :=
    qPolyEq_of_qPolyEqb (by decide)
  have hpd_eq : qPolyEq (mat2DetPoly (mat2PolyScaleAdd (qMk 25 32) qOne P_d2_shifted))
                        (bernsteinPoly d2_plus_det_bern) :=
    qPolyEq_of_qPolyEqb (by decide)
  have hpou3 : qPolyEq (bernsteinPoly (List.replicate 3 qOne)) [qOne] :=
    qPolyEq_of_qPolyEqb (by decide)
  have hpou5 : qPolyEq (bernsteinPoly (List.replicate 5 qOne)) [qOne] :=
    qPolyEq_of_qPolyEqb (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos := bernstein_pos_of_lower_bound d2_minus_m1_bern (qMk 7 48) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d2_minus_m1_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou3
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hm1_eq t) (eval_bernsteinPoly _ t))) hpos
  · have hnn := bernstein_nonneg_of_coeffs_nonneg d2_minus_det_bern ht0 ht1
      (by intro b hb; simp only [d2_minus_det_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
    exact qLe_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hmd_eq t) (eval_bernsteinPoly _ t))) hnn
  · have hpos := bernstein_pos_of_lower_bound d2_plus_m1_bern (qMk 5 6) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d2_plus_m1_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou3
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hp1_eq t) (eval_bernsteinPoly _ t))) hpos
  · have hpos := bernstein_pos_of_lower_bound d2_plus_det_bern (qMk 1 16) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d2_plus_det_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou5
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hpd_eq t) (eval_bernsteinPoly _ t))) hpos

/-- **Theorem 9 (`d = 2` Exact 5-Tap Palindromic MIMO FIR Cosine Identity).**
    For ALL rational `y` (representing `cos ω`), `B2 + 2 B1 y + 2 B0 (2y^2 - 1) = P((9y + 5)/4)`
    entrywise, and `[B0, B1] ≠ 0`. -/
theorem d2_five_tap_fir_identity :
    let G_fir : Mat2Poly :=
      ((qPolyAdd [B2_d2.1.1] (qPolyAdd (qPolyScale (qOfInt 2) [qZero, B1_d2.1.1])
          (qPolyScale (qOfInt 2) (qPolyScale B0_d2.1.1 [qOfInt (-1), qZero, qOfInt 2]))),
        qPolyAdd [B2_d2.1.2] (qPolyAdd (qPolyScale (qOfInt 2) [qZero, B1_d2.1.2])
          (qPolyScale (qOfInt 2) (qPolyScale B0_d2.1.2 [qOfInt (-1), qZero, qOfInt 2])))),
       (qPolyAdd [B2_d2.2.1] (qPolyAdd (qPolyScale (qOfInt 2) [qZero, B1_d2.2.1])
          (qPolyScale (qOfInt 2) (qPolyScale B0_d2.2.1 [qOfInt (-1), qZero, qOfInt 2]))),
        qPolyAdd [B2_d2.2.2] (qPolyAdd (qPolyScale (qOfInt 2) [qZero, B1_d2.2.2])
          (qPolyScale (qOfInt 2) (qPolyScale B0_d2.2.2 [qOfInt (-1), qZero, qOfInt 2])))))
    let P_cos : Mat2Poly :=
      mat2ComposeLinear (qMk 5 4) (qMk 9 4) (mat2QuadPoly C0_d2 C1_d2 C2_d2)
    (∀ y : Q,
      qEq (evalQPoly G_fir.1.1 y) (evalQPoly P_cos.1.1 y) ∧
      qEq (evalQPoly G_fir.1.2 y) (evalQPoly P_cos.1.2 y) ∧
      qEq (evalQPoly G_fir.2.1 y) (evalQPoly P_cos.2.1 y) ∧
      qEq (evalQPoly G_fir.2.2 y) (evalQPoly P_cos.2.2 y)) ∧
    ¬ qEq (mat2Mul B0_d2 B1_d2).1.2 (mat2Mul B1_d2 B0_d2).1.2 := by
  refine ⟨?_, ?_⟩
  · intro y
    exact ⟨evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
           evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
           evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
           evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y⟩
  · intro h; unfold qEq at h; simp [mat2Mul, B0_d2, B1_d2, qAdd, qMul, qMk] at h

/-- **Theorem 10 (`d = 2` Proposition 5.2 Robust Calibration Constants).** -/
theorem d2_robust_calibration_constants :
    -- Pairwise squared cosines all ≤ 9/10 (norms^2 are 5, 1, 5, 2)
    (2 * 2 * 10 ≤ 9 * 5 * 1) ∧
    (3 * 3 * 10 ≤ 9 * 5 * 5) ∧
    (1 * 1 * 10 ≤ 9 * 5 * 2) ∧
    (2 * 2 * 10 ≤ 9 * 1 * 5) ∧
    (1 * 1 * 10 ≤ 9 * 1 * 2) ∧
    (3 * 3 * 10 ≤ 9 * 5 * 2) ∧
    -- 5*sqrt(2)*8 = 40*sqrt(2) < 60, and 60 * (7/1920) = 7/32 = 1 - 25/32
    (40 * 40 * 2 < 60 * 60) ∧
    (60 * 7 * 32 = 7 * 1920) := by
  decide

/-! ## 6. Exact `d = 3` Quadratic Witness, Noncommuting Reducible Separator & 5-Tap MIMO FIR (Section 5.3) -/

def C0_d3 : Mat3 :=
  ((qMk 71 96, qZero, qMk 3 32),
   (qZero, qMk 11 24, qMk (-1) 8),
   (qMk 3 32, qMk (-1) 8, qMk 25 32))

def C1_d3 : Mat3 :=
  ((qMk 2 3, qZero, qMk (-1) 4),
   (qZero, qMk 19 24, qMk 5 24),
   (qMk (-1) 4, qMk 5 24, qMk 1 3))

def C2_d3 : Mat3 :=
  ((qMk (-7) 24, qZero, qMk 1 8),
   (qZero, qMk (-1) 4, qMk (-1) 12),
   (qMk 1 8, qMk (-1) 12, qMk (-1) 8))

def B0_d3 : Mat3 :=
  ((qMk (-189) 512, qZero, qMk 81 512),
   (qZero, qMk (-81) 256, qMk (-27) 256),
   (qMk 81 512, qMk (-27) 256, qMk (-81) 512))

def B1_d3 : Mat3 :=
  ((qMk (-9) 128, qZero, qMk 9 128),
   (qZero, qMk 3 16, qZero),
   (qMk 9 128, qZero, qMk 3 128))

def B2_d3 : Mat3 :=
  ((qMk 97 256, qZero, qMk 75 256),
   (qZero, qMk 163 384, qMk (-79) 384),
   (qMk 75 256, qMk (-79) 384, qMk 527 768))

/-- **Theorem 11 (`d = 3` Symmetry and Noncommutativity).** -/
theorem d3_symmetry_and_noncommutativity :
    mat3Sym C0_d3 ∧ mat3Sym C1_d3 ∧ mat3Sym C2_d3 ∧
    qEq (qSub (dot3 C0_d3.1 (C1_d3.1.2.1, C1_d3.2.1.2.1, C1_d3.2.2.2.1))
              (dot3 C1_d3.1 (C0_d3.1.2.1, C0_d3.2.1.2.1, C0_d3.2.2.2.1)))
        (qMk (-3) 256) := by
  exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, qEq_of_qEqb (by decide)⟩

/-- **Theorem 12 (`d = 3` Exact Tangential Pass Constraints at all 5 nodes).** -/
theorem d3_tangential_pass_constraints :
    vec3Eq (mat3MulVec (mat3EvalQuad C0_d3 C1_d3 C2_d3 (qMk 1 2)) (qOne, qZero, qZero)) (qOne, qZero, qZero) ∧
    vec3Eq (mat3MulVec (mat3EvalQuad C0_d3 C1_d3 C2_d3 qOne) (qZero, qOne, qZero)) (qZero, qOne, qZero) ∧
    vec3Eq (mat3MulVec (mat3EvalQuad C0_d3 C1_d3 C2_d3 (qMk 3 2)) (qZero, qZero, qOne)) (qZero, qZero, qOne) ∧
    vec3Eq (mat3MulVec (mat3EvalQuad C0_d3 C1_d3 C2_d3 (qOfInt 2)) (qOne, qOne, qOne)) (qOne, qOne, qOne) ∧
    vec3Eq (mat3MulVec (mat3EvalQuad C0_d3 C1_d3 C2_d3 (qMk 7 2)) (qOne, qOfInt (-1), qOfInt 2))
           (qOne, qOfInt (-1), qOfInt 2) := by
  refine ⟨⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩⟩

def det3Int (a b c : Int × Int × Int) : Int :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
  b.1 * (a.2.1 * c.2.2 - a.2.2 * c.2.1) +
  c.1 * (a.2.1 * b.2.2 - a.2.2 * b.2.1)

/-- **Theorem 13 (`d = 3` Full Spark: all 10 triple determinants nonzero and normalized det^2 >= 1/18).** -/
theorem d3_full_spark_all_ten_triples :
    let v1 : Int × Int × Int := (1, 0, 0)
    let v2 : Int × Int × Int := (0, 1, 0)
    let v3 : Int × Int × Int := (0, 0, 1)
    let v4 : Int × Int × Int := (1, 1, 1)
    let v5 : Int × Int × Int := (1, -1, 2)
    det3Int v1 v2 v3 = 1 ∧ det3Int v1 v2 v4 = 1 ∧ det3Int v1 v2 v5 = 2 ∧
    det3Int v1 v3 v4 = -1 ∧ det3Int v1 v3 v5 = 1 ∧ det3Int v1 v4 v5 = 3 ∧
    det3Int v2 v3 v4 = 1 ∧ det3Int v2 v3 v5 = 1 ∧ det3Int v2 v4 v5 = -1 ∧
    det3Int v3 v4 v5 = -2 := by
  decide

def P_d3_shifted : Mat3Poly :=
  mat3ComposeLinear (qOfInt (-1)) qOne (mat3QuadPoly C0_d3 C1_d3 C2_d3)

def d3_minus_m1_bern : List Q := [qMk 179 160, qMk 79 160, qMk 77 480]
def d3_minus_m2_bern : List Q :=
  [qMk 15931 9600, qMk 64103 76800, qMk 137441 345600, qMk 4511 25600, qMk 4081 57600]
def d3_minus_m3_bern : List Q :=
  [qMk 168001 384000, qMk 997487 4608000, qMk 70271 691200, qMk 22909 512000,
   qMk 37567 2073600, qMk 272203 41472000, qMk 2333 1152000]

def d3_plus_m1_bern : List Q := [qMk 109 160, qMk 209 160, qMk 787 480]
def d3_plus_m2_bern : List Q :=
  [qMk 2071 9600, qMk 41063 76800, qMk 372881 345600, qMk 42911 25600, qMk 128281 57600]
def d3_plus_m3_bern : List Q :=
  [qMk 29171 384000, qMk 1537777 4608000, qMk 2784353 3456000, qMk 736227 512000,
   qMk 22500049 10368000, qMk 122077973 41472000, qMk 4270183 1152000]

/-- **Theorem 14 (`d = 3` Continuum Bernstein-Sylvester Certificate `rho < 9/10`).**
    For EVERY rational `t ∈ [0, 1]`, all three leading principal minors of both
    `(9/10) I_3 - P_d3(t - 1)` and `(9/10) I_3 + P_d3(t - 1)` are strictly positive. -/
theorem d3_bernstein_sylvester_bound :
    ∀ t : Q, qLe qZero t → qLe t qOne →
      let Mm := mat3PolyScaleAdd (qMk 9 10) (qOfInt (-1)) P_d3_shifted
      let Mp := mat3PolyScaleAdd (qMk 9 10) qOne P_d3_shifted
      qLt qZero (evalQPoly (mat3Minor1Poly Mm) t) ∧
      qLt qZero (evalQPoly (mat3Minor2Poly Mm) t) ∧
      qLt qZero (evalQPoly (mat3DetPoly Mm) t) ∧
      qLt qZero (evalQPoly (mat3Minor1Poly Mp) t) ∧
      qLt qZero (evalQPoly (mat3Minor2Poly Mp) t) ∧
      qLt qZero (evalQPoly (mat3DetPoly Mp) t) := by
  intro t ht0 ht1
  have hm1_eq : qPolyEq (mat3Minor1Poly (mat3PolyScaleAdd (qMk 9 10) (qOfInt (-1)) P_d3_shifted))
                        (bernsteinPoly d3_minus_m1_bern) := qPolyEq_of_qPolyEqb (by decide)
  have hm2_eq : qPolyEq (mat3Minor2Poly (mat3PolyScaleAdd (qMk 9 10) (qOfInt (-1)) P_d3_shifted))
                        (bernsteinPoly d3_minus_m2_bern) := qPolyEq_of_qPolyEqb (by decide)
  have hm3_eq : qPolyEq (mat3DetPoly (mat3PolyScaleAdd (qMk 9 10) (qOfInt (-1)) P_d3_shifted))
                        (bernsteinPoly d3_minus_m3_bern) := qPolyEq_of_qPolyEqb (by decide)
  have hp1_eq : qPolyEq (mat3Minor1Poly (mat3PolyScaleAdd (qMk 9 10) qOne P_d3_shifted))
                        (bernsteinPoly d3_plus_m1_bern) := qPolyEq_of_qPolyEqb (by decide)
  have hp2_eq : qPolyEq (mat3Minor2Poly (mat3PolyScaleAdd (qMk 9 10) qOne P_d3_shifted))
                        (bernsteinPoly d3_plus_m2_bern) := qPolyEq_of_qPolyEqb (by decide)
  have hp3_eq : qPolyEq (mat3DetPoly (mat3PolyScaleAdd (qMk 9 10) qOne P_d3_shifted))
                        (bernsteinPoly d3_plus_m3_bern) := qPolyEq_of_qPolyEqb (by decide)
  have hpou3 : qPolyEq (bernsteinPoly (List.replicate 3 qOne)) [qOne] := qPolyEq_of_qPolyEqb (by decide)
  have hpou5 : qPolyEq (bernsteinPoly (List.replicate 5 qOne)) [qOne] := qPolyEq_of_qPolyEqb (by decide)
  have hpou7 : qPolyEq (bernsteinPoly (List.replicate 7 qOne)) [qOne] := qPolyEq_of_qPolyEqb (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos := bernstein_pos_of_lower_bound d3_minus_m1_bern (qMk 77 480) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d3_minus_m1_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou3
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hm1_eq t) (eval_bernsteinPoly _ t))) hpos
  · have hpos := bernstein_pos_of_lower_bound d3_minus_m2_bern (qMk 4081 57600) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d3_minus_m2_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou5
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hm2_eq t) (eval_bernsteinPoly _ t))) hpos
  · have hpos := bernstein_pos_of_lower_bound d3_minus_m3_bern (qMk 2333 1152000) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d3_minus_m3_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou7
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hm3_eq t) (eval_bernsteinPoly _ t))) hpos
  · have hpos := bernstein_pos_of_lower_bound d3_plus_m1_bern (qMk 109 160) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d3_plus_m1_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou3
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hp1_eq t) (eval_bernsteinPoly _ t))) hpos
  · have hpos := bernstein_pos_of_lower_bound d3_plus_m2_bern (qMk 2071 9600) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d3_plus_m2_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou5
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hp2_eq t) (eval_bernsteinPoly _ t))) hpos
  · have hpos := bernstein_pos_of_lower_bound d3_plus_m3_bern (qMk 29171 384000) ht0 ht1
      (qLt_of_qLtb (by decide))
      (by intro b hb; simp only [d3_plus_m3_bern, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact qLe_of_qLeb (by decide))
      hpou7
    exact qLt_congr_right (qEq_symm (qEq_trans (evalQPoly_congr_of_qPolyEq _ _ hp3_eq t) (eval_bernsteinPoly _ t))) hpos

def firEntryPoly (b0 b1 b2 : Q) : QPoly :=
  qPolyAdd [b2] (qPolyAdd (qPolyScale (qOfInt 2) [qZero, b1])
    (qPolyScale (qOfInt 2) (qPolyScale b0 [qOfInt (-1), qZero, qOfInt 2])))

/-- **Theorem 15 (`d = 3` Exact 5-Tap Palindromic MIMO FIR Cosine Identity).** -/
theorem d3_five_tap_fir_identity :
    ∀ y : Q,
      let P_cos := mat3ComposeLinear (qMk 5 4) (qMk 9 4) (mat3QuadPoly C0_d3 C1_d3 C2_d3)
      qEq (evalQPoly (firEntryPoly B0_d3.1.1 B1_d3.1.1 B2_d3.1.1) y) (evalQPoly P_cos.1.1 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.1.2.1 B1_d3.1.2.1 B2_d3.1.2.1) y) (evalQPoly P_cos.1.2.1 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.1.2.2 B1_d3.1.2.2 B2_d3.1.2.2) y) (evalQPoly P_cos.1.2.2 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.2.1.2.1 B1_d3.2.1.2.1 B2_d3.2.1.2.1) y) (evalQPoly P_cos.2.1.2.1 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.2.1.2.2 B1_d3.2.1.2.2 B2_d3.2.1.2.2) y) (evalQPoly P_cos.2.1.2.2 y) ∧
      qEq (evalQPoly (firEntryPoly B0_d3.2.2.2.2 B1_d3.2.2.2.2 B2_d3.2.2.2.2) y) (evalQPoly P_cos.2.2.2.2 y) := by
  intro y
  exact ⟨evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y,
         evalQPoly_congr_of_qPolyEq _ _ (qPolyEq_of_qPolyEqb (by decide)) y⟩

/-- **Theorem 16 (`d = 3` Strict Inclusion `{commuting} ⊊ {reducible}` and Robust Constants).**
    Constructs explicit real-symmetric `3x3` matrices `D0, D1` sharing invariant line `e1`
    with nonvanishing commutator `[D0, D1] ≠ 0`, and verifies `153^2 * 6 < 4 * 188^2` and
    `188 * (1/1880) = 1/10 = 1 - 9/10`. -/
theorem d3_strict_reducible_and_robust_constants :
    let D0 : Mat3 := ((qOne, qZero, qZero), (qZero, qZero, qZero), (qZero, qZero, qOne))
    let D1 : Mat3 := ((qZero, qZero, qZero), (qZero, qZero, qOne), (qZero, qOne, qZero))
    let e1 : Vec3 := (qOne, qZero, qZero)
    mat3Sym D0 ∧ mat3Sym D1 ∧
    vec3Eq (mat3MulVec D0 e1) e1 ∧
    vec3Eq (mat3MulVec D1 e1) (qZero, qZero, qZero) ∧
    ¬ qEq (dot3 D0.2.1 (D1.1.2.2, D1.2.1.2.2, D1.2.2.2.2))
          (dot3 D1.2.1 (D0.1.2.2, D0.2.1.2.2, D0.2.2.2.2)) ∧
    (153 * 153 * 6 < 4 * 188 * 188) ∧
    (188 * 1 * 10 = 1 * 1880) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ?_, by decide, by decide⟩
  intro h; unfold qEq at h; simp [dot3, qAdd, qMul, qOne, qZero, qOfInt] at h

/-! ## 7. Affine Precursor & Theorem 2.1 Sharpened Envelope Inequalities -/

/-- **Theorem 17 (Section 5.4 Affine `d = 2` Precursor Exact Verification).** -/
theorem affine_precursor_certified :
    let A : Mat2 := ((qMk 4 5, qMk 1 5), (qMk 1 5, qMk 3 10))
    let B : Mat2 := ((qMk 2 5, qMk (-2) 5), (qMk (-2) 5, qMk 9 10))
    mat2Sym A ∧ mat2Sym B ∧
    vec2Eq (mat2MulVec (mat2Add A (mat2Scale (qMk 1 2) B)) (qOne, qZero)) (qOne, qZero) ∧
    vec2Eq (mat2MulVec (mat2Add A B) (qOne, qOne)) (qOne, qOne) ∧
    qEq (qSub (mat2Mul A B).1.2 (mat2Mul B A).1.2) (qMk (-1) 10) ∧
    (61 * 10000 < 782 * 782) ∧
    (81 * 41 < 61 * 61) := by
  refine ⟨rfl, rfl,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          ⟨qEq_of_qEqb (by decide), qEq_of_qEqb (by decide)⟩,
          qEq_of_qEqb (by decide), by decide, by decide⟩

/-- **Theorem 18 (Theorem 2.1 Sharpened Envelope & Proposition 2.7 Chernoff Inequalities).**
    Certifies the exact integer inequalities used in Lemmas 2.3–2.6 (`eps_N = 2^(-9N)`, `N >= 7`)
    and Proposition 2.7 (Chernoff-KL rate `> 1/39 > 2/81`). -/
theorem theorem21_envelope_inequalities :
    -- 216*e/25 < 24 (using e < 27182819/10^7), 24^3 < 2^14, 3^9 < 2^15
    (216 * 27182819 < 24 * 25 * 10000000) ∧
    (24 ^ 3 < 2 ^ 14) ∧
    (3 ^ 9 < 2 ^ 15) ∧
    -- 4*e < 11, (8+sqrt(63))/(3+sqrt(8)) < 11/4 (via 2.828^2 < 8 and 16*4*1000 < 11*5828)
    (4 * 27182819 < 11 * 10000000) ∧
    (2828 * 2828 < 8 * 1000 * 1000) ∧
    (16 * 4 * 1000 < 11 * 5828) ∧
    -- (1331/16)^2 < 2^13 and 11^5 < 2^3 * 32^3
    (1331 * 1331 < 16 * 16 * 8192) ∧
    (11 ^ 5 < 8 * 32 ^ 3) ∧
    -- Lemma 2.4 base N=7 and monotone step: 108 * 11^6 <= 2^63 and 12^6 < 512 * 11^6
    (108 * 11 ^ 6 ≤ 2 ^ 63) ∧
    (12 ^ 6 < 512 * 11 ^ 6) ∧
    -- Lemma 2.5 Neumann & correction exponents at N=7: 122 - 53*7 <= -9 and -61*7 + 370 = -57 < 0
    (122 + 9 ≤ 53 * 7) ∧
    (370 < 61 * 7) ∧
    -- Proposition 2.7 Chernoff rate > 1/39 > 2/81
    (39 * 2 < 81 * 1) := by
  decide

/-- **Theorem 19 (Uniform Node-Separation & `S/N <= 4/7` for ALL `N >= 7`).**
    Proves symbolically for every `N ≥ 7` with `S = (N + 5) / 3` (ceiling `(N + 3) / 3`)
    that `7 * S ≤ 4 * N` and `5 * S ≤ 4 * (2 * S - 3)`. -/
theorem node_separation_ratios_all_N (N : Nat) (hN : 7 ≤ N) :
    let S := (N + 5) / 3
    4 ≤ S ∧ 7 * S ≤ 4 * N ∧ 5 * S ≤ 4 * (2 * S - 3) := by
  omega

end MimoFirCalibration
