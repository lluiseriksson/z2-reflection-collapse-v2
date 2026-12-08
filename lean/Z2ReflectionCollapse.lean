/-
  Z2ReflectionCollapse.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-223XBWQ8PQ8Z2RDS (v2):
  "The Collapse: Machine-Checked Bond and Site Reflection Positivity, Sharpness,
   and Osterwalder-Schrader Reconstruction for the Coupled Z_2^L Slice"

  Author: Lluis Eriksson
  License: MIT
  Axioms: strictly within [propext, Classical.choice, Quot.sound]; 0 sorry, 0 native_decide.
-/

namespace Z2ReflectionCollapse

/-! ## Section 1: Exact Rational Field `RatQ` (Quotient) and Complex Rationals `CQ` -/

structure RawQ where
  num : Int
  den : Int
  den_pos : 0 < den

namespace RawQ

def equiv (x y : RawQ) : Prop := x.num * y.den = y.num * x.den

theorem equiv_refl (x : RawQ) : equiv x x := rfl

theorem equiv_symm {x y : RawQ} (h : equiv x y) : equiv y x := h.symm

theorem equiv_trans {x y z : RawQ} (hxy : equiv x y) (hyz : equiv y z) : equiv x z := by
  unfold equiv at *
  have hd : y.den ≠ 0 := by have := y.den_pos; omega
  have h1 : (x.num * z.den) * y.den = (z.num * x.den) * y.den := by
    calc (x.num * z.den) * y.den
        = (x.num * y.den) * z.den := by rw [Int.mul_right_comm]
      _ = (y.num * x.den) * z.den := by rw [hxy]
      _ = (y.num * z.den) * x.den := by rw [Int.mul_right_comm]
      _ = (z.num * y.den) * x.den := by rw [hyz]
      _ = (z.num * x.den) * y.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hd h1

instance setoid : Setoid RawQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def zero : RawQ := ⟨0, 1, by omega⟩
def one : RawQ := ⟨1, 1, by omega⟩
def ofInt (n : Int) : RawQ := ⟨n, 1, by omega⟩

def neg (x : RawQ) : RawQ := ⟨-x.num, x.den, x.den_pos⟩

def add (x y : RawQ) : RawQ :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def mul (x y : RawQ) : RawQ :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def inv (x : RawQ) : RawQ :=
  if hpos : 0 < x.num then ⟨x.den, x.num, hpos⟩
  else if hneg : x.num < 0 then ⟨-x.den, -x.num, by omega⟩
  else zero

def le (x y : RawQ) : Prop := x.num * y.den ≤ y.num * x.den
def lt (x y : RawQ) : Prop := x.num * y.den < y.num * x.den

theorem neg_resp {x₁ x₂ : RawQ} (h : equiv x₁ x₂) : equiv (neg x₁) (neg x₂) := by
  unfold equiv neg at *
  rw [Int.neg_mul, Int.neg_mul, h]

theorem add_resp {x₁ x₂ y₁ y₂ : RawQ} (hx : equiv x₁ x₂) (hy : equiv y₁ y₂) :
    equiv (add x₁ y₁) (add x₂ y₂) := by
  unfold equiv add at *
  have h1 : (x₁.num * y₁.den) * (x₂.den * y₂.den) = (x₂.num * y₂.den) * (x₁.den * y₁.den) := by
    calc (x₁.num * y₁.den) * (x₂.den * y₂.den)
        = (x₁.num * x₂.den) * (y₁.den * y₂.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm y₁.den, ← Int.mul_assoc]
      _ = (x₂.num * x₁.den) * (y₁.den * y₂.den) := by rw [hx]
      _ = (x₂.num * y₂.den) * (x₁.den * y₁.den) := by
            rw [Int.mul_comm y₁.den y₂.den, Int.mul_assoc x₂.num, Int.mul_left_comm x₁.den y₂.den,
                ← Int.mul_assoc]
  have h2 : (y₁.num * x₁.den) * (x₂.den * y₂.den) = (y₂.num * x₂.den) * (x₁.den * y₁.den) := by
    calc (y₁.num * x₁.den) * (x₂.den * y₂.den)
        = (y₁.num * y₂.den) * (x₁.den * x₂.den) := by
            rw [Int.mul_comm x₂.den y₂.den, Int.mul_assoc y₁.num, Int.mul_left_comm x₁.den y₂.den,
                ← Int.mul_assoc]
      _ = (y₂.num * y₁.den) * (x₁.den * x₂.den) := by rw [hy]
      _ = (y₂.num * x₂.den) * (x₁.den * y₁.den) := by
            rw [Int.mul_comm x₁.den x₂.den, Int.mul_assoc y₂.num, Int.mul_left_comm y₁.den x₂.den,
                Int.mul_comm y₁.den x₁.den, ← Int.mul_assoc]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem mul_resp {x₁ x₂ y₁ y₂ : RawQ} (hx : equiv x₁ x₂) (hy : equiv y₁ y₂) :
    equiv (mul x₁ y₁) (mul x₂ y₂) := by
  unfold equiv mul at *
  calc (x₁.num * y₁.num) * (x₂.den * y₂.den)
      = (x₁.num * x₂.den) * (y₁.num * y₂.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm y₁.num, ← Int.mul_assoc]
    _ = (x₂.num * x₁.den) * (y₂.num * y₁.den) := by rw [hx, hy]
    _ = (x₂.num * y₂.num) * (x₁.den * y₁.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm x₁.den, ← Int.mul_assoc]

theorem inv_resp {x₁ x₂ : RawQ} (hx : equiv x₁ x₂) : equiv (inv x₁) (inv x₂) := by
  unfold equiv inv at *
  have hd1 := x₁.den_pos
  have hd2 := x₂.den_pos
  by_cases h1p : 0 < x₁.num
  · have h2p : 0 < x₂.num := by
      have hm : 0 < x₁.num * x₂.den := Int.mul_pos h1p hd2
      rw [hx] at hm
      exact Classical.byContradiction fun hle => by
        have hle' : x₂.num ≤ 0 := by omega
        have : x₂.num * x₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (by omega)
        omega
    simp only [h1p, h2p, ↓reduceDIte]
    rw [Int.mul_comm x₁.den x₂.num, ← hx, Int.mul_comm]
  · by_cases h1n : x₁.num < 0
    · have h2n : x₂.num < 0 := by
        have hm : x₁.num * x₂.den < 0 := Int.mul_neg_of_neg_of_pos h1n hd2
        rw [hx] at hm
        exact Classical.byContradiction fun hge => by
          have hge' : 0 ≤ x₂.num := by omega
          have : 0 ≤ x₂.num * x₁.den := Int.mul_nonneg hge' (by omega)
          omega
      have h2p : ¬ (0 < x₂.num) := by omega
      simp only [h1p, h1n, h2p, h2n, ↓reduceDIte]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_neg,
          Int.mul_comm x₁.den x₂.num, ← hx, Int.mul_comm]
    · have h1z : x₁.num = 0 := by omega
      have h2z : x₂.num = 0 := by
        rw [h1z, Int.zero_mul] at hx
        have hne : x₁.den ≠ 0 := by omega
        cases Int.mul_eq_zero.mp hx.symm with
        | inl h => exact h
        | inr h => exact absurd h hne
      have h2p : ¬ (0 < x₂.num) := by omega
      have h2n : ¬ (x₂.num < 0) := by omega
      simp only [h1p, h1n, h2p, h2n, ↓reduceDIte]

theorem le_resp_aux {x₁ x₂ y₁ y₂ : RawQ} (hx : equiv x₁ x₂) (hy : equiv y₁ y₂)
    (h : le x₁ y₁) : le x₂ y₂ := by
  unfold equiv le at *
  have hd : 0 < x₁.den * y₁.den := Int.mul_pos x₁.den_pos y₁.den_pos
  have h1 : (x₂.num * y₂.den) * (x₁.den * y₁.den) ≤ (y₂.num * x₂.den) * (x₁.den * y₁.den) := by
    have lhs_eq : (x₂.num * y₂.den) * (x₁.den * y₁.den) = (x₁.num * y₁.den) * (x₂.den * y₂.den) := by
      calc (x₂.num * y₂.den) * (x₁.den * y₁.den)
          = (x₂.num * x₁.den) * (y₁.den * y₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm y₂.den, Int.mul_comm y₂.den y₁.den, ← Int.mul_assoc]
        _ = (x₁.num * x₂.den) * (y₁.den * y₂.den) := by rw [← hx]
        _ = (x₁.num * y₁.den) * (x₂.den * y₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm x₂.den, ← Int.mul_assoc]
    have rhs_eq : (y₂.num * x₂.den) * (x₁.den * y₁.den) = (y₁.num * x₁.den) * (x₂.den * y₂.den) := by
      calc (y₂.num * x₂.den) * (x₁.den * y₁.den)
          = (y₂.num * y₁.den) * (x₁.den * x₂.den) := by
              rw [Int.mul_comm x₁.den y₁.den, Int.mul_assoc y₂.num, Int.mul_left_comm x₂.den y₁.den,
                  Int.mul_comm x₂.den x₁.den, ← Int.mul_assoc]
        _ = (y₁.num * y₂.den) * (x₁.den * x₂.den) := by rw [← hy]
        _ = (y₁.num * x₁.den) * (x₂.den * y₂.den) := by
              rw [Int.mul_assoc y₁.num, Int.mul_left_comm y₂.den x₁.den,
                  Int.mul_comm y₂.den x₂.den, ← Int.mul_assoc]
    rw [lhs_eq, rhs_eq]
    have hd2 : 0 ≤ x₂.den * y₂.den := by
      have := Int.mul_pos x₂.den_pos y₂.den_pos; omega
    exact Int.mul_le_mul_of_nonneg_right h hd2
  exact Classical.byContradiction fun hnot => by
    have hgt : y₂.num * x₂.den < x₂.num * y₂.den := by omega
    have := Int.mul_lt_mul_of_pos_right hgt hd
    omega

theorem le_resp {x₁ x₂ y₁ y₂ : RawQ} (hx : equiv x₁ x₂) (hy : equiv y₁ y₂) :
    le x₁ y₁ = le x₂ y₂ :=
  propext ⟨le_resp_aux hx hy, le_resp_aux hx.symm hy.symm⟩

theorem lt_resp_aux {x₁ x₂ y₁ y₂ : RawQ} (hx : equiv x₁ x₂) (hy : equiv y₁ y₂)
    (h : lt x₁ y₁) : lt x₂ y₂ := by
  unfold equiv lt at *
  have hd : 0 < x₁.den * y₁.den := Int.mul_pos x₁.den_pos y₁.den_pos
  have hd2 : 0 < x₂.den * y₂.den := Int.mul_pos x₂.den_pos y₂.den_pos
  have h1 : (x₂.num * y₂.den) * (x₁.den * y₁.den) < (y₂.num * x₂.den) * (x₁.den * y₁.den) := by
    have lhs_eq : (x₂.num * y₂.den) * (x₁.den * y₁.den) = (x₁.num * y₁.den) * (x₂.den * y₂.den) := by
      calc (x₂.num * y₂.den) * (x₁.den * y₁.den)
          = (x₂.num * x₁.den) * (y₁.den * y₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm y₂.den, Int.mul_comm y₂.den y₁.den, ← Int.mul_assoc]
        _ = (x₁.num * x₂.den) * (y₁.den * y₂.den) := by rw [← hx]
        _ = (x₁.num * y₁.den) * (x₂.den * y₂.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm x₂.den, ← Int.mul_assoc]
    have rhs_eq : (y₂.num * x₂.den) * (x₁.den * y₁.den) = (y₁.num * x₁.den) * (x₂.den * y₂.den) := by
      calc (y₂.num * x₂.den) * (x₁.den * y₁.den)
          = (y₂.num * y₁.den) * (x₁.den * x₂.den) := by
              rw [Int.mul_comm x₁.den y₁.den, Int.mul_assoc y₂.num, Int.mul_left_comm x₂.den y₁.den,
                  Int.mul_comm x₂.den x₁.den, ← Int.mul_assoc]
        _ = (y₁.num * y₂.den) * (x₁.den * x₂.den) := by rw [← hy]
        _ = (y₁.num * x₁.den) * (x₂.den * y₂.den) := by
              rw [Int.mul_assoc y₁.num, Int.mul_left_comm y₂.den x₁.den,
                  Int.mul_comm y₂.den x₂.den, ← Int.mul_assoc]
    rw [lhs_eq, rhs_eq]
    exact Int.mul_lt_mul_of_pos_right h hd2
  exact Classical.byContradiction fun hnot => by
    have hge : y₂.num * x₂.den ≤ x₂.num * y₂.den := by omega
    have := Int.mul_le_mul_of_nonneg_right hge (by omega : 0 ≤ x₁.den * y₁.den)
    omega

theorem lt_resp {x₁ x₂ y₁ y₂ : RawQ} (hx : equiv x₁ x₂) (hy : equiv y₁ y₂) :
    lt x₁ y₁ = lt x₂ y₂ :=
  propext ⟨lt_resp_aux hx hy, lt_resp_aux hx.symm hy.symm⟩

end RawQ

def RatQ : Type := Quotient RawQ.setoid

namespace RatQ

def mk (x : RawQ) : RatQ := Quotient.mk RawQ.setoid x
def ofInt (n : Int) : RatQ := mk (RawQ.ofInt n)
def ofNat (n : Nat) : RatQ := ofInt (Int.ofNat n)

instance : Zero RatQ := ⟨mk RawQ.zero⟩
instance : One RatQ := ⟨mk RawQ.one⟩
instance : OfNat RatQ n := ⟨ofNat n⟩

def neg : RatQ → RatQ :=
  Quotient.lift (fun x => mk (RawQ.neg x)) (fun _ _ h => Quotient.sound (RawQ.neg_resp h))

def add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun x y => mk (RawQ.add x y))
    (fun _ _ _ _ hx hy => Quotient.sound (RawQ.add_resp hx hy))

def mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun x y => mk (RawQ.mul x y))
    (fun _ _ _ _ hx hy => Quotient.sound (RawQ.mul_resp hx hy))

def inv : RatQ → RatQ :=
  Quotient.lift (fun x => mk (RawQ.inv x)) (fun _ _ h => Quotient.sound (RawQ.inv_resp h))

def sub (x y : RatQ) : RatQ := add x (neg y)
def div (x y : RatQ) : RatQ := mul x (inv y)

instance : Neg RatQ := ⟨neg⟩
instance : Add RatQ := ⟨add⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩

def le : RatQ → RatQ → Prop :=
  Quotient.lift₂ RawQ.le (fun _ _ _ _ hx hy => RawQ.le_resp hx hy)

def lt : RatQ → RatQ → Prop :=
  Quotient.lift₂ RawQ.lt (fun _ _ _ _ hx hy => RawQ.lt_resp hx hy)

instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

def pow (x : RatQ) : Nat → RatQ
  | 0 => 1
  | n + 1 => x * pow x n

theorem add_comm (x y : RatQ) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den])

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
           (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
           ((a.den * b.den) * c.den)
    have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
              a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.num, Int.mul_right_comm b.num,
          Int.mul_right_comm c.num, Int.mul_comm a.den b.den, Int.mul_assoc c.num,
          Int.mul_comm b.den a.den, ← Int.mul_assoc c.num, Int.add_assoc]
    rw [h1, Int.mul_assoc])

theorem zero_add (x : RatQ) : 0 + x = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul])

theorem add_zero (x : RatQ) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul])

theorem neg_add_cancel (x : RatQ) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (x y : RatQ) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
    rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den])

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
    rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den])

theorem mul_left_comm (x y z : RatQ) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem one_mul (x : RatQ) : 1 * x = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (1 * a.num) * a.den = a.num * (1 * a.den)
    rw [Int.one_mul, Int.one_mul])

theorem mul_one (x : RatQ) : x * 1 = x := by rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : 0 * x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (0 * a.num) * 1 = 0 * (1 * a.den)
    rw [Int.zero_mul, Int.zero_mul, Int.zero_mul])

theorem mul_zero (x : RatQ) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (x y z : RatQ) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (by
    show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
           (a.den * (b.den * c.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : (a.num * (b.num * c.den)) * ((a.den * b.den) * (a.den * c.den)) =
              ((a.num * b.num) * (a.den * c.den)) * (a.den * (b.den * c.den)) := by
      rw [← Int.mul_assoc a.num b.num c.den]
      calc ((a.num * b.num) * c.den) * ((a.den * b.den) * (a.den * c.den))
          = (a.num * b.num) * (c.den * ((a.den * b.den) * (a.den * c.den))) := Int.mul_assoc _ _ _
        _ = (a.num * b.num) * ((a.den * c.den) * (a.den * (b.den * c.den))) := by
              congr 1
              calc c.den * ((a.den * b.den) * (a.den * c.den))
                  = (a.den * c.den) * (c.den * (a.den * b.den)) := by
                      rw [Int.mul_comm (a.den * b.den), Int.mul_left_comm]
                _ = (a.den * c.den) * (a.den * (b.den * c.den)) := by
                      congr 1; rw [Int.mul_comm c.den, Int.mul_assoc]
        _ = ((a.num * b.num) * (a.den * c.den)) * (a.den * (b.den * c.den)) := (Int.mul_assoc _ _ _).symm
    have h2 : (a.num * (c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
              ((a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den)) := by
      rw [← Int.mul_assoc a.num c.num b.den]
      calc ((a.num * c.num) * b.den) * ((a.den * b.den) * (a.den * c.den))
          = (a.num * c.num) * (b.den * ((a.den * b.den) * (a.den * c.den))) := Int.mul_assoc _ _ _
        _ = (a.num * c.num) * ((a.den * b.den) * (a.den * (b.den * c.den))) := by
              congr 1
              calc b.den * ((a.den * b.den) * (a.den * c.den))
                  = (a.den * b.den) * (b.den * (a.den * c.den)) := Int.mul_left_comm _ _ _
                _ = (a.den * b.den) * (a.den * (b.den * c.den)) := by
                      congr 1; rw [Int.mul_left_comm]
        _ = ((a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den)) := (Int.mul_assoc _ _ _).symm
    rw [h1, h2])

theorem right_distrib (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (by
    show ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
    rw [Int.neg_mul])

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (x : RatQ) : -(-x) = x :=
  Quotient.inductionOn x fun a => Quotient.sound (by
    show (-(-a.num)) * a.den = a.num * a.den
    rw [Int.neg_neg])

theorem neg_zero : -(0 : RatQ) = 0 :=
  Quotient.sound (by show (-0 : Int) * 1 = 0 * 1; omega)

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) := by
  have h : (x + y) + ((-x) + (-y)) = 0 := by
    rw [add_assoc, ← add_assoc y (-x), add_comm y (-x), add_assoc (-x),
        add_neg_cancel y, add_zero, add_neg_cancel x]
  calc -(x + y) = -(x + y) + 0 := (add_zero _).symm
    _ = -(x + y) + ((x + y) + ((-x) + (-y))) := by rw [h]
    _ = (-(x + y) + (x + y)) + ((-x) + (-y)) := (add_assoc _ _ _).symm
    _ = 0 + ((-x) + (-y)) := by rw [neg_add_cancel]
    _ = (-x) + (-y) := zero_add _

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl
theorem sub_self (x : RatQ) : x - x = 0 := add_neg_cancel x

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  refine Quotient.inductionOn x (fun a ha => ?_) hx
  have hnz : a.num ≠ 0 := by
    intro h0
    apply ha
    exact Quotient.sound (by show a.num * 1 = 0 * a.den; rw [h0]; simp)
  apply Quotient.sound
  show (a.num * (RawQ.inv a).num) * 1 = 1 * (a.den * (RawQ.inv a).den)
  unfold RawQ.inv
  by_cases hp : 0 < a.num
  · simp only [hp, ↓reduceDIte]
    rw [Int.mul_one, Int.one_mul, Int.mul_comm]
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, ↓reduceDIte]
    rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_mul_cancel {x y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  show (x * inv y) * y = x
  rw [mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel {x y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  show (x * y) * inv y = x
  rw [mul_assoc, mul_inv_cancel hy, mul_one]

theorem le_refl (x : RatQ) : x ≤ x :=
  Quotient.inductionOn x fun _ => Int.le_refl _

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  refine Quotient.inductionOn₃ x y z (fun a b c hab hbc => ?_) hxy hyz
  show a.num * c.den ≤ c.num * a.den
  have h1 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := Int.mul_right_comm _ _ _
      _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right hab (by have := c.den_pos; omega)
      _ = (b.num * c.den) * a.den := Int.mul_right_comm _ _ _
      _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right hbc (by have := a.den_pos; omega)
      _ = (c.num * a.den) * b.den := Int.mul_right_comm _ _ _
  exact Classical.byContradiction fun hgt => by
    have : c.num * a.den < a.num * c.den := by omega
    have := Int.mul_lt_mul_of_pos_right this b.den_pos
    omega

theorem le_of_lt {x y : RatQ} (h : x < y) : x ≤ y :=
  Quotient.inductionOn₂ x y (fun _ _ hab => Int.le_of_lt hab) h

theorem ne_zero_of_pos {x : RatQ} (hx : 0 < x) : x ≠ 0 := by
  refine Quotient.inductionOn x (fun a ha h0 => ?_) hx
  have h1 : 0 < a.num := by have : 0 * a.den < a.num * 1 := ha; omega
  have h2 : a.num * 1 = 0 * a.den := Quotient.exact h0
  omega

theorem add_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  show 0 * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * 1
  have ha' : 0 ≤ a.num := by have : 0 * a.den ≤ a.num * 1 := ha; omega
  have hb' : 0 ≤ b.num := by have : 0 * b.den ≤ b.num * 1 := hb; omega
  have h1 := Int.mul_nonneg ha' (by have := b.den_pos; omega : 0 ≤ b.den)
  have h2 := Int.mul_nonneg hb' (by have := a.den_pos; omega : 0 ≤ a.den)
  omega

theorem add_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  show 0 * (a.den * b.den) < (a.num * b.den + b.num * a.den) * 1
  have ha' : 0 < a.num := by have : 0 * a.den < a.num * 1 := ha; omega
  have hb' : 0 < b.num := by have : 0 * b.den < b.num * 1 := hb; omega
  have h1 := Int.mul_pos ha' b.den_pos
  have h2 := Int.mul_pos hb' a.den_pos
  omega

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  show 0 * (a.den * b.den) ≤ (a.num * b.num) * 1
  have ha' : 0 ≤ a.num := by have : 0 * a.den ≤ a.num * 1 := ha; omega
  have hb' : 0 ≤ b.num := by have : 0 * b.den ≤ b.num * 1 := hb; omega
  have := Int.mul_nonneg ha' hb'
  omega

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  show 0 * (a.den * b.den) < (a.num * b.num) * 1
  have ha' : 0 < a.num := by have : 0 * a.den < a.num * 1 := ha; omega
  have hb' : 0 < b.num := by have : 0 * b.den < b.num * 1 := hb; omega
  have := Int.mul_pos ha' hb'
  omega

theorem mul_neg_of_pos_of_neg {x y : RatQ} (hx : 0 < x) (hy : y < 0) : x * y < 0 := by
  refine Quotient.inductionOn₂ x y (fun a b ha hb => ?_) hx hy
  show (a.num * b.num) * 1 < 0 * (a.den * b.den)
  have ha' : 0 < a.num := by have : 0 * a.den < a.num * 1 := ha; omega
  have hb' : b.num < 0 := by have : b.num * 1 < 0 * b.den := hb; omega
  have := Int.mul_neg_of_pos_of_neg ha' hb'
  omega

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x :=
  Quotient.inductionOn x fun a => by
    show 0 * (a.den * a.den) ≤ (a.num * a.num) * 1
    have h : 0 ≤ a.num * a.num := by
      by_cases h0 : 0 ≤ a.num
      · exact Int.mul_nonneg h0 h0
      · have : 0 ≤ -a.num := by omega
        have := Int.mul_nonneg this this
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at this
        exact this
    omega

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  refine Quotient.inductionOn x (fun a ha => ?_) hx
  have h1 : 0 < a.num := by have : 0 * a.den < a.num * 1 := ha; omega
  show 0 * (RawQ.inv a).den < (RawQ.inv a).num * 1
  unfold RawQ.inv
  simp only [h1, ↓reduceDIte]
  have := a.den_pos
  omega

theorem div_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y :=
  mul_nonneg hx (le_of_lt (inv_pos hy))

theorem sub_nonneg_of_le {x y : RatQ} (h : y ≤ x) : 0 ≤ x - y := by
  refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
  show 0 * (a.den * b.den) ≤ (a.num * b.den + (-b.num) * a.den) * 1
  have : b.num * a.den ≤ a.num * b.den := hab
  rw [Int.neg_mul]
  omega

theorem sub_pos_of_lt {x y : RatQ} (h : y < x) : 0 < x - y := by
  refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
  show 0 * (a.den * b.den) < (a.num * b.den + (-b.num) * a.den) * 1
  have : b.num * a.den < a.num * b.den := hab
  rw [Int.neg_mul]
  omega

theorem sub_neg_of_lt {x y : RatQ} (h : x < y) : x - y < 0 := by
  refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
  show (a.num * b.den + (-b.num) * a.den) * 1 < 0 * (a.den * b.den)
  have : a.num * b.den < b.num * a.den := hab
  rw [Int.neg_mul]
  omega

theorem le_of_sub_nonneg {x y : RatQ} (h : 0 ≤ y - x) : x ≤ y := by
  refine Quotient.inductionOn₂ x y (fun a b hab => ?_) h
  show a.num * b.den ≤ b.num * a.den
  have h1 : 0 * (b.den * a.den) ≤ (b.num * a.den + (-a.num) * b.den) * 1 := hab
  rw [Int.neg_mul] at h1
  omega

theorem sq_eq_zero_iff (x : RatQ) : x * x = 0 ↔ x = 0 := by
  constructor
  · refine Quotient.inductionOn x (fun a ha => ?_)
    have h1 : (a.num * a.num) * 1 = 0 * (a.den * a.den) := Quotient.exact ha
    have h2 : a.num * a.num = 0 := by omega
    have h3 : a.num = 0 := by
      cases Int.mul_eq_zero.mp h2 with
      | inl h => exact h
      | inr h => exact h
    exact Quotient.sound (by show a.num * 1 = 0 * a.den; rw [h3]; simp)
  · intro h; rw [h, zero_mul]

theorem add_eq_zero_iff_of_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · refine Quotient.inductionOn₂ x y (fun a b ha hb h0 => ?_) hx hy
    have ha' : 0 ≤ a.num := by have : 0 * a.den ≤ a.num * 1 := ha; omega
    have hb' : 0 ≤ b.num := by have : 0 * b.den ≤ b.num * 1 := hb; omega
    have hs : (a.num * b.den + b.num * a.den) * 1 = 0 * (a.den * b.den) := Quotient.exact h0
    have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha' (by have := b.den_pos; omega)
    have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb' (by have := a.den_pos; omega)
    have h1z : a.num * b.den = 0 := by omega
    have h2z : b.num * a.den = 0 := by omega
    have haz : a.num = 0 := by
      cases Int.mul_eq_zero.mp h1z with
      | inl h => exact h
      | inr h => have := b.den_pos; omega
    have hbz : b.num = 0 := by
      cases Int.mul_eq_zero.mp h2z with
      | inl h => exact h
      | inr h => have := a.den_pos; omega
    exact ⟨Quotient.sound (by show a.num * 1 = 0 * a.den; rw [haz]; simp),
           Quotient.sound (by show b.num * 1 = 0 * b.den; rw [hbz]; simp)⟩
  · rintro ⟨hx0, hy0⟩; rw [hx0, hy0, zero_add]

theorem mul_eq_zero_iff {x y : RatQ} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · refine Quotient.inductionOn₂ x y (fun a b h0 => ?_)
    have hs : (a.num * b.num) * 1 = 0 * (a.den * b.den) := Quotient.exact h0
    have hm : a.num * b.num = 0 := by omega
    cases Int.mul_eq_zero.mp hm with
    | inl ha => exact Or.inl (Quotient.sound (by show a.num * 1 = 0 * a.den; rw [ha]; simp))
    | inr hb => exact Or.inr (Quotient.sound (by show b.num * 1 = 0 * b.den; rw [hb]; simp))
  · rintro (hx | hy)
    · rw [hx, zero_mul]
    · rw [hy, mul_zero]

theorem one_pos : (0 : RatQ) < 1 := by show (0 : Int) * 1 < 1 * 1; omega
theorem two_pos : (0 : RatQ) < 2 := by show (0 : Int) * 1 < 2 * 1; omega

theorem two_eq_one_add_one : (2 : RatQ) = 1 + 1 :=
  Quotient.sound (by show (2 : Int) * (1 * 1) = (1 * 1 + 1 * 1) * 1; omega)

theorem pow_nonneg {x : RatQ} (hx : 0 ≤ x) : ∀ n, 0 ≤ pow x n
  | 0 => le_of_lt one_pos
  | n + 1 => mul_nonneg hx (pow_nonneg hx n)

theorem pow_pos {x : RatQ} (hx : 0 < x) : ∀ n, 0 < pow x n
  | 0 => one_pos
  | n + 1 => mul_pos hx (pow_pos hx n)

theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le hab)

theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hc hab

theorem le_of_pos_mul_le_pos_mul {c a b : RatQ} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have hi : 0 ≤ inv c := le_of_lt (inv_pos hc)
  have h1 := mul_le_mul_of_nonneg_left hi h
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel (ne_zero_of_pos hc), one_mul, one_mul] at h1
  exact h1

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  apply le_of_sub_nonneg
  have heq : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
        add_assoc, ← add_assoc d (-a), add_comm d (-a), add_assoc (-a), ← add_assoc]
  rw [heq]
  exact add_nonneg (sub_nonneg_of_le h1) (sub_nonneg_of_le h2)

theorem le_neg_of_le_neg {a b : RatQ} (h : a ≤ b) : -b ≤ -a := by
  apply le_of_sub_nonneg
  have heq : (-a) - (-b) = b - a := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
  rw [heq]
  exact sub_nonneg_of_le h

theorem neg_nonneg_of_nonpos {a : RatQ} (h : a ≤ 0) : 0 ≤ -a := by
  have := le_neg_of_le_neg h; rwa [neg_zero] at this

theorem mul_le_mul_of_nonpos_left {a b c : RatQ} (hc : c ≤ 0) (hab : a ≤ b) : c * b ≤ c * a := by
  have h := mul_le_mul_of_nonneg_left (neg_nonneg_of_nonpos hc) hab
  rw [neg_mul, neg_mul] at h
  have h2 := le_neg_of_le_neg h
  rwa [neg_neg, neg_neg] at h2

theorem add_sub_sub_eq_two_b (a b : RatQ) : (a + b) - (a - b) = (1 + 1) * b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, right_distrib, one_mul,
      add_assoc a b (-a + b), ← add_assoc b (-a) b, add_comm b (-a),
      add_assoc (-a) b b, ← add_assoc a (-a) (b + b), add_neg_cancel a, zero_add]

theorem abs_le_sum_of_pos {a b : RatQ} (ha : 0 < a) (hb : 0 < b) :
    -(a + b) ≤ a - b ∧ a - b ≤ a + b := by
  constructor
  · apply le_of_sub_nonneg
    have heq : (a - b) - (-(a + b)) = (1 + 1) * a := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, right_distrib, one_mul,
          add_assoc, ← add_assoc (-b), add_comm (-b) a, add_assoc a, neg_add_cancel b, add_zero]
    rw [heq]
    exact mul_nonneg (add_nonneg (le_of_lt one_pos) (le_of_lt one_pos)) (le_of_lt ha)
  · apply le_of_sub_nonneg
    rw [add_sub_sub_eq_two_b]
    exact mul_nonneg (add_nonneg (le_of_lt one_pos) (le_of_lt one_pos)) (le_of_lt hb)

theorem disc_nonneg_cauchy {A B C : RatQ} (hA : 0 ≤ A)
    (hquad : ∀ t : RatQ, 0 ≤ A * (t * t) + (2 * B) * t + C) :
    B * B ≤ A * C := by
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul]
    have hB0 : B = 0 := Classical.byContradiction fun hBn => by
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_add] at h1
      have h2B : (2 : RatQ) * B ≠ 0 := by
        intro h; cases mul_eq_zero_iff.mp h with
        | inl h2 => exact ne_zero_of_pos two_pos h2
        | inr hb => exact hBn hb
      have heq : (2 * B) * (-(C + 1) / (2 * B)) + C = -1 := by
        rw [mul_comm (2 * B), div_mul_cancel h2B, neg_add, add_assoc,
            add_comm (-1 : RatQ) C, ← add_assoc, neg_add_cancel C, zero_add]
      rw [heq] at h1
      have : (0 : Int) * 1 ≤ (-1 : Int) * 1 := h1
      omega
    rw [hB0, zero_mul]; exact le_refl 0
  · have hApos : 0 < A := by
      refine Quotient.inductionOn A (fun a hle hne => ?_) hA hA0
      have hge : 0 ≤ a.num := by have : 0 * a.den ≤ a.num * 1 := hle; omega
      have hnz : a.num ≠ 0 := by
        intro hz; apply hne
        exact Quotient.sound (by show a.num * 1 = 0 * a.den; rw [hz]; simp)
      show 0 * a.den < a.num * 1; omega
    have h1 := hquad (-B / A)
    have h2 : A * ((-B / A) * (-B / A)) + (2 * B) * (-B / A) + C = (A * C - B * B) / A := by
      have hmul : A * (A * ((-B / A) * (-B / A)) + (2 * B) * (-B / A) + C) = A * C - B * B := by
        rw [left_distrib, left_distrib]
        have t1 : A * (A * ((-B / A) * (-B / A))) = B * B := by
          calc A * (A * ((-B / A) * (-B / A)))
              = (A * (-B / A)) * (A * (-B / A)) := by
                  rw [mul_left_comm A (-B / A) (-B / A), ← mul_assoc A (-B / A)]
            _ = (-B) * (-B) := by rw [mul_comm A (-B / A), div_mul_cancel hA0]
            _ = B * B := by rw [neg_mul, mul_neg, neg_neg]
        have t2 : A * ((2 * B) * (-B / A)) = -(2 * (B * B)) := by
          calc A * ((2 * B) * (-B / A))
              = (2 * B) * ((-B / A) * A) := by
                  rw [mul_comm A, mul_assoc, mul_comm (-B / A) A]
            _ = (2 * B) * (-B) := by rw [div_mul_cancel hA0]
            _ = -(2 * (B * B)) := by rw [mul_neg, mul_assoc]
        rw [t1, t2, two_eq_one_add_one, right_distrib, one_mul, neg_add,
            ← add_assoc (B * B), add_neg_cancel (B * B), zero_add,
            add_comm (-(B * B)), sub_eq_add_neg]
      calc A * ((-B / A) * (-B / A)) + (2 * B) * (-B / A) + C
          = ((A * ((-B / A) * (-B / A)) + (2 * B) * (-B / A) + C) * A) / A :=
              (mul_div_cancel hA0).symm
        _ = (A * (A * ((-B / A) * (-B / A)) + (2 * B) * (-B / A) + C)) / A := by
              rw [mul_comm _ A]
        _ = (A * C - B * B) / A := by rw [hmul]
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_right (le_of_lt hApos) h1
    rw [zero_mul, div_mul_cancel hA0] at h3
    exact le_of_sub_nonneg h3

end RatQ

/-! ### Complex Rationals `CQ = RatQ[i]` -/

structure CQ where
  re : RatQ
  im : RatQ

namespace CQ

def ofRat (r : RatQ) : CQ := ⟨r, 0⟩
def zero : CQ := ⟨0, 0⟩
def one : CQ := ⟨1, 0⟩
def neg (z : CQ) : CQ := ⟨-z.re, -z.im⟩
def conj (z : CQ) : CQ := ⟨z.re, -z.im⟩
def add (z w : CQ) : CQ := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : CQ) : CQ := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : CQ) : CQ := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def smulRat (r : RatQ) (z : CQ) : CQ := ⟨r * z.re, r * z.im⟩
def normSq (z : CQ) : RatQ := z.re * z.re + z.im * z.im

instance : Zero CQ := ⟨zero⟩
instance : One CQ := ⟨one⟩
instance : Neg CQ := ⟨neg⟩
instance : Add CQ := ⟨add⟩
instance : Sub CQ := ⟨sub⟩
instance : Mul CQ := ⟨mul⟩

theorem ext {z w : CQ} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; cases hr; cases hi; rfl

theorem add_comm (z w : CQ) : z + w = w + z :=
  ext (RatQ.add_comm _ _) (RatQ.add_comm _ _)

theorem add_assoc (a b c : CQ) : (a + b) + c = a + (b + c) :=
  ext (RatQ.add_assoc _ _ _) (RatQ.add_assoc _ _ _)

theorem zero_add (z : CQ) : 0 + z = z :=
  ext (RatQ.zero_add _) (RatQ.zero_add _)

theorem add_zero (z : CQ) : z + 0 = z :=
  ext (RatQ.add_zero _) (RatQ.add_zero _)

theorem mul_comm (z w : CQ) : z * w = w * z := by
  apply ext
  · show z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [RatQ.mul_comm z.re, RatQ.mul_comm z.im]
  · show z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [RatQ.mul_comm z.re, RatQ.mul_comm z.im, RatQ.add_comm]

theorem mul_assoc (a b c : CQ) : (a * b) * c = a * (b * c) := by
  apply ext
  · show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
         a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [RatQ.sub_eq_add_neg, RatQ.right_distrib, RatQ.left_distrib,
               RatQ.neg_add, RatQ.neg_mul, RatQ.mul_neg, RatQ.mul_assoc]
    rw [RatQ.add_assoc (a.re * (b.re * c.re)),
        ← RatQ.add_assoc (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))),
        RatQ.add_comm (-(a.im * (b.im * c.re))) (-(a.re * (b.im * c.im))),
        RatQ.add_assoc (-(a.re * (b.im * c.im))),
        RatQ.add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im))),
        ← RatQ.add_assoc]
  · show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
         a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [RatQ.sub_eq_add_neg, RatQ.right_distrib, RatQ.left_distrib,
               RatQ.neg_mul, RatQ.mul_neg, RatQ.mul_assoc]
    rw [RatQ.add_assoc (a.re * (b.re * c.im)),
        ← RatQ.add_assoc (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)),
        RatQ.add_comm (-(a.im * (b.im * c.im))) (a.re * (b.im * c.re)),
        RatQ.add_assoc (a.re * (b.im * c.re)),
        RatQ.add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re)),
        ← RatQ.add_assoc]

theorem mul_left_comm (a b c : CQ) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem left_distrib (a b c : CQ) : a * (b + c) = a * b + a * c := by
  apply ext
  · show a.re * (b.re + c.re) - a.im * (b.im + c.im) =
         (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    simp only [RatQ.left_distrib, RatQ.sub_eq_add_neg, RatQ.neg_add]
    rw [RatQ.add_assoc (a.re * b.re), ← RatQ.add_assoc (a.re * c.re),
        RatQ.add_comm (a.re * c.re) (-(a.im * b.im)),
        RatQ.add_assoc (-(a.im * b.im)), ← RatQ.add_assoc]
  · show a.re * (b.im + c.im) + a.im * (b.re + c.re) =
         (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    simp only [RatQ.left_distrib]
    rw [RatQ.add_assoc (a.re * b.im), ← RatQ.add_assoc (a.re * c.im),
        RatQ.add_comm (a.re * c.im) (a.im * b.re),
        RatQ.add_assoc (a.im * b.re), ← RatQ.add_assoc]

theorem right_distrib (a b c : CQ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (z : CQ) : 0 * z = 0 := by
  apply ext
  · show 0 * z.re - 0 * z.im = 0
    rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.sub_self]
  · show 0 * z.im + 0 * z.re = 0
    rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_add]

theorem mul_zero (z : CQ) : z * 0 = 0 := by rw [mul_comm, zero_mul]

theorem one_mul (z : CQ) : 1 * z = z := by
  apply ext
  · show 1 * z.re - 0 * z.im = z.re
    rw [RatQ.one_mul, RatQ.zero_mul, RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
  · show 1 * z.im + 0 * z.re = z.im
    rw [RatQ.one_mul, RatQ.zero_mul, RatQ.add_zero]

theorem mul_one (z : CQ) : z * 1 = z := by rw [mul_comm, one_mul]

theorem ofRat_mul (r : RatQ) (z : CQ) : ofRat r * z = smulRat r z := by
  apply ext
  · show r * z.re - 0 * z.im = r * z.re
    rw [RatQ.zero_mul, RatQ.sub_eq_add_neg, RatQ.neg_zero, RatQ.add_zero]
  · show r * z.im + 0 * z.re = r * z.im
    rw [RatQ.zero_mul, RatQ.add_zero]

theorem ofRat_mul_ofRat (r s : RatQ) : ofRat (r * s) = ofRat r * ofRat s := by
  rw [ofRat_mul]; exact ext rfl (RatQ.mul_zero r).symm

theorem ofRat_one : ofRat 1 = 1 := rfl

theorem conj_add (z w : CQ) : conj (z + w) = conj z + conj w :=
  ext rfl (RatQ.neg_add _ _)

theorem conj_mul (z w : CQ) : conj (z * w) = conj z * conj w := by
  apply ext
  · show z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im)
    rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
  · show -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re
    rw [RatQ.neg_add, RatQ.mul_neg, RatQ.neg_mul]

theorem conj_ofRat (r : RatQ) : conj (ofRat r) = ofRat r :=
  ext rfl RatQ.neg_zero

theorem conj_mul_self (z : CQ) : conj z * z = ofRat (normSq z) := by
  apply ext
  · show z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im
    rw [RatQ.neg_mul, RatQ.sub_eq_add_neg, RatQ.neg_neg]
  · show z.re * z.im + (-z.im) * z.re = 0
    rw [RatQ.neg_mul, RatQ.mul_comm z.im z.re, RatQ.add_neg_cancel]

theorem normSq_nonneg (z : CQ) : 0 ≤ normSq z :=
  RatQ.add_nonneg (RatQ.sq_nonneg z.re) (RatQ.sq_nonneg z.im)

theorem normSq_eq_zero_iff (z : CQ) : normSq z = 0 ↔ z = 0 := by
  unfold normSq
  rw [RatQ.add_eq_zero_iff_of_nonneg (RatQ.sq_nonneg _) (RatQ.sq_nonneg _),
      RatQ.sq_eq_zero_iff, RatQ.sq_eq_zero_iff]
  constructor
  · rintro ⟨hr, hi⟩; exact ext hr hi
  · intro h; rw [h]; exact ⟨rfl, rfl⟩

end CQ

/-! ## Section 2: Finite List Sums and Generic Complexification Lemma -/

def sumListQ {α : Type} : List α → (α → RatQ) → RatQ
  | [], _ => 0
  | x :: xs, f => f x + sumListQ xs f

def sumListC {α : Type} : List α → (α → CQ) → CQ
  | [], _ => 0
  | x :: xs, f => f x + sumListC xs f

theorem sumListQ_append {α : Type} (xs ys : List α) (f : α → RatQ) :
    sumListQ (xs ++ ys) f = sumListQ xs f + sumListQ ys f := by
  induction xs with
  | nil => simp [sumListQ, RatQ.zero_add]
  | cons x xs ih => simp [sumListQ, ih, RatQ.add_assoc]

theorem sumListQ_map {α β : Type} (xs : List α) (g : α → β) (f : β → RatQ) :
    sumListQ (xs.map g) f = sumListQ xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumListQ, ih]

theorem sumListQ_congr {α : Type} {xs : List α} {f g : α → RatQ} (h : ∀ x ∈ xs, f x = g x) :
    sumListQ xs f = sumListQ xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListQ]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumListQ_add {α : Type} (xs : List α) (f g : α → RatQ) :
    sumListQ xs (fun x => f x + g x) = sumListQ xs f + sumListQ xs g := by
  induction xs with
  | nil => simp [sumListQ, RatQ.zero_add]
  | cons x xs ih =>
    simp only [sumListQ, ih]
    rw [RatQ.add_assoc (f x), ← RatQ.add_assoc (g x), RatQ.add_comm (g x),
        RatQ.add_assoc (sumListQ xs f), ← RatQ.add_assoc]

theorem sumListQ_mul_left {α : Type} (c : RatQ) (xs : List α) (f : α → RatQ) :
    c * sumListQ xs f = sumListQ xs (fun x => c * f x) := by
  induction xs with
  | nil => simp [sumListQ, RatQ.mul_zero]
  | cons x xs ih => simp [sumListQ, RatQ.left_distrib, ih]

theorem sumListQ_mul_right {α : Type} (c : RatQ) (xs : List α) (f : α → RatQ) :
    sumListQ xs f * c = sumListQ xs (fun x => f x * c) := by
  induction xs with
  | nil => simp [sumListQ, RatQ.zero_mul]
  | cons x xs ih => simp [sumListQ, RatQ.right_distrib, ih]

theorem sumListQ_zero {α : Type} (xs : List α) : sumListQ xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [sumListQ, ih, RatQ.zero_add]

theorem sumListQ_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → RatQ) :
    sumListQ xs (fun x => sumListQ ys (fun y => f x y)) =
    sumListQ ys (fun y => sumListQ xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumListQ ys (fun _ => 0)
    exact (sumListQ_zero ys).symm
  | cons x xs ih =>
    simp only [sumListQ, ih, sumListQ_add]

theorem sumListQ_nonneg {α : Type} (xs : List α) (f : α → RatQ) (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ sumListQ xs f := by
  induction xs with
  | nil => exact RatQ.le_refl 0
  | cons x xs ih =>
    exact RatQ.add_nonneg (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumListQ_eq_zero_iff {α : Type} (xs : List α) (f : α → RatQ)
    (h : ∀ x ∈ xs, 0 ≤ f x) : sumListQ xs f = 0 ↔ ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => simp [sumListQ]
  | cons x xs ih =>
    simp only [sumListQ]
    have hx := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 0 ≤ f y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [RatQ.add_eq_zero_iff_of_nonneg hx (sumListQ_nonneg xs f hxs), ih hxs]
    constructor
    · rintro ⟨hx0, hall⟩ y hy
      cases hy with
      | head => exact hx0
      | tail _ hy' => exact hall y hy'
    · intro hall
      exact ⟨hall x (List.mem_cons_self ..), fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩

theorem sumListQ_neg {α : Type} (xs : List α) (f : α → RatQ) :
    sumListQ xs (fun x => -(f x)) = -(sumListQ xs f) := by
  induction xs with
  | nil => simp [sumListQ, RatQ.neg_zero]
  | cons x xs ih => simp [sumListQ, ih, RatQ.neg_add]

theorem sumListQ_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → RatQ) :
    sumListQ (xs.flatMap g) f = sumListQ xs (fun x => sumListQ (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, sumListQ_append, sumListQ, ih]

theorem sumListC_re {α : Type} (xs : List α) (f : α → CQ) :
    (sumListC xs f).re = sumListQ xs (fun x => (f x).re) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (f x).re + (sumListC xs f).re = (f x).re + sumListQ xs (fun x => (f x).re)
    rw [ih]

theorem sumListC_im {α : Type} (xs : List α) (f : α → CQ) :
    (sumListC xs f).im = sumListQ xs (fun x => (f x).im) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show (f x).im + (sumListC xs f).im = (f x).im + sumListQ xs (fun x => (f x).im)
    rw [ih]

theorem sumListC_ofRat {α : Type} (xs : List α) (f : α → RatQ) :
    sumListC xs (fun x => CQ.ofRat (f x)) = CQ.ofRat (sumListQ xs f) := by
  apply CQ.ext
  · rw [sumListC_re]; rfl
  · rw [sumListC_im]; exact sumListQ_zero xs

theorem sumListC_append {α : Type} (xs ys : List α) (f : α → CQ) :
    sumListC (xs ++ ys) f = sumListC xs f + sumListC ys f := by
  induction xs with
  | nil => simp [sumListC, CQ.zero_add]
  | cons x xs ih => simp [sumListC, ih, CQ.add_assoc]

theorem sumListC_map {α β : Type} (xs : List α) (g : α → β) (f : β → CQ) :
    sumListC (xs.map g) f = sumListC xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumListC, ih]

theorem sumListC_congr {α : Type} {xs : List α} {f g : α → CQ} (h : ∀ x ∈ xs, f x = g x) :
    sumListC xs f = sumListC xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumListC]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sumListC_add {α : Type} (xs : List α) (f g : α → CQ) :
    sumListC xs (fun x => f x + g x) = sumListC xs f + sumListC xs g := by
  induction xs with
  | nil => simp [sumListC, CQ.zero_add]
  | cons x xs ih =>
    simp only [sumListC, ih]
    rw [CQ.add_assoc (f x), ← CQ.add_assoc (g x), CQ.add_comm (g x),
        CQ.add_assoc (sumListC xs f), ← CQ.add_assoc]

theorem sumListC_mul_left {α : Type} (c : CQ) (xs : List α) (f : α → CQ) :
    c * sumListC xs f = sumListC xs (fun x => c * f x) := by
  induction xs with
  | nil => simp [sumListC, CQ.mul_zero]
  | cons x xs ih => simp [sumListC, CQ.left_distrib, ih]

theorem sumListC_mul_right {α : Type} (c : CQ) (xs : List α) (f : α → CQ) :
    sumListC xs f * c = sumListC xs (fun x => f x * c) := by
  induction xs with
  | nil => simp [sumListC, CQ.zero_mul]
  | cons x xs ih => simp [sumListC, CQ.right_distrib, ih]

theorem sumListC_conj {α : Type} (xs : List α) (f : α → CQ) :
    CQ.conj (sumListC xs f) = sumListC xs (fun x => CQ.conj (f x)) := by
  induction xs with
  | nil => exact CQ.ext rfl RatQ.neg_zero
  | cons x xs ih => simp [sumListC, CQ.conj_add, ih]

theorem sumListC_zero {α : Type} (xs : List α) : sumListC xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [sumListC, ih, CQ.zero_add]

theorem sumListC_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → CQ) :
    sumListC xs (fun x => sumListC ys (fun y => f x y)) =
    sumListC ys (fun y => sumListC xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = sumListC ys (fun _ => 0)
    exact (sumListC_zero ys).symm
  | cons x xs ih =>
    simp only [sumListC, ih, sumListC_add]

theorem sumListC_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → CQ) :
    sumListC (xs.flatMap g) f = sumListC xs (fun x => sumListC (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, sumListC_append, sumListC, ih]

theorem sumListQ_antisymm_zero {α : Type} (xs : List α) (A : α → α → RatQ)
    (hanti : ∀ x y, A x y = -(A y x)) :
    sumListQ xs (fun x => sumListQ xs (fun y => A x y)) = 0 := by
  let S := sumListQ xs (fun x => sumListQ xs (fun y => A x y))
  have hneg : S = -S := by
    calc S = sumListQ xs (fun x => sumListQ xs (fun y => -(A y x))) := by
            apply sumListQ_congr; intro x _; apply sumListQ_congr; intro y _; exact hanti x y
      _ = sumListQ xs (fun x => -(sumListQ xs (fun y => A y x))) := by
            apply sumListQ_congr; intro x _; exact sumListQ_neg xs _
      _ = -(sumListQ xs (fun x => sumListQ xs (fun y => A y x))) := sumListQ_neg xs _
      _ = -S := by rw [sumListQ_swap]
  have h2 : (2 : RatQ) * S = 0 := by
    rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul]
    conv => lhs; rhs; rw [hneg]
    exact RatQ.add_neg_cancel S
  cases RatQ.mul_eq_zero_iff.mp h2 with
  | inl h20 => exact absurd h20 (RatQ.ne_zero_of_pos RatQ.two_pos)
  | inr hS0 => exact hS0

/-- Generic real-to-complex quadratic form theorem (Lemma 3.1). -/
theorem complexQuad_eq {α : Type} (xs : List α) (K : α → α → RatQ)
    (hsym : ∀ x y, K x y = K y x) (z : α → CQ) :
    sumListC xs (fun x => sumListC xs (fun y => CQ.conj (z x) * CQ.ofRat (K x y) * z y)) =
    CQ.ofRat (sumListQ xs (fun x => sumListQ xs (fun y => K x y * (z x).re * (z y).re)) +
              sumListQ xs (fun x => sumListQ xs (fun y => K x y * (z x).im * (z y).im))) := by
  apply CQ.ext
  · rw [sumListC_re]
    have hre : ∀ x y, (CQ.conj (z x) * CQ.ofRat (K x y) * z y).re =
        K x y * (z x).re * (z y).re + K x y * (z x).im * (z y).im := by
      intro x y
      show ((z x).re * K x y - (-(z x).im) * 0) * (z y).re -
           ((z x).re * 0 + (-(z x).im) * K x y) * (z y).im =
           K x y * (z x).re * (z y).re + K x y * (z x).im * (z y).im
      rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.sub_eq_add_neg _ 0, RatQ.neg_zero,
          RatQ.add_zero, RatQ.zero_add, RatQ.neg_mul, RatQ.neg_mul,
          RatQ.sub_eq_add_neg, RatQ.neg_neg, RatQ.mul_comm (z x).re (K x y),
          RatQ.mul_comm (z x).im (K x y)]
    calc sumListQ xs (fun x => (sumListC xs (fun y => CQ.conj (z x) * CQ.ofRat (K x y) * z y)).re)
        = sumListQ xs (fun x => sumListQ xs (fun y =>
            K x y * (z x).re * (z y).re + K x y * (z x).im * (z y).im)) := by
            apply sumListQ_congr; intro x _; rw [sumListC_re]
            apply sumListQ_congr; intro y _; exact hre x y
      _ = sumListQ xs (fun x => sumListQ xs (fun y => K x y * (z x).re * (z y).re) +
            sumListQ xs (fun y => K x y * (z x).im * (z y).im)) := by
            apply sumListQ_congr; intro x _; exact sumListQ_add xs _ _
      _ = _ := sumListQ_add xs _ _
  · rw [sumListC_im]
    have him : ∀ x y, (CQ.conj (z x) * CQ.ofRat (K x y) * z y).im =
        K x y * ((z x).re * (z y).im - (z x).im * (z y).re) := by
      intro x y
      show ((z x).re * K x y - (-(z x).im) * 0) * (z y).im +
           ((z x).re * 0 + (-(z x).im) * K x y) * (z y).re =
           K x y * ((z x).re * (z y).im - (z x).im * (z y).re)
      rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.sub_eq_add_neg _ 0, RatQ.neg_zero,
          RatQ.add_zero, RatQ.zero_add, RatQ.neg_mul, RatQ.neg_mul,
          RatQ.mul_sub, RatQ.sub_eq_add_neg,
          RatQ.mul_comm (z x).re (K x y), RatQ.mul_assoc (K x y),
          RatQ.mul_comm (z x).im (K x y), RatQ.mul_assoc (K x y)]
    calc sumListQ xs (fun x => (sumListC xs (fun y => CQ.conj (z x) * CQ.ofRat (K x y) * z y)).im)
        = sumListQ xs (fun x => sumListQ xs (fun y =>
            K x y * ((z x).re * (z y).im - (z x).im * (z y).re))) := by
            apply sumListQ_congr; intro x _; rw [sumListC_im]
            apply sumListQ_congr; intro y _; exact him x y
      _ = 0 := by
            apply sumListQ_antisymm_zero
            intro x y
            rw [hsym x y, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                RatQ.mul_comm (z y).re (z x).im, RatQ.mul_comm (z y).im (z x).re,
                RatQ.left_distrib, RatQ.left_distrib, RatQ.neg_add,
                RatQ.mul_neg, RatQ.mul_neg, RatQ.neg_neg, RatQ.add_comm]

theorem complexQuad_psd {α : Type} (xs : List α) (K : α → α → RatQ)
    (hsym : ∀ x y, K x y = K y x)
    (hpsd : ∀ v : α → RatQ, 0 ≤ sumListQ xs (fun x => sumListQ xs (fun y => K x y * v x * v y)))
    (z : α → CQ) :
    (sumListC xs (fun x => sumListC xs (fun y => CQ.conj (z x) * CQ.ofRat (K x y) * z y))).im = 0 ∧
    0 ≤ (sumListC xs (fun x => sumListC xs (fun y => CQ.conj (z x) * CQ.ofRat (K x y) * z y))).re := by
  rw [complexQuad_eq xs K hsym z]
  exact ⟨rfl, RatQ.add_nonneg (hpsd (fun x => (z x).re)) (hpsd (fun x => (z x).im))⟩

/-! ## Section 3: Fixed-Length Vectors `Vec`, Slices `Z_2^L`, and Walsh-Hadamard Spectrum -/

inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)
  deriving DecidableEq

namespace Vec

def snoc {α : Type} : {n : Nat} → Vec α n → α → Vec α (n + 1)
  | 0, .nil, y => .cons y .nil
  | _ + 1, .cons x xs, y => .cons x (snoc xs y)

def head {α : Type} : {n : Nat} → Vec α (n + 1) → α
  | _, .cons x _ => x

def tail {α : Type} : {n : Nat} → Vec α (n + 1) → Vec α n
  | _, .cons _ xs => xs

def last {α : Type} : {n : Nat} → Vec α (n + 1) → α
  | 0, .cons x .nil => x
  | _ + 1, .cons _ xs => last xs

def init {α : Type} : {n : Nat} → Vec α (n + 1) → Vec α n
  | 0, .cons _ .nil => .nil
  | _ + 1, .cons x xs => .cons x (init xs)

def reverse {α : Type} : {n : Nat} → Vec α n → Vec α n
  | 0, .nil => .nil
  | _ + 1, .cons x xs => snoc (reverse xs) x

def prepend {α : Type} : {n k : Nat} → Vec α n → Vec α k → Vec α (k + n)
  | 0, _, .nil, ys => ys
  | _ + 1, _, .cons x xs, ys => .cons x (prepend xs ys)

def takeRight {α : Type} : (n : Nat) → {k : Nat} → Vec α (k + n) → Vec α n
  | 0, _, _ => .nil
  | n + 1, _, .cons x xs => .cons x (takeRight n xs)

def dropRight {α : Type} : (n : Nat) → {k : Nat} → Vec α (k + n) → Vec α k
  | 0, _, xs => xs
  | n + 1, _, .cons _ xs => dropRight n xs

def replicate {α : Type} (x : α) : (n : Nat) → Vec α n
  | 0 => .nil
  | n + 1 => .cons x (replicate x n)

theorem snoc_init_last {α : Type} : {n : Nat} → (v : Vec α (n + 1)) → snoc (init v) (last v) = v
  | 0, .cons _ .nil => rfl
  | _ + 1, .cons x xs => by simp [init, last, snoc, snoc_init_last xs]

theorem init_snoc {α : Type} : {n : Nat} → (v : Vec α n) → (y : α) → init (snoc v y) = v
  | 0, .nil, _ => rfl
  | _ + 1, .cons x xs, y => by simp [snoc, init, init_snoc xs y]

theorem last_snoc {α : Type} : {n : Nat} → (v : Vec α n) → (y : α) → last (snoc v y) = y
  | 0, .nil, _ => rfl
  | _ + 1, .cons _ xs, y => by simp [snoc, last, last_snoc xs y]

theorem reverse_snoc {α : Type} : {n : Nat} → (v : Vec α n) → (y : α) →
    reverse (snoc v y) = .cons y (reverse v)
  | 0, .nil, _ => rfl
  | _ + 1, .cons x xs, y => by simp [snoc, reverse, reverse_snoc xs y]

theorem reverse_reverse {α : Type} : {n : Nat} → (v : Vec α n) → reverse (reverse v) = v
  | 0, .nil => rfl
  | _ + 1, .cons x xs => by simp [reverse, reverse_snoc, reverse_reverse xs]

theorem head_reverse {α : Type} : {n : Nat} → (v : Vec α (n + 1)) → head (reverse v) = last v
  | 0, .cons _ .nil => rfl
  | _ + 1, .cons x xs => by
      have h1 : reverse (.cons x xs) = snoc (reverse xs) x := rfl
      rw [h1]
      cases hxs : reverse xs with
      | cons y ys =>
        have : head (snoc (.cons y ys) x) = y := rfl
        rw [this]
        have hh : head (reverse xs) = y := by rw [hxs]; rfl
        rw [← hh, head_reverse xs]; rfl

theorem last_reverse {α : Type} : {n : Nat} → (v : Vec α (n + 1)) → last (reverse v) = head v
  | 0, .cons _ .nil => rfl
  | _ + 1, .cons x xs => by simp [reverse, last_snoc, head]

theorem takeRight_prepend {α : Type} : {n k : Nat} → (a : Vec α n) → (b : Vec α k) →
    takeRight n (prepend a b) = a
  | 0, _, .nil, _ => rfl
  | _ + 1, _, .cons x xs, b => by simp [prepend, takeRight, takeRight_prepend xs b]

theorem dropRight_prepend {α : Type} : {n k : Nat} → (a : Vec α n) → (b : Vec α k) →
    dropRight n (prepend a b) = b
  | 0, _, .nil, _ => rfl
  | _ + 1, _, .cons _ xs, b => by simp [prepend, dropRight, dropRight_prepend xs b]

theorem prepend_take_drop {α : Type} : (n : Nat) → {k : Nat} → (v : Vec α (k + n)) →
    prepend (takeRight n v) (dropRight n v) = v
  | 0, _, _ => rfl
  | n + 1, _, .cons x xs => by simp [takeRight, dropRight, prepend, prepend_take_drop n xs]

def head0 {α : Type} (d : α) : {N : Nat} → Vec α N → α
  | 0, .nil => d
  | _ + 1, .cons x _ => x

def last0 {α : Type} (d : α) : {N : Nat} → Vec α N → α
  | 0, .nil => d
  | 1, .cons x .nil => x
  | _ + 2, .cons _ (.cons y ys) => last0 d (.cons y ys)

theorem head0_eq_head {α : Type} (d : α) {n : Nat} (v : Vec α (n + 1)) : head0 d v = head v := by
  cases v; rfl

theorem last0_eq_last {α : Type} (d : α) : {n : Nat} → (v : Vec α (n + 1)) → last0 d v = last v
  | 0, .cons _ .nil => rfl
  | _ + 1, .cons _ (.cons y ys) => last0_eq_last d (.cons y ys)

theorem head0_prepend {α : Type} (d : α) {n k : Nat} (a : Vec α (n + 1)) (b : Vec α k) :
    head0 d (prepend a b) = head a := by
  cases a; rfl

theorem last0_cons_ne_zero {α : Type} (d : α) : {M : Nat} → M ≠ 0 → (x : α) → (v : Vec α M) →
    last0 d (.cons x v) = last0 d v
  | 0, h, _, .nil => absurd rfl h
  | _ + 1, _, _, .cons _ _ => rfl

theorem last0_prepend {α : Type} (d : α) : {n k : Nat} → (a : Vec α n) → (b : Vec α (k + 1)) →
    last0 d (prepend a b) = last b
  | 0, _, .nil, b => last0_eq_last d b
  | n + 1, k, .cons x xs, b => by
      have hne : k + 1 + n ≠ 0 := by omega
      change last0 d (.cons x (prepend xs b)) = last b
      rw [last0_cons_ne_zero d hne x (prepend xs b), last0_prepend d xs b]

end Vec

abbrev Slice (L : Nat) := Vec Bool L
abbrev Path (L N : Nat) := Vec (Slice L) N
abbrev HalfPath (L m : Nat) := Path L (m + 1)

def zeroSlice (L : Nat) : Slice L := Vec.replicate false L

def allSlices : (L : Nat) → List (Slice L)
  | 0 => [.nil]
  | L + 1 => (allSlices L).map (.cons false) ++ (allSlices L).map (.cons true)

theorem mem_allSlices : {L : Nat} → (σ : Slice L) → σ ∈ allSlices L
  | 0, .nil => List.mem_cons_self ..
  | L + 1, .cons b σ => by
      cases b
      · exact List.mem_append_left _ (List.mem_map_of_mem (mem_allSlices σ))
      · exact List.mem_append_right _ (List.mem_map_of_mem (mem_allSlices σ))

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    {xs : List α} → xs.Nodup → (xs.map f).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hnd => by
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      apply List.nodup_cons.mpr
      refine ⟨?_, nodup_map_of_inj hinj hxs⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hx (hinj y x hfy ▸ hy)

theorem allSlices_nodup : (L : Nat) → (allSlices L).Nodup
  | 0 => by simp [allSlices]
  | L + 1 => by
      simp only [allSlices, List.nodup_append]
      refine ⟨nodup_map_of_inj (fun _ _ h => by injection h) (allSlices_nodup L),
              nodup_map_of_inj (fun _ _ h => by injection h) (allSlices_nodup L), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      injection hxy with _ hbool
      exact Bool.noConfusion hbool

def allPaths (L : Nat) : (N : Nat) → List (Path L N)
  | 0 => [.nil]
  | N + 1 => (allSlices L).flatMap (fun σ => (allPaths L N).map (.cons σ))

theorem mem_allPaths {L : Nat} : {N : Nat} → (X : Path L N) → X ∈ allPaths L N
  | 0, .nil => List.mem_cons_self ..
  | _ + 1, .cons σ Xs => by
      simp only [allPaths, List.mem_flatMap, List.mem_map]
      exact ⟨σ, mem_allSlices σ, Xs, mem_allPaths Xs, rfl⟩

theorem nodup_flatMap_cons {α : Type} {n : Nat} {ys : List (Vec α n)} (hys : ys.Nodup) :
    {xs : List α} → xs.Nodup → (xs.flatMap (fun x => ys.map (Vec.cons x))).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, hxs => by
      have ⟨hxnot, hxs'⟩ := List.nodup_cons.mp hxs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨nodup_map_of_inj (fun _ _ h => by injection h) hys,
              nodup_flatMap_cons hys hxs', ?_⟩
      intro u hu v hv huv
      rcases List.mem_map.mp hu with ⟨a, _, rfl⟩
      rcases List.mem_flatMap.mp hv with ⟨y, hy, hvy⟩
      rcases List.mem_map.mp hvy with ⟨b, _, rfl⟩
      injection huv with _ hxy _
      exact hxnot (hxy ▸ hy)

theorem allPaths_nodup (L : Nat) : (N : Nat) → (allPaths L N).Nodup
  | 0 => by simp [allPaths]
  | N + 1 => nodup_flatMap_cons (allPaths_nodup L N) (allSlices_nodup L)

theorem allPaths_length_prepend {L : Nat} : (n k : Nat) → (f : Path L (k + n) → CQ) →
    sumListC (allPaths L (k + n)) f =
    sumListC (allPaths L n) (fun a => sumListC (allPaths L k) (fun b => f (Vec.prepend a b)))
  | 0, _, f => by simp [allPaths, sumListC, CQ.add_zero, Vec.prepend]
  | n + 1, k, f => by
      change sumListC ((allSlices L).flatMap (fun σ => (allPaths L (k + n)).map (.cons σ))) f =
             sumListC ((allSlices L).flatMap (fun σ => (allPaths L n).map (.cons σ)))
               (fun a => sumListC (allPaths L k) (fun b => f (Vec.prepend a b)))
      rw [sumListC_flatMap, sumListC_flatMap]
      apply sumListC_congr; intro σ _
      rw [sumListC_map, sumListC_map]
      exact allPaths_length_prepend n k (fun rest => f (.cons σ rest))

theorem sumListC_allPaths_snoc {L : Nat} : (m : Nat) → (f : HalfPath L m → CQ) →
    sumListC (allPaths L (m + 1)) f =
    sumListC (allSlices L) (fun σ => sumListC (allPaths L m) (fun init => f (Vec.snoc init σ)))
  | 0, f => by
      simp only [allPaths, sumListC_flatMap, sumListC_map, sumListC, CQ.add_zero, Vec.snoc]
  | m + 1, f => by
      change sumListC ((allSlices L).flatMap (fun σ => (allPaths L (m + 1)).map (.cons σ))) f =
             sumListC (allSlices L) (fun τ =>
               sumListC ((allSlices L).flatMap (fun σ => (allPaths L m).map (.cons σ)))
                 (fun init => f (Vec.snoc init τ)))
      rw [sumListC_flatMap]
      have h1 : sumListC (allSlices L) (fun σ => sumListC ((allPaths L (m + 1)).map (.cons σ)) f) =
          sumListC (allSlices L) (fun σ =>
            sumListC (allSlices L) (fun τ => sumListC (allPaths L m) (fun init => f (.cons σ (Vec.snoc init τ))))) := by
        apply sumListC_congr; intro σ _
        rw [sumListC_map]
        exact sumListC_allPaths_snoc m (fun rest => f (.cons σ rest))
      rw [h1, sumListC_swap]
      apply sumListC_congr; intro τ _
      rw [sumListC_flatMap]
      apply sumListC_congr; intro σ _
      rw [sumListC_map]
      rfl

theorem sumListC_allPaths_reverse {L : Nat} : (N : Nat) → (f : Path L N → CQ) →
    sumListC (allPaths L N) (fun X => f (Vec.reverse X)) = sumListC (allPaths L N) f
  | 0, f => by simp [allPaths, sumListC, Vec.reverse]
  | N + 1, f => by
      rw [sumListC_allPaths_snoc N f]
      change sumListC ((allSlices L).flatMap (fun σ => (allPaths L N).map (.cons σ)))
               (fun X => f (Vec.reverse X)) = _
      rw [sumListC_flatMap]
      apply sumListC_congr; intro σ _
      rw [sumListC_map]
      exact sumListC_allPaths_reverse N (fun rest => f (Vec.snoc rest σ))

/-! ### Ising Kernel `K_ising`, Walsh Characters `chi`, and Exact Spectral Decomposition -/

def K_ising (a b : RatQ) : {L : Nat} → Slice L → Slice L → RatQ
  | 0, .nil, .nil => 1
  | _ + 1, .cons s σ, .cons t τ => (if s == t then a else b) * K_ising a b σ τ

def chi : {L : Nat} → Slice L → Slice L → RatQ
  | 0, .nil, .nil => 1
  | _ + 1, .cons s S, .cons t σ => (if s && t then -1 else 1) * chi S σ

def lambdaS (a b : RatQ) : {L : Nat} → Slice L → RatQ
  | 0, .nil => 1
  | _ + 1, .cons s S => (if s then a - b else a + b) * lambdaS a b S

def e0Slice : (L : Nat) → Slice (L + 1)
  | L => .cons true (zeroSlice L)

theorem K_ising_symm (a b : RatQ) : {L : Nat} → (σ τ : Slice L) →
    K_ising a b σ τ = K_ising a b τ σ
  | 0, .nil, .nil => rfl
  | _ + 1, .cons s σ, .cons t τ => by
      simp only [K_ising, K_ising_symm a b σ τ]
      cases s <;> cases t <;> rfl

theorem K_ising_pos {a b : RatQ} (ha : 0 < a) (hb : 0 < b) :
    {L : Nat} → (σ τ : Slice L) → 0 < K_ising a b σ τ
  | 0, .nil, .nil => RatQ.one_pos
  | _ + 1, .cons s σ, .cons t τ => by
      simp only [K_ising]
      cases s <;> cases t <;>
        exact RatQ.mul_pos (by assumption) (K_ising_pos ha hb σ τ)

theorem K_ising_L0 (a b : RatQ) (σ τ : Slice 0) : K_ising a b σ τ = 1 := by
  cases σ; cases τ; rfl

theorem K_ising_eq_const {a : RatQ} : {L : Nat} → (σ τ : Slice L) →
    K_ising a a σ τ = RatQ.pow a L
  | 0, .nil, .nil => rfl
  | _ + 1, .cons s σ, .cons t τ => by
      simp only [K_ising, RatQ.pow, K_ising_eq_const σ τ]
      cases s <;> cases t <;> rfl

/-- Exact Walsh-Hadamard spectral decomposition of `K_ising` (Theorem 2.1):
    `2^L * K_{a,b}(σ, τ) = ∑_{S ∈ Z_2^L} λ_S(a, b) * χ_S(σ) * χ_S(τ)` for ALL `L, a, b`. -/
theorem K_ising_walsh_decomp (a b : RatQ) : {L : Nat} → (σ τ : Slice L) →
    RatQ.pow 2 L * K_ising a b σ τ =
    sumListQ (allSlices L) (fun S => lambdaS a b S * chi S σ * chi S τ)
  | 0, .nil, .nil => by
      simp [RatQ.pow, K_ising, allSlices, sumListQ, lambdaS, chi, RatQ.one_mul, RatQ.add_zero]
  | L + 1, .cons s σ, .cons t τ => by
      change RatQ.pow 2 (L + 1) * K_ising a b (.cons s σ) (.cons t τ) =
        sumListQ ((allSlices L).map (.cons false) ++ (allSlices L).map (.cons true))
          (fun S => lambdaS a b S * chi S (.cons s σ) * chi S (.cons t τ))
      rw [sumListQ_append, sumListQ_map, sumListQ_map]
      have hfalse : sumListQ (allSlices L)
          (fun S => lambdaS a b (.cons false S) * chi (.cons false S) (.cons s σ) *
                    chi (.cons false S) (.cons t τ)) =
          (a + b) * (RatQ.pow 2 L * K_ising a b σ τ) := by
        rw [K_ising_walsh_decomp a b σ τ, sumListQ_mul_left]
        apply sumListQ_congr; intro S _
        simp only [lambdaS, chi, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
                   RatQ.one_mul, RatQ.mul_assoc]
      have htrue : sumListQ (allSlices L)
          (fun S => lambdaS a b (.cons true S) * chi (.cons true S) (.cons s σ) *
                    chi (.cons true S) (.cons t τ)) =
          ((if s == t then 1 else -1) * (a - b)) * (RatQ.pow 2 L * K_ising a b σ τ) := by
        rw [K_ising_walsh_decomp a b σ τ, sumListQ_mul_left]
        apply sumListQ_congr; intro S _
        cases s <;> cases t
        · simp only [lambdaS, chi, ↓reduceIte, Bool.true_and, beq_self_eq_true,
                     Bool.false_eq_true, RatQ.one_mul, RatQ.mul_assoc]
        · simp only [lambdaS, chi, ↓reduceIte, Bool.true_and, Bool.false_eq_true, RatQ.one_mul]
          have hne : (false == true) = false := rfl
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [RatQ.neg_mul, RatQ.one_mul, RatQ.mul_neg, RatQ.neg_mul, RatQ.one_mul,
              RatQ.neg_mul, RatQ.mul_assoc (a - b), RatQ.mul_assoc (a - b), RatQ.mul_assoc (lambdaS a b S)]
        · simp only [lambdaS, chi, ↓reduceIte, Bool.true_and, Bool.false_eq_true, RatQ.one_mul]
          have hne : (true == false) = false := rfl
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [RatQ.neg_mul, RatQ.one_mul, RatQ.mul_neg, RatQ.neg_mul, RatQ.neg_mul, RatQ.one_mul,
              RatQ.neg_mul, RatQ.mul_assoc (a - b), RatQ.mul_assoc (a - b), RatQ.mul_assoc (lambdaS a b S)]
        · simp only [lambdaS, chi, ↓reduceIte, Bool.true_and, beq_self_eq_true, RatQ.one_mul]
          rw [RatQ.neg_mul, RatQ.one_mul, RatQ.mul_neg, RatQ.neg_mul,
              RatQ.neg_mul, RatQ.one_mul, RatQ.mul_neg, RatQ.neg_neg,
              RatQ.mul_assoc (a - b), RatQ.mul_assoc (a - b), RatQ.mul_assoc (lambdaS a b S)]
      rw [hfalse, htrue, ← RatQ.right_distrib]
      have hcomb : (a + b) + (if s == t then 1 else -1) * (a - b) =
          2 * (if s == t then a else b) := by
        cases s <;> cases t
        · simp only [beq_self_eq_true, ↓reduceIte]
          rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul, RatQ.one_mul,
              RatQ.sub_eq_add_neg, RatQ.add_assoc a b (a + -b), RatQ.add_comm b (a + -b),
              RatQ.add_assoc a (-b) b, RatQ.neg_add_cancel b, RatQ.add_zero]
        · have hne : (false == true) = false := rfl
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul, RatQ.neg_mul,
              RatQ.one_mul, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg,
              RatQ.add_comm a b, RatQ.add_assoc b a, ← RatQ.add_assoc a (-a) b,
              RatQ.add_neg_cancel a, RatQ.zero_add]
        · have hne : (true == false) = false := rfl
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul, RatQ.neg_mul,
              RatQ.one_mul, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg,
              RatQ.add_comm a b, RatQ.add_assoc b a, ← RatQ.add_assoc a (-a) b,
              RatQ.add_neg_cancel a, RatQ.zero_add]
        · simp only [beq_self_eq_true, ↓reduceIte]
          rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul, RatQ.one_mul,
              RatQ.sub_eq_add_neg, RatQ.add_assoc a b (a + -b), RatQ.add_comm b (a + -b),
              RatQ.add_assoc a (-b) b, RatQ.neg_add_cancel b, RatQ.add_zero]
      rw [hcomb]
      simp only [RatQ.pow, K_ising]
      rw [RatQ.mul_assoc 2 (if s == t then a else b),
          RatQ.mul_left_comm (if s == t then a else b) (RatQ.pow 2 L),
          RatQ.mul_assoc 2 (RatQ.pow 2 L)]

theorem lambdaS_nonneg {a b : RatQ} (hsum : 0 ≤ a + b) (hge : b ≤ a) :
    {L : Nat} → (S : Slice L) → 0 ≤ lambdaS a b S
  | 0, .nil => RatQ.le_of_lt RatQ.one_pos
  | _ + 1, .cons s S => by
      simp only [lambdaS]
      cases s
      · exact RatQ.mul_nonneg hsum (lambdaS_nonneg hsum hge S)
      · exact RatQ.mul_nonneg (RatQ.sub_nonneg_of_le hge) (lambdaS_nonneg hsum hge S)

theorem lambdaS_pos {a b : RatQ} (hsum : 0 < a + b) (hgt : b < a) :
    {L : Nat} → (S : Slice L) → 0 < lambdaS a b S
  | 0, .nil => RatQ.one_pos
  | _ + 1, .cons s S => by
      simp only [lambdaS]
      cases s
      · exact RatQ.mul_pos hsum (lambdaS_pos hsum hgt S)
      · exact RatQ.mul_pos (RatQ.sub_pos_of_lt hgt) (lambdaS_pos hsum hgt S)

theorem K_ising_quad_walsh_identity {L : Nat} (a b : RatQ) (v : Slice L → RatQ) :
    RatQ.pow 2 L * sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun τ =>
      K_ising a b σ τ * v σ * v τ)) =
    sumListQ (allSlices L) (fun S =>
      lambdaS a b S * (sumListQ (allSlices L) (fun σ => chi S σ * v σ) *
                       sumListQ (allSlices L) (fun τ => chi S τ * v τ))) := by
  rw [sumListQ_mul_left]
  calc sumListQ (allSlices L) (fun σ =>
          RatQ.pow 2 L * sumListQ (allSlices L) (fun τ => K_ising a b σ τ * v σ * v τ))
      = sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun τ =>
          (RatQ.pow 2 L * K_ising a b σ τ) * (v σ * v τ))) := by
          apply sumListQ_congr; intro σ _; rw [sumListQ_mul_left]
          apply sumListQ_congr; intro τ _; rw [RatQ.mul_assoc, RatQ.mul_assoc]
    _ = sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun τ =>
          sumListQ (allSlices L) (fun S => lambdaS a b S * chi S σ * chi S τ * (v σ * v τ)))) := by
          apply sumListQ_congr; intro σ _; apply sumListQ_congr; intro τ _
          rw [K_ising_walsh_decomp a b σ τ, sumListQ_mul_right]
    _ = sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun S =>
          sumListQ (allSlices L) (fun τ => lambdaS a b S * chi S σ * chi S τ * (v σ * v τ)))) := by
          apply sumListQ_congr; intro σ _; exact sumListQ_swap (allSlices L) (allSlices L) _
    _ = sumListQ (allSlices L) (fun S => sumListQ (allSlices L) (fun σ =>
          sumListQ (allSlices L) (fun τ => lambdaS a b S * chi S σ * chi S τ * (v σ * v τ)))) := by
          exact sumListQ_swap (allSlices L) (allSlices L) _
    _ = _ := by
          apply sumListQ_congr; intro S _
          rw [sumListQ_mul_right, sumListQ_mul_left]
          apply sumListQ_congr; intro σ _
          rw [sumListQ_mul_left, sumListQ_mul_left]
          apply sumListQ_congr; intro τ _
          calc lambdaS a b S * chi S σ * chi S τ * (v σ * v τ)
              = (lambdaS a b S * (chi S σ * v σ)) * (chi S τ * v τ) := by
                  rw [RatQ.mul_assoc (lambdaS a b S), RatQ.mul_assoc (lambdaS a b S),
                      RatQ.mul_assoc (chi S σ), RatQ.mul_left_comm (chi S τ) (v σ),
                      ← RatQ.mul_assoc (chi S σ), ← RatQ.mul_assoc (lambdaS a b S)]
            _ = lambdaS a b S * ((chi S σ * v σ) * (chi S τ * v τ)) := RatQ.mul_assoc _ _ _

/-- Self-contained PSD theorem for `K_ising` (Theorem 2.2). -/
theorem K_ising_psd_of_ge {L : Nat} {a b : RatQ} (hsum : 0 ≤ a + b) (hge : b ≤ a)
    (v : Slice L → RatQ) :
    0 ≤ sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun τ =>
          K_ising a b σ τ * v σ * v τ)) := by
  have h2pos : 0 < RatQ.pow 2 L := RatQ.pow_pos RatQ.two_pos L
  apply RatQ.le_of_pos_mul_le_pos_mul h2pos
  rw [RatQ.mul_zero, K_ising_quad_walsh_identity]
  apply sumListQ_nonneg; intro S _
  exact RatQ.mul_nonneg (lambdaS_nonneg hsum hge S) (RatQ.sq_nonneg _)

/-- Exact Walsh-Hadamard orthogonality (Lemma 2.3). -/
theorem walsh_orthogonality : {L : Nat} → (S T : Slice L) →
    sumListQ (allSlices L) (fun σ => chi S σ * chi T σ) =
    if S = T then RatQ.pow 2 L else 0
  | 0, .nil, .nil => by
      simp [allSlices, sumListQ, chi, RatQ.pow, RatQ.one_mul, RatQ.add_zero]
  | L + 1, .cons s S, .cons t T => by
      change sumListQ ((allSlices L).map (.cons false) ++ (allSlices L).map (.cons true))
        (fun σ => chi (.cons s S) σ * chi (.cons t T) σ) = _
      rw [sumListQ_append, sumListQ_map, sumListQ_map]
      have hfalse : sumListQ (allSlices L) (fun σ =>
          chi (.cons s S) (.cons false σ) * chi (.cons t T) (.cons false σ)) =
          sumListQ (allSlices L) (fun σ => chi S σ * chi T σ) := by
        apply sumListQ_congr; intro σ _
        simp only [chi, Bool.and_false, Bool.false_eq_true, ↓reduceIte, RatQ.one_mul]
      have htrue : sumListQ (allSlices L) (fun σ =>
          chi (.cons s S) (.cons true σ) * chi (.cons t T) (.cons true σ)) =
          (if s = t then 1 else -1) * sumListQ (allSlices L) (fun σ => chi S σ * chi T σ) := by
        rw [sumListQ_mul_left]
        apply sumListQ_congr; intro σ _
        cases s <;> cases t <;> simp only [chi, Bool.and_true, ↓reduceIte, Bool.false_eq_true,
          Bool.true_eq_false, RatQ.one_mul]
        · rw [RatQ.neg_mul, RatQ.one_mul, RatQ.mul_neg, RatQ.neg_mul, RatQ.one_mul]
        · rw [RatQ.neg_mul, RatQ.one_mul, RatQ.neg_mul, RatQ.neg_mul, RatQ.one_mul]
        · rw [RatQ.neg_mul 1 (chi S σ), RatQ.one_mul, RatQ.neg_mul 1 (chi T σ),
              RatQ.one_mul, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
      rw [hfalse, htrue, walsh_orthogonality S T]
      by_cases hst : s = t
      · subst hst
        by_cases hST : S = T
        · subst hST
          simp only [↓reduceIte, RatQ.one_mul, RatQ.pow]
          rw [RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul]
        · have hne : Vec.cons s S ≠ Vec.cons s T := by intro h; injection h; contradiction
          simp only [↓reduceIte, hST, hne, RatQ.mul_zero, RatQ.add_zero]
      · have hne : Vec.cons s S ≠ Vec.cons t T := by intro h; injection h; contradiction
        simp only [hst, hne, ↓reduceIte, RatQ.neg_mul, RatQ.one_mul, RatQ.add_neg_cancel]

/-- Exact eigenvalue action of `K_ising` on every Walsh character `χ_S` (Corollary 2.4). -/
theorem K_ising_eigen_action (a b : RatQ) {L : Nat} (S σ : Slice L) :
    sumListQ (allSlices L) (fun τ => K_ising a b σ τ * chi S τ) =
    lambdaS a b S * chi S σ := by
  have h2pos : 0 < RatQ.pow 2 L := RatQ.pow_pos RatQ.two_pos L
  have h2ne : RatQ.pow 2 L ≠ 0 := RatQ.ne_zero_of_pos h2pos
  have hmul : RatQ.pow 2 L * sumListQ (allSlices L) (fun τ => K_ising a b σ τ * chi S τ) =
      RatQ.pow 2 L * (lambdaS a b S * chi S σ) := by
    rw [sumListQ_mul_left]
    calc sumListQ (allSlices L) (fun τ => RatQ.pow 2 L * (K_ising a b σ τ * chi S τ))
        = sumListQ (allSlices L) (fun τ =>
            sumListQ (allSlices L) (fun T => lambdaS a b T * chi T σ * chi T τ * chi S τ)) := by
            apply sumListQ_congr; intro τ _
            rw [← RatQ.mul_assoc, K_ising_walsh_decomp a b σ τ, sumListQ_mul_right]
      _ = sumListQ (allSlices L) (fun T =>
            sumListQ (allSlices L) (fun τ => lambdaS a b T * chi T σ * (chi T τ * chi S τ))) := by
            rw [sumListQ_swap]
            apply sumListQ_congr; intro T _; apply sumListQ_congr; intro τ _
            rw [RatQ.mul_assoc]
      _ = sumListQ (allSlices L) (fun T =>
            lambdaS a b T * chi T σ * (if T = S then RatQ.pow 2 L else 0)) := by
            apply sumListQ_congr; intro T _
            rw [← sumListQ_mul_left, walsh_orthogonality T S]
      _ = RatQ.pow 2 L * (lambdaS a b S * chi S σ) := by
            have hdelta : ∀ (xs : List (Slice L)), S ∈ xs → xs.Nodup →
                sumListQ xs (fun T => lambdaS a b T * chi T σ * (if T = S then RatQ.pow 2 L else 0)) =
                RatQ.pow 2 L * (lambdaS a b S * chi S σ) := by
              intro xs hmem hnd
              induction xs with
              | nil => cases hmem
              | cons x xs ih =>
                simp only [sumListQ]
                have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
                by_cases hxeq : x = S
                · subst hxeq
                  have hrest : sumListQ xs (fun T =>
                      lambdaS a b T * chi T σ * (if T = x then RatQ.pow 2 L else 0)) = 0 := by
                    calc _ = sumListQ xs (fun _ => 0) := by
                            apply sumListQ_congr; intro T hT
                            have hne : T ≠ x := fun he => hxnot (he ▸ hT)
                            simp [hne, RatQ.mul_zero]
                      _ = 0 := sumListQ_zero xs
                  rw [hrest, RatQ.add_zero]
                  simp only [↓reduceIte, RatQ.mul_comm]
                · have hmem' : S ∈ xs := by
                    cases hmem with
                    | head => exact absurd rfl hxeq
                    | tail _ hm => exact hm
                  simp only [hxeq, ↓reduceIte, RatQ.mul_zero, RatQ.zero_add]
                  exact ih hmem' hnd'
            exact hdelta (allSlices L) (mem_allSlices S) (allSlices_nodup L)
  calc sumListQ (allSlices L) (fun τ => K_ising a b σ τ * chi S τ)
      = (RatQ.pow 2 L * sumListQ (allSlices L) (fun τ => K_ising a b σ τ * chi S τ)) / RatQ.pow 2 L := by
          rw [RatQ.mul_comm (RatQ.pow 2 L), RatQ.mul_div_cancel h2ne]
    _ = (RatQ.pow 2 L * (lambdaS a b S * chi S σ)) / RatQ.pow 2 L := by rw [hmul]
    _ = lambdaS a b S * chi S σ := by rw [RatQ.mul_comm (RatQ.pow 2 L), RatQ.mul_div_cancel h2ne]

theorem lambdaS_zeroSlice (a b : RatQ) : (L : Nat) → lambdaS a b (zeroSlice L) = RatQ.pow (a + b) L
  | 0 => rfl
  | L + 1 => by
      change (a + b) * lambdaS a b (zeroSlice L) = (a + b) * RatQ.pow (a + b) L
      rw [lambdaS_zeroSlice a b L]

theorem lambdaS_e0 (a b : RatQ) (L : Nat) :
    lambdaS a b (e0Slice L) = (a - b) * RatQ.pow (a + b) L := by
  change (a - b) * lambdaS a b (zeroSlice L) = (a - b) * RatQ.pow (a + b) L
  rw [lambdaS_zeroSlice]

/-- Exact quadratic-form value on the single-site parity witness `χ_{e_0}` (Proposition 2.5). -/
theorem K_ising_e0_quad (a b : RatQ) (L : Nat) :
    sumListQ (allSlices (L + 1)) (fun σ => sumListQ (allSlices (L + 1)) (fun τ =>
      K_ising a b σ τ * chi (e0Slice L) σ * chi (e0Slice L) τ)) =
    RatQ.pow 2 (L + 1) * ((a - b) * RatQ.pow (a + b) L) := by
  have h1 : sumListQ (allSlices (L + 1)) (fun σ => sumListQ (allSlices (L + 1)) (fun τ =>
      K_ising a b σ τ * chi (e0Slice L) σ * chi (e0Slice L) τ)) =
      sumListQ (allSlices (L + 1)) (fun σ =>
        chi (e0Slice L) σ * (lambdaS a b (e0Slice L) * chi (e0Slice L) σ)) := by
    apply sumListQ_congr; intro σ _
    rw [← K_ising_eigen_action a b (e0Slice L) σ, sumListQ_mul_left]
    apply sumListQ_congr; intro τ _
    rw [RatQ.mul_assoc, RatQ.mul_left_comm (chi (e0Slice L) σ) (K_ising a b σ τ), ← RatQ.mul_assoc]
  rw [h1]
  have h2 : sumListQ (allSlices (L + 1)) (fun σ =>
      chi (e0Slice L) σ * (lambdaS a b (e0Slice L) * chi (e0Slice L) σ)) =
      lambdaS a b (e0Slice L) * sumListQ (allSlices (L + 1)) (fun σ =>
        chi (e0Slice L) σ * chi (e0Slice L) σ) := by
    rw [sumListQ_mul_left]
    apply sumListQ_congr; intro σ _
    rw [RatQ.mul_left_comm]
  rw [h2, walsh_orthogonality]
  simp only [↓reduceIte, lambdaS_e0, RatQ.mul_comm]

/-- Exact minimum-eigenvalue bound for `K_ising` at antiferromagnetic coupling `0 < a < b` (Theorem 2.6a). -/
theorem lambdaS_min_neg {a b : RatQ} (ha : 0 < a) (hb : 0 < b) (hab : a < b) :
    {L : Nat} → (S : Slice (L + 1)) →
    (a - b) * RatQ.pow (a + b) L ≤ lambdaS a b S := by
  have hbounds : ∀ M (T : Slice M), -(RatQ.pow (a + b) M) ≤ lambdaS a b T ∧
      lambdaS a b T ≤ RatQ.pow (a + b) M := by
    intro M T
    induction M with
    | zero =>
      cases T
      simp only [lambdaS, RatQ.pow]
      constructor
      · apply RatQ.le_of_sub_nonneg
        rw [RatQ.sub_eq_add_neg, RatQ.neg_neg]
        exact RatQ.add_nonneg (RatQ.le_of_lt RatQ.one_pos) (RatQ.le_of_lt RatQ.one_pos)
      · exact RatQ.le_refl 1
    | succ M ih =>
      cases T with
      | cons t T =>
        have ⟨hlo, hhi⟩ := ih T
        have hsum_pos : 0 < a + b := RatQ.add_pos ha hb
        have ⟨hmlo, _⟩ := RatQ.abs_le_sum_of_pos ha hb
        simp only [lambdaS, RatQ.pow]
        cases t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · rw [← RatQ.mul_neg]
            exact RatQ.mul_le_mul_of_nonneg_left (RatQ.le_of_lt hsum_pos) hlo
          · exact RatQ.mul_le_mul_of_nonneg_left (RatQ.le_of_lt hsum_pos) hhi
        · simp only [↓reduceIte]
          have hneg : a - b ≤ 0 := RatQ.le_of_lt (RatQ.sub_neg_of_lt hab)
          have hpow_nn : 0 ≤ RatQ.pow (a + b) M := RatQ.pow_nonneg (RatQ.le_of_lt hsum_pos) M
          constructor
          · have h1 := RatQ.mul_le_mul_of_nonpos_left hneg hhi
            have h2 := RatQ.mul_le_mul_of_nonneg_right hpow_nn hmlo
            rw [RatQ.neg_mul] at h2
            exact RatQ.le_trans h2 h1
          · have h1 := RatQ.mul_le_mul_of_nonpos_left hneg hlo
            rw [RatQ.mul_neg] at h1
            have hle : -(a - b) ≤ a + b := by
              have := RatQ.le_neg_of_le_neg hmlo; rwa [RatQ.neg_neg] at this
            have h3 : -(a - b) * RatQ.pow (a + b) M ≤ (a + b) * RatQ.pow (a + b) M :=
              RatQ.mul_le_mul_of_nonneg_right hpow_nn hle
            rw [← RatQ.neg_mul] at h1
            exact RatQ.le_trans h1 h3
  intro L S
  induction L with
  | zero =>
    cases S with
    | cons s rest =>
      cases rest
      simp only [lambdaS, RatQ.pow, RatQ.mul_one]
      cases s
      · exact (RatQ.abs_le_sum_of_pos ha hb).2
      · exact RatQ.le_refl (a - b)
  | succ L ih =>
    cases S with
    | cons s T =>
      simp only [lambdaS, RatQ.pow]
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep := ih T
        have hsum_nn : 0 ≤ a + b := RatQ.le_of_lt (RatQ.add_pos ha hb)
        have hmul := RatQ.mul_le_mul_of_nonneg_left hsum_nn hstep
        rwa [← RatQ.mul_assoc, RatQ.mul_comm (a + b) (a - b), RatQ.mul_assoc] at hmul
      · simp only [↓reduceIte]
        have hneg : a - b ≤ 0 := RatQ.le_of_lt (RatQ.sub_neg_of_lt hab)
        have hhi := (hbounds (L + 1) T).2
        exact RatQ.mul_le_mul_of_nonpos_left hneg hhi

/-- Exact minimum-eigenvalue bound for `K_ising` at ferromagnetic coupling `0 ≤ b ≤ a` (Theorem 2.6b). -/
theorem lambdaS_min_nonneg {a b : RatQ} (hb : 0 ≤ b) (hab : b ≤ a) :
    {L : Nat} → (S : Slice L) → RatQ.pow (a - b) L ≤ lambdaS a b S
  | 0, .nil => RatQ.le_refl 1
  | L + 1, .cons s S => by
      simp only [lambdaS, RatQ.pow]
      have hdiff_nn : 0 ≤ a - b := RatQ.sub_nonneg_of_le hab
      have hsum_ge : a - b ≤ a + b := by
        apply RatQ.le_of_sub_nonneg
        rw [RatQ.add_sub_sub_eq_two_b]
        exact RatQ.mul_nonneg (RatQ.add_nonneg (RatQ.le_of_lt RatQ.one_pos) (RatQ.le_of_lt RatQ.one_pos)) hb
      have ih := lambdaS_min_nonneg hb hab S
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := RatQ.mul_le_mul_of_nonneg_right (RatQ.pow_nonneg hdiff_nn L) hsum_ge
        have h2 := RatQ.mul_le_mul_of_nonneg_left (RatQ.le_trans hdiff_nn hsum_ge) ih
        exact RatQ.le_trans h1 h2
      · simp only [↓reduceIte]
        exact RatQ.mul_le_mul_of_nonneg_left hdiff_nn ih

/-! ## Section 4: Open-Boundary Gibbs Weight `W`, Boundary Collapse `Φ`, and Pinned Lift `J` -/

def gibbsW {L : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ) :
    {N : Nat} → Path L N → RatQ
  | 0, .nil => 1
  | 1, .cons σ .nil => w σ
  | _ + 2, .cons σ (.cons τ rest) => w σ * K σ τ * gibbsW K w (.cons τ rest)

theorem gibbsW_pos {L : Nat} {K : Slice L → Slice L → RatQ} {w : Slice L → RatQ}
    (hK : ∀ σ τ, 0 < K σ τ) (hw : ∀ σ, 0 < w σ) :
    {N : Nat} → (X : Path L N) → 0 < gibbsW K w X
  | 0, .nil => RatQ.one_pos
  | 1, .cons σ .nil => hw σ
  | _ + 2, .cons σ (.cons τ rest) =>
      RatQ.mul_pos (RatQ.mul_pos (hw σ) (hK σ τ)) (gibbsW_pos hK hw (.cons τ rest))

theorem gibbsW_snoc {L : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ) :
    {N : Nat} → (X : Path L (N + 1)) → (τ : Slice L) →
    gibbsW K w (Vec.snoc X τ) = gibbsW K w X * K (Vec.last X) τ * w τ
  | 0, .cons σ .nil, τ => by simp [Vec.snoc, gibbsW, Vec.last]
  | _ + 1, .cons σ (.cons ρ rest), τ => by
      change w σ * K σ ρ * gibbsW K w (Vec.snoc (.cons ρ rest) τ) =
             (w σ * K σ ρ * gibbsW K w (.cons ρ rest)) * K (Vec.last (.cons ρ rest)) τ * w τ
      rw [gibbsW_snoc K w (.cons ρ rest) τ, ← RatQ.mul_assoc, ← RatQ.mul_assoc]

theorem gibbsW_reverse {L : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) :
    {N : Nat} → (X : Path L (N + 1)) → gibbsW K w (Vec.reverse X) = gibbsW K w X
  | 0, .cons _ .nil => rfl
  | _ + 1, .cons σ (.cons ρ rest) => by
      change gibbsW K w (Vec.snoc (Vec.reverse (.cons ρ rest)) σ) =
             w σ * K σ ρ * gibbsW K w (.cons ρ rest)
      rw [gibbsW_snoc K w (Vec.reverse (.cons ρ rest)) σ,
          gibbsW_reverse K w hsym (.cons ρ rest),
          Vec.last_reverse (.cons ρ rest), Vec.head, hsym ρ σ]
      rw [RatQ.mul_comm (gibbsW K w (.cons ρ rest)), RatQ.mul_comm _ (w σ),
          ← RatQ.mul_assoc (w σ)]

theorem gibbsW_prepend {L : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ) :
    {n k : Nat} → (a : Path L (n + 1)) → (b : Path L (k + 1)) →
    gibbsW K w (Vec.prepend a b) = gibbsW K w a * K (Vec.last a) (Vec.head b) * gibbsW K w b
  | 0, _, .cons σ .nil, .cons τ rest => rfl
  | _ + 1, _, .cons σ (.cons ρ rest), b => by
      change w σ * K σ ρ * gibbsW K w (Vec.prepend (.cons ρ rest) b) =
             (w σ * K σ ρ * gibbsW K w (.cons ρ rest)) * K (Vec.last (.cons ρ rest)) (Vec.head b) * gibbsW K w b
      rw [gibbsW_prepend K w (.cons ρ rest) b, ← RatQ.mul_assoc, ← RatQ.mul_assoc]

/-- Boundary collapse operator `Φ_m` (Definition 2.1). -/
def collapse {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (F : HalfPath L m → CQ) (σ : Slice L) : CQ :=
  sumListC (allPaths L m) (fun init =>
    CQ.ofRat (gibbsW K w (Vec.snoc init σ)) * F (Vec.snoc init σ))

theorem collapse_add {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (F G : HalfPath L m → CQ) (σ : Slice L) :
    collapse K w (fun a => F a + G a) σ = collapse K w F σ + collapse K w G σ := by
  unfold collapse
  rw [← sumListC_add]
  apply sumListC_congr; intro init _
  exact CQ.left_distrib _ _ _

theorem collapse_smul {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (c : CQ) (F : HalfPath L m → CQ) (σ : Slice L) :
    collapse K w (fun a => c * F a) σ = c * collapse K w F σ := by
  unfold collapse
  rw [sumListC_mul_left]
  apply sumListC_congr; intro init _
  rw [CQ.mul_left_comm]

theorem collapse_sum {α : Type} {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (xs : List α) (c : α → CQ) (F : α → HalfPath L m → CQ) (σ : Slice L) :
    collapse K w (fun a => sumListC xs (fun i => c i * F i a)) σ =
    sumListC xs (fun i => c i * collapse K w (F i) σ) := by
  induction xs with
  | nil =>
    unfold collapse
    simp only [sumListC]
    calc sumListC (allPaths L m) (fun init => CQ.ofRat (gibbsW K w (Vec.snoc init σ)) * 0)
        = sumListC (allPaths L m) (fun _ => 0) := by
            apply sumListC_congr; intro _ _; exact CQ.mul_zero _
      _ = 0 := sumListC_zero _
  | cons x xs ih =>
    simp only [sumListC]
    rw [collapse_add, collapse_smul, ih]

/-- Explicit right inverse (pinned-interior lift) `J_m` (Lemma 4.2). -/
def pinnedLift {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (v : Slice L → CQ) (a : HalfPath L m) : CQ :=
  if Vec.init a = Vec.replicate (zeroSlice L) m then
    CQ.ofRat (RatQ.inv (gibbsW K w a)) * v (Vec.last a)
  else 0

/-- Exact right-inverse / surjectivity theorem for `Φ_m` (Theorem 4.2). -/
theorem collapse_pinnedLift {L m : Nat} {K : Slice L → Slice L → RatQ} {w : Slice L → RatQ}
    (hK : ∀ σ τ, 0 < K σ τ) (hw : ∀ σ, 0 < w σ) (v : Slice L → CQ) (σ : Slice L) :
    @collapse L m K w (@pinnedLift L m K w v) σ = v σ := by
  unfold collapse
  let z0 : Path L m := Vec.replicate (zeroSlice L) m
  have hdelta : ∀ (xs : List (Path L m)), z0 ∈ xs → xs.Nodup →
      sumListC xs (fun init =>
        CQ.ofRat (gibbsW K w (Vec.snoc init σ)) * pinnedLift K w v (Vec.snoc init σ)) =
      v σ := by
    intro xs hmem hnd
    induction xs with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [sumListC]
      have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
      by_cases hxeq : x = z0
      · subst hxeq
        have hrest : sumListC xs (fun init =>
            CQ.ofRat (gibbsW K w (Vec.snoc init σ)) * pinnedLift K w v (Vec.snoc init σ)) = 0 := by
          calc _ = sumListC xs (fun _ => 0) := by
                apply sumListC_congr; intro init hi
                have hne : init ≠ z0 := fun he => hxnot (he ▸ hi)
                unfold pinnedLift
                rw [Vec.init_snoc]
                have hif : (if init = z0 then CQ.ofRat (RatQ.inv (gibbsW K w (Vec.snoc init σ))) * v (Vec.last (Vec.snoc init σ)) else 0) = 0 := by
                  split
                  · contradiction
                  · rfl
                rw [hif, CQ.mul_zero]
            _ = 0 := sumListC_zero xs
        rw [hrest, CQ.add_zero]
        unfold pinnedLift
        rw [Vec.init_snoc, Vec.last_snoc]
        have hif : (if z0 = z0 then CQ.ofRat (RatQ.inv (gibbsW K w (Vec.snoc z0 σ))) * v σ else 0) =
            CQ.ofRat (RatQ.inv (gibbsW K w (Vec.snoc z0 σ))) * v σ := by
          split
          · rfl
          · contradiction
        rw [hif, ← CQ.mul_assoc, ← CQ.ofRat_mul_ofRat]
        have hpos := gibbsW_pos hK hw (Vec.snoc z0 σ)
        rw [RatQ.mul_inv_cancel (RatQ.ne_zero_of_pos hpos), CQ.ofRat_one, CQ.one_mul]
      · have hmem' : z0 ∈ xs := by
          cases hmem with
          | head => exact absurd rfl hxeq
          | tail _ hm => exact hm
        have hterm : CQ.ofRat (gibbsW K w (Vec.snoc x σ)) *
            pinnedLift K w v (Vec.snoc x σ) = 0 := by
          unfold pinnedLift
          rw [Vec.init_snoc]
          have hif : (if x = z0 then CQ.ofRat (RatQ.inv (gibbsW K w (Vec.snoc x σ))) * v (Vec.last (Vec.snoc x σ)) else 0) = 0 := by
            split
            · contradiction
            · rfl
          rw [hif, CQ.mul_zero]
        rw [hterm, CQ.zero_add]
        exact ih hmem' hnd'
  exact hdelta (allPaths L m) (mem_allPaths z0) (allPaths_nodup L m)

/-! ## Section 5: Bond Reflection Bridge, Positivity, and Sharpness (Even Paths `2m + 2`) -/

abbrev BondPath (L m : Nat) := Path L ((m + 1) + (m + 1))

def joinBond {L m : Nat} (a b : HalfPath L m) : BondPath L m :=
  Vec.prepend a (Vec.reverse b)

def pastBond {L m : Nat} (X : BondPath L m) : HalfPath L m :=
  Vec.takeRight (m + 1) X

def revBond {L m : Nat} (X : BondPath L m) : HalfPath L m :=
  Vec.reverse (Vec.dropRight (m + 1) X)

def thetaBond {L m : Nat} (X : BondPath L m) : BondPath L m :=
  joinBond (revBond X) (pastBond X)

theorem pastBond_joinBond {L m : Nat} (a b : HalfPath L m) : pastBond (joinBond a b) = a :=
  Vec.takeRight_prepend a (Vec.reverse b)

theorem revBond_joinBond {L m : Nat} (a b : HalfPath L m) : revBond (joinBond a b) = b := by
  unfold revBond joinBond
  rw [Vec.dropRight_prepend, Vec.reverse_reverse]

theorem joinBond_pastBond_revBond {L m : Nat} (X : BondPath L m) :
    joinBond (pastBond X) (revBond X) = X := by
  unfold joinBond pastBond revBond
  rw [Vec.reverse_reverse, Vec.prepend_take_drop]

theorem thetaBond_involutive {L m : Nat} (X : BondPath L m) :
    thetaBond (thetaBond X) = X := by
  unfold thetaBond
  rw [pastBond_joinBond, revBond_joinBond, joinBond_pastBond_revBond]

/-- Bond weight factorization (Lemma 5.2). -/
theorem gibbsW_joinBond {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (a b : HalfPath L m) :
    gibbsW K w (joinBond a b) = gibbsW K w a * K (Vec.last a) (Vec.last b) * gibbsW K w b := by
  unfold joinBond
  rw [gibbsW_prepend K w a (Vec.reverse b), Vec.head_reverse, gibbsW_reverse K w hsym b]

theorem gibbsW_thetaBond {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (X : BondPath L m) :
    gibbsW K w (thetaBond X) = gibbsW K w X := by
  conv => rhs; rw [← joinBond_pastBond_revBond X]
  unfold thetaBond
  rw [gibbsW_joinBond K w hsym, gibbsW_joinBond K w hsym, hsym (Vec.last (revBond X))]
  rw [RatQ.mul_comm (gibbsW K w (revBond X)), RatQ.mul_assoc,
      RatQ.mul_comm (gibbsW K w (revBond X)), ← RatQ.mul_assoc,
      RatQ.mul_comm (K (Vec.last (pastBond X)) (Vec.last (revBond X)))]

def bondMeasPairing {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (F G : HalfPath L m → CQ) : CQ :=
  sumListC (allPaths L ((m + 1) + (m + 1))) (fun X =>
    CQ.conj (F (pastBond X)) * G (revBond X) * CQ.ofRat (gibbsW K w X))

/-- Bond collapse bridge theorem (Theorem 5.3). -/
theorem bondMeasPairing_eq_collapse {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (F G : HalfPath L m → CQ) :
    bondMeasPairing K w F G =
    sumListC (allSlices L) (fun σ => sumListC (allSlices L) (fun τ =>
      CQ.conj (collapse K w F σ) * CQ.ofRat (K σ τ) * collapse K w G τ)) := by
  unfold bondMeasPairing
  rw [allPaths_length_prepend (m + 1) (m + 1)]
  have hrev : sumListC (allPaths L (m + 1)) (fun a => sumListC (allPaths L (m + 1)) (fun b =>
      CQ.conj (F (pastBond (Vec.prepend a b))) * G (revBond (Vec.prepend a b)) *
      CQ.ofRat (gibbsW K w (Vec.prepend a b)))) =
      sumListC (allPaths L (m + 1)) (fun a => sumListC (allPaths L (m + 1)) (fun b =>
        CQ.conj (F a) * G b * CQ.ofRat (gibbsW K w a * K (Vec.last a) (Vec.last b) * gibbsW K w b))) := by
    apply sumListC_congr; intro a _
    rw [← sumListC_allPaths_reverse (m + 1)]
    apply sumListC_congr; intro b _
    have hjb : Vec.prepend a (Vec.reverse b) = joinBond a b := rfl
    rw [hjb, pastBond_joinBond, revBond_joinBond, gibbsW_joinBond K w hsym a b]
  rw [hrev]
  rw [sumListC_allPaths_snoc m]
  apply sumListC_congr; intro σ _
  have hinner : sumListC (allPaths L m) (fun initA =>
      sumListC (allPaths L (m + 1)) (fun b =>
        CQ.conj (F (Vec.snoc initA σ)) * G b *
        CQ.ofRat (gibbsW K w (Vec.snoc initA σ) * K (Vec.last (Vec.snoc initA σ)) (Vec.last b) * gibbsW K w b))) =
      sumListC (allPaths L m) (fun initA =>
        sumListC (allSlices L) (fun τ => sumListC (allPaths L m) (fun initB =>
          CQ.conj (CQ.ofRat (gibbsW K w (Vec.snoc initA σ)) * F (Vec.snoc initA σ)) *
          CQ.ofRat (K σ τ) *
          (CQ.ofRat (gibbsW K w (Vec.snoc initB τ)) * G (Vec.snoc initB τ))))) := by
    apply sumListC_congr; intro initA _
    rw [sumListC_allPaths_snoc m]
    apply sumListC_congr; intro τ _; apply sumListC_congr; intro initB _
    rw [Vec.last_snoc, Vec.last_snoc, CQ.conj_mul, CQ.conj_ofRat,
        CQ.ofRat_mul_ofRat, CQ.ofRat_mul_ofRat]
    let wa := CQ.ofRat (gibbsW K w (Vec.snoc initA σ))
    let wb := CQ.ofRat (gibbsW K w (Vec.snoc initB τ))
    let kst := CQ.ofRat (K σ τ)
    let fa := CQ.conj (F (Vec.snoc initA σ))
    let gb := G (Vec.snoc initB τ)
    show fa * gb * (wa * kst * wb) = wa * fa * kst * (wb * gb)
    calc fa * gb * (wa * kst * wb)
        = fa * (gb * (wa * kst * wb)) := CQ.mul_assoc _ _ _
      _ = fa * ((wa * kst) * (wb * gb)) := by
            congr 1; rw [CQ.mul_comm gb, CQ.mul_assoc (wa * kst) wb gb]
      _ = (wa * fa * kst) * (wb * gb) := by
            rw [← CQ.mul_assoc fa (wa * kst), ← CQ.mul_assoc fa wa kst, CQ.mul_comm fa wa]
  rw [hinner, sumListC_swap]
  apply sumListC_congr; intro τ _
  unfold collapse
  rw [sumListC_conj, sumListC_mul_right, sumListC_mul_right]
  apply sumListC_congr; intro initA _
  rw [sumListC_mul_left]

/-- Bond Gram-matrix identity on the Gibbs measure (Theorem 5.4a). -/
theorem bondMeasPairing_gram_eq {α : Type} {L m : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (xs : List α) (c : α → CQ) (F : α → HalfPath L m → CQ) :
    sumListC xs (fun i => sumListC xs (fun j =>
      CQ.conj (c i) * c j * bondMeasPairing K w (F i) (F j))) =
    bondMeasPairing K w (fun a => sumListC xs (fun i => c i * F i a))
                        (fun a => sumListC xs (fun j => c j * F j a)) := by
  unfold bondMeasPairing
  calc sumListC xs (fun i => sumListC xs (fun j =>
          CQ.conj (c i) * c j * sumListC (allPaths L ((m + 1) + (m + 1))) (fun X =>
            CQ.conj (F i (pastBond X)) * F j (revBond X) * CQ.ofRat (gibbsW K w X))))
      = sumListC xs (fun i => sumListC xs (fun j =>
          sumListC (allPaths L ((m + 1) + (m + 1))) (fun X =>
            CQ.conj (c i * F i (pastBond X)) * (c j * F j (revBond X)) * CQ.ofRat (gibbsW K w X)))) := by
          apply sumListC_congr; intro i _; apply sumListC_congr; intro j _
          rw [sumListC_mul_left]
          apply sumListC_congr; intro X _
          rw [CQ.conj_mul]
          let ci := CQ.conj (c i); let cj := c j
          let fi := CQ.conj (F i (pastBond X)); let fj := F j (revBond X)
          let wx := CQ.ofRat (gibbsW K w X)
          show ci * cj * (fi * fj * wx) = ci * fi * (cj * fj) * wx
          rw [← CQ.mul_assoc (ci * cj) (fi * fj) wx]
          congr 1
          rw [← CQ.mul_assoc (ci * cj) fi fj, CQ.mul_assoc ci cj fi,
              CQ.mul_comm cj fi, ← CQ.mul_assoc ci fi cj, CQ.mul_assoc (ci * fi) cj fj]
    _ = sumListC xs (fun i => sumListC (allPaths L ((m + 1) + (m + 1))) (fun X =>
          sumListC xs (fun j =>
            CQ.conj (c i * F i (pastBond X)) * (c j * F j (revBond X)) * CQ.ofRat (gibbsW K w X)))) := by
          apply sumListC_congr; intro i _; exact sumListC_swap xs _ _
    _ = sumListC (allPaths L ((m + 1) + (m + 1))) (fun X =>
          sumListC xs (fun i => sumListC xs (fun j =>
            CQ.conj (c i * F i (pastBond X)) * (c j * F j (revBond X)) * CQ.ofRat (gibbsW K w X)))) := by
          exact sumListC_swap xs _ _
    _ = _ := by
          apply sumListC_congr; intro X _
          rw [sumListC_conj, sumListC_mul_right, sumListC_mul_right]
          apply sumListC_congr; intro i _
          rw [sumListC_mul_left, sumListC_mul_right]

/-- Osterwalder-Schrader bond reflection positivity on the Gibbs measure (Theorem 5.4b). -/
theorem bondMeasPairing_gram_psd {α : Type} {L m : Nat} {a b : RatQ}
    (hsum : 0 ≤ a + b) (hge : b ≤ a) (w : Slice L → RatQ)
    (xs : List α) (c : α → CQ) (F : α → HalfPath L m → CQ) :
    (sumListC xs (fun i => sumListC xs (fun j =>
      CQ.conj (c i) * c j * bondMeasPairing (K_ising a b) w (F i) (F j)))).im = 0 ∧
    0 ≤ (sumListC xs (fun i => sumListC xs (fun j =>
      CQ.conj (c i) * c j * bondMeasPairing (K_ising a b) w (F i) (F j)))).re := by
  rw [bondMeasPairing_gram_eq, bondMeasPairing_eq_collapse (K_ising a b) w (K_ising_symm a b)]
  exact complexQuad_psd (allSlices L) (K_ising a b) (K_ising_symm a b)
    (K_ising_psd_of_ge hsum hge) _

/-- Exact sharpness / necessity witness for ALL `L ≥ 1` and ALL `m ≥ 0` (Theorem 5.5). -/
theorem bondMeasPairing_neg_witness {L m : Nat} {a b : RatQ}
    (ha : 0 < a) (hb : 0 < b) (hab : a < b)
    (w : Slice (L + 1) → RatQ) (hw : ∀ σ, 0 < w σ) :
    let Fstar : HalfPath (L + 1) m → CQ :=
      pinnedLift (K_ising a b) w (fun σ => CQ.ofRat (chi (e0Slice L) σ))
    bondMeasPairing (K_ising a b) w Fstar Fstar =
      CQ.ofRat (RatQ.pow 2 (L + 1) * ((a - b) * RatQ.pow (a + b) L)) ∧
    (bondMeasPairing (K_ising a b) w Fstar Fstar).re < 0 := by
  intro Fstar
  have hKpos : ∀ σ τ : Slice (L + 1), 0 < K_ising a b σ τ := K_ising_pos ha hb
  have heq : bondMeasPairing (K_ising a b) w Fstar Fstar =
      CQ.ofRat (RatQ.pow 2 (L + 1) * ((a - b) * RatQ.pow (a + b) L)) := by
    rw [bondMeasPairing_eq_collapse (K_ising a b) w (K_ising_symm a b)]
    have hc : ∀ σ, collapse (K_ising a b) w Fstar σ = CQ.ofRat (chi (e0Slice L) σ) :=
      collapse_pinnedLift hKpos hw _
    calc sumListC (allSlices (L + 1)) (fun σ => sumListC (allSlices (L + 1)) (fun τ =>
            CQ.conj (collapse (K_ising a b) w Fstar σ) * CQ.ofRat (K_ising a b σ τ) *
            collapse (K_ising a b) w Fstar τ))
        = sumListC (allSlices (L + 1)) (fun σ => sumListC (allSlices (L + 1)) (fun τ =>
            CQ.ofRat (K_ising a b σ τ * chi (e0Slice L) σ * chi (e0Slice L) τ))) := by
            apply sumListC_congr; intro σ _; apply sumListC_congr; intro τ _
            rw [hc σ, hc τ, CQ.conj_ofRat, ← CQ.ofRat_mul_ofRat, ← CQ.ofRat_mul_ofRat,
                RatQ.mul_comm (chi (e0Slice L) σ) (K_ising a b σ τ)]
      _ = CQ.ofRat (sumListQ (allSlices (L + 1)) (fun σ => sumListQ (allSlices (L + 1)) (fun τ =>
            K_ising a b σ τ * chi (e0Slice L) σ * chi (e0Slice L) τ))) := by
            rw [← sumListC_ofRat]
            apply sumListC_congr; intro σ _; exact sumListC_ofRat _ _
      _ = CQ.ofRat (RatQ.pow 2 (L + 1) * ((a - b) * RatQ.pow (a + b) L)) := by
            rw [K_ising_e0_quad a b L]
  refine ⟨heq, ?_⟩
  rw [heq]
  show RatQ.pow 2 (L + 1) * ((a - b) * RatQ.pow (a + b) L) < 0
  have h1 : 0 < RatQ.pow 2 (L + 1) := RatQ.pow_pos RatQ.two_pos (L + 1)
  have h2 : 0 < RatQ.pow (a + b) L := RatQ.pow_pos (RatQ.add_pos ha hb) L
  have h3 : a - b < 0 := RatQ.sub_neg_of_lt hab
  have h4 : (a - b) * RatQ.pow (a + b) L < 0 := by
    rw [RatQ.mul_comm]; exact RatQ.mul_neg_of_pos_of_neg h2 h3
  exact RatQ.mul_neg_of_pos_of_neg h1 h4

/-- Exact necessity-and-sufficiency characterization of bond reflection positivity (Corollary 5.6). -/
theorem bond_os_iff {L m : Nat} {a b : RatQ}
    (ha : 0 < a) (hb : 0 < b) (w : Slice (L + 1) → RatQ) (hw : ∀ σ, 0 < w σ) :
    (∀ F : HalfPath (L + 1) m → CQ,
      (bondMeasPairing (K_ising a b) w F F).im = 0 ∧
      0 ≤ (bondMeasPairing (K_ising a b) w F F).re) ↔ b ≤ a := by
  constructor
  · intro hall
    exact Classical.byContradiction fun hnot => by
      have hlt : a < b := by
        refine Quotient.inductionOn₂ a b (fun x y h => ?_) hnot
        show x.num * y.den < y.num * x.den
        have : ¬ (y.num * x.den ≤ x.num * y.den) := h
        omega
      have ⟨_, hneg⟩ := bondMeasPairing_neg_witness (m := m) ha hb hlt w hw
      have hnn := (hall (pinnedLift (K_ising a b) w (fun σ => CQ.ofRat (chi (e0Slice L) σ)))).2
      have : False := by
        revert hnn hneg
        generalize (bondMeasPairing (K_ising a b) w
          (pinnedLift (K_ising a b) w (fun σ => CQ.ofRat (chi (e0Slice L) σ)))
          (pinnedLift (K_ising a b) w (fun σ => CQ.ofRat (chi (e0Slice L) σ)))).re = x
        refine Quotient.inductionOn x (fun q hneg' hnn' => ?_)
        have h1' : 0 * q.den ≤ q.num * 1 := hnn'
        have h2' : q.num * 1 < 0 * q.den := hneg'
        omega
      exact this
  · intro hge F
    have hsum : 0 ≤ a + b := RatQ.le_of_lt (RatQ.add_pos ha hb)
    rw [bondMeasPairing_eq_collapse (K_ising a b) w (K_ising_symm a b)]
    exact complexQuad_psd (allSlices (L + 1)) (K_ising a b) (K_ising_symm a b)
      (K_ising_psd_of_ge hsum hge) _

/-! ## Section 6: Site Reflection Bridge & Universal All-Beta Positivity (Odd Paths `2m + 1`) -/

abbrev SitePath (L m : Nat) := Path L ((m + 1) + m)

abbrev FibredHalfPair (L m : Nat) := { p : HalfPath L m × HalfPath L m // Vec.last p.1 = Vec.last p.2 }

def joinSite {L m : Nat} (p : FibredHalfPair L m) : SitePath L m :=
  Vec.prepend (Vec.init p.1.1) (.cons (Vec.last p.1.1) (Vec.reverse (Vec.init p.1.2)))

def pastSite {L m : Nat} (X : SitePath L m) : HalfPath L m :=
  Vec.snoc (Vec.takeRight m X) (Vec.head (Vec.dropRight m X))

def revSite {L m : Nat} (X : SitePath L m) : HalfPath L m :=
  Vec.snoc (Vec.reverse (Vec.tail (Vec.dropRight m X))) (Vec.head (Vec.dropRight m X))

theorem last_pastSite_eq_last_revSite {L m : Nat} (X : SitePath L m) :
    Vec.last (pastSite X) = Vec.last (revSite X) := by
  simp [pastSite, revSite, Vec.last_snoc]

def splitSite {L m : Nat} (X : SitePath L m) : FibredHalfPair L m :=
  ⟨(pastSite X, revSite X), last_pastSite_eq_last_revSite X⟩

def thetaSite {L m : Nat} (X : SitePath L m) : SitePath L m :=
  joinSite ⟨(revSite X, pastSite X), (last_pastSite_eq_last_revSite X).symm⟩

/-- Site assembly bijection (Theorem 6.1a). -/
theorem splitSite_joinSite {L m : Nat} (p : FibredHalfPair L m) :
    splitSite (joinSite p) = p := by
  apply Subtype.ext
  rcases p with ⟨⟨a, b⟩, hlast⟩
  apply Prod.ext
  · show pastSite (joinSite ⟨(a, b), hlast⟩) = a
    unfold pastSite joinSite
    rw [Vec.takeRight_prepend, Vec.dropRight_prepend, Vec.head, Vec.snoc_init_last]
  · show revSite (joinSite ⟨(a, b), hlast⟩) = b
    unfold revSite joinSite
    rw [Vec.dropRight_prepend, Vec.tail, Vec.head, Vec.reverse_reverse, hlast, Vec.snoc_init_last]

/-- Site assembly bijection inverse (Theorem 6.1b). -/
theorem joinSite_splitSite {L m : Nat} (X : SitePath L m) :
    joinSite (splitSite X) = X := by
  unfold joinSite splitSite pastSite revSite
  simp only [Vec.init_snoc, Vec.last_snoc, Vec.reverse_reverse]
  cases hd : Vec.dropRight m X with
  | cons mid right =>
    simp only [Vec.head, Vec.tail]
    have hpre := Vec.prepend_take_drop m X
    rw [hd] at hpre
    exact hpre

theorem thetaSite_involutive {L m : Nat} (X : SitePath L m) :
    thetaSite (thetaSite X) = X := by
  let p0 : FibredHalfPair L m := ⟨(revSite X, pastSite X), (last_pastSite_eq_last_revSite X).symm⟩
  have hp : pastSite (thetaSite X) = revSite X :=
    congrArg (fun p => p.1.1) (splitSite_joinSite p0)
  have hr : revSite (thetaSite X) = pastSite X :=
    congrArg (fun p => p.1.2) (splitSite_joinSite p0)
  have hsp : splitSite (thetaSite X) = ⟨(revSite X, pastSite X), (last_pastSite_eq_last_revSite X).symm⟩ := by
    apply Subtype.ext; exact Prod.ext hp hr
  have hsw : (⟨(revSite (thetaSite X), pastSite (thetaSite X)),
      (last_pastSite_eq_last_revSite (thetaSite X)).symm⟩ : FibredHalfPair L m) = splitSite X := by
    apply Subtype.ext; exact Prod.ext hr hp
  show joinSite ⟨(revSite (thetaSite X), pastSite (thetaSite X)),
      (last_pastSite_eq_last_revSite (thetaSite X)).symm⟩ = X
  rw [hsw, joinSite_splitSite]

/-- Site weight factorization (Theorem 6.2a). -/
theorem gibbsW_joinSite_mul {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (p : FibredHalfPair L m) :
    gibbsW K w (joinSite p) * w (Vec.last p.1.1) =
    gibbsW K w p.1.1 * gibbsW K w p.1.2 := by
  rcases p with ⟨⟨a, b⟩, hlast⟩
  simp only
  let σ := Vec.last a
  have hpre : ∀ (k : Nat) (u : Path L k) (v : Path L (m + 1)),
      gibbsW K w (Vec.prepend u v) * w (Vec.head v) =
      gibbsW K w (Vec.snoc u (Vec.head v)) * gibbsW K w v := by
    intro k u v
    induction u with
    | nil =>
      cases v with
      | cons ρ rest =>
        change gibbsW K w (.cons ρ rest) * w ρ = w ρ * gibbsW K w (.cons ρ rest)
        exact RatQ.mul_comm _ _
    | cons ρ us ih =>
      cases us with
      | nil =>
        cases v with
        | cons τ rest =>
          change (w ρ * K ρ τ * gibbsW K w (.cons τ rest)) * w τ =
                 (w ρ * K ρ τ * w τ) * gibbsW K w (.cons τ rest)
          rw [RatQ.mul_comm (w ρ * K ρ τ * gibbsW K w (.cons τ rest)),
              ← RatQ.mul_assoc (w τ), RatQ.mul_comm (w τ) (w ρ * K ρ τ)]
      | cons ρ2 us' =>
        have hstep : gibbsW K w (Vec.prepend (.cons ρ (.cons ρ2 us')) v) =
            w ρ * K ρ ρ2 * gibbsW K w (Vec.prepend (.cons ρ2 us') v) := rfl
        have hsnoc : gibbsW K w (Vec.snoc (.cons ρ (.cons ρ2 us')) (Vec.head v)) =
            w ρ * K ρ ρ2 * gibbsW K w (Vec.snoc (.cons ρ2 us') (Vec.head v)) := rfl
        rw [hstep, hsnoc, RatQ.mul_assoc, ih, ← RatQ.mul_assoc]
  unfold joinSite
  have h1 := hpre m (Vec.init a) (.cons σ (Vec.reverse (Vec.init b)))
  simp only [Vec.head] at h1
  rw [h1, Vec.snoc_init_last a]
  congr 1
  have hrevb : Vec.cons σ (Vec.reverse (Vec.init b)) = Vec.reverse b := by
    change Vec.cons (Vec.last a) (Vec.reverse (Vec.init b)) = Vec.reverse b
    rw [hlast, ← Vec.reverse_snoc, Vec.snoc_init_last]
  rw [hrevb, gibbsW_reverse K w hsym b]

theorem gibbsW_joinSite_div {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (hw : ∀ σ, 0 < w σ) (p : FibredHalfPair L m) :
    gibbsW K w (joinSite p) =
    (gibbsW K w p.1.1 * gibbsW K w p.1.2) / w (Vec.last p.1.1) := by
  have hne := RatQ.ne_zero_of_pos (hw (Vec.last p.1.1))
  rw [← gibbsW_joinSite_mul K w hsym p, RatQ.mul_div_cancel hne]

def siteMeasPairing {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (F G : HalfPath L m → CQ) : CQ :=
  sumListC (allPaths L ((m + 1) + m)) (fun X =>
    CQ.conj (F (pastSite X)) * G (revSite X) * CQ.ofRat (gibbsW K w X))

/-- Site collapse bridge theorem (Theorem 6.3, closing v1 open gap #1). -/
theorem siteMeasPairing_eq_collapse {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (hw : ∀ σ, 0 < w σ) (F G : HalfPath L m → CQ) :
    siteMeasPairing K w F G =
    sumListC (allSlices L) (fun σ =>
      CQ.conj (collapse K w F σ) * collapse K w G σ * CQ.ofRat (RatQ.inv (w σ))) := by
  unfold siteMeasPairing
  rw [allPaths_length_prepend m (m + 1)]
  have hsplit : sumListC (allPaths L m) (fun left => sumListC (allPaths L (m + 1)) (fun rest =>
      CQ.conj (F (pastSite (Vec.prepend left rest))) * G (revSite (Vec.prepend left rest)) *
      CQ.ofRat (gibbsW K w (Vec.prepend left rest)))) =
      sumListC (allSlices L) (fun σ => sumListC (allPaths L m) (fun left =>
        sumListC (allPaths L m) (fun right =>
          CQ.conj (F (Vec.snoc left σ)) * G (Vec.snoc right σ) *
          CQ.ofRat (gibbsW K w (Vec.snoc left σ) * gibbsW K w (Vec.snoc right σ) * RatQ.inv (w σ))))) := by
    have h1 : ∀ left ∈ allPaths L m,
        sumListC (allPaths L (m + 1)) (fun rest =>
          CQ.conj (F (pastSite (Vec.prepend left rest))) * G (revSite (Vec.prepend left rest)) *
          CQ.ofRat (gibbsW K w (Vec.prepend left rest))) =
        sumListC (allSlices L) (fun σ => sumListC (allPaths L m) (fun right =>
          CQ.conj (F (Vec.snoc left σ)) * G (Vec.snoc right σ) *
          CQ.ofRat (gibbsW K w (Vec.snoc left σ) * gibbsW K w (Vec.snoc right σ) * RatQ.inv (w σ)))) := by
      intro left _
      change sumListC ((allSlices L).flatMap (fun σ => (allPaths L m).map (Vec.cons σ))) _ = _
      rw [sumListC_flatMap]
      apply sumListC_congr; intro σ _
      rw [sumListC_map, ← sumListC_allPaths_reverse m]
      apply sumListC_congr; intro right _
      have hp : pastSite (Vec.prepend left (.cons σ (Vec.reverse right))) = Vec.snoc left σ := by
        unfold pastSite
        rw [Vec.takeRight_prepend, Vec.dropRight_prepend, Vec.head]
      have hr : revSite (Vec.prepend left (.cons σ (Vec.reverse right))) = Vec.snoc right σ := by
        unfold revSite
        rw [Vec.dropRight_prepend, Vec.tail, Vec.head, Vec.reverse_reverse]
      have hfib : Vec.last (Vec.snoc left σ) = Vec.last (Vec.snoc right σ) := by
        rw [Vec.last_snoc, Vec.last_snoc]
      have hjoin : Vec.prepend left (.cons σ (Vec.reverse right)) =
          joinSite ⟨(Vec.snoc left σ, Vec.snoc right σ), hfib⟩ := by
        unfold joinSite
        simp only [Vec.init_snoc, Vec.last_snoc]
      rw [hp, hr, hjoin, gibbsW_joinSite_div K w hsym hw, Vec.last_snoc]
      rfl
    rw [sumListC_congr h1, sumListC_swap]
  rw [hsplit]
  apply sumListC_congr; intro σ _
  unfold collapse
  rw [sumListC_conj, sumListC_mul_right, sumListC_mul_right]
  apply sumListC_congr; intro left _
  rw [sumListC_mul_left, sumListC_mul_right]
  apply sumListC_congr; intro right _
  rw [CQ.conj_mul, CQ.conj_ofRat, CQ.ofRat_mul_ofRat, CQ.ofRat_mul_ofRat]
  let wa := CQ.ofRat (gibbsW K w (Vec.snoc left σ))
  let wb := CQ.ofRat (gibbsW K w (Vec.snoc right σ))
  let iw := CQ.ofRat (RatQ.inv (w σ))
  let fa := CQ.conj (F (Vec.snoc left σ))
  let gb := G (Vec.snoc right σ)
  show fa * gb * (wa * wb * iw) = wa * fa * (wb * gb) * iw
  rw [← CQ.mul_assoc (fa * gb) (wa * wb) iw]
  congr 1
  rw [← CQ.mul_assoc (fa * gb) wa wb, CQ.mul_assoc fa gb wa, CQ.mul_comm gb wa,
      ← CQ.mul_assoc fa wa gb, CQ.mul_comm fa wa, CQ.mul_assoc (wa * fa) gb wb,
      CQ.mul_comm gb wb]

/-- Site Gram-matrix identity on the Gibbs measure (Theorem 6.4a). -/
theorem siteMeasPairing_gram_eq {α : Type} {L m : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (xs : List α) (c : α → CQ) (F : α → HalfPath L m → CQ) :
    sumListC xs (fun i => sumListC xs (fun j =>
      CQ.conj (c i) * c j * siteMeasPairing K w (F i) (F j))) =
    siteMeasPairing K w (fun a => sumListC xs (fun i => c i * F i a))
                        (fun a => sumListC xs (fun j => c j * F j a)) := by
  unfold siteMeasPairing
  calc sumListC xs (fun i => sumListC xs (fun j =>
          CQ.conj (c i) * c j * sumListC (allPaths L ((m + 1) + m)) (fun X =>
            CQ.conj (F i (pastSite X)) * F j (revSite X) * CQ.ofRat (gibbsW K w X))))
      = sumListC xs (fun i => sumListC xs (fun j =>
          sumListC (allPaths L ((m + 1) + m)) (fun X =>
            CQ.conj (c i * F i (pastSite X)) * (c j * F j (revSite X)) * CQ.ofRat (gibbsW K w X)))) := by
          apply sumListC_congr; intro i _; apply sumListC_congr; intro j _
          rw [sumListC_mul_left]
          apply sumListC_congr; intro X _
          rw [CQ.conj_mul]
          let ci := CQ.conj (c i); let cj := c j
          let fi := CQ.conj (F i (pastSite X)); let fj := F j (revSite X)
          let wx := CQ.ofRat (gibbsW K w X)
          show ci * cj * (fi * fj * wx) = ci * fi * (cj * fj) * wx
          rw [← CQ.mul_assoc (ci * cj) (fi * fj) wx]
          congr 1
          rw [← CQ.mul_assoc (ci * cj) fi fj, CQ.mul_assoc ci cj fi,
              CQ.mul_comm cj fi, ← CQ.mul_assoc ci fi cj, CQ.mul_assoc (ci * fi) cj fj]
    _ = sumListC xs (fun i => sumListC (allPaths L ((m + 1) + m)) (fun X =>
          sumListC xs (fun j =>
            CQ.conj (c i * F i (pastSite X)) * (c j * F j (revSite X)) * CQ.ofRat (gibbsW K w X)))) := by
          apply sumListC_congr; intro i _; exact sumListC_swap xs _ _
    _ = sumListC (allPaths L ((m + 1) + m)) (fun X =>
          sumListC xs (fun i => sumListC xs (fun j =>
            CQ.conj (c i * F i (pastSite X)) * (c j * F j (revSite X)) * CQ.ofRat (gibbsW K w X)))) := by
          exact sumListC_swap xs _ _
    _ = _ := by
          apply sumListC_congr; intro X _
          rw [sumListC_conj, sumListC_mul_right, sumListC_mul_right]
          apply sumListC_congr; intro i _
          rw [sumListC_mul_left, sumListC_mul_right]

/-- Universal site reflection positivity for ALL couplings (Theorem 6.4b). -/
theorem siteMeasPairing_gram_psd_all_beta {α : Type} {L m : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (hw : ∀ σ, 0 < w σ)
    (xs : List α) (c : α → CQ) (F : α → HalfPath L m → CQ) :
    (sumListC xs (fun i => sumListC xs (fun j =>
      CQ.conj (c i) * c j * siteMeasPairing K w (F i) (F j)))).im = 0 ∧
    0 ≤ (sumListC xs (fun i => sumListC xs (fun j =>
      CQ.conj (c i) * c j * siteMeasPairing K w (F i) (F j)))).re := by
  rw [siteMeasPairing_gram_eq, siteMeasPairing_eq_collapse K w hsym hw]
  let H : HalfPath L m → CQ := fun a => sumListC xs (fun i => c i * F i a)
  have hreal : sumListC (allSlices L) (fun σ =>
      CQ.conj (collapse K w H σ) * collapse K w H σ * CQ.ofRat (RatQ.inv (w σ))) =
      CQ.ofRat (sumListQ (allSlices L) (fun σ => CQ.normSq (collapse K w H σ) / w σ)) := by
    rw [← sumListC_ofRat]
    apply sumListC_congr; intro σ _
    rw [CQ.conj_mul_self, ← CQ.ofRat_mul_ofRat]
    rfl
  change (sumListC (allSlices L) (fun σ =>
      CQ.conj (collapse K w H σ) * collapse K w H σ * CQ.ofRat (RatQ.inv (w σ)))).im = 0 ∧
    0 ≤ (sumListC (allSlices L) (fun σ =>
      CQ.conj (collapse K w H σ) * collapse K w H σ * CQ.ofRat (RatQ.inv (w σ)))).re
  rw [hreal]
  refine ⟨rfl, sumListQ_nonneg _ _ ?_⟩
  intro σ _
  exact RatQ.div_nonneg (CQ.normSq_nonneg _) (hw σ)

/-! ## Section 7: OS Reconstruction, Null Spaces, Shift-Transfer Intertwining, and Cauchy-Schwarz -/

def ipW {L : Nat} (w : Slice L → RatQ) (u v : Slice L → CQ) : CQ :=
  sumListC (allSlices L) (fun σ => CQ.conj (u σ) * v σ * CQ.ofRat (RatQ.inv (w σ)))

def transferOp {L : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (u : Slice L → CQ) (σ : Slice L) : CQ :=
  CQ.ofRat (w σ) * sumListC (allSlices L) (fun τ => CQ.ofRat (K σ τ) * u τ)

def shiftObs {L m : Nat} (F : HalfPath L m → CQ) (a : HalfPath L (m + 1)) : CQ :=
  F (Vec.init a)

/-- Exact site null-space theorem (Theorem 7.1a). -/
theorem site_null_iff_collapse_zero {L m : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (hw : ∀ σ, 0 < w σ) (F : HalfPath L m → CQ) :
    siteMeasPairing K w F F = 0 ↔ ∀ σ : Slice L, collapse K w F σ = 0 := by
  rw [siteMeasPairing_eq_collapse K w hsym hw]
  have hreal : sumListC (allSlices L) (fun σ =>
      CQ.conj (collapse K w F σ) * collapse K w F σ * CQ.ofRat (RatQ.inv (w σ))) =
      CQ.ofRat (sumListQ (allSlices L) (fun σ => CQ.normSq (collapse K w F σ) / w σ)) := by
    rw [← sumListC_ofRat]
    apply sumListC_congr; intro σ _
    rw [CQ.conj_mul_self, ← CQ.ofRat_mul_ofRat]; rfl
  rw [hreal]
  have hofRat0 : ∀ r : RatQ, CQ.ofRat r = 0 ↔ r = 0 := by
    intro r; constructor
    · intro h; exact congrArg CQ.re h
    · intro h; rw [h]; rfl
  rw [hofRat0, sumListQ_eq_zero_iff _ _ (fun σ _ => RatQ.div_nonneg (CQ.normSq_nonneg _) (hw σ))]
  constructor
  · intro hall σ
    have h0 := hall σ (mem_allSlices σ)
    have hmul : CQ.normSq (collapse K w F σ) / w σ * w σ = 0 := by rw [h0, RatQ.zero_mul]
    rw [RatQ.div_mul_cancel (RatQ.ne_zero_of_pos (hw σ))] at hmul
    exact (CQ.normSq_eq_zero_iff _).mp hmul
  · intro hall σ _
    rw [hall σ]
    show (0 * 0 + 0 * 0) * RatQ.inv (w σ) = 0
    rw [RatQ.zero_mul, RatQ.zero_add, RatQ.zero_mul]

/-- Exact critical `β = 0` (`a = b`) bond rank-1 collapse theorem (Theorem 7.1b). -/
theorem bond_zero_beta_rank_one {L m : Nat} (a : RatQ) (w : Slice L → RatQ)
    (F : HalfPath L m → CQ) :
    bondMeasPairing (K_ising a a) w F F =
    CQ.ofRat (RatQ.pow a L * CQ.normSq (sumListC (allSlices L) (collapse (K_ising a a) w F))) := by
  rw [bondMeasPairing_eq_collapse (K_ising a a) w (K_ising_symm a a)]
  have h1 : sumListC (allSlices L) (fun σ => sumListC (allSlices L) (fun τ =>
      CQ.conj (collapse (K_ising a a) w F σ) * CQ.ofRat (K_ising a a σ τ) *
      collapse (K_ising a a) w F τ)) =
      CQ.ofRat (RatQ.pow a L) *
      (CQ.conj (sumListC (allSlices L) (collapse (K_ising a a) w F)) *
       sumListC (allSlices L) (collapse (K_ising a a) w F)) := by
    rw [sumListC_conj, sumListC_mul_right, sumListC_mul_left]
    apply sumListC_congr; intro σ _
    rw [sumListC_mul_left, sumListC_mul_left]
    apply sumListC_congr; intro τ _
    rw [K_ising_eq_const σ τ, CQ.mul_left_comm (CQ.ofRat (RatQ.pow a L)), CQ.mul_assoc]
  rw [h1, CQ.conj_mul_self, ← CQ.ofRat_mul_ofRat]

theorem chi_symm : {L : Nat} → (S σ : Slice L) → chi S σ = chi σ S
  | 0, .nil, .nil => rfl
  | _ + 1, .cons s S, .cons t σ => by simp only [chi, chi_symm S σ, Bool.and_comm]

/-- Exact strict-coupling (`b < a`, `0 < a + b`) bond null-space theorem (Theorem 7.1c). -/
theorem bond_null_strict_beta_iff {L m : Nat} {a b : RatQ}
    (hsum : 0 < a + b) (hgt : b < a) (w : Slice L → RatQ) (F : HalfPath L m → CQ) :
    bondMeasPairing (K_ising a b) w F F = 0 ↔ ∀ σ : Slice L, collapse (K_ising a b) w F σ = 0 := by
  rw [bondMeasPairing_eq_collapse (K_ising a b) w (K_ising_symm a b),
      complexQuad_eq (allSlices L) (K_ising a b) (K_ising_symm a b)]
  have hofRat0 : ∀ r : RatQ, CQ.ofRat r = 0 ↔ r = 0 := by
    intro r; constructor
    · intro h; exact congrArg CQ.re h
    · intro h; rw [h]; rfl
  rw [hofRat0]
  have hpsd := K_ising_psd_of_ge (L := L) (RatQ.le_of_lt hsum) (RatQ.le_of_lt hgt)
  rw [RatQ.add_eq_zero_iff_of_nonneg (hpsd _) (hpsd _)]
  have hreal_null : ∀ v : Slice L → RatQ,
      sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun τ =>
        K_ising a b σ τ * v σ * v τ)) = 0 ↔ ∀ σ, v σ = 0 := by
    intro v
    constructor
    · intro h0
      have h2pos : 0 < RatQ.pow 2 L := RatQ.pow_pos RatQ.two_pos L
      have hmul : RatQ.pow 2 L * sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun τ =>
          K_ising a b σ τ * v σ * v τ)) = 0 := by rw [h0, RatQ.mul_zero]
      rw [K_ising_quad_walsh_identity] at hmul
      have hallS := (sumListQ_eq_zero_iff (allSlices L) _ (fun S _ =>
        RatQ.mul_nonneg (RatQ.le_of_lt (lambdaS_pos hsum hgt S)) (RatQ.sq_nonneg _))).mp hmul
      have hhat0 : ∀ S, sumListQ (allSlices L) (fun σ => chi S σ * v σ) = 0 := by
        intro S
        have hS := hallS S (mem_allSlices S)
        cases RatQ.mul_eq_zero_iff.mp hS with
        | inl hl => exact absurd hl (RatQ.ne_zero_of_pos (lambdaS_pos hsum hgt S))
        | inr hsq => exact (RatQ.sq_eq_zero_iff _).mp hsq
      intro τ
      have hinv : RatQ.pow 2 L * v τ = 0 := by
        have hsum_walsh : sumListQ (allSlices L) (fun S =>
            chi S τ * sumListQ (allSlices L) (fun σ => chi S σ * v σ)) = 0 := by
          calc _ = sumListQ (allSlices L) (fun _ => 0) := by
                apply sumListQ_congr; intro S _; rw [hhat0 S, RatQ.mul_zero]
            _ = 0 := sumListQ_zero _
        have hreord : sumListQ (allSlices L) (fun S =>
            chi S τ * sumListQ (allSlices L) (fun σ => chi S σ * v σ)) =
            RatQ.pow 2 L * v τ := by
          calc sumListQ (allSlices L) (fun S =>
                  chi S τ * sumListQ (allSlices L) (fun σ => chi S σ * v σ))
              = sumListQ (allSlices L) (fun S => sumListQ (allSlices L) (fun σ =>
                  chi S τ * chi S σ * v σ)) := by
                  apply sumListQ_congr; intro S _; rw [sumListQ_mul_left]
                  apply sumListQ_congr; intro σ _; rw [RatQ.mul_assoc]
            _ = sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun S =>
                  chi τ S * chi σ S * v σ)) := by
                  rw [sumListQ_swap]
                  apply sumListQ_congr; intro σ _; apply sumListQ_congr; intro S _
                  rw [chi_symm S τ, chi_symm S σ]
            _ = sumListQ (allSlices L) (fun σ =>
                  (if τ = σ then RatQ.pow 2 L else 0) * v σ) := by
                  apply sumListQ_congr; intro σ _
                  rw [← sumListQ_mul_right, walsh_orthogonality τ σ]
            _ = RatQ.pow 2 L * v τ := by
                  have hdelta : ∀ (xs : List (Slice L)), τ ∈ xs → xs.Nodup →
                      sumListQ xs (fun σ => (if τ = σ then RatQ.pow 2 L else 0) * v σ) =
                      RatQ.pow 2 L * v τ := by
                    intro xs hm hnd
                    induction xs with
                    | nil => cases hm
                    | cons x xs ih =>
                      simp only [sumListQ]
                      have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
                      by_cases hxeq : τ = x
                      · subst hxeq
                        have hrest : sumListQ xs (fun σ => (if τ = σ then RatQ.pow 2 L else 0) * v σ) = 0 := by
                          calc _ = sumListQ xs (fun _ => 0) := by
                                apply sumListQ_congr; intro σ hσ
                                have hne : τ ≠ σ := fun he => hxnot (he ▸ hσ)
                                simp [hne, RatQ.zero_mul]
                            _ = 0 := sumListQ_zero xs
                        rw [hrest, RatQ.add_zero]; simp only [↓reduceIte]
                      · have hm' : τ ∈ xs := by
                          cases hm with
                          | head => exact absurd rfl hxeq
                          | tail _ h => exact h
                        simp only [hxeq, ↓reduceIte, RatQ.zero_mul, RatQ.zero_add]
                        exact ih hm' hnd'
                  exact hdelta (allSlices L) (mem_allSlices τ) (allSlices_nodup L)
        rw [← hreord]; exact hsum_walsh
      cases RatQ.mul_eq_zero_iff.mp hinv with
      | inl h2 => exact absurd h2 (RatQ.ne_zero_of_pos h2pos)
      | inr hv => exact hv
    · intro hall
      calc sumListQ (allSlices L) (fun σ => sumListQ (allSlices L) (fun τ =>
              K_ising a b σ τ * v σ * v τ))
          = sumListQ (allSlices L) (fun _ => 0) := by
              apply sumListQ_congr; intro σ _
              calc _ = sumListQ (allSlices L) (fun _ => 0) := by
                    apply sumListQ_congr; intro τ _; rw [hall σ, RatQ.mul_zero, RatQ.zero_mul]
                _ = 0 := sumListQ_zero _
        _ = 0 := sumListQ_zero _
  rw [hreal_null, hreal_null]
  constructor
  · rintro ⟨hre, him⟩ σ; exact CQ.ext (hre σ) (him σ)
  · intro hall; exact ⟨fun σ => by rw [hall σ]; rfl, fun σ => by rw [hall σ]; rfl⟩

/-- Self-adjointness of `transferOp` on `(C^(2^L), ⟨·,·⟩_{w⁻¹})` (Theorem 7.2). -/
theorem transferOp_selfAdjoint {L : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (hw : ∀ σ, 0 < w σ)
    (u v : Slice L → CQ) :
    ipW w (transferOp K w u) v = ipW w u (transferOp K w v) := by
  unfold ipW transferOp
  have hlhs : sumListC (allSlices L) (fun σ =>
      CQ.conj (CQ.ofRat (w σ) * sumListC (allSlices L) (fun τ => CQ.ofRat (K σ τ) * u τ)) *
      v σ * CQ.ofRat (RatQ.inv (w σ))) =
      sumListC (allSlices L) (fun σ => sumListC (allSlices L) (fun τ =>
        CQ.conj (u τ) * CQ.ofRat (K σ τ) * v σ)) := by
    apply sumListC_congr; intro σ _
    rw [CQ.conj_mul, CQ.conj_ofRat, sumListC_conj,
        CQ.mul_assoc (CQ.ofRat (w σ)), CQ.mul_comm (CQ.ofRat (w σ)),
        CQ.mul_assoc _ (CQ.ofRat (w σ)), ← CQ.ofRat_mul_ofRat,
        RatQ.mul_inv_cancel (RatQ.ne_zero_of_pos (hw σ)), CQ.ofRat_one, CQ.mul_one,
        sumListC_mul_right]
    apply sumListC_congr; intro τ _
    rw [CQ.conj_mul, CQ.conj_ofRat, CQ.mul_comm (CQ.ofRat (K σ τ))]
  have hrhs : sumListC (allSlices L) (fun σ =>
      CQ.conj (u σ) * (CQ.ofRat (w σ) * sumListC (allSlices L) (fun τ => CQ.ofRat (K σ τ) * v τ)) *
      CQ.ofRat (RatQ.inv (w σ))) =
      sumListC (allSlices L) (fun σ => sumListC (allSlices L) (fun τ =>
        CQ.conj (u σ) * CQ.ofRat (K σ τ) * v τ)) := by
    apply sumListC_congr; intro σ _
    rw [CQ.mul_left_comm (CQ.conj (u σ)) (CQ.ofRat (w σ)),
        CQ.mul_comm (CQ.ofRat (w σ)), CQ.mul_assoc _ (CQ.ofRat (w σ)),
        ← CQ.ofRat_mul_ofRat, RatQ.mul_inv_cancel (RatQ.ne_zero_of_pos (hw σ)),
        CQ.ofRat_one, CQ.mul_one, sumListC_mul_left]
    apply sumListC_congr; intro τ _
    rw [CQ.mul_assoc]
  rw [hlhs, hrhs, sumListC_swap]
  apply sumListC_congr; intro τ _; apply sumListC_congr; intro σ _
  rw [hsym σ τ]

/-- Shift-Transfer Intertwining Theorem (Theorem 7.3): `Φ_{m+1}(U F) = T̃ (Φ_m F)`. -/
theorem collapse_shift_eq_transfer {L m : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (F : HalfPath L m → CQ) (σ : Slice L) :
    collapse K w (shiftObs F) σ = transferOp K w (collapse K w F) σ := by
  unfold collapse shiftObs transferOp
  rw [sumListC_allPaths_snoc m, sumListC_mul_left]
  apply sumListC_congr; intro τ _
  rw [sumListC_mul_left, sumListC_mul_left]
  apply sumListC_congr; intro init _
  rw [Vec.init_snoc, gibbsW_snoc K w (Vec.snoc init τ) σ, Vec.last_snoc, hsym τ σ,
      CQ.ofRat_mul_ofRat, CQ.ofRat_mul_ofRat]
  let wi := CQ.ofRat (gibbsW K w (Vec.snoc init τ))
  let kst := CQ.ofRat (K σ τ)
  let ws := CQ.ofRat (w σ)
  let fi := F (Vec.snoc init τ)
  show wi * kst * ws * fi = ws * (kst * (wi * fi))
  rw [CQ.mul_comm (wi * kst) ws, CQ.mul_assoc ws (wi * kst) fi,
      CQ.mul_comm wi kst, CQ.mul_assoc kst wi fi]

/-- Unification Theorem: Bond pairing equals `⟨Φ_m F, T̃ (Φ_m G)⟩_{w⁻¹}` (Theorem 7.4a). -/
theorem bond_eq_ipW_transfer {L m : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (hw : ∀ σ, 0 < w σ) (F G : HalfPath L m → CQ) :
    bondMeasPairing K w F G = ipW w (collapse K w F) (transferOp K w (collapse K w G)) := by
  rw [bondMeasPairing_eq_collapse K w hsym]
  unfold ipW transferOp
  apply sumListC_congr; intro σ _
  rw [CQ.mul_left_comm (CQ.conj (collapse K w F σ)) (CQ.ofRat (w σ)),
      CQ.mul_comm (CQ.ofRat (w σ)), CQ.mul_assoc _ (CQ.ofRat (w σ)),
      ← CQ.ofRat_mul_ofRat, RatQ.mul_inv_cancel (RatQ.ne_zero_of_pos (hw σ)),
      CQ.ofRat_one, CQ.mul_one, sumListC_mul_left]
  apply sumListC_congr; intro τ _
  rw [CQ.mul_assoc]

/-- Unification Theorem: Shifted site pairing equals `⟨Φ_m F, T̃² (Φ_m G)⟩_{w⁻¹}` (Theorem 7.4b). -/
theorem site_shift_eq_ipW_transfer_sq {L m : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (hw : ∀ σ, 0 < w σ) (F G : HalfPath L m → CQ) :
    siteMeasPairing K w (shiftObs F) (shiftObs G) =
    ipW w (collapse K w F) (transferOp K w (transferOp K w (collapse K w G))) := by
  rw [siteMeasPairing_eq_collapse K w hsym hw]
  change ipW w (collapse K w (shiftObs F)) (collapse K w (shiftObs G)) = _
  have h1 : collapse K w (shiftObs F) = transferOp K w (collapse K w F) :=
    funext (collapse_shift_eq_transfer K w hsym F)
  have h2 : collapse K w (shiftObs G) = transferOp K w (collapse K w G) :=
    funext (collapse_shift_eq_transfer K w hsym G)
  rw [h1, h2, transferOp_selfAdjoint K w hsym hw]

/-- Osterwalder-Schrader Cauchy-Schwarz / Log-Convexity Inequality (Theorem 7.5). -/
theorem os_cauchy_schwarz {L m : Nat}
    (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (hw : ∀ σ, 0 < w σ) (F : HalfPath L m → CQ) :
    (bondMeasPairing K w F F).re * (bondMeasPairing K w F F).re ≤
    (siteMeasPairing K w F F).re * (siteMeasPairing K w (shiftObs F) (shiftObs F)).re := by
  let u := collapse K w F
  let v := transferOp K w u
  have hA_eq : (siteMeasPairing K w F F).re =
      sumListQ (allSlices L) (fun σ => CQ.normSq (u σ) / w σ) := by
    rw [siteMeasPairing_eq_collapse K w hsym hw]
    have hreal : sumListC (allSlices L) (fun σ =>
        CQ.conj (u σ) * u σ * CQ.ofRat (RatQ.inv (w σ))) =
        CQ.ofRat (sumListQ (allSlices L) (fun σ => CQ.normSq (u σ) / w σ)) := by
      rw [← sumListC_ofRat]; apply sumListC_congr; intro σ _
      rw [CQ.conj_mul_self, ← CQ.ofRat_mul_ofRat]; rfl
    change (sumListC (allSlices L) (fun σ => CQ.conj (u σ) * u σ * CQ.ofRat (RatQ.inv (w σ)))).re = _
    rw [hreal]; rfl
  have hC_eq : (siteMeasPairing K w (shiftObs F) (shiftObs F)).re =
      sumListQ (allSlices L) (fun σ => CQ.normSq (v σ) / w σ) := by
    rw [siteMeasPairing_eq_collapse K w hsym hw]
    have hc : ∀ σ, collapse K w (shiftObs F) σ = v σ := collapse_shift_eq_transfer K w hsym F
    have hreal : sumListC (allSlices L) (fun σ =>
        CQ.conj (collapse K w (shiftObs F) σ) * collapse K w (shiftObs F) σ * CQ.ofRat (RatQ.inv (w σ))) =
        CQ.ofRat (sumListQ (allSlices L) (fun σ => CQ.normSq (v σ) / w σ)) := by
      rw [← sumListC_ofRat]; apply sumListC_congr; intro σ _
      rw [hc σ, CQ.conj_mul_self, ← CQ.ofRat_mul_ofRat]; rfl
    rw [hreal]; rfl
  have hB_eq : (bondMeasPairing K w F F).re =
      sumListQ (allSlices L) (fun σ => ((u σ).re * (v σ).re + (u σ).im * (v σ).im) / w σ) := by
    rw [bond_eq_ipW_transfer K w hsym hw]
    unfold ipW
    rw [sumListC_re]
    apply sumListQ_congr; intro σ _
    show (((u σ).re * (v σ).re - (-(u σ).im) * (v σ).im) * RatQ.inv (w σ) -
          ((u σ).re * (v σ).im + (-(u σ).im) * (v σ).re) * 0) =
         ((u σ).re * (v σ).re + (u σ).im * (v σ).im) * RatQ.inv (w σ)
    rw [RatQ.mul_zero, RatQ.sub_eq_add_neg _ 0, RatQ.neg_zero, RatQ.add_zero,
        RatQ.neg_mul, RatQ.sub_eq_add_neg, RatQ.neg_neg]
  have hA_nn : 0 ≤ (siteMeasPairing K w F F).re := by
    rw [hA_eq]; apply sumListQ_nonneg; intro σ _
    exact RatQ.div_nonneg (CQ.normSq_nonneg _) (hw σ)
  apply RatQ.disc_nonneg_cauchy hA_nn
  intro t
  rw [hA_eq, hB_eq, hC_eq]
  have hquad : sumListQ (allSlices L) (fun σ => CQ.normSq (u σ) / w σ) * (t * t) +
      (2 * sumListQ (allSlices L) (fun σ => ((u σ).re * (v σ).re + (u σ).im * (v σ).im) / w σ)) * t +
      sumListQ (allSlices L) (fun σ => CQ.normSq (v σ) / w σ) =
      sumListQ (allSlices L) (fun σ =>
        ((t * (u σ).re + (v σ).re) * (t * (u σ).re + (v σ).re) +
         (t * (u σ).im + (v σ).im) * (t * (u σ).im + (v σ).im)) / w σ) := by
    rw [sumListQ_mul_right, sumListQ_mul_left, sumListQ_mul_right,
        ← sumListQ_add, ← sumListQ_add]
    apply sumListQ_congr; intro σ _
    let ur := (u σ).re; let ui := (u σ).im
    let vr := (v σ).re; let vi := (v σ).im
    let iw := RatQ.inv (w σ)
    show (ur * ur + ui * ui) * iw * (t * t) + 2 * ((ur * vr + ui * vi) * iw) * t +
         (vr * vr + vi * vi) * iw =
         ((t * ur + vr) * (t * ur + vr) + (t * ui + vi) * (t * ui + vi)) * iw
    have expand_sq : ∀ x y : RatQ, (t * x + y) * (t * x + y) =
        x * x * (t * t) + 2 * (x * y) * t + y * y := by
      intro x y
      rw [RatQ.right_distrib, RatQ.left_distrib, RatQ.left_distrib,
          RatQ.two_eq_one_add_one, RatQ.right_distrib, RatQ.one_mul,
          RatQ.right_distrib]
      have p1 : t * x * (t * x) = x * x * (t * t) := by
        rw [RatQ.mul_assoc t x, RatQ.mul_left_comm x t x, ← RatQ.mul_assoc t t,
            RatQ.mul_comm (t * t)]
      have p2 : t * x * y = x * y * t := by
        rw [RatQ.mul_comm t x, RatQ.mul_assoc x t y, RatQ.mul_comm t y, ← RatQ.mul_assoc]
      have p3 : y * (t * x) = x * y * t := by
        rw [RatQ.mul_comm y (t * x), p2]
      rw [p1, p2, p3, RatQ.add_assoc (x * x * (t * t)),
          ← RatQ.add_assoc (x * y * t) (x * y * t), RatQ.add_assoc (x * x * (t * t))]
    rw [expand_sq ur vr, expand_sq ui vi]
    have hfactor : ∀ a1 a2 a3 : RatQ, a1 * iw + a2 * iw + a3 * iw = (a1 + a2 + a3) * iw := by
      intro a1 a2 a3; rw [RatQ.right_distrib, RatQ.right_distrib]
    have hrew1 : (ur * ur + ui * ui) * iw * (t * t) = ((ur * ur + ui * ui) * (t * t)) * iw := by
      rw [RatQ.mul_assoc, RatQ.mul_comm iw (t * t), ← RatQ.mul_assoc]
    have hrew2 : 2 * ((ur * vr + ui * vi) * iw) * t = (2 * (ur * vr + ui * vi) * t) * iw := by
      rw [← RatQ.mul_assoc 2, RatQ.mul_assoc (2 * (ur * vr + ui * vi)) iw t,
          RatQ.mul_comm iw t, ← RatQ.mul_assoc]
    rw [hrew1, hrew2, hfactor]
    congr 1
    rw [RatQ.right_distrib (ur * ur), RatQ.left_distrib 2, RatQ.right_distrib (2 * (ur * vr))]
    let A1 := ur * ur * (t * t); let A2 := ui * ui * (t * t)
    let B1 := 2 * (ur * vr) * t; let B2 := 2 * (ui * vi) * t
    let C1 := vr * vr; let C2 := vi * vi
    show A1 + A2 + (B1 + B2) + (C1 + C2) = (A1 + B1 + C1) + (A2 + B2 + C2)
    rw [RatQ.add_assoc A1 A2, ← RatQ.add_assoc A2 B1 B2, RatQ.add_comm A2 B1,
        RatQ.add_assoc B1 A2 B2, ← RatQ.add_assoc A1 B1 (A2 + B2),
        RatQ.add_assoc (A1 + B1) (A2 + B2) (C1 + C2),
        ← RatQ.add_assoc (A2 + B2) C1 C2, RatQ.add_comm (A2 + B2) C1,
        RatQ.add_assoc C1 (A2 + B2) C2, ← RatQ.add_assoc (A1 + B1) C1]
  rw [hquad]
  apply sumListQ_nonneg; intro σ _
  exact RatQ.div_nonneg (RatQ.add_nonneg (RatQ.sq_nonneg _) (RatQ.sq_nonneg _)) (hw σ)

/-! ## Section 8: Open vs. Periodic Temporal Boundaries (Two-Boundary `K ⊗ K` Collapse) -/

def gibbsWPer {L : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    {N : Nat} (X : Path L N) : RatQ :=
  gibbsW K w X * K (Vec.last0 (zeroSlice L) X) (Vec.head0 (zeroSlice L) X)

/-- Periodic bond weight factorization (Lemma 8.1). -/
theorem gibbsWPer_joinBond {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (a b : HalfPath L m) :
    gibbsWPer K w (joinBond a b) =
    gibbsW K w a * K (Vec.last a) (Vec.last b) * K (Vec.head a) (Vec.head b) * gibbsW K w b := by
  unfold gibbsWPer joinBond
  rw [gibbsW_prepend K w a (Vec.reverse b), Vec.head_reverse, gibbsW_reverse K w hsym b,
      Vec.last0_prepend, Vec.last_reverse, Vec.head0_prepend, hsym (Vec.head b) (Vec.head a)]
  rw [RatQ.mul_assoc (gibbsW K w a * K (Vec.last a) (Vec.last b)),
      RatQ.mul_comm (gibbsW K w b) (K (Vec.head a) (Vec.head b)),
      ← RatQ.mul_assoc]

/-- Explicit counterexample proving single-boundary factorization fails under periodic temporal
    boundary conditions at `L = 1, m = 1, w ≡ 1, a = 2, b = 1` (Proposition 8.2). -/
theorem periodic_breaks_single_bond_factorization :
    let K := K_ising (L := 1) 2 1
    let w : Slice 1 → RatQ := fun _ => 1
    let s0 : Slice 1 := .cons false .nil
    let halfA : HalfPath 1 1 := .cons s0 (.cons s0 .nil)
    gibbsWPer K w (joinBond halfA halfA) ≠
    gibbsW K w halfA * K (Vec.last halfA) (Vec.last halfA) * gibbsW K w halfA := by
  intro K w s0 halfA heq
  rw [gibbsWPer_joinBond K w (K_ising_symm 2 1)] at heq
  have hA : gibbsW K w halfA = 2 := by
    simp [halfA, gibbsW, K, K_ising, w, s0, RatQ.one_mul, RatQ.mul_one]
  have hK0 : K (Vec.last halfA) (Vec.last halfA) = 2 := by
    simp [halfA, Vec.last, K, K_ising, s0, RatQ.mul_one]
  have hH0 : K (Vec.head halfA) (Vec.head halfA) = 2 := by
    simp [halfA, Vec.head, K, K_ising, s0, RatQ.mul_one]
  rw [hA, hK0, hH0] at heq
  have hq : ((2 * 2 * 2 * 2 : Int) * (1 * 1 * 1)) = (2 * 2 * 2 : Int) * (1 * 1 * 1 * 1) := by
    exact Quotient.exact heq
  omega

def collapseTwoBdry {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (F : HalfPath L (m + 1) → CQ) (σ0 σm : Slice L) : CQ :=
  sumListC (allPaths L m) (fun mid =>
    CQ.ofRat (gibbsW K w (.cons σ0 (Vec.snoc mid σm))) * F (.cons σ0 (Vec.snoc mid σm)))

def bondPerPairing {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (F G : HalfPath L (m + 1) → CQ) : CQ :=
  sumListC (allPaths L ((m + 2) + (m + 2))) (fun X =>
    CQ.conj (F (pastBond X)) * G (revBond X) * CQ.ofRat (gibbsWPer K w X))

/-- Periodic two-boundary bond collapse theorem (Theorem 8.3). -/
theorem bondPerPairing_eq_twoBdry {L m : Nat} (K : Slice L → Slice L → RatQ) (w : Slice L → RatQ)
    (hsym : ∀ σ τ, K σ τ = K τ σ) (F G : HalfPath L (m + 1) → CQ) :
    bondPerPairing K w F G =
    sumListC (allSlices L) (fun σ0 => sumListC (allSlices L) (fun σm =>
      sumListC (allSlices L) (fun τ0 => sumListC (allSlices L) (fun τm =>
        CQ.conj (collapseTwoBdry K w F σ0 σm) *
        CQ.ofRat (K σ0 τ0 * K σm τm) *
        collapseTwoBdry K w G τ0 τm)))) := by
  unfold bondPerPairing
  rw [allPaths_length_prepend (m + 2) (m + 2)]
  have hrev : sumListC (allPaths L (m + 2)) (fun a => sumListC (allPaths L (m + 2)) (fun b =>
      CQ.conj (F (pastBond (Vec.prepend a b))) * G (revBond (Vec.prepend a b)) *
      CQ.ofRat (gibbsWPer K w (Vec.prepend a b)))) =
      sumListC (allPaths L (m + 2)) (fun a => sumListC (allPaths L (m + 2)) (fun b =>
        CQ.conj (F a) * G b *
        CQ.ofRat (gibbsW K w a * K (Vec.last a) (Vec.last b) * K (Vec.head a) (Vec.head b) * gibbsW K w b))) := by
    apply sumListC_congr; intro a _
    rw [← sumListC_allPaths_reverse (m + 2)]
    apply sumListC_congr; intro b _
    have hjb : Vec.prepend a (Vec.reverse b) = joinBond a b := rfl
    rw [hjb, pastBond_joinBond, revBond_joinBond, gibbsWPer_joinBond K w hsym a b]
  rw [hrev]
  change sumListC ((allSlices L).flatMap (fun σ0 => (allPaths L (m + 1)).map (Vec.cons σ0))) _ = _
  rw [sumListC_flatMap]
  apply sumListC_congr; intro σ0 _
  rw [sumListC_map, sumListC_allPaths_snoc m]
  apply sumListC_congr; intro σm _
  have hmidA : sumListC (allPaths L m) (fun midA =>
      sumListC (allPaths L (m + 2)) (fun b =>
        CQ.conj (F (.cons σ0 (Vec.snoc midA σm))) * G b *
        CQ.ofRat (gibbsW K w (.cons σ0 (Vec.snoc midA σm)) *
          K (Vec.last (.cons σ0 (Vec.snoc midA σm))) (Vec.last b) *
          K (Vec.head (.cons σ0 (Vec.snoc midA σm))) (Vec.head b) *
          gibbsW K w b))) =
      sumListC (allPaths L m) (fun midA =>
        sumListC (allSlices L) (fun τ0 => sumListC (allSlices L) (fun τm =>
          sumListC (allPaths L m) (fun midB =>
            CQ.conj (CQ.ofRat (gibbsW K w (.cons σ0 (Vec.snoc midA σm))) * F (.cons σ0 (Vec.snoc midA σm))) *
            CQ.ofRat (K σ0 τ0 * K σm τm) *
            (CQ.ofRat (gibbsW K w (.cons τ0 (Vec.snoc midB τm))) * G (.cons τ0 (Vec.snoc midB τm))))))) := by
    apply sumListC_congr; intro midA _
    change sumListC ((allSlices L).flatMap (fun τ0 => (allPaths L (m + 1)).map (Vec.cons τ0))) _ = _
    rw [sumListC_flatMap]
    apply sumListC_congr; intro τ0 _
    rw [sumListC_map, sumListC_allPaths_snoc m]
    apply sumListC_congr; intro τm _; apply sumListC_congr; intro midB _
    simp only [Vec.last, Vec.head, Vec.last_snoc]
    rw [CQ.conj_mul, CQ.conj_ofRat, CQ.ofRat_mul_ofRat, CQ.ofRat_mul_ofRat,
        CQ.ofRat_mul_ofRat, CQ.ofRat_mul_ofRat]
    let wa := CQ.ofRat (gibbsW K w (.cons σ0 (Vec.snoc midA σm)))
    let wb := CQ.ofRat (gibbsW K w (.cons τ0 (Vec.snoc midB τm)))
    let k0 := CQ.ofRat (K σ0 τ0); let km := CQ.ofRat (K σm τm)
    let fa := CQ.conj (F (.cons σ0 (Vec.snoc midA σm)))
    let gb := G (.cons τ0 (Vec.snoc midB τm))
    show fa * gb * (wa * km * k0 * wb) = wa * fa * (k0 * km) * (wb * gb)
    calc fa * gb * (wa * km * k0 * wb)
        = fa * (gb * ((wa * (k0 * km)) * wb)) := by
            rw [CQ.mul_assoc fa gb, CQ.mul_assoc wa km k0, CQ.mul_comm km k0]
      _ = fa * ((wa * (k0 * km)) * (wb * gb)) := by
            congr 1; rw [CQ.mul_comm gb, CQ.mul_assoc (wa * (k0 * km)) wb gb]
      _ = wa * fa * (k0 * km) * (wb * gb) := by
            rw [← CQ.mul_assoc fa (wa * (k0 * km)), ← CQ.mul_assoc fa wa (k0 * km),
                CQ.mul_comm fa wa]
  rw [hmidA, sumListC_swap]
  apply sumListC_congr; intro τ0 _
  rw [sumListC_swap]
  apply sumListC_congr; intro τm _
  unfold collapseTwoBdry
  rw [sumListC_conj, sumListC_mul_right, sumListC_mul_right]
  apply sumListC_congr; intro midA _
  rw [sumListC_mul_left]

/-- Exact periodic bond reflection positivity for `β ≥ 0` (Corollary 8.4). -/
theorem bondPerPairing_psd {L m : Nat} {a b : RatQ}
    (hsum : 0 ≤ a + b) (hge : b ≤ a) (w : Slice L → RatQ) (F : HalfPath L (m + 1) → CQ) :
    (bondPerPairing (K_ising a b) w F F).im = 0 ∧
    0 ≤ (bondPerPairing (K_ising a b) w F F).re := by
  rw [bondPerPairing_eq_twoBdry (K_ising a b) w (K_ising_symm a b)]
  let pairs : List (Slice L × Slice L) :=
    (allSlices L).flatMap (fun σ0 => (allSlices L).map (fun σm => (σ0, σm)))
  let K2 : (Slice L × Slice L) → (Slice L × Slice L) → RatQ :=
    fun p q => K_ising a b p.1 q.1 * K_ising a b p.2 q.2
  let z : (Slice L × Slice L) → CQ :=
    fun p => collapseTwoBdry (K_ising a b) w F p.1 p.2
  have heq : sumListC (allSlices L) (fun σ0 => sumListC (allSlices L) (fun σm =>
      sumListC (allSlices L) (fun τ0 => sumListC (allSlices L) (fun τm =>
        CQ.conj (collapseTwoBdry (K_ising a b) w F σ0 σm) *
        CQ.ofRat (K_ising a b σ0 τ0 * K_ising a b σm τm) *
        collapseTwoBdry (K_ising a b) w F τ0 τm)))) =
      sumListC pairs (fun p => sumListC pairs (fun q =>
        CQ.conj (z p) * CQ.ofRat (K2 p q) * z q)) := by
    simp only [pairs, sumListC_flatMap, sumListC_map]
    rfl
  rw [heq]
  have hK2sym : ∀ p q, K2 p q = K2 q p := fun p q => by
    simp only [K2, K_ising_symm a b p.1 q.1, K_ising_symm a b p.2 q.2]
  have hK2psd : ∀ v : (Slice L × Slice L) → RatQ,
      0 ≤ sumListQ pairs (fun p => sumListQ pairs (fun q => K2 p q * v p * v q)) := by
    intro v
    have h2pos : 0 < RatQ.pow 2 L * RatQ.pow 2 L :=
      RatQ.mul_pos (RatQ.pow_pos RatQ.two_pos L) (RatQ.pow_pos RatQ.two_pos L)
    apply RatQ.le_of_pos_mul_le_pos_mul h2pos
    rw [RatQ.mul_zero, sumListQ_mul_left]
    have hdecomp : ∀ p q, (RatQ.pow 2 L * RatQ.pow 2 L) * K2 p q =
        sumListQ pairs (fun S =>
          (lambdaS a b S.1 * lambdaS a b S.2) * (chi S.1 p.1 * chi S.2 p.2) *
          (chi S.1 q.1 * chi S.2 q.2)) := by
      intro p q
      have h1 : (RatQ.pow 2 L * RatQ.pow 2 L) * K2 p q =
          (RatQ.pow 2 L * K_ising a b p.1 q.1) * (RatQ.pow 2 L * K_ising a b p.2 q.2) := by
        simp only [K2]
        rw [RatQ.mul_assoc, RatQ.mul_left_comm (RatQ.pow 2 L) (K_ising a b p.1 q.1),
            ← RatQ.mul_assoc]
      rw [h1, K_ising_walsh_decomp a b p.1 q.1, K_ising_walsh_decomp a b p.2 q.2]
      simp only [pairs, sumListQ_flatMap, sumListQ_map]
      rw [sumListQ_mul_right]
      apply sumListQ_congr; intro S1 _
      rw [sumListQ_mul_left]
      apply sumListQ_congr; intro S2 _
      let l1 := lambdaS a b S1; let l2 := lambdaS a b S2
      let a1 := chi S1 p.1; let b1 := chi S1 q.1
      let a2 := chi S2 p.2; let b2 := chi S2 q.2
      show l1 * a1 * b1 * (l2 * a2 * b2) = l1 * l2 * (a1 * a2) * (b1 * b2)
      calc l1 * a1 * b1 * (l2 * a2 * b2)
          = (l1 * a1) * ((l2 * a2) * (b1 * b2)) := by
              rw [RatQ.mul_assoc (l1 * a1) b1, RatQ.mul_left_comm b1 (l2 * a2) b2]
        _ = l1 * l2 * (a1 * a2) * (b1 * b2) := by
              rw [← RatQ.mul_assoc (l1 * a1) (l2 * a2), RatQ.mul_assoc l1 a1 (l2 * a2),
                  RatQ.mul_left_comm a1 l2 a2, ← RatQ.mul_assoc l1 l2 (a1 * a2)]
    have hrew : sumListQ pairs (fun p =>
        (RatQ.pow 2 L * RatQ.pow 2 L) * sumListQ pairs (fun q => K2 p q * v p * v q)) =
        sumListQ pairs (fun S =>
          (lambdaS a b S.1 * lambdaS a b S.2) *
          (sumListQ pairs (fun p => (chi S.1 p.1 * chi S.2 p.2) * v p) *
           sumListQ pairs (fun q => (chi S.1 q.1 * chi S.2 q.2) * v q))) := by
      calc sumListQ pairs (fun p =>
              (RatQ.pow 2 L * RatQ.pow 2 L) * sumListQ pairs (fun q => K2 p q * v p * v q))
          = sumListQ pairs (fun p => sumListQ pairs (fun q =>
              ((RatQ.pow 2 L * RatQ.pow 2 L) * K2 p q) * (v p * v q))) := by
              apply sumListQ_congr; intro p _; rw [sumListQ_mul_left]
              apply sumListQ_congr; intro q _
              rw [RatQ.mul_assoc (RatQ.pow 2 L * RatQ.pow 2 L), RatQ.mul_assoc (K2 p q)]
        _ = sumListQ pairs (fun p => sumListQ pairs (fun q =>
              sumListQ pairs (fun S =>
                (lambdaS a b S.1 * lambdaS a b S.2) * (chi S.1 p.1 * chi S.2 p.2) *
                (chi S.1 q.1 * chi S.2 q.2) * (v p * v q)))) := by
              apply sumListQ_congr; intro p _; apply sumListQ_congr; intro q _
              rw [hdecomp p q, sumListQ_mul_right]
        _ = sumListQ pairs (fun S => sumListQ pairs (fun p => sumListQ pairs (fun q =>
              (lambdaS a b S.1 * lambdaS a b S.2) * (chi S.1 p.1 * chi S.2 p.2) *
              (chi S.1 q.1 * chi S.2 q.2) * (v p * v q)))) := by
              have hs1 : ∀ p ∈ pairs, sumListQ pairs (fun q => sumListQ pairs (fun S =>
                  (lambdaS a b S.1 * lambdaS a b S.2) * (chi S.1 p.1 * chi S.2 p.2) *
                  (chi S.1 q.1 * chi S.2 q.2) * (v p * v q))) =
                  sumListQ pairs (fun S => sumListQ pairs (fun q =>
                    (lambdaS a b S.1 * lambdaS a b S.2) * (chi S.1 p.1 * chi S.2 p.2) *
                    (chi S.1 q.1 * chi S.2 q.2) * (v p * v q))) :=
                fun p _ => sumListQ_swap pairs pairs _
              rw [sumListQ_congr hs1, sumListQ_swap]
        _ = _ := by
              apply sumListQ_congr; intro S _
              rw [sumListQ_mul_right, sumListQ_mul_left]
              apply sumListQ_congr; intro p _
              rw [sumListQ_mul_left, sumListQ_mul_left]
              apply sumListQ_congr; intro q _
              let ls := lambdaS a b S.1 * lambdaS a b S.2
              let cp := chi S.1 p.1 * chi S.2 p.2
              let cq := chi S.1 q.1 * chi S.2 q.2
              show ls * cp * cq * (v p * v q) = ls * (cp * v p * (cq * v q))
              rw [RatQ.mul_assoc ls cp cq, RatQ.mul_assoc ls (cp * cq),
                  RatQ.mul_assoc cp cq, RatQ.mul_left_comm cq (v p),
                  ← RatQ.mul_assoc cp (v p)]
    rw [hrew]
    apply sumListQ_nonneg; intro S _
    exact RatQ.mul_nonneg
      (RatQ.mul_nonneg (lambdaS_nonneg hsum hge S.1) (lambdaS_nonneg hsum hge S.2))
      (RatQ.sq_nonneg _)
  exact complexQuad_psd pairs K2 hK2sym hK2psd z

end Z2ReflectionCollapse
