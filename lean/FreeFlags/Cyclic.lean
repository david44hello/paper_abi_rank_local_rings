-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

/-!
# The induced summands in Lemma 3.1

Use the signed rotations to identify all the members of a free orbit with
its representative M. In these coordinates the cyclic action shifts the
index, and the internal differential acts on values. The splitting below
uses a cut between the last and first coordinates. It works for every
positive orbit size, without dividing by that size.
-/

namespace FreeFlags.Cyclic

open scoped Fin.CommRing

variable (R : Type*) [CommRing R] (p : ℕ) [NeZero p]
variable (M : Type*) [AddCommGroup M] [Module R M]

/-- Pullback by translation by one on the orbit. -/
def rotation : Module.End R (Fin p → M) where
  toFun x i := x (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def difference : Module.End R (Fin p → M) := 1 - rotation R p M

/-- Augmentation followed by inclusion of the constant functions. -/
def norm : Module.End R (Fin p → M) where
  toFun x _ := ∑ i, x i
  map_add' x y := by funext i; simp [Finset.sum_add_distrib]
  map_smul' a x := by funext i; simp [Finset.smul_sum]

/-- Negative partial sums solve the difference equation for inputs with
zero augmentation. The value at coordinate zero is fixed to be zero. -/
def primitive : Module.End R (Fin p → M) where
  toFun x i := -(∑ j ∈ Finset.range i.val, x (j : Fin p))
  map_add' x y := by funext i; simp [Finset.sum_add_distrib, add_comm]
  map_smul' a x := by funext i; simp [Finset.smul_sum]

/-- Send the value at zero to the last coordinate and clear the others. -/
def lastSlot : Module.End R (Fin p → M) where
  toFun x i := if i = -1 then x 0 else 0
  map_add' x y := by funext i; by_cases h : i = -1 <;> simp [h]
  map_smul' a x := by funext i; by_cases h : i = -1 <;> simp [h]

variable {M}

theorem rotation_pow_apply (n : ℕ) (x : Fin p → M) (i : Fin p) :
    (rotation R p M ^ n) x i = x (i + (n : Fin p)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    change x (i + (n : Fin p) + 1) = _
    rw [Nat.cast_succ, add_assoc]

variable (M)

theorem rotation_period : rotation R p M ^ p = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  simp [rotation_pow_apply]

theorem norm_eq_sum : norm R p M = ∑ j ∈ Finset.range p, rotation R p M ^ j := by
  apply LinearMap.ext
  intro x
  funext i
  rw [LinearMap.sum_apply, Finset.sum_apply]
  simp only [rotation_pow_apply, Finset.sum_range, Fin.cast_val_eq_self]
  exact (Equiv.sum_comp (Equiv.addLeft i) x).symm

theorem difference_norm : difference R p M * norm R p M = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  exact sub_self (∑ j, x j)

theorem norm_difference : norm R p M * difference R p M = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j, (x j - x (j + 1))) = 0
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : Fin p)) x).symm

/-- Telescoping recovers the input up to its constant term. -/
theorem norm_lastSlot_add_primitive_difference :
    norm R p M * lastSlot R p M + primitive R p M * difference R p M = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j : Fin p, if j = -1 then x 0 else 0) +
    -(∑ j ∈ Finset.range i.val, (x (j : Fin p) - x ((j : Fin p) + 1))) = x i
  have ht := Finset.sum_range_sub' (fun j : ℕ => x (j : Fin p)) i.val
  simp only [Nat.cast_succ, Fin.cast_val_eq_self, Nat.cast_zero] at ht
  rw [ht]
  simp

/-- The missing augmentation occurs exactly where the index wraps around. -/
theorem difference_primitive_add_lastSlot_norm :
    difference R p M * primitive R p M + lastSlot R p M * norm R p M = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  change -(∑ j ∈ Finset.range i.val, x (j : Fin p)) -
    -(∑ j ∈ Finset.range (i + 1).val, x (j : Fin p)) +
    (if i = -1 then ∑ j, x j else 0) = x i
  have step : ((i.val + 1 : ℕ) : Fin p) = i + 1 := by simp
  by_cases h : i.val + 1 = p
  · have hz : i + 1 = 0 := by rw [← step, h, Fin.natCast_self]
    have hi : i = -1 := eq_neg_of_add_eq_zero_left hz
    have hs := Finset.sum_range (n := p) (fun j : ℕ => x (j : Fin p))
    simp only [Fin.cast_val_eq_self] at hs
    rw [hz, ite_eq_left hi, ← hs, ← congrArg Finset.range h, Finset.sum_range_succ]
    simp
  · have hv : (i + 1).val = i.val + 1 := by
      rw [← step, Fin.val_cast_of_lt (lt_of_le_of_ne i.isLt h)]
    have hi : i ≠ -1 := by
      intro he
      rw [he, neg_add_cancel, Fin.val_zero] at hv
      exact Nat.succ_ne_zero _ hv.symm
    rw [ite_eq_right hi, hv, Finset.sum_range_succ, Fin.cast_val_eq_self]
    abel

/-- Two copies of the induced summand, one for each resolution row. -/
abbrev Rows (p : ℕ) (M : Type*) := (Fin p → M) × (Fin p → M)

/-- The difference sends the first row to the second. The norm sends
the second row back to the first. -/
def horizontal : Module.End R (Rows p M) :=
  ((norm R p M).comp (LinearMap.snd R _ _)).prod
    ((difference R p M).comp (LinearMap.fst R _ _))

/-- The homotopy sends (x, y) to the negative partial sums of y in the
first row and the value x 0 placed in the last slot of the second row. -/
def homotopy : Module.End R (Rows p M) :=
  ((primitive R p M).comp (LinearMap.snd R _ _)).prod
    ((lastSlot R p M).comp (LinearMap.fst R _ _))

theorem horizontal_square : horizontal R p M * horizontal R p M = 0 := by
  apply LinearMap.ext
  intro x
  exact Prod.ext (DFunLike.congr_fun (norm_difference R p M) x.1)
    (DFunLike.congr_fun (difference_norm R p M) x.2)

theorem horizontal_contraction :
    horizontal R p M * homotopy R p M + homotopy R p M * horizontal R p M = 1 := by
  apply LinearMap.ext
  intro x
  exact Prod.ext (DFunLike.congr_fun (norm_lastSlot_add_primitive_difference R p M) x.1)
    (DFunLike.congr_fun (difference_primitive_add_lastSlot_norm R p M) x.2)

/-! ### Totalization

Write e for the internal degree sign. In both the differential and its
homotopy the horizontal term carries e. Two horizontal terms lose both
signs, while the mixed terms with the internal differential cancel.
-/

section Signs

variable {A : Type*} [Ring A] {d e a b : A}

private theorem signed_product (he : e * e = 1) (ha : a * e = e * a) (b : A) :
    e * a * (e * b) = a * b := by
  rw [← mul_assoc, mul_assoc e a e, ha, ← mul_assoc e e a, he, one_mul]

private theorem mixed_cancel (hde : d * e = -(e * d)) (hb : b * d = d * b) :
    d * (e * b) + e * b * d = 0 := by
  rw [← mul_assoc, hde, neg_mul, mul_assoc, mul_assoc e b d, hb, neg_add_cancel]

private theorem signed_square (hd : d * d = 0) (he : e * e = 1)
    (hde : d * e = -(e * d)) (hae : a * e = e * a) (had : a * d = d * a)
    (ha : a * a = 0) : (d + e * a) * (d + e * a) = 0 := by
  rw [add_mul, mul_add, mul_add, hd, signed_product he hae, ha, zero_add, add_zero,
    mixed_cancel hde had]

private theorem signed_contraction (he : e * e = 1) (hde : d * e = -(e * d))
    (hae : a * e = e * a) (hbe : b * e = e * b) (hbd : b * d = d * b)
    (hab : a * b + b * a = 1) :
    (d + e * a) * (e * b) + e * b * (d + e * a) = 1 := by
  rw [add_mul, mul_add, signed_product he hae, signed_product he hbe,
    add_add_add_comm, mixed_cancel hde hbd, zero_add, hab]

end Signs

/-- Apply an endomorphism of the representative independently at each
coordinate in each row. -/
def onRows : Module.End R M →+* Module.End R (Rows p M) where
  toFun f := (f.compLeft (Fin p)).prodMap (f.compLeft (Fin p))
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {R M}

theorem horizontal_onRows (f : Module.End R M) :
    horizontal R p M * onRows R p M f = onRows R p M f * horizontal R p M := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · funext i
    exact (map_sum f x.2 Finset.univ).symm
  · funext i
    exact (map_sub f (x.1 i) (x.1 (i + 1))).symm

theorem lastSlot_compLeft (f : Module.End R M) :
    lastSlot R p M * f.compLeft (Fin p) = f.compLeft (Fin p) * lastSlot R p M := by
  apply LinearMap.ext
  intro x
  funext i
  change (if i = -1 then f (x 0) else 0) = f (if i = -1 then x 0 else 0)
  split <;> simp

theorem homotopy_onRows (f : Module.End R M) :
    homotopy R p M * onRows R p M f = onRows R p M f * homotopy R p M := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · funext i
    change -(∑ j ∈ Finset.range i.val, f (x.2 (j : Fin p))) =
      f (-(∑ j ∈ Finset.range i.val, x.2 (j : Fin p)))
    rw [map_neg, map_sum]
  · exact DFunLike.congr_fun (lastSlot_compLeft p f) x.1

/-- The differential on the two resolution rows. Here d is the internal
differential and ε acts as (-1)^i on internal degree i. -/
def total (d ε : Module.End R M) : Module.End R (Rows p M) :=
  onRows R p M d + onRows R p M ε * horizontal R p M

/-- Give the contracting homotopy the same sign as the horizontal map. -/
def totalHomotopy (ε : Module.End R M) : Module.End R (Rows p M) :=
  onRows R p M ε * homotopy R p M

theorem total_square (d ε : Module.End R M) (hd : d * d = 0)
    (hε : ε * ε = 1) (hdε : d * ε = -(ε * d)) :
    total p d ε * total p d ε = 0 := by
  apply signed_square _ _ _ (horizontal_onRows p ε) (horizontal_onRows p d)
    (horizontal_square R p M)
  · rw [← map_mul, hd, map_zero]
  · rw [← map_mul, hε, map_one]
  · rw [← map_mul, hdε, map_neg, map_mul]

/-- The signed splitting contracts the total differential. The homotopy
identity itself needs only the parity rule on d. -/
theorem total_contraction (d ε : Module.End R M)
    (hε : ε * ε = 1) (hdε : d * ε = -(ε * d)) :
    total p d ε * totalHomotopy p ε + totalHomotopy p ε * total p d ε = 1 := by
  apply signed_contraction _ _ (horizontal_onRows p ε) (homotopy_onRows p ε)
    (homotopy_onRows p d) (horizontal_contraction R p M)
  · rw [← map_mul, hε, map_one]
  · rw [← map_mul, hdε, map_neg, map_mul]

/-! ### One resolution row in characteristic two -/

variable (R M)

/-- The one-row horizontal differential at two. -/
def single : Module.End R (Fin 2 → M) := 1 + rotation R 2 M

theorem norm_two : norm R 2 M = single R M := by
  rw [norm_eq_sum]
  simp [Finset.sum_range_succ, single]

variable [CharP R 2]

private theorem neg_in_char_two {N : Type*} [AddCommGroup N] [Module R N] (x : N) :
    -x = x := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul R x, CharTwo.two_eq_zero, zero_smul]

theorem difference_two : difference R 2 M = single R M := by
  rw [difference, sub_eq_add_neg, neg_in_char_two R, single]

/-- In characteristic two the two homotopy maps agree on a two-element
orbit. Both send (x₀, x₁) to (0, x₀). -/
theorem primitive_two : primitive R 2 M = lastSlot R 2 M := by
  apply LinearMap.ext
  intro x
  funext i
  change -(∑ j ∈ Finset.range i.val, x (j : Fin 2)) = if i = -1 then x 0 else 0
  rw [neg_in_char_two R, show (-1 : Fin 2) = 1 by decide]
  fin_cases i <;> simp

theorem single_square : single R M * single R M = 0 := by
  simpa only [difference_two, norm_two] using difference_norm R 2 M

theorem single_contraction :
    single R M * lastSlot R 2 M + lastSlot R 2 M * single R M = 1 := by
  simpa only [norm_two, primitive_two, difference_two] using
    norm_lastSlot_add_primitive_difference R 2 M

variable {R M}

/-- In characteristic two the internal degree sign is the identity. -/
def singleTotal (d : Module.End R M) : Module.End R (Fin 2 → M) :=
  d.compLeft (Fin 2) + single R M

private theorem single_parity (D : Module.End R (Fin 2 → M)) :
    D * 1 = -(1 * D) := by
  rw [mul_one, one_mul, neg_in_char_two R]

theorem singleTotal_square (d : Module.End R M) (hd : d * d = 0) :
    singleTotal d * singleTotal d = 0 := by
  have hd' : d.compLeft (Fin 2) * d.compLeft (Fin 2) = 0 := by
    apply LinearMap.ext
    intro x
    funext i
    exact DFunLike.congr_fun hd (x i)
  have hc : single R M * d.compLeft (Fin 2) = d.compLeft (Fin 2) * single R M := by
    apply LinearMap.ext
    intro x
    funext i
    exact (map_add d (x i) (x (i + 1))).symm
  simpa only [singleTotal, one_mul] using signed_square hd' (one_mul 1)
    (single_parity _) (Commute.one_right _) hc (single_square R M)

/-- No grading or restriction on the representative module is required
at two. The internal cross terms cancel because two acts by zero. -/
theorem singleTotal_contraction (d : Module.End R M) :
    singleTotal d * lastSlot R 2 M + lastSlot R 2 M * singleTotal d = 1 := by
  simpa only [singleTotal, one_mul] using signed_contraction (one_mul 1)
    (single_parity (d.compLeft (Fin 2))) (Commute.one_right _) (Commute.one_right _)
    (lastSlot_compLeft 2 d) (single_contraction R M)

end FreeFlags.Cyclic
