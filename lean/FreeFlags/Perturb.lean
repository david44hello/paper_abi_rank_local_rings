-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.KFunctor
public import FreeFlags.LayerHom

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R]

namespace Perturb

open KoszulDegree

variable (Z : Differential R)

local notation "K" => Differential.koszul (Differential.zero R Z.M)
local notation "P" => project R Z.M

/-- Identify the underlying modules by matching both copies at each cone step. -/
def coords : (xs : List R) → (Z.koszul xs).M ≃ₗ[R] (K xs).M
  | [] => LinearEquiv.refl R Z.M
  | _ :: xs => (coords xs).prodCongr (coords xs)

/-- The extra differential preserves degree. Consequently, on a missing coordinate
the total differential agrees with the ordinary Koszul differential. -/
theorem project_d (xs : List R) (k : ℤ) (z : (Z.koszul xs).M)
    (hz : P xs k (coords Z xs z) = 0) :
    P xs k (coords Z xs ((Z.koszul xs).d z)) = P xs k ((K xs).d (coords Z xs z)) := by
  induction xs generalizing k with
  | nil =>
    by_cases h : k = 0
    · subst k
      change z = 0 at hz
      simp only [hz, map_zero]
    · simp [project, h]
  | cons x xs ih =>
    let e := coords Z xs
    let d := (Z.koszul xs).d
    let δ := (K xs).d
    change (Z.koszul xs).M × (Z.koszul xs).M at z
    change (P xs k (e z.1), P xs (k - 1) (e z.2)) = (0, 0) at hz
    change (P xs k (e (d z.1 + x • z.2)), P xs (k - 1) (e (-d z.2))) =
      (P xs k (δ (e z.1) + x • e z.2), P xs (k - 1) (-δ (e z.2)))
    simp only [e, d, δ, map_add, map_smul, map_neg, ih k z.1 (congrArg Prod.fst hz),
      ih (k - 1) z.2 (congrArg Prod.snd hz)]

variable (xs : List R)

/-- Total cycles with vanishing coordinates below degree j. -/
def filtered (j : ℤ) : Submodule R (LinearMap.ker (Z.koszul xs).d) where
  carrier := {z | ∀ k < j, P xs k (coords Z xs z.val) = 0}
  zero_mem' := by
    intro k _
    simp
  add_mem' := by
    intro a b ha hb k hk
    change P xs k (coords Z xs (a.val + b.val)) = 0
    rw [map_add, map_add, ha k hk, hb k hk, add_zero]
  smul_mem' := by
    intro r a ha k hk
    change P xs k (coords Z xs (r • a.val)) = 0
    rw [map_smul, map_smul, ha k hk, smul_zero]

/-- Sending filtered cycles to their total homology classes gives the image filtration. -/
def toTotal (j : ℤ) : filtered Z xs j →ₗ[R] Hom (Z.koszul xs).d :=
  (Z.koszul xs).boundaries.mkQ.comp (filtered Z xs j).subtype

theorem range_succ_le (j : ℤ) :
    (toTotal Z xs (j + 1)).range ≤ (toTotal Z xs j).range := by
  rintro _ ⟨z, rfl⟩
  exact ⟨⟨z.val, fun k hk => z.property k (by omega)⟩, rfl⟩

/-- At the first allowed degree, the ordinary differential of a coordinate
is zero by the total cycle equation one degree lower. -/
def leadingCycle (j : ℤ) : filtered Z xs j →ₗ[R] (K xs).d.ker :=
  let f := (P xs j).comp ((coords Z xs).toLinearMap.comp
    ((Z.koszul xs).d.ker.subtype.comp (filtered Z xs j).subtype))
  f.codRestrict _ (by
    intro z
    change (K xs).d (P xs j (coords Z xs z.val.val)) = 0
    rw [d_project, ← project_d Z xs (j - 1) _ (z.property _ (by omega)),
      LinearMap.mem_ker.mp z.val.property, map_zero, map_zero])

/-- The class of the leading coordinate in ordinary Koszul homology. -/
def leadingClass (j : ℤ) : filtered Z xs j →ₗ[R] Hom (K xs).d :=
  (K xs).boundaries.mkQ.comp (leadingCycle Z xs j)

/-- When the leading coordinate is an ordinary boundary, its primitive can
be taken in degree j + 1. Subtracting the corresponding total boundary
kills degree j without changing any lower coordinate. -/
theorem raise_filtration (j : ℤ) (z : filtered Z xs j) (hz : leadingClass Z xs j z = 0) :
    toTotal Z xs j z ∈ (toTotal Z xs (j + 1)).range := by
  change (K xs).boundaries.mkQ (leadingCycle Z xs j z) = 0 at hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  obtain ⟨w, hw⟩ := hz
  change (K xs).d w = P xs j (coords Z xs z.val.val) at hw
  let v := (coords Z xs).symm (P xs (j + 1) w)
  have hv : coords Z xs v = P xs (j + 1) w := (coords Z xs).apply_symm_apply _
  have hd : (K xs).d (coords Z xs v) = P xs j (coords Z xs z.val.val) := by
    rw [hv, d_project, add_sub_cancel_right, hw, project_eq_self _ _ _ _ _ (project_mem ..)]
  let b : (Z.koszul xs).d.ker := ⟨(Z.koszul xs).d v, (Z.koszul xs).square v⟩
  have hb : (Z.koszul xs).boundaries.mkQ b = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨v, rfl⟩
  refine ⟨⟨z.val - b, ?_⟩, ?_⟩
  · intro k hk
    have hvk : P xs k (coords Z xs v) = 0 := by
      rw [hv]
      exact project_eq_zero _ _ _ _ _ hk.ne _ (project_mem ..)
    change P xs k (coords Z xs (z.val.val - (Z.koszul xs).d v)) = 0
    rw [map_sub, map_sub, project_d Z xs k v hvk, hd, sub_eq_zero]
    by_cases h : k = j
    · subst k
      exact (project_eq_self _ _ _ _ _ (project_mem ..)).symm
    · rw [z.property k (by omega)]
      exact (project_eq_zero _ _ _ _ _ h _ (project_mem ..)).symm
  · change (Z.koszul xs).boundaries.mkQ (z.val - b) = (Z.koszul xs).boundaries.mkQ z.val
    rw [map_sub, hb, sub_zero]

/-- If elements in the kernel of g land in S under f, then the quotient
of the image of f by S is a quotient of the image of g. -/
private theorem length_range_le {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : A →ₗ[R] C) (S : Submodule R B) (hs : S ≤ f.range)
    (h : ∀ a, g a = 0 → f a ∈ S) :
    Module.length R f.range ≤ Module.length R S + Module.length R C := by
  let U := S.comap f.range.subtype
  have hk : g.ker ≤ U.comap f.rangeRestrict := fun a ha => h a ha
  rw [Module.length_eq_add_of_exact U.subtype U.mkQ U.subtype_injective U.mkQ_surjective
    (LinearMap.exact_subtype_mkQ U)]
  refine add_le_add (Submodule.comapSubtypeEquivOfLe hs).length_eq.le ?_
  refine (Module.length_le_of_surjective (g.ker.mapQ U f.rangeRestrict hk) ?_).trans ?_
  · intro q
    obtain ⟨y, rfl⟩ := U.mkQ_surjective q
    obtain ⟨a, rfl⟩ := f.surjective_rangeRestrict y
    exact ⟨g.ker.mkQ a, rfl⟩
  · rw [g.quotKerEquivRange.length_eq]
    exact Module.length_le_of_injective g.range.subtype g.range.subtype_injective

theorem length_step (j : ℤ) :
    Module.length R (toTotal Z xs j).range ≤
      Module.length R (toTotal Z xs (j + 1)).range + (K xs).len :=
  length_range_le _ (leadingClass Z xs j) _ (range_succ_le Z xs j) (raise_filtration Z xs j)

theorem range_zero : (toTotal Z xs 0).range = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro q
  obtain ⟨z, rfl⟩ := (Z.koszul xs).boundaries.mkQ_surjective q
  exact ⟨⟨z, fun k hk => project_outside R Z.M xs k (.inl hk) _⟩, rfl⟩

/-- After the last cone degree the reconstruction formula forces every cycle to vanish. -/
theorem range_end : (toTotal Z xs (↑(xs.length + 1 : ℕ))).range = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨z, rfl⟩
  have hz : coords Z xs z.val.val = 0 := by
    rw [← sum_project R Z.M xs (coords Z xs z.val.val)]
    apply Finset.sum_eq_zero
    intro i hi
    exact z.property i (Int.ofNat_lt.mpr (Finset.mem_range.mp hi))
  have hz' : z = 0 :=
    Subtype.ext (Subtype.ext ((coords Z xs).injective (hz.trans (map_zero _).symm)))
  rw [hz', map_zero]
  exact Submodule.zero_mem _

theorem length_iterate (n : ℕ) :
    (Z.koszul xs).len ≤ Module.length R (toTotal Z xs n).range + (n : ℕ∞) * (K xs).len := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, range_zero, Module.length_top, zero_mul, add_zero]
    exact le_rfl
  | succ n ih =>
    refine ih.trans ((add_le_add (length_step Z xs n) le_rfl).trans ?_)
    rw [show (↑(n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, Nat.cast_succ, add_mul, one_mul]
    rw [add_assoc, add_comm (K xs).len]

end Perturb

/-- Filtering total cycles by their lowest Koszul degree bounds total homology
by one copy of the ordinary Koszul homology length for each possible degree. -/
theorem Differential.koszul_vertical (Z : Differential R) (xs : List R) :
    (Z.koszul xs).len ≤ (↑(xs.length + 1 : ℕ) : ℕ∞) * (koszulOn R Z.M xs).len := by
  have h := Perturb.length_iterate Z xs (xs.length + 1)
  rw [Perturb.range_end, Module.length_bot, zero_add] at h
  exact h

end FreeFlags
