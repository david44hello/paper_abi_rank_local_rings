-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Augment
public import FreeFlags.KFunctor

@[expose] public section

noncomputable section
namespace FreeFlags
namespace Koszul

variable {R : Type} [CommRing R]

/-- The outer cone acts injectively on the degree-zero homology of the
remaining cones, at every step of the construction. -/
def SuffixRegular (xs : List R) : Prop :=
  ∀ (x : R) (tail : List R), x :: tail <:+ xs → IsSMulRegular (R ⧸ ideal tail) x

theorem SuffixRegular.cons {x : R} {xs : List R} (ht : SuffixRegular xs)
    (hx : IsSMulRegular (R ⧸ ideal xs) x) : SuffixRegular (x :: xs) := by
  rintro y ys ⟨l, h⟩
  cases l with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact hx
  | cons a l => exact ht y ys ⟨l, (List.cons.inj h).2⟩

/-- A cycle with zero augmentation is a boundary. -/
theorem exact_of_scalar_mem (xs : List R) (hreg : SuffixRegular xs)
    (z : (complex xs).M) (hz : (complex xs).d z = 0) (hs : scalar xs z ∈ ideal xs) :
    ∃ w, (complex xs).d w = z := by
  induction xs with
  | nil =>
    change (z : R) ∈ ideal ([] : List R) at hs
    simp [ideal] at hs
    exact ⟨0, hs.symm⟩
  | cons x xs ih =>
    have hx := hreg x xs (List.suffix_refl _)
    have ht : SuffixRegular xs := fun y ys h => hreg y ys (h.trans ⟨[x], rfl⟩)
    change (complex xs).M × (complex xs).M at z
    obtain ⟨a, b⟩ := z
    change ((complex xs).d a + x • b, -(complex xs).d b) = (0, 0) at hz
    obtain ⟨ha, hb⟩ := Prod.mk.inj hz
    -- Regularity makes the second component a boundary on the tail.
    have hsb : scalar xs b ∈ ideal xs := by
      apply mem_of_isSMulRegular_quotient_of_smul_mem hx
      rw [← map_smul, eq_neg_of_add_eq_zero_right ha, map_neg]
      exact (ideal xs).neg_mem (scalar_d_mem xs a)
    obtain ⟨w, hw⟩ := ih ht b (neg_eq_zero.mp hb) hsb
    -- Adjust the primitive by a cycle to get the desired scalar modulo the tail.
    change scalar xs a ∈ Ideal.span {y | y ∈ x :: xs} at hs
    rw [show {y | y ∈ x :: xs} = insert x {y | y ∈ xs} by ext; simp,
      Ideal.mem_span_insert'] at hs
    obtain ⟨r, hr⟩ := hs
    obtain ⟨v, hv, hsv⟩ := lift_scalar xs (r - scalar xs w)
    have hwv : (complex xs).d (w + v) = b := by rw [map_add, hw, hv, add_zero]
    obtain ⟨u, hu⟩ := ih ht (a + x • (w + v))
      (by rw [map_add, map_smul, hwv, ha])
      (by rw [map_add, map_smul, map_add, hsv, add_sub_cancel, smul_eq_mul, mul_comm x]
          exact hr)
    refine ⟨(u, -(w + v)), ?_⟩
    change ((complex xs).d u + x • (-(w + v)), -(complex xs).d (-(w + v))) = (a, b)
    rw [hu, smul_neg, add_neg_cancel_right, map_neg, neg_neg, hwv]

/-- Exactness on cycles with vanishing degree-zero coordinate. -/
theorem exact_of_scalar_eq_zero (xs : List R) (hreg : SuffixRegular xs)
    (z : (complex xs).M) (hz : (complex xs).d z = 0) (hs : scalar xs z = 0) :
    ∃ w, (complex xs).d w = z :=
  exact_of_scalar_mem xs hreg z hz (hs.symm ▸ (ideal xs).zero_mem)

section FreeModule

variable (M : Type) [AddCommGroup M] [Module R M]

/-- Projection to degree zero for general coefficients. -/
def scalarOn : (xs : List R) → (koszulOn R M xs).M →ₗ[R] M
  | [] => LinearMap.id
  | _ :: xs => (scalarOn xs).comp (LinearMap.fst R (koszulOn R M xs).M (koszulOn R M xs).M)

variable {M}

theorem scalar_koszulMap (f : M →ₗ[R] R) (xs : List R) (z : (koszulOn R M xs).M) :
    scalar xs (koszulMap f xs z) = f (scalarOn M xs z) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih z.1

/-- Even for an infinite basis, finitely many coordinates suffice for each
element. Take the union of the supports needed by the two cone summands. -/
private theorem sum_coords {ι : Type} (b : Module.Basis ι R M) (xs : List R)
    (z : (koszulOn R M xs).M) :
    ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t →
      ∑ i ∈ t, koszulMap (LinearMap.toSpanSingleton R M (b i)) xs
        (koszulMap (b.coord i) xs z) = z := by
  classical
  induction xs with
  | nil =>
    refine ⟨(b.repr z).support, fun t ht => ?_⟩
    have h := b.linearCombination_repr z
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ ht _ (by simp)] at h
    exact h
  | cons x xs ih =>
    obtain ⟨s₁, h₁⟩ := ih z.1
    obtain ⟨s₂, h₂⟩ := ih z.2
    refine ⟨s₁ ∪ s₂, fun t ht => Prod.ext ?_ ?_⟩
    · exact Prod.fst_sum.trans (h₁ t (Finset.subset_union_left.trans ht))
    · exact Prod.snd_sum.trans (h₂ t (Finset.subset_union_right.trans ht))

/-- Exactness in positive degrees with coefficients in any free module. -/
theorem exact_free_of_scalar_eq_zero [Module.Free R M] (xs : List R) (hreg : SuffixRegular xs)
    (z : (koszulOn R M xs).M) (hz : (koszulOn R M xs).d z = 0) (hs : scalarOn M xs z = 0) :
    ∃ w, (koszulOn R M xs).d w = z := by
  let b := Module.Free.chooseBasis R M
  obtain ⟨s, h⟩ := sum_coords b xs z
  apply LinearMap.mem_range.mp
  rw [← h s (Finset.Subset.refl _)]
  apply Submodule.sum_mem
  intro i _
  have hi := koszulMap_comm (b.coord i) xs z
  rw [hz, map_zero] at hi
  obtain ⟨w, hw⟩ := exact_of_scalar_eq_zero xs hreg (koszulMap (b.coord i) xs z) hi
    (by rw [scalar_koszulMap, hs, map_zero])
  let f := LinearMap.toSpanSingleton R M (b i)
  exact ⟨koszulMap f xs w, (koszulMap_comm f xs w).trans (congrArg (koszulMap f xs) hw)⟩

end FreeModule

section PowerSeries

open MvPowerSeries
variable {σ k : Type} [CommRing k]

/-- Drop the first n coefficients in the variable i. -/
private def coeffShift (i : σ) (n : ℕ) (f : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun m => coeff (m + Finsupp.single i n) f

private theorem coeffShift_mul_X_pow (i : σ) (n : ℕ) (f : MvPowerSeries σ k) :
    coeffShift i n (f * X i ^ n) = f := by
  apply MvPowerSeries.ext
  intro m
  change coeff (m + Finsupp.single i n) (f * X i ^ n) = coeff m f
  rw [X_pow_eq, coeff_add_mul_monomial, mul_one]

private theorem coeffShift_mul_X_pow_of_ne {i j : σ} (hji : j ≠ i) (n : ℕ)
    (f : MvPowerSeries σ k) :
    coeffShift i n (f * X j ^ n) = coeffShift i n f * X j ^ n := by
  classical
  apply MvPowerSeries.ext
  intro m
  change coeff (m + Finsupp.single i n) (f * X j ^ n) = coeff m (coeffShift i n f * X j ^ n)
  have h : Finsupp.single j n ≤ m + Finsupp.single i n ↔ Finsupp.single j n ≤ m := by
    simp [Finsupp.single_le_iff, Finsupp.single_eq_of_ne hji]
  rw [X_pow_eq, coeff_mul_monomial, coeff_mul_monomial]
  by_cases hm : Finsupp.single j n ≤ m
  · rw [ite_eq_left (h.mpr hm), ite_eq_left hm, ← tsub_add_eq_add_tsub hm]
    rfl
  · rw [ite_eq_right (mt h.mp hm), ite_eq_right hm]

/-- A variable power acts injectively modulo powers of other variables.
The coefficient shift is additive and preserves the ideal of the other powers. -/
theorem isSMulRegular_X_pow (k : Type) [CommRing k] {i : σ} {js : List σ}
    (hi : i ∉ js) (n : ℕ) :
    IsSMulRegular (MvPowerSeries σ k ⧸ ideal (js.map fun j => (X j : MvPowerSeries σ k) ^ n))
      ((X i : MvPowerSeries σ k) ^ n) := by
  let ys := js.map fun j => (X j : MvPowerSeries σ k) ^ n
  have shift_mem (g : MvPowerSeries σ k) (hg : g ∈ ideal ys) :
      coeffShift i n g ∈ ideal ys := by
    induction hg using Submodule.closure_induction with
    | zero => exact (ideal ys).zero_mem
    | add _ _ _ _ ha hb => exact (ideal ys).add_mem ha hb
    | smul_mem a y hy =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (show y ∈ ys from hy)
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [smul_eq_mul, coeffShift_mul_X_pow_of_ne hji]
      exact (ideal ys).mul_mem_left _ (Ideal.subset_span hy)
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem (ideal ys) _).mpr
  intro f hf
  rw [smul_eq_mul, mul_comm] at hf
  simpa only [coeffShift_mul_X_pow] using shift_mem _ hf

/-- Powers of variables in any order without repetition satisfy the cone hypothesis. -/
theorem suffixRegular_X_pow_of_nodup (k : Type) [CommRing k] (n : ℕ) (js : List σ)
    (hjs : js.Nodup) :
    SuffixRegular (js.map fun j => (X j : MvPowerSeries σ k) ^ n) := by
  induction js with
  | nil =>
    rintro x tail ⟨l, h⟩
    simp at h
  | cons i js ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hjs
    exact (ih ht).cons (isSMulRegular_X_pow k hi n)

/-- Regularity in the order used by the Koszul complex on the variable powers. -/
theorem suffixRegular_X_pow (k : Type) [CommRing k] (d n : ℕ) :
    SuffixRegular (List.ofFn fun i : Fin d => (X i : MvPowerSeries (Fin d) k) ^ n) := by
  rw [List.ofFn_eq_map]
  exact suffixRegular_X_pow_of_nodup k n _ (List.nodup_finRange d)

end PowerSeries

end Koszul
end FreeFlags
