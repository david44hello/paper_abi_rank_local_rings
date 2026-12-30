-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section

noncomputable section
open IsLocalRing MvPowerSeries

namespace FreeFlags.ParameterRing

variable (k : Type) [Field k] (d : ℕ)

local notation "S" => MvPowerSeries (Fin d) k

/-- Over a field, a power series is a nonunit precisely when its constant term vanishes. -/
theorem maximalIdeal_eq_ker_constantCoeff :
    maximalIdeal S = RingHom.ker (constantCoeff : S →+* k) := by
  ext f
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
    not_not, RingHom.mem_ker]

-- At each step, separate the terms divisible by X i from those independent of i.
private theorem mem_span_X_of_coeff_eq_zero (t : Finset (Fin d)) (f : S)
    (hf : ∀ m : Fin d →₀ ℕ, (∀ i ∈ t, m i = 0) → coeff m f = 0) :
    f ∈ Ideal.span (Set.range (X : Fin d → S)) := by
  induction t using Finset.induction_on generalizing f with
  | empty =>
    have h : f = 0 := MvPowerSeries.ext fun m => by simpa using hf m (by simp)
    rw [h]
    exact Ideal.zero_mem _
  | @insert i t _ ih =>
    let g : S := fun m => if m i = 0 then coeff m f else 0
    have hg : g ∈ Ideal.span (Set.range (X : Fin d → S)) := by
      apply ih
      intro m hm
      change (if m i = 0 then coeff m f else 0) = 0
      split
      · apply hf
        simpa using And.intro ‹m i = 0› hm
      · rfl
    have hd : X i ∣ f - g := by
      apply X_dvd_iff.mpr
      intro m hm
      rw [map_sub, sub_eq_zero]
      exact (ite_eq_left hm).symm
    exact (Submodule.sub_mem_iff_left _ hg).mp
      (Ideal.mem_of_dvd _ hd (Ideal.subset_span (Set.mem_range_self i)))

/-- Finiteness of the variable set makes the constant-term kernel algebraically generated
by the variables. -/
theorem ker_constantCoeff_eq_span_X :
    RingHom.ker (constantCoeff : S →+* k) = Ideal.span (Set.range (X : Fin d → S)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro f hf
    apply mem_span_X_of_coeff_eq_zero k d Finset.univ f
    intro m hm
    have h : m = 0 := Finsupp.ext fun i => hm i (Finset.mem_univ i)
    rw [h, coeff_zero_eq_constantCoeff_apply]
    exact RingHom.mem_ker.mp hf
  · rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (constantCoeff_X i)

theorem maximalIdeal_eq_span_X :
    maximalIdeal S = Ideal.span (Set.range (X : Fin d → S)) :=
  (maximalIdeal_eq_ker_constantCoeff k d).trans (ker_constantCoeff_eq_span_X k d)

theorem isAdicComplete : IsAdicComplete (maximalIdeal S) S := by
  rw [maximalIdeal_eq_span_X]
  infer_instance

/-- Every residue class is represented by its constant term. -/
theorem algebraMap_quotient_surjective :
    Function.Surjective (algebraMap k (S ⧸ maximalIdeal S)) := by
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨constantCoeff f, ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← c_eq_algebraMap, Ideal.Quotient.eq,
    maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]

variable (R : Type) [CommRing R] [Algebra (MvPowerSeries (Fin d) k) R]

theorem map_maximalIdeal_eq_span :
    (maximalIdeal S).map (algebraMap S R) =
      Ideal.span (Set.range (fun i : Fin d => algebraMap S R (X i))) := by
  rw [maximalIdeal_eq_span_X, Ideal.map_span, ← Set.range_comp']

variable [IsLocalRing R] [IsLocalHom (algebraMap (MvPowerSeries (Fin d) k) R)]

theorem algebraMap_X_mem_maximalIdeal (i : Fin d) :
    algebraMap S R (X i) ∈ maximalIdeal R := by
  apply map_nonunit
  rw [maximalIdeal_eq_span_X]
  exact Ideal.subset_span (Set.mem_range_self i)

variable [Module.Finite (MvPowerSeries (Fin d) k) R]

/-- Every prime containing the parameters contracts to the maximal ideal of the power
series ring, so integrality makes it maximal. -/
theorem radical_span_eq_maximalIdeal :
    (Ideal.span (Set.range (fun i : Fin d => algebraMap S R (X i)))).radical =
      maximalIdeal R := by
  rw [← map_maximalIdeal_eq_span, Ideal.radical_eq_sInf]
  refine le_antisymm (sInf_le ⟨map_maximalIdeal_le _, inferInstance⟩) (le_sInf ?_)
  rintro P ⟨hle, hp⟩
  refine (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_under
    (R := S) P ?_)).symm.le
  exact (IsLocalRing.isMaximal_iff S).mpr (le_antisymm (le_maximalIdeal_of_isPrime _)
    (Ideal.map_le_iff_le_comap.mp hle))

/-- In a finite Noetherian local extension the parameter ideal contains a power of
the maximal ideal. -/
theorem exists_pow_maximalIdeal_le_span [IsNoetherianRing R] :
    ∃ C : ℕ, maximalIdeal R ^ C ≤
      Ideal.span (Set.range (fun i : Fin d => algebraMap S R (X i))) :=
  Ideal.exists_pow_le_of_le_radical_of_fg (radical_span_eq_maximalIdeal k d R).symm.le
    ((isNoetherianRing_iff_ideal_fg R).mp inferInstance _)

end FreeFlags.ParameterRing
