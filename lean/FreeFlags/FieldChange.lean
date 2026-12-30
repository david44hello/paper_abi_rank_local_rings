-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.ParameterRing

@[expose] public section

noncomputable section
open IsLocalRing MvPowerSeries

namespace FreeFlags

namespace FieldChange

variable {A : Type} [CommRing A] [IsLocalRing A] (J : Ideal A) [IsLocalRing (A ⧸ J)]

private theorem quotient_isAdicComplete [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (A ⧸ J)) (A ⧸ J) := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
    ← Ideal.Quotient.algebraMap_eq, IsAdicComplete.map_algebraMap_iff]
  refine AdicCompletion.of_bijective_iff.mp ⟨AdicCompletion.of_injective _ _, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := AdicCompletion.map_surjective (maximalIdeal A) J.mkQ_surjective x
  obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal A) A y
  exact ⟨J.mkQ a, (AdicCompletion.map_of _ _ _).symm⟩

private theorem quotient_residue_surjective {K : Type} [Field K] [Algebra K A]
    (h : Function.Surjective (algebraMap K (ResidueField A))) :
    Function.Surjective (algebraMap K (ResidueField (A ⧸ J))) := by
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  intro x
  obtain ⟨y, rfl⟩ := residue_surjective x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨c, hc⟩ := h (residue A a)
  exact ⟨c, congrArg (ResidueField.map (Ideal.Quotient.mk J)) hc⟩

/-- Extension of coefficients fixes the generators of the maximal ideal. -/
theorem map_maximalIdeal (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) :
    (maximalIdeal (MvPowerSeries (Fin n) k)).map (MvPowerSeries.map (algebraMap k K)) =
      maximalIdeal (MvPowerSeries (Fin n) K) := by
  rw [ParameterRing.maximalIdeal_eq_span_X k, ParameterRing.maximalIdeal_eq_span_X K,
    Ideal.map_span, ← Set.range_comp']
  simp only [MvPowerSeries.map_X]

end FieldChange

variable {k R : Type} [Field k] [CommRing R] [IsLocalRing R] {n : ℕ}

/-- Extend the coefficient field of a power series presentation. The induced local map
extends the maximal ideal to the maximal ideal of the explicit quotient. -/
theorem fieldChange (K : Type) [Field K] [Algebra k K] (p : ℕ) [CharP k p]
    (f : MvPowerSeries (Fin n) k →+* R) (hf : Function.Surjective f) :
    let I := (RingHom.ker f).map (MvPowerSeries.map (algebraMap k K))
    let B := MvPowerSeries (Fin n) K ⧸ I
    ∃ (_ : IsLocalRing B), IsNoetherianRing B ∧ IsAdicComplete (maximalIdeal B) B ∧
      CharP B p ∧ Function.Surjective (algebraMap K (ResidueField B)) ∧
      ∃ g : R →+* B, IsLocalHom g ∧ (maximalIdeal R).map g = maximalIdeal B := by
  intro I B
  let φ := MvPowerSeries.map (σ := Fin n) (algebraMap k K)
  have hm : (maximalIdeal (MvPowerSeries (Fin n) k)).map φ =
      maximalIdeal (MvPowerSeries (Fin n) K) := FieldChange.map_maximalIdeal k K n
  have hI : I ≠ ⊤ := by
    apply ne_top_of_le_ne_top (maximalIdeal.isMaximal (MvPowerSeries (Fin n) K)).ne_top
    rw [← hm]
    exact Ideal.map_mono (le_maximalIdeal (RingHom.ker_ne_top f))
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing B :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := ParameterRing.isAdicComplete K n
  refine ⟨inferInstance, inferInstance, FieldChange.quotient_isAdicComplete I,
    charP_of_injective_ringHom ((algebraMap K B).comp (algebraMap k K)).injective p,
    FieldChange.quotient_residue_surjective I (ParameterRing.algebraMap_quotient_surjective K n),
    ?_⟩
  let q := Ideal.Quotient.mk I
  have hker : RingHom.ker f ≤ RingHom.ker (q.comp φ) := by
    intro x hx
    exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem φ hx))
  let g := f.liftOfSurjective hf ⟨q.comp φ, hker⟩
  have hg : g.comp f = q.comp φ := f.liftOfSurjective_comp hf ⟨q.comp φ, hker⟩
  have hmap : (maximalIdeal R).map g = maximalIdeal B := by
    rw [← map_maximalIdeal_of_surjective f hf, Ideal.map_map, hg, ← Ideal.map_map, hm]
    exact map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective
  exact ⟨g, ((local_hom_tfae g).out 1 3).mpr hmap.le, hmap⟩

end FreeFlags
