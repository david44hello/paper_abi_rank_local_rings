-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open IsLocalRing
namespace FreeFlags

variable {S R : Type*} [CommRing S] [CommRing R]

/- A finite free module over a precomplete ring is precomplete, coordinate by coordinate. -/
private theorem precomplete_fin (I : Ideal S) [IsPrecomplete I S] (n : ℕ) :
    IsPrecomplete I (Fin n → S) := by
  apply AdicCompletion.of_surjective_iff.mp
  intro x
  choose y hy using fun i ↦
    AdicCompletion.of_surjective I S (AdicCompletion.piEquivFin I n x i)
  refine ⟨y, (AdicCompletion.piEquivFin I n).injective ?_⟩
  rw [AdicCompletion.piEquivFin_apply]
  exact funext hy

/- Lift a finite generating family modulo I, then use complete Nakayama. -/
private theorem finite_of_finite_reduction (I : Ideal S) [IsPrecomplete I S]
    (M : Type*) [AddCommGroup M] [Module S M] [IsHausdorff I M]
    (h : Module.Finite S (M ⧸ (I • ⊤ : Submodule S M))) : Module.Finite S M := by
  let N : Submodule S M := I • ⊤
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S (M ⧸ N)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ f N.mkQ_surjective
  have := precomplete_fin I n
  apply Module.Finite.of_surjective g
  apply surjective_of_mkQ_comp_surjective (I := I)
  rwa [hg]

variable [IsLocalRing S] [IsLocalRing R] [Algebra S R] [IsLocalHom (algebraMap S R)]

/-- A local map of complete Noetherian local rings inducing a surjection on residue
fields is module-finite if the extended maximal ideal contains a power of the
target maximal ideal. -/
theorem moduleFinite_of_complete_of_maximalIdeal_pow_le
    [IsNoetherianRing S] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal S) S] [IsAdicComplete (maximalIdeal R) R]
    (hres : Function.Surjective (ResidueField.map (algebraMap S R)))
    (hpow : ∃ C : ℕ, maximalIdeal R ^ C ≤ (maximalIdeal S).map (algebraMap S R)) :
    Module.Finite S R := by
  let J := (maximalIdeal S).map (algebraMap S R)
  have hle : J ≤ maximalIdeal R := map_maximalIdeal_le (algebraMap S R)
  -- Every prime in the support of the closed fibre contains the maximal ideal.
  obtain ⟨C, hC⟩ := hpow
  have hmin : maximalIdeal R ∈ J.minimalPrimes := by
    refine ⟨⟨inferInstance, hle⟩, ?_⟩
    intro P hP _
    exact hP.1.le_of_pow_le (hC.trans hP.2)
  have := quotient_artinian_of_mem_minimalPrimes_of_isLocalRing J hmin
  have hR : IsFiniteLength R (R ⧸ J) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨isNoetherian_quotient J,
        isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := J))⟩
  -- The residue extension has degree one, so restriction of scalars preserves length.
  have hκ : Function.Surjective (algebraMap (ResidueField S) (ResidueField R)) := hres
  have hS : IsFiniteLength S (R ⧸ J) := by
    rw [← Module.length_ne_top_iff, length_restrictScalars S R (R ⧸ J),
      Module.length_eq_of_surjective (M := ResidueField R) hκ,
      Module.length_eq_one (ResidueField R) (ResidueField R), mul_one]
    exact Module.length_ne_top_iff.mpr hR
  have : IsNoetherian S (R ⧸ J) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hS).1
  have : IsHausdorff (maximalIdeal S) R := IsHausdorff.of_map hle
  apply finite_of_finite_reduction (maximalIdeal S) R
  rw [Ideal.smul_top_eq_map]
  exact Module.IsNoetherian.finite S (R ⧸ J)

end FreeFlags
