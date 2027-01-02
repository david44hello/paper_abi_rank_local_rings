-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The first prime of a chain of length `d` gives a domain quotient of dimension `d`. -/
theorem exists_prime_quotient_ringKrullDim (hd : ringKrullDim R = d) :
    ∃ P : PrimeSpectrum R, ringKrullDim (R ⧸ P.asIdeal) = d := by
  obtain ⟨l, rfl⟩ := Order.le_krullDim_iff.mp hd.ge
  refine ⟨l.head, le_antisymm ((ringKrullDim_quotient_le _).trans hd.le) ?_⟩
  rw [ringKrullDim_quotient]
  change (l.length : WithBot ℕ∞) ≤ Order.krullDim (Set.Ici l.head)
  rw [← Order.coheight_eq_krullDim_Ici, ← WithBot.coe_natCast, WithBot.coe_le_coe]
  exact Order.length_le_coheight_head

open IsLocalRing

variable [IsLocalRing R]

/-- The quotient by a prime of a local ring is local. -/
scoped instance primeQuotient_isLocalRing (P : PrimeSpectrum R) :
    IsLocalRing (R ⧸ P.asIdeal) :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk P.asIdeal) Ideal.Quotient.mk_surjective

theorem primeQuotient_map_maximalIdeal (P : PrimeSpectrum R) :
    (maximalIdeal R).map (Ideal.Quotient.mk P.asIdeal) = maximalIdeal (R ⧸ P.asIdeal) :=
  map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective

/-- Choose a prime quotient preserving both dimension and the image of the maximal ideal. -/
theorem exists_prime_quotient (hd : ringKrullDim R = d) :
    ∃ P : PrimeSpectrum R, ringKrullDim (R ⧸ P.asIdeal) = d ∧
      (maximalIdeal R).map (Ideal.Quotient.mk P.asIdeal) = maximalIdeal (R ⧸ P.asIdeal) := by
  obtain ⟨P, hP⟩ := exists_prime_quotient_ringKrullDim hd
  exact ⟨P, hP, primeQuotient_map_maximalIdeal P⟩

/-- A complete Noetherian local ring stays complete modulo any prime. -/
theorem primeQuotient_isAdicComplete [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (P : PrimeSpectrum R) : IsAdicComplete (maximalIdeal (R ⧸ P.asIdeal)) (R ⧸ P.asIdeal) := by
  rw [← primeQuotient_map_maximalIdeal, ← Ideal.Quotient.algebraMap_eq,
    IsAdicComplete.map_algebraMap_iff]
  refine AdicCompletion.of_bijective_iff.mp ⟨AdicCompletion.of_injective _ _, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := AdicCompletion.map_surjective (maximalIdeal R) P.asIdeal.mkQ_surjective x
  obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal R) R y
  exact ⟨P.asIdeal.mkQ r, (AdicCompletion.map_of _ _ _).symm⟩

/-- If the scalars cover the residue field, they also cover it after a prime quotient. -/
theorem primeQuotient_residue_surjective {k : Type*} [CommRing k] [Algebra k R]
    (P : PrimeSpectrum R) (h : Function.Surjective (algebraMap k (ResidueField R))) :
    Function.Surjective (algebraMap k (ResidueField (R ⧸ P.asIdeal))) := by
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk P.asIdeal) Ideal.Quotient.mk_surjective
  intro x
  obtain ⟨y, rfl⟩ := residue_surjective x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := h (residue R r)
  exact ⟨a, congrArg (ResidueField.map (Ideal.Quotient.mk P.asIdeal)) ha⟩

/-- Reduce a complete Noetherian local ring to a complete local domain of the same dimension. -/
theorem exists_complete_local_domain_quotient [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (hd : ringKrullDim R = d) :
    ∃ P : PrimeSpectrum R, IsDomain (R ⧸ P.asIdeal) ∧
      IsAdicComplete (maximalIdeal (R ⧸ P.asIdeal)) (R ⧸ P.asIdeal) ∧
      ringKrullDim (R ⧸ P.asIdeal) = d ∧
      (maximalIdeal R).map (Ideal.Quotient.mk P.asIdeal) = maximalIdeal (R ⧸ P.asIdeal) := by
  obtain ⟨P, hP⟩ := exists_prime_quotient hd
  exact ⟨P, inferInstance, primeQuotient_isAdicComplete P, hP⟩

end FreeFlags
