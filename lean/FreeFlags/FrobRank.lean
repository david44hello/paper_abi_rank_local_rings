-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.FrobBasis

@[expose] public section

noncomputable section

namespace FreeFlags

/-- Finiteness over the Frobenius range passes to a finite extension of domains,
and the rank over that range is unchanged. -/
private theorem frobRange_extension (S R : Type*) [CommRing S] [IsDomain S]
    [CommRing R] [IsDomain R] [Algebra S R] [Module.Finite S R]
    (p : ℕ) [ExpChar S p] [ExpChar R p] [Module.Finite (frobenius S p).range S]
    (hinj : Function.Injective (algebraMap S R)) :
    Module.Finite (frobenius R p).range R ∧
      Module.finrank (frobenius R p).range R = Module.finrank (frobenius S p).range S := by
  let A := (frobenius S p).range
  let B := (frobenius R p).range
  let : Algebra A R := ((algebraMap S R).comp A.subtype).toAlgebra
  have : IsScalarTower A S R := IsScalarTower.of_algebraMap_eq' rfl
  -- Restrict the algebra map to the two Frobenius ranges.
  let f : A →+* B := (algebraMap A R).codRestrict B fun x => by
    obtain ⟨y, hy⟩ := x.property
    change ∃ z : R, frobenius R p z = algebraMap S R x.val
    exact ⟨algebraMap S R y, by rw [← hy, RingHom.map_frobenius]⟩
  let : Algebra A B := f.toAlgebra
  have : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite A R := Module.Finite.trans S R
  refine ⟨Module.Finite.of_restrictScalars_finite A B R, ?_⟩
  -- Frobenius identifies S → R with A → B.
  have hAB : Module.finrank S R = Module.finrank A B := by
    refine Algebra.finrank_eq_of_equiv_equiv
      (RingEquiv.ofLeftInverse (frobenius_inj S p).hasLeftInverse.choose_spec)
      (RingEquiv.ofLeftInverse (frobenius_inj R p).hasLeftInverse.choose_spec) ?_
    exact RingHom.ext fun x => Subtype.ext (map_pow (algebraMap S R) x p)
  have : Module.IsTorsionFree S R := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Module.IsTorsionFree B R :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr fun _ _ h => Subtype.ext h
  -- Compute the rank over A through B and through S, then cancel the common factor.
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := S) (M := R))
  calc
    Module.finrank S R * Module.finrank B R = Module.finrank A R := by
      rw [hAB, Module.IsTorsionFree.finrank_mul_finrank A B R]
    _ = Module.finrank S R * Module.finrank A S := by
      rw [mul_comm, Module.IsTorsionFree.finrank_mul_finrank A S R]

/-- Lemma 2.1. A domain finite over the power series ring in `t` variables over
a perfect field has rank `p ^ t` over its Frobenius range. -/
theorem finite_and_finrank_frobRange (k : Type*) [Field k] [PerfectField k]
    (t p : ℕ) [Fact p.Prime] [CharP k p] (R : Type*) [CommRing R] [IsDomain R]
    [CharP R p] [Algebra (MvPowerSeries (Fin t) k) R]
    [Module.Finite (MvPowerSeries (Fin t) k) R]
    (hinj : Function.Injective (algebraMap (MvPowerSeries (Fin t) k) R)) :
    Module.Finite (frobenius R p).range R ∧ Module.finrank (frobenius R p).range R = p ^ t := by
  have : IsDomain (MvPowerSeries (Fin t) k) := {}
  have : ExpChar (MvPowerSeries (Fin t) k) p :=
    expChar_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective p
  have : Module.Finite (frobenius (MvPowerSeries (Fin t) k) p).range
      (MvPowerSeries (Fin t) k) := Module.Finite.of_basis (frobBasis k t p)
  obtain ⟨hfin, hrank⟩ := frobRange_extension (MvPowerSeries (Fin t) k) R p hinj
  exact ⟨hfin, hrank.trans (finrank_frobRange k t p)⟩

end FreeFlags
