-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Generic
public import FreeFlags.KRestrict
public import FreeFlags.KFunctor

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

/-- Under a surjection the two quotients by the annihilators are isomorphic. -/
private theorem supportDim_of_surjective (R U M : Type) [CommRing R] [CommRing U]
    [Algebra R U] [AddCommGroup M] [Module R M] [Module U M] [IsScalarTower R U M]
    [Module.Finite R M] [Module.Finite U M] (h : Function.Surjective (algebraMap R U)) :
    Module.supportDim R M = Module.supportDim U M := by
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
    Module.supportDim_eq_ringKrullDim_quotient_annihilator,
    ← Module.comap_annihilator (R := U)]
  exact (RingEquiv.ofBijective
    (Ideal.quotientMap (Module.annihilator U M) (algebraMap R U) le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective h⟩).ringKrullDim

/-- In a domain Frobenius identifies the acting ring with the Frobenius range. -/
theorem finite_finrank_frobPush (U : Type) [CommRing U] [IsDomain U]
    (p : ℕ) [ExpChar U p] [Module.Finite (frobenius U p).range U] :
    Module.Finite U (FrobPush U p U) ∧
      Module.finrank U (FrobPush U p U) = Module.finrank (frobenius U p).range U := by
  let i := RingEquiv.ofLeftInverse (frobenius_inj U p).hasLeftInverse.choose_spec
  let : CommRing (FrobPush U p U) := ‹CommRing U›
  let : Algebra U (FrobPush U p U) := (frobenius U p).toAlgebra
  let j : FrobPush U p U ≃+* U := RingEquiv.refl U
  refine ⟨Module.Finite.of_equiv_equiv i.symm j.symm ?_,
    Algebra.finrank_eq_of_equiv_equiv i j rfl⟩
  exact RingHom.ext fun x => congrArg Subtype.val (i.apply_symm_apply x)

/-- Lemma 2.1. A single lower-dimensional cokernel controls every Frobenius
step in the Koszul homology lengths of a prime quotient. -/
theorem koszulOn_prime_step (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing (IsLocalRing.ResidueField R) p]
    (P : PrimeSpectrum R) (t : ℕ) (ht : ringKrullDim (R ⧸ P.asIdeal) = t)
    (xs : ℕ → List R) (hxs : ∀ e, xs (e + 1) = (xs e).map (fun x => x ^ p)) :
    let U := R ⧸ P.asIdeal
    let _ : CharP U p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (algebraMap R U), CharP.cast_eq_zero R p, map_zero])
    Module.Finite (frobenius U p).range U →
    Module.finrank (frobenius U p).range U = p ^ t →
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q),
      Module.supportDim R Q < t ∧ ∀ e : ℕ,
        (koszulOn R U (xs (e + 1))).len ≤
          (↑(p ^ t : ℕ) : ℕ∞) * (koszulOn R U (xs e)).len + (koszulOn R Q (xs e)).len := by
  intro U hU hfin hrank
  -- The two actions agree because Frobenius commutes with the quotient map.
  let M := FrobPush R p U
  let : Module U M := (frobenius U p).toModule
  have : IsScalarTower R U M := IsScalarTower.of_algebraMap_smul fun r x => by
    change (algebraMap R U r) ^ p * (show U from x) = r ^ p • (show U from x)
    rw [Algebra.smul_def, map_pow]
  obtain ⟨hfinite, hr⟩ := finite_finrank_frobPush U p
  have : Module.Finite U M := hfinite
  have hM : p ^ t = Module.finrank U M := (hr.trans hrank).symm
  obtain ⟨f, hf, hdim⟩ := exists_generic_free_submodule (R := U) (M := M) ht hM
  let Q := M ⧸ f.range
  have : Module.Finite R Q := Module.Finite.trans U Q
  refine ⟨Q, inferInstance, inferInstance, inferInstance, ?_, fun e => ?_⟩
  · rw [supportDim_of_surjective R U Q Ideal.Quotient.mk_surjective]
    exact hdim
  · have h := koszulOn_len_subadditive (f.restrictScalars R) (f.range.mkQ.restrictScalars R)
      hf f.range.mkQ_surjective (LinearMap.exact_map_mkQ_range f) (xs e)
    rw [koszulOn_len_fin] at h
    rw [hxs, koszulOn, ← Differential.koszul_frobenius_len p U (xs e)]
    exact h

end FreeFlags
