-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Endo
public import FreeFlags.ClosedSupport

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] {b p : ℕ}

/-- A nullhomotopy of scalar multiplication sends each cycle to a witness
that its scalar multiple is a boundary. -/
private theorem mem_annihilator_of_nullhomotopy (D T : Matrix (Fin b) (Fin b) R) (a : R)
    (hT : D * T + T * D = a • (1 : Matrix (Fin b) (Fin b) R)) :
    a ∈ Module.annihilator R (homology D) := by
  apply Module.mem_annihilator.mpr
  intro z
  induction z using Submodule.Quotient.induction_on with
  | _ x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨T *ᵥ x.val, ?_⟩
    have hx : D *ᵥ x.val = 0 := x.property
    change D *ᵥ (T *ᵥ x.val) = a • x.val
    simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, smul_mulVec,
      one_mulVec] using congrArg (fun A => A *ᵥ x.val) hT

variable [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing S]

/-- Finite length of flag homology persists if the radical of the extended
maximal ideal contains the maximal ideal of the target. -/
theorem Flag.h_map_lt_top_of_le_radical (P : Flag R p b) (hfin : h P.D < ⊤) (f : R →+* S)
    (hf : IsLocalRing.maximalIdeal S ≤ ((IsLocalRing.maximalIdeal R).map f).radical) :
    h (P.D.map f) < ⊤ := by
  obtain ⟨C, _, hC⟩ := P.exists_uniform_pow_nullhomotopy hfin
  rw [h, lt_top_iff_ne_top, Module.length_ne_top_iff]
  apply finite_length_closed
  intro q hq
  refine Set.mem_singleton_iff.mpr (PrimeSpectrum.ext ?_)
  refine le_antisymm (IsLocalRing.le_maximalIdeal q.isPrime.ne_top) (hf.trans ?_)
  rw [q.isPrime.radical_le_iff, Ideal.map_le_iff_le_comap]
  intro x hx
  obtain ⟨T, hT⟩ := hC x hx
  -- The mapped homotopy makes (f x)^C annihilate the new homology.
  apply Ideal.mem_comap.mpr
  apply q.isPrime.mem_of_pow_mem C
  apply Module.annihilator_le_of_mem_support hq
  apply mem_annihilator_of_nullhomotopy _ (T.map f)
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add f (map_add f), hT,
    Matrix.map_smul' f _ _ (map_mul f), map_pow, Matrix.map_one f (map_zero f) (map_one f)]

/-- Base change carrying the maximal ideal onto the target maximal ideal
preserves finite length of flag homology. -/
theorem Flag.h_map_lt_top (P : Flag R p b) (hfin : h P.D < ⊤) (f : R →+* S)
    (hf : (IsLocalRing.maximalIdeal R).map f = IsLocalRing.maximalIdeal S) :
    h (P.D.map f) < ⊤ :=
  P.h_map_lt_top_of_le_radical hfin f (hf.ge.trans Ideal.le_radical)

/-- Every Frobenius iterate preserves finite length of flag homology. -/
theorem Flag.h_iterateFrobenius_lt_top [IsNoetherianRing R] [Fact p.Prime] [CharP R p]
    (P : Flag R p b) (hfin : h P.D < ⊤) (e : ℕ) :
    h (P.D.map (iterateFrobenius R p e)) < ⊤ := by
  apply P.h_map_lt_top_of_le_radical hfin
  intro x hx
  exact ⟨p ^ e, Ideal.mem_map_of_mem (iterateFrobenius R p e) hx⟩

end FreeFlags
