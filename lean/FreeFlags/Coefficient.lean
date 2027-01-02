-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.ParameterMap
public import FreeFlags.ParameterRing
public import Mathlib.RingTheory.Smooth.AdicCompletion

@[expose] public section

noncomputable section
namespace FreeFlags

open IsLocalRing

/-- Evaluating at generators of the maximal ideal gives a surjection whenever
the coefficients already cover the residue field. -/
private theorem exists_surjective_of_coefficientField (R k : Type) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] [Algebra k R] (hk : Function.Surjective (algebraMap k (ResidueField R))) :
    ∃ (n : ℕ) (f : MvPowerSeries (Fin n) k →+* R), Function.Surjective f := by
  obtain ⟨n, x, hspan⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    ((isNoetherianRing_iff_ideal_fg R).mp inferInstance (maximalIdeal R))
  have hx : ∀ i, x i ∈ maximalIdeal R := by
    rw [← hspan]
    exact fun i => Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨alg, _, heval, hloc, hres⟩ := exists_parameterAlgebra hk x hx
  let S := MvPowerSeries (Fin n) k
  have hmap : (maximalIdeal S).map (algebraMap S R) = maximalIdeal R := by
    rw [ParameterRing.map_maximalIdeal_eq_span k n R, funext heval]
    exact hspan
  have : IsAdicComplete (maximalIdeal S) S := ParameterRing.isAdicComplete k n
  have : IsHausdorff ((maximalIdeal S).map (algebraMap S R)) R := by
    rw [hmap]
    infer_instance
  refine ⟨n, algebraMap S R, surjective_of_mk_map_comp_surjective (I := maximalIdeal S)
    (algebraMap S R) ?_⟩
  rw [hmap]
  exact hres.comp (residue_surjective (R := S))

/-- A complete Noetherian local ring in prime characteristic is a quotient of
a power series ring over its residue field, provided the latter is formally smooth
over the prime field. -/
theorem exists_surjective_mvPowerSeries (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    [IsAdicComplete (maximalIdeal R) R] [Algebra (ZMod p) R]
    [Algebra.FormallySmooth (ZMod p) (ResidueField R)] :
    ∃ (k : Type) (_ : Field k) (_ : CharP k p) (n : ℕ)
      (f : MvPowerSeries (Fin n) k →+* R), Function.Surjective f := by
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := maximalIdeal R) (AlgHom.id (ZMod p) (ResidueField R))
  let : Algebra (ResidueField R) R := s.toRingHom.toAlgebra
  refine ⟨ResidueField R, inferInstance, s.toRingHom.charP s.toRingHom.injective p,
    exists_surjective_of_coefficientField R (ResidueField R) ?_⟩
  exact fun a => ⟨a, DFunLike.congr_fun hs a⟩

end FreeFlags
