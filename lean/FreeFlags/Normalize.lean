-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.KoszulGrowth
public import FreeFlags.ParameterMap
public import FreeFlags.ParameterRing
public import FreeFlags.SystemParams
public import FreeFlags.CompleteFinite
public import FreeFlags.PrimeDomain

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing MvPowerSeries

variable {R k : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [Field k] [Algebra k R] {d p : ℕ}

/-- Noether normalization for a complete equicharacteristic local ring
with given coefficient field. Evaluation on a system of parameters
produces the finite map. Dimension forces its injectivity. -/
theorem normalization [IsAdicComplete (maximalIdeal R) R]
    (hd : ringKrullDim R = d) (hk : Function.Surjective (algebraMap k (ResidueField R))) :
    let S := MvPowerSeries (Fin d) k
    ∃ (_ : Algebra S R) (_ : IsLocalHom (algebraMap S R)),
      Function.Surjective (ResidueField.map (algebraMap S R)) ∧ Module.Finite S R ∧
      Function.Injective (algebraMap S R) ∧ ringKrullDim S = d := by
  intro S
  obtain ⟨x, hx, C, hC⟩ := exists_system_of_parameters R hd
  obtain ⟨a, _, hmap, hloc, hres⟩ := exists_parameterAlgebra hk x hx
  have hdom : IsDomain (MvPowerSeries (Fin d) k) := {}
  have hnoeth : IsNoetherianRing S := by unfold S; infer_instance
  have hcomplete : IsAdicComplete (maximalIdeal S) S := ParameterRing.isAdicComplete k d
  have hpow : ∃ c : ℕ, maximalIdeal R ^ c ≤ (maximalIdeal S).map (algebraMap S R) := by
    refine ⟨C, ?_⟩
    rw [ParameterRing.map_maximalIdeal_eq_span k d R, funext hmap]
    exact hC
  have hfin : Module.Finite S R := moduleFinite_of_complete_of_maximalIdeal_pow_le hres hpow
  exact ⟨a, hloc, hres, hfin, algebraMap_injective_and_ringKrullDim_eq S R
    (X : Fin d → S) (ParameterRing.maximalIdeal_eq_span_X k d) hd⟩

theorem subrings [IsAdicComplete (maximalIdeal R) R] [PerfectField k] [CharP k p]
    (hk : Function.Surjective (algebraMap k (ResidueField R))) : PrimeSubrings R p := by
  intro P t ht
  have hc := primeQuotient_isAdicComplete P
  obtain ⟨a, _, _, hfin, hinj, _⟩ := normalization ht (primeQuotient_residue_surjective P hk)
  exact ⟨k, inferInstance, inferInstance, inferInstance, a, hfin, hinj⟩

omit [IsNoetherianRing R] in
theorem perfect_residue [PerfectField k] [Fact p.Prime] [CharP k p]
    (hk : Function.Surjective (algebraMap k (ResidueField R))) :
    PerfectRing (ResidueField R) p := by
  have : CharP (ResidueField R) p :=
    charP_of_injective_ringHom (algebraMap k (ResidueField R)).injective p
  refine ⟨frobenius_inj _ _, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := hk y
  obtain ⟨a, ha⟩ := (PerfectRing.bijective_frobenius (R := k) (p := p)).2 z
  exact ⟨algebraMap k (ResidueField R) a, (map_pow _ _ _).symm.trans (congrArg _ ha)⟩

end FreeFlags
