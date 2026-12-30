-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
namespace FreeFlags

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Evaluate formal power series at a tuple in the maximal ideal. The target is
given its maximal-ideal topology and the coefficient field the discrete topology
only inside the proof. -/
theorem exists_parameterMap (k : Type*) [Field k] [Algebra k R]
    [IsAdicComplete (maximalIdeal R) R] {d : ℕ} (x : Fin d → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) :
    ∃ f : MvPowerSeries (Fin d) k →ₐ[k] R,
      (∀ i, f (MvPowerSeries.X i) = x i) ∧ IsLocalHom f.toRingHom := by
  let : UniformSpace k := ⊥
  let : WithIdeal R := ⟨maximalIdeal R⟩
  have : ContinuousSMul k R := DiscreteTopology.instContinuousSMul k R
  have hadic : IsAdic (maximalIdeal R) := rfl
  obtain ⟨hcomplete, hsep⟩ := hadic.isAdicComplete_iff.mp inferInstance
  have heval : MvPowerSeries.HasEval x := by
    refine ⟨fun i ↦ WithIdeal.isTopologicallyNilpotent_of_mem (hx i), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  refine ⟨MvPowerSeries.aeval heval, fun i ↦ ?_, ⟨fun p hp ↦ ?_⟩⟩
  · rw [MvPowerSeries.coe_aeval, MvPowerSeries.eval₂_X]
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  intro hzero
  have hopen : IsOpen (maximalIdeal R : Set R) := by
    simpa using (isAdic_iff.mp hadic).1 1
  have hclosed : IsClosed (maximalIdeal R : Set R) :=
    (maximalIdeal R).toAddSubgroup.isClosed_of_isOpen hopen
  -- Every nonconstant term contains a positive power of some x i.
  suffices MvPowerSeries.aeval heval p ∈ maximalIdeal R from this hp
  refine (MvPowerSeries.hasSum_aeval heval p).mem hclosed fun m ↦ ?_
  by_cases hm : m = 0
  · simp [hm, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hzero]
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm
  rw [Algebra.smul_def, Finsupp.prod]
  exact (maximalIdeal R).mul_mem_left _ <| (maximalIdeal R).prod_mem hi <|
    (maximalIdeal R).pow_mem_of_mem (hx i) _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))

/-- If the coefficient field maps onto the residue field, so does the map
on residue fields induced by any local algebra homomorphism over it. -/
theorem residueField_map_surjective {k S : Type*} [Field k] [Algebra k R]
    [CommRing S] [IsLocalRing S] [Algebra k S]
    (hk : Function.Surjective (algebraMap k (ResidueField R)))
    (f : S →ₐ[k] R) [IsLocalHom f.toRingHom] :
    Function.Surjective (ResidueField.map f.toRingHom) := by
  intro y
  obtain ⟨a, rfl⟩ := hk y
  exact ⟨residue S (algebraMap k S a), congrArg (residue R) (f.commutes a)⟩

/-- The algebra structure supplied by evaluation is compatible with the
coefficient field and gives a local map surjective on residue fields. -/
theorem exists_parameterAlgebra {k : Type*} [Field k] [Algebra k R]
    [IsAdicComplete (maximalIdeal R) R]
    (hk : Function.Surjective (algebraMap k (ResidueField R)))
    {d : ℕ} (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R) :
    let S := MvPowerSeries (Fin d) k
    ∃ _ : Algebra S R, IsScalarTower k S R ∧
      (∀ i, algebraMap S R (MvPowerSeries.X i) = x i) ∧
      ∃ _ : IsLocalHom (algebraMap S R),
        Function.Surjective (ResidueField.map (algebraMap S R)) := by
  obtain ⟨f, hf, hloc⟩ := exists_parameterMap k x hx
  let : Algebra (MvPowerSeries (Fin d) k) R := f.toRingHom.toAlgebra
  exact ⟨f.toRingHom.toAlgebra, IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm,
    hf, hloc, residueField_map_surjective hk f⟩

end FreeFlags
