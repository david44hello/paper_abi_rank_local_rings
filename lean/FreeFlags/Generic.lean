-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.RingTheory.KrullDimension.Module

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module.Finite R M]

/-- A finite torsion module has smaller support dimension than its finite-dimensional
base ring. The zero module has support dimension `⊥`, so this includes `d = 0`. -/
lemma supportDim_lt_of_isTorsion {d : ℕ} (hd : ringKrullDim R = d)
    (hM : Module.IsTorsion R M) : Module.supportDim R M < d := by
  obtain ⟨x, hx, hxreg⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  rw [Submodule.annihilator_top] at hx
  have hle : Module.supportDim R M + 1 ≤ d := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator, ← hd]
    exact ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk _)
      Ideal.Quotient.mk_surjective hxreg (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hlt : (d : WithBot ℕ∞) < d + 1 := by
    rw [← Nat.cast_add_one]
    exact_mod_cast Nat.lt_succ_self d
  exact lt_of_not_ge fun h ↦ hlt.not_ge ((add_le_add_left h 1).trans hle)

/-- The generic free submodule used in Lemma 2.1 and Proposition 4.2.
A full-rank independent family gives an injection with lower-dimensional cokernel. -/
theorem exists_generic_free_submodule [IsDomain R] {d r : ℕ}
    (hd : ringKrullDim R = d) (hr : r = Module.finrank R M) :
    ∃ f : (Fin r → R) →ₗ[R] M, Function.Injective f ∧
      Module.supportDim R (M ⧸ f.range) < d := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hr.le
  let f := Fintype.linearCombination R v
  have hf : Function.Injective f := hv.fintypeLinearCombination_injective
  refine ⟨f, hf, supportDim_lt_of_isTorsion hd ?_⟩
  rw [← Module.finrank_eq_zero_iff_isTorsion, Submodule.finrank_quotient,
    LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun, hr, Nat.sub_self]

end FreeFlags
