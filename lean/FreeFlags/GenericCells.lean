-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Denominator
public import FreeFlags.OnPoint

@[expose] public section

noncomputable section
namespace FreeFlags

variable {R : Type} [CommRing R] {p r : ℕ}

/-- A full generic basis has one common denominator on a finite module. -/
theorem generic_denominator [IsDomain R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hr : Module.finrank R M = r) :
    ∃ (z : R) (f : (Fin r → R) →ₗ[R] M), z ≠ 0 ∧ Function.Injective f ∧
      ∀ y, ∃ x, f x = z • y := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hr.ge
  let f := Fintype.linearCombination R v
  have hf : Function.Injective f := hv.fintypeLinearCombination_injective
  have ht : Module.IsTorsion R (M ⧸ f.range) := by
    rw [← Module.finrank_eq_zero_iff_isTorsion, Submodule.finrank_quotient,
      LinearMap.finrank_range_of_inj hf, Module.finrank_fin_fun, hr, Nat.sub_self]
  obtain ⟨z, hz, hreg⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  rw [Submodule.annihilator_top] at hz
  refine ⟨z, f, mem_nonZeroDivisors_iff_ne_zero.mp hreg, hf, fun y => ?_⟩
  have h := Module.mem_annihilator.mp hz (f.range.mkQ y)
  rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ] at h
  exact h

abbrev CellIndex (p r : ℕ) := Fin (period p) × Fin r

variable [Fact p.Prime] [CharP R p]

/-- A copy of the generic basis in each Tate row in any input degree.
The scalar z is independent of the input degree. -/
theorem tate_generic_cells [IsDomain R] [Module.Finite R (FrobPush R p R)]
    (hr : Module.finrank R (FrobPush R p R) = r) :
    ∃ z : R, z ≠ 0 ∧ ∀ j : ZMod (period p),
      ∃ g : (CellIndex p r → R) →ₗ[R] FrobPush R p ((tateFunctor R p).H (point R p j)),
        Function.Injective g ∧ ∀ y, ∃ x, g x = z • y := by
  obtain ⟨z, f, hz, hf, hl⟩ := generic_denominator (R := R) _ hr
  refine ⟨z, hz, fun j => ?_⟩
  obtain ⟨e⟩ := tate_point R p j
  let u := restrictEquiv (frobenius R p) e
  let q : (CellIndex p r → R) →ₗ[R] (Fin (period p) → FrobPush R p R) :=
    LinearMap.pi fun i => f.comp (LinearMap.pi fun k => LinearMap.proj (i,k))
  let v : (Fin (period p) → FrobPush R p R) ≃ₗ[R] FrobPush R p (Fin (period p) → R) :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let w := v.trans u.symm
  refine ⟨w.toLinearMap.comp q, w.injective.comp ?_, fun y => ?_⟩
  · intro x y h
    funext ⟨i,k⟩
    exact congrFun (hf (a₁ := fun t => x (i,t)) (a₂ := fun t => y (i,t)) (congrFun h i)) k
  · choose x hx using fun i => hl (w.symm y i)
    refine ⟨Function.uncurry x, ?_⟩
    have hq : q (Function.uncurry x) = z • w.symm y := funext hx
    rw [LinearMap.comp_apply, hq, map_smul, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]

end FreeFlags
