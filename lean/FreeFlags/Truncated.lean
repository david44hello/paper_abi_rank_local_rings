-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Specialize

@[expose] public section

noncomputable section
namespace FreeFlags

open IsLocalRing Polynomial
open scoped Pointwise

variable {k R A B M : Type*}

/-- Quotienting by an ideal and by a scalar commutes. Both orders give
the quotient of the original module by the sum of the two submodules. -/
def fiberQuotientEquiv [CommRing A] [AddCommGroup M] [Module A M] (I : Ideal A) (r : A) :
    (Fiber M r ⧸ (I • (⊤ : Submodule A (Fiber M r)))) ≃ₗ[A]
      Fiber (M ⧸ (I • (⊤ : Submodule A M))) r := by
  let P := r • (⊤ : Submodule A M)
  let Q := I • (⊤ : Submodule A M)
  have hQ : Q.map P.mkQ = I • ⊤ := by
    simp only [Q, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  have hP : P.map Q.mkQ = r • ⊤ := by
    simp only [P, Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ]
  exact Submodule.quotEquivOfEq _ _ hQ.symm ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup P Q ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (sup_comm P Q) ≪≫ₗ
    (Submodule.quotientQuotientEquivQuotientSup Q P).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hP

/-- Move the truncation inside the fiber, extending the coefficient ideal
to the larger ring so that the quotient retains its action. -/
def truncateFiberEquiv [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] (n : ℕ) (r : A) :
    Truncate R (Fiber M r) n ≃ₗ[R]
      Fiber (M ⧸ (((maximalIdeal R) ^ n).map (algebraMap R A) • (⊤ : Submodule A M))) r := by
  let I := (maximalIdeal R) ^ n
  have h : (I.map (algebraMap R A) • (⊤ : Submodule A (Fiber M r))).restrictScalars R =
      I • ⊤ := by rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  exact Submodule.quotEquivOfEq _ _ h.symm ≪≫ₗ
    (fiberQuotientEquiv (M := M) (I.map (algebraMap R A)) r).restrictScalars R

/-- Taking a fiber at the image of a scalar commutes with restricting scalars. -/
def fiberMapEquiv [CommRing B] [CommRing A] [Algebra B A] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower B A M] (r : B) :
    Fiber M (algebraMap B A r) ≃ₗ[B] Fiber M r := by
  have h : (algebraMap B A r • (⊤ : Submodule A M)).restrictScalars B =
      r • ⊤ := by rw [element_smul_restrictScalars, Submodule.restrictScalars_top]
  exact Submodule.quotEquivOfEq _ _ h

/-- A coefficient field mapping onto the residue field preserves length,
including infinite length. -/
theorem length_eq_of_residue_surjective [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (h : Function.Surjective (algebraMap k (ResidueField R))) :
    Module.length R M = Module.length k M := by
  have hs : Function.Surjective (algebraMap (ResidueField k) (ResidueField R)) := by
    intro a
    obtain ⟨x, rfl⟩ := h a
    exact ⟨residue k x, rfl⟩
  rw [length_restrictScalars k R M, Module.length_eq_of_surjective (M := ResidueField R) hs,
    Module.length_eq_one (ResidueField R) (ResidueField R), mul_one]

private theorem finite_quotient_power [CommRing B] [CommRing A] [Algebra B A]
    [IsNoetherianRing A] (I : Ideal A) [Module.Finite B (A ⧸ I)] (n : ℕ) :
    Module.Finite B (A ⧸ I ^ n) := by
  cases n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    infer_instance
  | succ n =>
    have hle : I ^ (n + 1) ≤ I := Ideal.pow_le_self n.succ_ne_zero
    refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ B hle)
      (Ideal.Quotient.factor_surjective hle) ?_ (IsNoetherian.noetherian _)
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk I a = 0 at ha
    apply mem_nilradical.mpr
    refine ⟨n + 1, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp ha) _

private theorem finite_quotient_smul [CommRing B] [CommRing A] [Algebra B A]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower B A M] [Module.Finite A M]
    (I : Ideal A) [Module.Finite B (A ⧸ I)] :
    Module.Finite B (M ⧸ (I • (⊤ : Submodule A M))) := by
  have : Module.Finite (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) :=
    Module.Finite.of_restrictScalars_finite A _ _
  exact Module.Finite.trans (A ⧸ I) _

attribute [local instance] Polynomial.algebra

/-- The polynomial algebra modulo the extension of a power of the maximal
ideal is finite over the polynomial ring of the coefficient field. -/
theorem finite_polynomial_truncation [Field k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R]
    (h : Function.Surjective (algebraMap k (ResidueField R))) (n : ℕ) :
    Module.Finite k[X] (R[X] ⧸ ((maximalIdeal R) ^ n).map (algebraMap R R[X])) := by
  let I := (maximalIdeal R).map (algebraMap R R[X])
  have hs : Function.Surjective (algebraMap k[X] (R[X] ⧸ I)) := by
    intro p
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨q, hq⟩ := Polynomial.map_surjective _ h (p.map (residue R))
    refine ⟨q, Ideal.Quotient.eq.mpr ?_⟩
    change q.map (algebraMap k R) - p ∈ (maximalIdeal R).map (C : R →+* R[X])
    rw [← ker_residue, ← Polynomial.ker_mapRingHom, RingHom.mem_ker, map_sub, sub_eq_zero,
      coe_mapRingHom, Polynomial.map_map]
    exact hq
  have : Module.Finite k[X] (R[X] ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap k[X] (R[X] ⧸ I)) hs
  rw [Ideal.map_pow]
  exact finite_quotient_power I n

universe u

/-- One finite polynomial module computes every fiber length at a fixed
truncation order. The module is `M` modulo the action of the `n`th power
of the maximal ideal, with scalars restricted from `R[X]` to `k[X]`. -/
theorem exists_truncated_fibers [Field k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Algebra k R] {M : Type u} [AddCommGroup M]
    [Module R[X] M] [Module R M] [IsScalarTower R R[X] M] [Module.Finite R[X] M]
    (h : Function.Surjective (algebraMap k (ResidueField R))) (n : ℕ) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module k[X] U) (_ : Module k U)
      (_ : IsScalarTower k k[X] U) (_ : Module.Finite k[X] U), ∀ x : k,
        Module.length R (Truncate R (Fiber M (X - C (algebraMap k R x))) n) =
          Module.length k (Fiber U (X - C x)) := by
  let : Module k[X] M := Module.compHom M (algebraMap k[X] R[X])
  have : IsScalarTower k[X] R[X] M := .of_compHom _ _ _
  let : Module k M := Module.compHom M (algebraMap k R[X])
  have : IsScalarTower k R[X] M := .of_compHom _ _ _
  have : IsScalarTower k R M := .to₁₂₄ k R R[X] M
  have : IsScalarTower k k[X] M := .to₁₂₄ k k[X] R[X] M
  let I := ((maximalIdeal R) ^ n).map (algebraMap R R[X])
  let U := M ⧸ (I • (⊤ : Submodule R[X] M))
  have : Module.Finite k[X] (R[X] ⧸ I) := finite_polynomial_truncation h n
  have hU : Module.Finite k[X] U := finite_quotient_smul I
  refine ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, hU, ?_⟩
  intro x
  let t := algebraMap k[X] R[X] (X - C x)
  have hx : t = X - C (algebraMap k R x) := by
    unfold t
    rw [map_sub, Polynomial.algebraMap_def, coe_mapRingHom, map_X, map_C]
  rw [← hx]
  calc
    _ = Module.length R (Fiber U t) := (truncateFiberEquiv (M := M) (R := R) n t).length_eq
    _ = Module.length k (Fiber U t) := length_eq_of_residue_surjective h
    _ = Module.length k (Fiber U (X - C x)) :=
      ((fiberMapEquiv (A := R[X]) (M := U) (X - C x)).restrictScalars k).length_eq

end FreeFlags
