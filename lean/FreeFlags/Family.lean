-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Specialize

@[expose] public section

noncomputable section
open scoped ENat Pointwise
namespace FreeFlags

open Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Evaluation embeds the fiber of homology into the homology of the evaluated
matrix, giving equality of lengths when the scalar is regular on homology. -/
theorem fiber_length_eval (D : Matrix (Fin n) (Fin n) R[X]) (hsq : D * D = 0) (x : R) :
    Module.length R (Fiber (homology D) (X - C x)) ≤ h (D.map (Polynomial.eval x)) ∧
    (Function.Injective (fun z : homology D => (X - C x) • z) →
      h (D.map (Polynomial.eval x)) ≤ Module.length R (Fiber (homology D) (X - C x))) := by
  -- Restrict the action on the evaluated vectors along evaluation at x.
  let _ : Module R[X] (Fin n → R) := Module.compHom _ (evalRingHom x)
  let _ : IsScalarTower R R[X] (Fin n → R) := IsScalarTower.of_algebraMap_smul fun a v => by
    change Polynomial.eval x (C a) • v = a • v
    rw [eval_C]
  let f : (Fin n → R[X]) →ₗ[R[X]] (Fin n → R) :=
    { toFun := fun v i => Polynomial.eval x (v i)
      map_add' := fun _ _ => funext fun _ => eval_add
      map_smul' := fun _ _ => funext fun _ => eval_mul }
  let E := (D.map (Polynomial.eval x)).mulVecLin
  let e : (Fin n → R) →ₗ[R[X]] (Fin n → R) :=
    { toFun := E
      map_add' := map_add E
      map_smul' := fun p v => map_smul E (Polynomial.eval x p) v }
  have hd (v : Fin n → R[X]) : D.mulVecLin (D.mulVecLin v) = 0 := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hsq,
      Matrix.zero_mulVec]
  have hr : Function.Injective (fun v : Fin n → R[X] => (X - C x) • v) := by
    intro v w h
    exact funext fun i => (monic_X_sub_C x).isRegular.left (congrFun h i)
  have hf : Function.Surjective f :=
    fun v => ⟨fun i => C (v i), funext fun _ => eval_C⟩
  have hker (v : Fin n → R[X]) : f v = 0 ↔ ∃ w, (X - C x) • w = v := by
    constructor
    · intro hv
      exact ⟨fun i => v i /ₘ (X - C x),
        funext fun i => mul_divByMonic_eq_iff_isRoot.mpr (congrFun hv i)⟩
    · rintro ⟨w, rfl⟩
      funext i
      change Polynomial.eval x ((X - C x) * w i) = 0
      rw [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have he (v : Fin n → R[X]) : e (f v) = f (D.mulVecLin v) :=
    funext fun i => ((evalRingHom x).map_mulVec D v i).symm
  exact fiber_length (R := R) D.mulVecLin hd (X - C x) hr e f hf hker he

/-- Polynomial generators of the homology also generate its fiber over R,
since the quotient map is semilinear for evaluation. -/
theorem finite_fiber_eval [IsNoetherianRing R] (D : Matrix (Fin n) (Fin n) R[X]) (x : R) :
    Module.Finite R (Fiber (homology D) (X - C x)) := by
  let P := (X - C x) • (⊤ : Submodule R[X] (homology D))
  let q : homology D →ₛₗ[evalRingHom x] Fiber (homology D) (X - C x) :=
    { toFun := P.mkQ
      map_add' := map_add P.mkQ
      map_smul' := by
        intro p z
        refine (Submodule.Quotient.eq P (x := p • z) (y := p.eval x • z)).mpr ?_
        obtain ⟨a, ha⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := x)
        rw [← IsScalarTower.algebraMap_smul R[X] (p.eval x), Polynomial.algebraMap_eq,
          ← sub_smul, ha, mul_smul]
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
          ⟨a • z, Submodule.mem_top, rfl⟩ }
  exact Module.Finite.of_surjective q P.mkQ_surjective

end FreeFlags
