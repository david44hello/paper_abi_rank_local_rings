-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Functor
public import FreeFlags.Value

@[expose] public section

noncomputable section
namespace FreeFlags

namespace Flag

variable {R : Type} [CommRing R] {p b c : ℕ}

/-- Scaling each letter contributes one factor of the scalar to the word. -/
theorem wordMatrix_smul (r : R) (A : Matrix (Fin c) (Fin b) R) (n : ℕ) :
    wordMatrix (r • A) n = r ^ n • wordMatrix A n := by
  ext w v
  simp [wordMatrix_apply, Finset.prod_mul_distrib]

namespace Morphism

variable (P : Flag R p b) (r : R)

@[simp] theorem scalar_matrix : (scalar P r).matrix = r • 1 := rfl

variable [CharP R p]

theorem powerMap_scalar_pow (m : ℕ) :
    (scalar P r).powerMap m = r ^ (m+1) • (1 : Module.End R (P.power m).M) := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords m).injective
  rw [powerCoords_powerMap, scalar_matrix, wordMap, wordMatrix_smul, wordMatrix_one,
    Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.smul_apply,
    one_apply_eq_self, map_smul]

theorem powerMap_scalar : (scalar P r).powerMap (p-1) = P.powerScalar r := by
  rw [powerMap_scalar_pow, powerScalar, P.powerDiagonal_scalars (p-1) (fun _ => r)]
  simp

theorem rowMap_scalar_eq_rowsScalar : (scalar P r).rowMap = P.rowsScalar r := by
  unfold rowMap rowsScalar Differential.rows
  rw [powerMap_scalar]
  cases decide (p = 2) <;> rfl

/-- The induced map on all Tate rows is multiplication by the p-th power. -/
theorem rowMap_scalar [NeZero p] :
    (scalar P r).rowMap = r ^ p • (1 : Module.End R ((P.power (p-1)).rows p).M) :=
  (rowMap_scalar_eq_rowsScalar P r).trans (P.rowsScalar_eq r)

theorem rowMap_scalar_apply [NeZero p] (x : ((P.power (p-1)).rows p).M) :
    (scalar P r).rowMap x = r ^ p • x := by
  rw [rowMap_scalar, LinearMap.smul_apply, one_apply_eq_self]

end Morphism

end Flag

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]

/-- The total Tate differential of the degree-zero generator vanishes. -/
theorem generator_rotationAction_total_d :
    (generator R p).rotationAction.total.d = 0 :=
  generator_total_d (generator R p).rotationAction rfl

/-- The unique word on the generator gives one basis vector per Tate row. -/
def generatorTotalEquiv :
    (generator R p).rotationAction.total.M ≃ₗ[R] (Fin (period p) → R) :=
  let words := Pi.basisFun R (Fin (p-1+1) → Fin 1)
  let basis := (words.map ((generator R p).powerCoords (p-1)).symm).reindex
    (Equiv.ofUnique _ (Fin 1))
  let rows := ((generator R p).power (p-1)).rowsBasis p basis
  (rows.reindex (finCongr (Nat.mul_one (period p)))).equivFun

theorem generatorTotalEquiv_rowMap_scalar (r : R) (x : (generator R p).rotationAction.total.M) :
    generatorTotalEquiv R p ((Flag.Morphism.scalar (generator R p) r).rowMap x) =
      r ^ p • generatorTotalEquiv R p x :=
  (congrArg (generatorTotalEquiv R p)
    (Flag.Morphism.rowMap_scalar_apply (generator R p) r x)).trans
      (map_smul (generatorTotalEquiv R p) (r ^ p) x)

end FreeFlags
