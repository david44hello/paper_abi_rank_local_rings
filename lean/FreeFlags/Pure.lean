-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Weight

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p a b c : ℕ}

/-! The retractions only split the underlying modules. We therefore lift
arbitrary rectangular matrices to the tensor power and to its resolution rows. -/

section Matrices

variable [CharP R p] (U : Flag R p a) (P : Flag R p b) (Z : Flag R p c)

/-- The p-fold power of a matrix in the word coordinates of the two flags. -/
def matrixPowerMap (A : Matrix (Fin b) (Fin a) R) : U.Space →ₗ[R] P.Space :=
  (P.powerCoords (p-1)).symm.toLinearMap.comp
    ((wordMap A (p-1+1)).comp (U.powerCoords (p-1)).toLinearMap)

theorem powerCoords_matrixPowerMap (A : Matrix (Fin b) (Fin a) R) (x : U.Space) :
    P.powerCoords (p-1) (U.matrixPowerMap P A x) =
      wordMap A (p-1+1) (U.powerCoords (p-1) x) :=
  (P.powerCoords (p-1)).apply_symm_apply _

/-- Transport `wordMap_comp`, the linear-map form of `wordMatrix_mul`, through the
word coordinates of the three flags. -/
theorem matrixPowerMap_mul (B : Matrix (Fin c) (Fin b) R) (A : Matrix (Fin b) (Fin a) R) :
    U.matrixPowerMap Z (B * A) = (P.matrixPowerMap Z B).comp (U.matrixPowerMap P A) := by
  apply LinearMap.ext
  intro x
  apply (Z.powerCoords (p-1)).injective
  rw [powerCoords_matrixPowerMap, wordMap_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    powerCoords_matrixPowerMap, powerCoords_matrixPowerMap]

@[simp] theorem matrixPowerMap_one : P.matrixPowerMap P 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [powerCoords_matrixPowerMap, wordMap_id]
  rfl

@[simp] theorem matrixPowerMap_zero : U.matrixPowerMap P 0 = 0 := by
  have hz : wordMatrix (0 : Matrix (Fin b) (Fin a) R) (p-1+1) = 0 := by
    ext w v
    simp [wordMatrix_apply]
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [powerCoords_matrixPowerMap, wordMap, hz, Matrix.mulVecLin_zero,
    LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

variable [Fact p.Prime]

/-- Apply a matrix in word coordinates on every row, without a chain condition. -/
def matrixRowMap (A : Matrix (Fin b) (Fin a) R) : U.RowSpace →ₗ[R] P.RowSpace :=
  Differential.mapRowComplex _ _ (U.matrixPowerMap P A) (decide (p = 2))

theorem matrixRowMap_mul (B : Matrix (Fin c) (Fin b) R) (A : Matrix (Fin b) (Fin a) R) :
    U.matrixRowMap Z (B * A) = (P.matrixRowMap Z B).comp (U.matrixRowMap P A) := by
  unfold matrixRowMap
  rw [matrixPowerMap_mul U P Z, Differential.mapRowComplex_comp]
  rfl

@[simp] theorem matrixRowMap_one : P.matrixRowMap P 1 = LinearMap.id := by
  rw [matrixRowMap, matrixPowerMap_one, Differential.mapRowComplex_id]
  rfl

@[simp] theorem matrixRowMap_zero : U.matrixRowMap P 0 = 0 := by
  have hz (V W : Differential R) (oneRow : Bool) :
      Differential.mapRowComplex V W 0 oneRow = 0 := by
    cases oneRow <;> rfl
  rw [matrixRowMap, matrixPowerMap_zero, hz]
  rfl

end Matrices

/-- In the word basis a diagonal acts by the product of its letter coefficients. -/
theorem wordMatrix_diagonal (d : Fin b → R) (n : ℕ) :
    wordMatrix (Matrix.diagonal d) n = Matrix.diagonal (fun w => ∏ k, d (w k)) := by
  ext w v
  by_cases h : w = v
  · subst v
    simp [wordMatrix_apply]
  rw [Matrix.diagonal_apply_ne _ h, wordMatrix_apply]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.diagonal_apply_ne d hk)

private theorem weight_pure_iff {n : ℕ} (u : Fin n → Bool) (side : Bool) :
    weight id u = (if side then n else 0) ↔ ∀ k, u k = side := by
  cases side
  · simp [weight]
  · simpa [weight] using
      (Finset.card_filter_eq_iff (s := Finset.univ) (p := fun k => u k = true))

section Pure

variable [CharP R p] [Fact p.Prime] (P : Flag R p b) (χ : Fin b → Bool)

/-- Selecting one side in every tensor factor selects precisely one extreme weight. -/
theorem matrixPowerMap_pure (side : Bool) :
    P.matrixPowerMap P (Matrix.diagonal fun i => if χ i = side then 1 else 0) =
      P.weightProj χ (if side then p else 0) := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [powerCoords_matrixPowerMap, wordMap, wordMatrix_diagonal, weightProj, powerCoords_diag]
  funext w
  have hw := weight_pure_iff (χ ∘ w) side
  rw [show (if side then p-1+1 else 0) = (if side then p else 0) by
    rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos]] at hw
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Fintype.prod_boole]
  split
  next h => rw [ite_eq_left (hw.mpr h)]
  next h => rw [ite_eq_right (mt hw.mp h)]

/-- The same extreme-weight projection on each resolution row. -/
theorem matrixRowMap_pure (side : Bool) :
    P.matrixRowMap P (Matrix.diagonal fun i => if χ i = side then 1 else 0) =
      P.weightRows χ (if side then p else 0) := by
  have h (W : Differential R) (L : Module.End R W.M) (oneRow : Bool) :
      Differential.mapRowComplex W W L oneRow = TateAction.traceRowMap W L oneRow := by
    cases oneRow <;> rfl
  rw [matrixRowMap, matrixPowerMap_pure, h]
  rfl

end Pure

namespace Morphism

variable [CharP R p] [Fact p.Prime] {U : Flag R p a} {P : Flag R p b} {Z : Flag R p c}
  (f : Morphism U P) (g : Morphism P Z)
  {i' : Matrix (Fin a) (Fin b) R} {j' : Matrix (Fin b) (Fin c) R}

theorem rowMap_eq_matrixRowMap : f.rowMap = U.matrixRowMap P f.matrix := rfl

theorem rowMap_leftInverse (hi : i' * f.matrix = 1) :
    Function.LeftInverse (P.matrixRowMap U i') f.rowMap := by
  have h := U.matrixRowMap_mul P U i' f.matrix
  rw [hi, matrixRowMap_one] at h
  exact fun x => LinearMap.congr_fun h.symm x

theorem rowMap_rightInverse (hj : g.matrix * j' = 1) :
    Function.RightInverse (Z.matrixRowMap P j') g.rowMap := by
  have h := Z.matrixRowMap_mul P Z g.matrix j'
  rw [hj, matrixRowMap_one] at h
  exact fun x => LinearMap.congr_fun h.symm x

theorem rowMap_injective (hi : i' * f.matrix = 1) : Function.Injective f.rowMap :=
  (f.rowMap_leftInverse hi).injective

theorem rowMap_surjective (hj : g.matrix * j' = 1) : Function.Surjective g.rowMap :=
  (g.rowMap_rightInverse hj).surjective

theorem rowMap_comp_eq_zero (g : Morphism P Z) (f : Morphism U P)
    (hgf : g.matrix * f.matrix = 0) :
    g.rowMap.comp f.rowMap = 0 := by
  rw [← rowMap_comp, rowMap_eq_matrixRowMap, comp_matrix, hgf, matrixRowMap_zero]
  rfl

/-- Complementarity already forces the composite to vanish. Only the matrix
identities are needed, even when the retractions do not commute with the differentials. -/
theorem rowMap_of_complementary_retractions (hi : i' * f.matrix = 1)
    (hj : g.matrix * j' = 1) (hsum : f.matrix * i' + j' * g.matrix = 1) :
    Function.Injective f.rowMap ∧ Function.Surjective g.rowMap ∧
      g.rowMap.comp f.rowMap = 0 := by
  refine ⟨f.rowMap_injective hi, g.rowMap_surjective hj, g.rowMap_comp_eq_zero f ?_⟩
  have h := congrArg (fun A => g.matrix * (A * f.matrix)) hsum
  simp only [Matrix.add_mul, Matrix.mul_assoc f.matrix, Matrix.mul_assoc j', hi, Matrix.mul_one,
    Matrix.mul_add, ← Matrix.mul_assoc g.matrix j', hj, Matrix.one_mul] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

variable (χ : Fin b → Bool)

/-- The low-cell projector factors through the inclusion on rows. -/
theorem weightRows_zero_eq_comp
    (hlo : f.matrix * i' = Matrix.diagonal fun i => if χ i = false then 1 else 0) :
    P.weightRows χ 0 = f.rowMap.comp (P.matrixRowMap U i') := by
  exact (P.matrixRowMap_pure χ false).symm.trans
    (hlo ▸ P.matrixRowMap_mul U P f.matrix i')

/-- The high-cell projector factors through the projection on rows. -/
theorem weightRows_p_eq_comp
    (hhi : j' * g.matrix = Matrix.diagonal fun i => if χ i = true then 1 else 0) :
    P.weightRows χ p = (Z.matrixRowMap P j').comp g.rowMap := by
  exact (P.matrixRowMap_pure χ true).symm.trans
    (hhi ▸ P.matrixRowMap_mul Z P j' g.matrix)

theorem range_rowMap_eq_range_weightRows_zero (hi : i' * f.matrix = 1)
    (hlo : f.matrix * i' = Matrix.diagonal fun i => if χ i = false then 1 else 0) :
    LinearMap.range f.rowMap = LinearMap.range (P.weightRows χ 0) := by
  rw [f.weightRows_zero_eq_comp χ hlo]
  exact (LinearMap.range_comp_of_range_eq_top f.rowMap
    (LinearMap.range_eq_top.mpr (f.rowMap_leftInverse hi).surjective)).symm

theorem ker_rowMap_eq_ker_weightRows_p (hj : g.matrix * j' = 1)
    (hhi : j' * g.matrix = Matrix.diagonal fun i => if χ i = true then 1 else 0) :
    LinearMap.ker g.rowMap = LinearMap.ker (P.weightRows χ p) := by
  rw [g.weightRows_p_eq_comp χ hhi]
  exact (LinearMap.ker_comp_of_ker_eq_bot g.rowMap
    (LinearMap.ker_eq_bot.mpr (g.rowMap_rightInverse hj).injective)).symm

end Morphism

end FreeFlags.Flag
