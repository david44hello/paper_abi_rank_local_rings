-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

variable {R : Type*} [CommRing R] {p b : ℕ} (P : Flag R p b)

/-- The degree +1 part of an arbitrary matrix in the homogeneous basis of the flag. -/
def degreeOnePart (U : Matrix (Fin b) (Fin b) R) : Matrix (Fin b) (Fin b) R :=
  Matrix.of fun i j => if P.degree i = P.degree j + 1 then U i j else 0

theorem degreeOnePart_graded (U : Matrix (Fin b) (Fin b) R) (i j : Fin b)
    (h : P.degreeOnePart U i j ≠ 0) : P.degree i = P.degree j + 1 := by
  by_contra hij
  exact h (by simp [degreeOnePart, hij])

@[simp]
theorem degreeOnePart_idem (U : Matrix (Fin b) (Fin b) R) :
    P.degreeOnePart (P.degreeOnePart U) = P.degreeOnePart U := by
  ext i j
  by_cases hij : P.degree i = P.degree j + 1 <;> simp [degreeOnePart, hij]

/-- Since the differential lowers degree by one, projecting the homotopy to degree +1
projects its anticommutator with the differential to degree zero. -/
theorem degreeOnePart_anticommutator_apply (U : Matrix (Fin b) (Fin b) R) (i j : Fin b) :
    (P.D * P.degreeOnePart U + P.degreeOnePart U * P.D) i j =
      if P.degree i = P.degree j then (P.D * U + U * P.D) i j else 0 := by
  have left (k : Fin b) :
      P.D i k * P.degreeOnePart U k j =
        if P.degree i = P.degree j then P.D i k * U k j else 0 := by
    by_cases h : P.D i k = 0
    · simp [h]
    · have hk := eq_sub_iff_add_eq.mp (P.graded i k h)
      simp [degreeOnePart, ← hk, mul_ite]
  have right (k : Fin b) :
      P.degreeOnePart U i k * P.D k j =
        if P.degree i = P.degree j then U i k * P.D k j else 0 := by
    by_cases h : P.D k j = 0
    · simp [h]
    · have hk := eq_sub_iff_add_eq.mp (P.graded k j h)
      simp [degreeOnePart, hk, ite_mul]
  by_cases hij : P.degree i = P.degree j <;> simp [Matrix.mul_apply, left, right, hij]

/-- A scalar matrix is supported in degree zero, so the projected homotopy suffices. -/
theorem degreeOnePart_nullhomotopy (y : R) (U : Matrix (Fin b) (Fin b) R)
    (hU : P.D * U + U * P.D = y • 1) :
    P.D * P.degreeOnePart U + P.degreeOnePart U * P.D = y • 1 := by
  ext i j
  rw [P.degreeOnePart_anticommutator_apply, hU]
  split
  · rfl
  · rename_i hij
    have hne : i ≠ j := fun h => hij (congrArg P.degree h)
    simp [hne]

theorem exists_homogeneous_nullhomotopy (y : R) (U : Matrix (Fin b) (Fin b) R)
    (hU : P.D * U + U * P.D = y • 1) :
    ∃ V : Matrix (Fin b) (Fin b) R, P.D * V + V * P.D = y • 1 ∧
      ∀ i j, V i j ≠ 0 → P.degree i = P.degree j + 1 :=
  ⟨P.degreeOnePart U, P.degreeOnePart_nullhomotopy y U hU, P.degreeOnePart_graded U⟩

theorem degreeOnePart_contraction (U : Matrix (Fin b) (Fin b) R)
    (hU : P.D * U + U * P.D = 1) :
    P.D * P.degreeOnePart U + P.degreeOnePart U * P.D = 1 := by
  simpa only [one_smul] using
    P.degreeOnePart_nullhomotopy 1 U (by simpa only [one_smul] using hU)

/-- A contraction of the flattened differential gives a degree +1 chain contraction. -/
theorem exists_homogeneous_contraction (U : Matrix (Fin b) (Fin b) R)
    (hU : P.D * U + U * P.D = 1) :
    ∃ V : Matrix (Fin b) (Fin b) R, P.D * V + V * P.D = 1 ∧
      ∀ i j, V i j ≠ 0 → P.degree i = P.degree j + 1 :=
  ⟨P.degreeOnePart U, P.degreeOnePart_contraction U hU, P.degreeOnePart_graded U⟩

/-- The projected map takes the degree d summand into the degree d + 1 summand. -/
theorem degreeOnePart_mulVecLin_graded (U : Matrix (Fin b) (Fin b) R)
    (d : ZMod (period p)) (x : Fin b → R) (hx : ∀ j, x j ≠ 0 → P.degree j = d)
    (i : Fin b) (hi : (P.degreeOnePart U).mulVecLin x i ≠ 0) :
    P.degree i = d + 1 := by
  by_contra h
  apply hi
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : x j = 0
  · simp [hj]
  · simp [degreeOnePart, hx j hj, h]

/-- On the total module the projected map contracts the identity to zero. -/
theorem degreeOnePart_chain_contraction (U : Matrix (Fin b) (Fin b) R)
    (hU : P.D * U + U * P.D = 1) :
    P.D.mulVecLin.comp (P.degreeOnePart U).mulVecLin +
      (P.degreeOnePart U).mulVecLin.comp P.D.mulVecLin = LinearMap.id := by
  simpa only [Matrix.mulVecLin_add, Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
    using congrArg Matrix.mulVecLin (P.degreeOnePart_contraction U hU)

end FreeFlags.Flag
