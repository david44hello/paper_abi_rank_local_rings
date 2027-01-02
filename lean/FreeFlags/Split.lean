-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Mixed
public import FreeFlags.Pure

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open _root_.FreeFlags.Flag

variable {R : Type} [CommRing R] {p a b c : ℕ}

/-- The images give an injection, a surjection, zero composite and an
acyclic kernel modulo the image. The last condition is stated on cycles. -/
def ExactModulo (A B C : Differential R) (i : A.M →ₗ[R] B.M) (j : B.M →ₗ[R] C.M) : Prop :=
  Function.Injective i ∧ Function.Surjective j ∧ j.comp i = 0 ∧
    ∀ x, j x = 0 → B.d x ∈ i.range → ∃ y, j y = 0 ∧ x - B.d y ∈ i.range

variable [Fact p.Prime] [CharP R p]

/-- In prime characteristic the signed Tate construction carries an
adapted graded-split sequence of free flags to an exact sequence up to
the acyclic subquotient of mixed words. -/
theorem tate_split {U : Flag R p a} {P : Flag R p b} {Z : Flag R p c}
    (i : Morphism U P) (j : Morphism P Z) (h : Adapted i j) :
    ExactModulo U.rotationAction.total P.rotationAction.total Z.rotationAction.total
      i.rowMap j.rowMap := by
  obtain ⟨χ, l, r, hχ, hl, hr, hlo, hhi⟩ := h
  have hsum : i.matrix * l + r * j.matrix = 1 := by
    rw [hlo, hhi]
    ext s t
    by_cases he : s = t
    · subst t
      cases ht : χ s <;> simp [ht]
    · simp [Matrix.diagonal_apply_ne _ he, Matrix.one_apply_ne he]
  obtain ⟨hi, hj, hji⟩ := i.rowMap_of_complementary_retractions j hl hr hsum
  have hlow (z : P.RowSpace) : z ∈ i.rowMap.range ↔ Filtration.Below (P.weightRows χ) 0 z := by
    rw [i.range_rowMap_eq_range_weightRows_zero χ hl hlo, P.weightRows_below_zero_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact P.weightRows_idem χ 0 y
    · exact fun he => ⟨z, he⟩
  have hhigh (z : P.RowSpace) : j.rowMap z = 0 ↔
      Filtration.Below (P.weightRows χ) (p-1) z := by
    change z ∈ LinearMap.ker j.rowMap ↔ _
    rw [j.ker_rowMap_eq_ker_weightRows_p χ hr hhi,
      P.weightRows_below_pred_iff]
    exact Iff.rfl
  refine ⟨hi, hj, hji, ?_⟩
  intro x hx hdx
  obtain ⟨y, hy, hz⟩ := P.mixed_acyclic χ hχ x ((hhigh x).mp hx) ((hlow _).mp hdx)
  exact ⟨y, (hhigh y).mpr hy, (hlow _).mpr hz⟩

end FreeFlags
