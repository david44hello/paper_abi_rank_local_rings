-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Functor
public import FreeFlags.Contract
public import FreeFlags.Homogeneous

@[expose] public section

noncomputable section
open scoped Matrix
namespace FreeFlags.Flag.Morphism

variable {R : Type} [CommRing R] {p b c : ℕ} {P : Flag R p b} {Q : Flag R p c}
  (f : Morphism P Q)

/-- The cone differential in the order Q, P[1]. -/
def coneMatrix : Matrix (Fin c ⊕ Fin b) (Fin c ⊕ Fin b) R :=
  Matrix.fromBlocks Q.D f.matrix 0 (-P.D)

theorem coneMatrix_square : f.coneMatrix * f.coneMatrix = 0 := by
  simp only [coneMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_neg, Matrix.neg_mul, Q.square, P.square, f.chain, add_neg_cancel,
    neg_zero, add_zero, Matrix.fromBlocks_zero]

/-- Listing Q first makes every entry in the off-diagonal block strictly lowering.
The shift of P makes this block homogeneous of degree -1. -/
def cone : Flag R p (c + b) where
  D := Matrix.reindexRingEquiv R finSumFinEquiv f.coneMatrix
  degree := Sum.elim Q.degree (fun i => P.degree i + 1) ∘ finSumFinEquiv.symm
  square := by rw [← map_mul, f.coneMatrix_square, map_zero]
  lowers i j h := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    change f.coneMatrix (finSumFinEquiv.symm (finSumFinEquiv i))
      (finSumFinEquiv.symm (finSumFinEquiv j)) ≠ 0 at h
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    rcases i with i | i <;> rcases j with j | j
    · exact Q.lowers i j h
    · change i.val < c + j.val
      omega
    · exact (h rfl).elim
    · change c + i.val < c + j.val
      exact Nat.add_lt_add_left (P.lowers i j (neg_ne_zero.mp h)) _
  graded i j h := by
    change f.coneMatrix (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) ≠ 0 at h
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = a, finSumFinEquiv.symm j = d at h ⊢
    rcases a with i | i <;> rcases d with j | j
    · exact Q.graded i j h
    · simpa only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel_right] using f.graded i j h
    · exact (h rfl).elim
    · simp only [Sum.elim_inr, P.graded i j (neg_ne_zero.mp h),
        sub_add_cancel, add_sub_cancel_right]

theorem coneMatrix_mulVec (z : Fin c ⊕ Fin b → R) :
    f.coneMatrix *ᵥ z = Sum.elim
      (Q.D *ᵥ (z ∘ Sum.inl) + f.matrix *ᵥ (z ∘ Sum.inr)) (-(P.D *ᵥ (z ∘ Sum.inr))) := by
  rw [coneMatrix, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec]

variable
  (hsurj : ∀ y, Q.D *ᵥ y = 0 → ∃ x z, P.D *ᵥ x = 0 ∧ Q.D *ᵥ z = y - f.matrix *ᵥ x)
  (hinj : ∀ x, P.D *ᵥ x = 0 → (∃ y, Q.D *ᵥ y = f.matrix *ᵥ x) → ∃ u, P.D *ᵥ u = x)

include hsurj hinj

/-- Injectivity first fills the P coordinate of a cone cycle. Surjectivity
then fills the remaining Q cycle, allowing a correction by a P cycle. -/
theorem coneMatrix_acyclic (z : Fin c ⊕ Fin b → R) (hz : f.coneMatrix *ᵥ z = 0) :
    ∃ w, f.coneMatrix *ᵥ w = z := by
  let y := z ∘ Sum.inl
  let x := z ∘ Sum.inr
  rw [f.coneMatrix_mulVec] at hz
  have hy : Q.D *ᵥ y + f.matrix *ᵥ x = 0 := funext fun i => congrFun hz (.inl i)
  have hx : -(P.D *ᵥ x) = 0 := funext fun i => congrFun hz (.inr i)
  obtain ⟨u, hu⟩ := hinj x (neg_eq_zero.mp hx)
    ⟨-y, by rw [Matrix.mulVec_neg, eq_neg_of_add_eq_zero_left hy, neg_neg]⟩
  have hcycle : Q.D *ᵥ (y + f.matrix *ᵥ u) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← f.chain, ← Matrix.mulVec_mulVec, hu, hy]
  obtain ⟨v, w, hv, hw⟩ := hsurj _ hcycle
  refine ⟨Sum.elim w (v - u), ?_⟩
  rw [f.coneMatrix_mulVec]
  change Sum.elim (Q.D *ᵥ w + f.matrix *ᵥ (v - u)) (-(P.D *ᵥ (v - u))) = z
  have htop : Q.D *ᵥ w + f.matrix *ᵥ (v - u) = y := by
    rw [hw, Matrix.mulVec_sub]
    abel
  rw [htop, Matrix.mulVec_sub, hv, hu, zero_sub, neg_neg]
  funext i
  cases i <;> rfl

theorem cone_acyclic (z : Fin (c + b) → R) (hz : f.cone.D *ᵥ z = 0) :
    ∃ w, f.cone.D *ᵥ w = z := by
  simp only [cone, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
    Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.comp_symm_eq] at hz ⊢
  obtain ⟨w, hw⟩ := f.coneMatrix_acyclic hsurj hinj (z ∘ finSumFinEquiv) hz
  exact ⟨w ∘ finSumFinEquiv.symm, by simpa only [Function.comp_assoc,
    Equiv.symm_comp_self, Function.comp_id] using hw⟩

/-- Transport the degree-one contraction back to the block coordinates. -/
theorem coneMatrix_contraction :
    ∃ S : Matrix (Fin c ⊕ Fin b) (Fin c ⊕ Fin b) R,
      f.coneMatrix * S + S * f.coneMatrix = 1 ∧
      ∀ i j, S i j ≠ 0 →
        Sum.elim Q.degree (fun k => P.degree k + 1) i =
          Sum.elim Q.degree (fun k => P.degree k + 1) j + 1 := by
  obtain ⟨U, hU⟩ := flag_contraction f.cone.D f.cone.lowers f.cone.square
    (f.cone_acyclic hsurj hinj)
  obtain ⟨V, hV, hdeg⟩ := f.cone.exists_homogeneous_contraction U hU
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := c) (n := b))
  refine ⟨e.symm V, e.injective ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_one, RingEquiv.apply_symm_apply]
    exact hV
  · intro i j hij
    simpa only [cone, Function.comp_apply, Equiv.symm_apply_apply] using
      hdeg (finSumFinEquiv i) (finSumFinEquiv j) hij

/-- An isomorphism on ungraded cycles modulo boundaries has a degree-zero
homotopy inverse. In a degree-one contraction of the cone, block (2,1) gives
the inverse, block (2,2) the homotopy on P and minus block (1,1) the one on Q. -/
theorem homotopy_inverse_of_quasiIso :
    ∃ g : Morphism Q P,
      (∃ H : Matrix (Fin b) (Fin b) R, (g.comp f).matrix - 1 = P.D * H + H * P.D ∧
        ∀ i j, H i j ≠ 0 → P.degree i = P.degree j + 1) ∧
      (∃ H : Matrix (Fin c) (Fin c) R, (f.comp g).matrix - 1 = Q.D * H + H * Q.D ∧
        ∀ i j, H i j ≠ 0 → Q.degree i = Q.degree j + 1) := by
  obtain ⟨S, hS, hdeg⟩ := f.coneMatrix_contraction hsurj hinj
  rw [coneMatrix, ← Matrix.fromBlocks_toBlocks S, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj] at hS
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    Matrix.neg_mul, Matrix.mul_neg] at hS
  obtain ⟨hQ, _, hchain, hP⟩ := hS
  rw [neg_add_eq_sub, sub_eq_zero] at hchain
  let g : Morphism Q P :=
    { matrix := S.toBlocks₂₁
      graded := fun i j h => add_right_cancel (hdeg (.inr i) (.inl j) h)
      chain := hchain }
  refine ⟨g, ⟨S.toBlocks₂₂, ?_, ?_⟩, ⟨-S.toBlocks₁₁, ?_, ?_⟩⟩
  · change S.toBlocks₂₁ * f.matrix - 1 = _
    rw [← hP]
    abel
  · intro i j h
    exact add_right_cancel (hdeg (.inr i) (.inr j) h)
  · change f.matrix * S.toBlocks₂₁ - 1 = _
    rw [← hQ, Matrix.mul_neg, Matrix.neg_mul]
    abel
  · intro i j h
    exact hdeg (.inl i) (.inl j) (neg_ne_zero.mp h)

end FreeFlags.Flag.Morphism
