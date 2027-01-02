-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Weight

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p b : ℕ}

/-- It suffices to test an equality on each resolution row. -/
private theorem row_ext (W : Differential R) (π : ℕ → Module.End R W.M) (oneRow : Bool)
    {x y : (W.rowComplex oneRow).M}
    (h : ∀ f : (W.rowComplex oneRow).M →ₗ[R] W.M,
      (∀ i z, f (TateAction.traceRowMap W (π i) oneRow z) = π i (f z)) → f x = f y) :
    x = y := by
  cases oneRow with
  | true => exact h LinearMap.id (fun _ _ => rfl)
  | false =>
    exact Prod.ext (h (LinearMap.fst R W.M W.M) (fun _ _ => rfl))
      (h (LinearMap.snd R W.M W.M) (fun _ _ => rfl))

variable [CharP R p] [Fact p.Prime] (P : Flag R p b) (χ : Fin b → Bool)

/-- Word coordinates on each row separate points and retain exactly their own weight. -/
private theorem weightRows_ext {x y : P.RowSpace}
    (h : ∀ (w : Fin ((p-1)+1) → Fin b) (f : P.RowSpace →ₗ[R] R),
      (∀ i z, f (P.weightRows χ i z) = if weight χ w = i then f z else 0) → f x = f y) :
    x = y := by
  apply row_ext (P.power (p-1)) (P.weightProj χ) (decide (p = 2))
  intro row hrow
  apply (P.powerCoords (p-1)).injective
  funext w
  refine h w ((LinearMap.proj w).comp ((P.powerCoords (p-1)).toLinearMap.comp row)) ?_
  intro i z
  change P.powerCoords (p-1) (row (P.weightRows χ i z)) w =
    if weight χ w = i then P.powerCoords (p-1) (row z) w else 0
  have he : row (P.weightRows χ i z) = P.weightProj χ i (row z) := hrow i z
  rw [he, weightProj, powerCoords_diag]
  change (if weight χ w = i then (1 : R) else 0) * P.powerCoords (p-1) (row z) w = _
  rw [ite_mul, one_mul, zero_mul]

theorem weightRows_idem (i : ℕ) (x : P.RowSpace) :
    P.weightRows χ i (P.weightRows χ i x) = P.weightRows χ i x := by
  apply P.weightRows_ext χ
  intro w f hf
  by_cases h : weight χ w = i <;> simp [hf, h]

theorem weightRows_orth (i j : ℕ) (x : P.RowSpace) (hij : i ≠ j) :
    P.weightRows χ i (P.weightRows χ j x) = 0 := by
  apply P.weightRows_ext χ
  intro w f hf
  by_cases h : weight χ w = i
  · simp [hf, h, hij]
  · simp [hf, h]

theorem weightRows_below_p (x : P.RowSpace) : Filtration.Below (P.weightRows χ) p x := by
  intro j hj
  apply P.weightRows_ext χ
  intro w f hf
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : weight χ w ≤ p := by
    calc
      weight χ w ≤ ∑ _ : Fin ((p-1)+1), (1 : ℕ) :=
        Finset.sum_le_sum fun i _ => by split <;> simp
      _ = p := by simp [Nat.sub_add_cancel hp]
  rw [hf, ite_eq_right (ne_of_lt (hw.trans_lt hj)), map_zero]

theorem weightRows_below_pred_iff (x : P.RowSpace) :
    Filtration.Below (P.weightRows χ) (p-1) x ↔ P.weightRows χ p x = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  constructor
  · exact fun h => h p (by omega)
  · intro h j hj
    rcases eq_or_lt_of_le (show p ≤ j by omega) with rfl | hlt
    · exact h
    · exact P.weightRows_below_p χ x j hlt

theorem weightRows_below_zero_iff (x : P.RowSpace) :
    Filtration.Below (P.weightRows χ) 0 x ↔ P.weightRows χ 0 x = x := by
  constructor
  · intro h
    apply P.weightRows_ext χ
    intro w f hf
    rw [hf]
    split
    · rfl
    next hw =>
      have hz := congrArg f (h (weight χ w) (Nat.pos_of_ne_zero hw))
      simpa [hf] using hz.symm
  · intro h j hj
    rw [← h]
    exact P.weightRows_orth χ j 0 x (ne_of_gt hj)

end FreeFlags.Flag
