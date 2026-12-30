-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Weight

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p b : ℕ} [CharP R p]
  (P Q : Flag R p b) (χ : Fin b → Bool)
  (hχ : ∀ i j, P.D i j ≠ 0 → χ i = true → χ j = true)

private theorem powerCoords_changeCells (x : P.Space) :
    Q.powerCoords (p-1) (P.changeCells Q x) = P.powerCoords (p-1) x :=
  (Q.powerCoords (p-1)).apply_symm_apply _

private theorem weightProj_coord (i : ℕ) (x : P.Space) (w : Fin ((p-1)+1) → Fin b) :
    P.powerCoords (p-1) (P.weightProj χ i x) w =
      (if wordWeight χ w = i then 1 else 0) * P.powerCoords (p-1) x w :=
  congrFun (P.powerCoords_diag χ (fun s => if weight id s = i then 1 else 0) x) w

private theorem changeCells_lower :
    let Q := P.block χ hχ
    ∀ (r : ℕ) (x : P.Space), Filtration.Below (Q.weightProj χ) r (P.changeCells Q x) →
      ∀ i, r ≤ i →
        Q.weightProj χ i (P.changeCells Q ((P.power (p-1)).d x)) =
          Q.weightProj χ i ((Q.power (p-1)).d (P.changeCells Q x)) := by
  intro Q r x hx i hi
  have hv (u : Fin ((p-1)+1) → Fin b) (hu : r < wordWeight χ u) :
      P.powerCoords (p-1) x u = 0 := by
    have h := congrFun (congrArg (Q.powerCoords (p-1)) (hx _ hu)) u
    rw [weightProj_coord, ite_eq_left rfl, one_mul, powerCoords_changeCells, map_zero] at h
    exact h
  apply (Q.powerCoords (p-1)).injective
  funext w
  rw [weightProj_coord, weightProj_coord, powerCoords_changeCells, powerCoords_d,
    powerCoords_d, powerCoords_changeCells]
  by_cases hw : wordWeight χ w = i
  · exact congrArg (_ * ·) (sub_eq_zero.mp
      (P.wordDiff_sub_block_eq_zero χ hχ r _ hv w (hi.trans_eq hw.symm)))
  · rw [ite_eq_right hw, zero_mul, zero_mul]

private theorem rowEquiv_lower (U V : Differential R) (e : U.M ≃ₗ[R] V.M)
    (π : ℕ → Module.End R V.M)
    (he : ∀ r x, Filtration.Below π r (e x) →
      ∀ i, r ≤ i → π i (e (U.d x)) = π i (V.d (e x)))
    (oneRow : Bool) (r : ℕ) (x : (U.rowComplex oneRow).M)
    (hx : Filtration.Below (fun j => TateAction.traceRowMap V (π j) oneRow) r
      (rowEquiv U V e oneRow x)) (i : ℕ) (hi : r ≤ i) :
    TateAction.traceRowMap V (π i) oneRow (rowEquiv U V e oneRow ((U.rowComplex oneRow).d x)) =
      TateAction.traceRowMap V (π i) oneRow
        ((V.rowComplex oneRow).d (rowEquiv U V e oneRow x)) := by
  cases oneRow with
  | true => exact he r x hx i hi
  | false =>
    exact Prod.ext (he r x.1 (fun j hj => congrArg Prod.fst (hx j hj)) i hi)
      (he r x.2 (fun j hj => congrArg Prod.snd (hx j hj)) i hi)

private theorem rowEquiv_apply (U V : Differential R) (e : U.M ≃ₗ[R] V.M)
    (oneRow : Bool) (x : (U.rowComplex oneRow).M) :
    rowEquiv U V e oneRow x = Differential.mapRowComplex U V e.toLinearMap oneRow x := by
  cases oneRow <;> rfl

variable [Fact p.Prime]

-- Deleting the off-block entries leaves all degrees, hence both signs, unchanged.
private theorem changeRows_phi :
    let Q := P.block χ hχ
    ∀ x : P.RowSpace, P.changeRows Q (P.rotationAction.φ x) =
      Q.rotationAction.φ (P.changeRows Q x) := by
  intro Q x
  have hσ (y : P.Space) : P.changeCells Q (P.sigma y) = Q.sigma (P.changeCells Q y) := by
    apply (Q.powerCoords (p-1)).injective
    rw [powerCoords_changeCells, powerCoords_sigma, powerCoords_sigma, powerCoords_changeCells]
    rfl
  have hε (y : P.Space) : P.changeCells Q (P.epsilon y) = Q.epsilon (P.changeCells Q y) := by
    apply (Q.powerCoords (p-1)).injective
    rw [powerCoords_changeCells, powerCoords_epsilon, powerCoords_epsilon, powerCoords_changeCells]
    rfl
  unfold changeRows
  erw [rowEquiv_apply, rowEquiv_apply]
  exact P.rotationAction.mapRowComplex_horizontal Q.rotationAction (P.changeCells Q).toLinearMap
    hσ hε _ x

/-- The transported total differential differs from the block differential only
in strictly lower weights. This supplies the lower hypothesis of Filtration.eliminate. -/
theorem transported_lower :
    let Q := P.block χ hχ
    ∀ (r : ℕ) (x : Q.RowSpace), Filtration.Below (Q.weightRows χ) r x →
      ∀ i, r ≤ i → Q.weightRows χ i (P.transported Q x) =
        Q.weightRows χ i (Q.rotationAction.total.d x) := by
  intro Q r y hy i hi
  obtain ⟨x, rfl⟩ := (P.changeRows Q).surjective y
  change Q.weightRows χ i (P.changeRows Q
    (P.rotationAction.total.d ((P.changeRows Q).symm (P.changeRows Q x)))) = _
  rw [LinearEquiv.symm_apply_apply]
  change Q.weightRows χ i (P.changeRows Q (P.rotationAction.δ x + P.rotationAction.φ x)) =
    Q.weightRows χ i
      (Q.rotationAction.δ (P.changeRows Q x) + Q.rotationAction.φ (P.changeRows Q x))
  erw [map_add, P.changeRows_phi χ hχ, map_add, map_add]
  exact congrArg (· + _) (rowEquiv_lower (P.power (p-1)) (Q.power (p-1)) (P.changeCells Q)
    (Q.weightProj χ) (P.changeCells_lower χ hχ) (decide (p = 2)) r x hy i hi)

end FreeFlags.Flag
