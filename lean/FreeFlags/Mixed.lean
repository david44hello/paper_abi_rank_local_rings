-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Projectors
public import FreeFlags.BlockTrace
public import FreeFlags.Decrease

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

namespace Flag

variable {R : Type} [CommRing R] {p b : ℕ} [CharP R p] [Fact p.Prime]
  (P Q : Flag R p b) (χ : Fin b → Bool)

omit [Fact p.Prime] in
theorem changeCells_weight (i : ℕ) (x : P.Space) :
    P.changeCells Q (P.weightProj χ i x) = Q.weightProj χ i (P.changeCells Q x) := by
  apply (Q.powerCoords (p-1)).injective
  simp only [changeCells, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    weightProj, powerCoords_diag]

theorem changeRows_weight (i : ℕ) (x : P.RowSpace) :
    P.changeRows Q (P.weightRows χ i x) = Q.weightRows χ i (P.changeRows Q x) := by
  have aux (c : Bool) (z : ((P.power (p-1)).rowComplex c).M) :
      rowEquiv _ _ (P.changeCells Q) c
        (TateAction.traceRowMap (P.power (p-1)) (P.weightProj χ i) c z) =
      TateAction.traceRowMap (Q.power (p-1)) (Q.weightProj χ i) c
        (rowEquiv (P.power (p-1)) (Q.power (p-1)) (P.changeCells Q) c z) := by
    cases c
    · exact Prod.ext (P.changeCells_weight Q χ i z.1) (P.changeCells_weight Q χ i z.2)
    · exact P.changeCells_weight Q χ i z
  exact aux _ x

theorem changeRows_below (r : ℕ) (x : P.RowSpace) :
    Filtration.Below (Q.weightRows χ) r (P.changeRows Q x) ↔
    Filtration.Below (P.weightRows χ) r x := by
  simp only [Filtration.Below, ← changeRows_weight, map_eq_zero_iff _ (P.changeRows Q).injective]

/-- The quotient of the mixed terms is acyclic. A cycle modulo the
all-low subcomplex is a boundary modulo that subcomplex. -/
theorem mixed_acyclic (hχ : ∀ i j, P.D i j ≠ 0 → χ i = true → χ j = true)
    (x : P.RowSpace) (hx : Filtration.Below (P.weightRows χ) (p-1) x)
    (hcycle : Filtration.Below (P.weightRows χ) 0 (P.rotationAction.total.d x)) :
    ∃ y, Filtration.Below (P.weightRows χ) (p-1) y ∧
      Filtration.Below (P.weightRows χ) 0 (x - P.rotationAction.total.d y) := by
  let V := P.block χ hχ
  let f := P.changeRows V
  have hconj (v : P.RowSpace) : P.transported V (f v) = f (P.rotationAction.total.d v) := by
    change f (P.rotationAction.total.d (f.symm (f v))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hs (v : V.RowSpace) : P.transported V (P.transported V v) = 0 := by
    obtain ⟨u, rfl⟩ := f.surjective v
    rw [hconj, hconj, P.rotationAction.total.square, map_zero]
  have hpos := (Fact.out : p.Prime).pos
  have hh : Filtration.Below (V.weightRows χ) 0 (P.transported V (f x)) := by
    rw [hconj]
    exact (P.changeRows_below V χ _ _).mpr hcycle
  obtain ⟨z, hz, hred⟩ := Filtration.eliminate (P.transported V) V.rotationAction.total.d
    (V.weightRows χ) p hs (V.weightRows_idem χ) (V.weightRows_orth χ)
    (P.block_weightRows_commute χ hχ) (P.transported_lower χ hχ)
    (P.block_weightRows_nullhomotopic χ hχ) (p-1) (by omega) (f x)
    ((P.changeRows_below V χ _ _).mpr hx) hh
  obtain ⟨y, rfl⟩ := f.surjective z
  refine ⟨y, (P.changeRows_below V χ _ _).mp hz, (P.changeRows_below V χ _ _).mp ?_⟩
  rw [map_sub]
  rwa [hconj] at hred

end Flag
end FreeFlags
