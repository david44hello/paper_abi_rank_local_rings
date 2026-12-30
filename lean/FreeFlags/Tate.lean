-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Functor
public import FreeFlags.Assemble

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {p b : ℕ} [CharP R p] [Fact p.Prime]

/-- Tensor-word coordinates, with one or two resolution rows. -/
def Flag.rowBasis (P : Flag R p b) :
    Module.Basis (Fin (period p * Fintype.card (Fin ((p-1)+1) → Fin b))) R
      ((P.power (p-1)).rows p).M :=
  (P.power (p-1)).rowsBasis p ((Module.Basis.ofEquivFun (P.powerCoords (p-1))).reindex
    (Fintype.equivFin _))

def Flag.pull (P : Flag R p b) (e : ℕ) : Flag R p b :=
  P.baseChange (iterateFrobenius R p e)

/-- The two maps on the polynomial family before and after scaling.
The horizontal operator uses the actual signed cyclic action. -/
def cyclicRows (P : Flag R p b) (e : ℕ) : Rows P e where
  n := period p * Fintype.card (Fin ((p-1)+1) → Fin b)
  δ := (P.pull e).rotationAction.δMatrix (P.pull e).rowBasis
  φ := (P.pull e).rotationAction.φMatrix (P.pull e).rowBasis
  sq₁ := (P.pull e).rotationAction.δMatrix_square (P.pull e).rowBasis
  sq₂ := (P.pull e).rotationAction.φMatrix_square (P.pull e).rowBasis
  mixed := (P.pull e).rotationAction.matrix_anticommute (P.pull e).rowBasis
  rows := (P.pull e).rotationAction.h_δMatrix (P.pull e).rowBasis

/-- For a free flag with finite-length homology over a Noetherian local
ring in prime characteristic p, specialize the signed cyclic construction
at a unit in the infinite coefficient field k. The map to the residue
field is assumed surjective. -/
theorem tate_specialization [IsLocalRing R] [IsNoetherianRing R] {k : Type} [Field k]
    [Infinite k] [Algebra k R]
    (hk : Function.Surjective (algebraMap k (IsLocalRing.ResidueField R)))
    (P : Flag R p b) (hf : h P.D < ⊤) (e : ℕ) :
    ∃ a : kˣ, h ((cyclicRows P e).matrix (scalarUnit R a)) ≤
      (period p : ℕ∞) * (internal P e).len := by
  let W := cyclicRows P e
  have hfin : h W.δ < ⊤ := (rows_upper P hf e W).trans_lt (ENat.natCast_lt_top _)
  obtain ⟨a, ha⟩ := specialization hk W.δ W.φ W.sq₁ W.sq₂ W.mixed hfin
  exact ⟨a, ha.trans_eq W.rows⟩

end FreeFlags
