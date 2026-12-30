-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Eliminate
public import FreeFlags.OffBlock
public import FreeFlags.OrbitSelector
public import FreeFlags.Trace
public import FreeFlags.Functor

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

namespace Flag

variable {R : Type} [CommRing R] {p b : ℕ} [CharP R p] [Fact p.Prime]
  (P Q : Flag R p b) (χ : Fin b → Bool)

abbrev Space := (P.power (p-1)).M
abbrev RowSpace := P.rotationAction.total.M

def weightProj (r : ℕ) : Module.End R P.Space :=
  P.diag χ (fun pattern => if weight id pattern = r then 1 else 0)

def weightRows (r : ℕ) : Module.End R P.RowSpace :=
  P.rotationAction.traceRowEnd (P.weightProj χ r)

def changeCells : P.Space ≃ₗ[R] Q.Space :=
  (P.powerCoords (p-1)).trans (Q.powerCoords (p-1)).symm

def rowEquiv (U V : Differential R) (e : U.M ≃ₗ[R] V.M) :
    (oneRow : Bool) → (U.rowComplex oneRow).M ≃ₗ[R] (V.rowComplex oneRow).M
  | true => e
  | false => e.prodCongr e

def changeRows : P.RowSpace ≃ₗ[R] Q.RowSpace :=
  rowEquiv (P.power (p-1)) (Q.power (p-1)) (P.changeCells Q) (decide (p = 2))

def transported : Module.End R Q.RowSpace :=
  (P.changeRows Q).conjRingEquiv P.rotationAction.total.d

end Flag
end FreeFlags
