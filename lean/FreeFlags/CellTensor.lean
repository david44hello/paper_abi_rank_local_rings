-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Comparison
public import FreeFlags.ScalePower
public import FreeFlags.Homogeneous
public import FreeFlags.CellPrefix

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {p b : ℕ}

variable [CharP R p] [Fact p.Prime]

def Flag.input (P : Flag R p b) (e : ℕ) (a : Rˣ) :=
  (P.baseChange (iterateFrobenius R p e)).rescale a

theorem Flag.input_D (P : Flag R p b) (e : ℕ) (a : Rˣ) :
    (P.input e a).D = scaled P e a := rfl

end FreeFlags
