-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Models
public import FreeFlags.Parity
public import FreeFlags.DiskPower

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open _root_.FreeFlags.Flag
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- The signed Tate construction as a functor on the category of finite
free flags and all degree-zero chain maps. -/
def tateFunctor (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    FlagFunctor R p where
  obj P := P.rotationAction.total
  parity P := P.totalParity
  involution P := P.totalParity_sq
  two P := P.totalParity_two
  sign P := P.totalParity_anticommute
  map f := f.rowMap
  chain f x := (f.rowMap_total x).symm
  graded f := f.rowMap_totalParity
  id P := Morphism.rowMap_id P
  comp g f := Morphism.rowMap_comp g f

theorem tate_exact : (tateFunctor R p).ExactOnCells :=
  fun i j h => tate_split i j h

theorem tate_scalars : (tateFunctor R p).ScalarLaw (frobenius R p) :=
  fun P r x => Morphism.rowMap_scalar_apply P r x

theorem tate_value : (tateFunctor R p).UnitRows :=
  ⟨generator_rotationAction_total_d R p, generatorTotalEquiv R p,
    generatorTotalEquiv_totalParity R p⟩

theorem tate_disk (j : ZMod (period p)) :
    Module.length R (Hom ((tateFunctor R p).obj (Flag.disk R p j)).d) = 0 :=
  Flag.disk_hom_length_eq_zero R p j

end FreeFlags
