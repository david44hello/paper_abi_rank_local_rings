-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Powers

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

/-- The quotient ring as a differential module with zero differential. -/
def quotientModule (R : Type) [CommRing R] (I : Ideal R) : Differential R where
  M := R ⧸ I
  d := 0
  square _ := rfl

/-- Restricting scalars along a surjection preserves homology length. -/
theorem hom_length_restrictScalars {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (hs : Function.Surjective (algebraMap R S)) (d : M →ₗ[S] M) :
    Module.length R (Hom (d.restrictScalars R)) = Module.length S (Hom d) := by
  -- The kernel and range of the restricted map have the same underlying sets.
  let B := (LinearMap.range d).comap (LinearMap.ker d).subtype
  calc
    _ = Module.length R (Hom d) :=
      (Submodule.Quotient.restrictScalarsEquiv R B).length_eq
    _ = _ := Module.length_eq_of_surjective hs

variable {R : Type} [CommRing R] {p b : ℕ} [CharP R p]

/-- Tensoring with the quotient computes the homology length of the reduced matrix. -/
theorem quotient_tensor_length (P : Flag R p b) (I : Ideal R) :
    (P.tensor (quotientModule R I)).len = h (P.D.map (Ideal.Quotient.mk I)) := by
  have hD : P.tensorMap (quotientModule R I) =
      (P.D.map (Ideal.Quotient.mk I)).mulVecLin.restrictScalars R := by
    apply LinearMap.ext
    intro (x : Fin b → R ⧸ I)
    funext i
    refine (P.tensorMap_apply (quotientModule R I) x i).trans ?_
    change (∑ j, P.D i j • x j) + (P.sign i : R) • (0 : R ⧸ I) =
      ∑ j, Ideal.Quotient.mk I (P.D i j) * x j
    rw [smul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def (P.D i j) (x j)
  change Module.length R (Hom (P.tensorMap (quotientModule R I))) = _
  rw [hD]
  exact hom_length_restrictScalars (R := R) (S := R ⧸ I) (M := Fin b → R ⧸ I)
    Ideal.Quotient.mk_surjective (P.D.map (Ideal.Quotient.mk I)).mulVecLin

end FreeFlags
