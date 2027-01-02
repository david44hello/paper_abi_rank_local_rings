-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Invariance
public import FreeFlags.CellPrefix

@[expose] public section

noncomputable section
open scoped ENat Matrix
namespace FreeFlags

def point (R : Type) [CommRing R] (p : ℕ) (j : ZMod (period p)) : Flag R p 1 where
  D := 0
  degree _ := j
  square := zero_mul _
  lowers := by simp
  graded := by simp

variable {R : Type} [CommRing R] {p a b c : ℕ} {P : Flag R p b} {Q : Flag R p c}

def Flag.Morphism.onH (f : Flag.Morphism P Q) : homology P.D →ₗ[R] homology Q.D :=
  homMap (A := P.total) (B := Q.total) f.matrix.mulVecLin (by
    intro x
    change Fin b → R at x
    change Q.D *ᵥ (f.matrix *ᵥ x) = f.matrix *ᵥ (P.D *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.chain])

abbrev FlagFunctor.H (F : FlagFunctor R p) {n} (U : Flag R p n) := Hom (F.obj U).d

def FlagFunctor.Adds (F : FlagFunctor R p) : Prop :=
  ∀ {m n} {U : Flag R p m} {V : Flag R p n} (f g : Flag.Morphism U V),
    F.induced (f.plus g) = F.induced f + F.induced g

def FlagFunctor.ExactH (F : FlagFunctor R p) : Prop :=
  ∀ {m n l} {U : Flag R p m} {V : Flag R p n} {W : Flag R p l}
    (i : Flag.Morphism U V) (j : Flag.Morphism V W), Adapted i j →
      Function.Exact (F.induced i) (F.induced j)

end FreeFlags
