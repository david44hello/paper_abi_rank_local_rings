-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.Regular.IsSMulRegular

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

/-- Period of the grading, with trivial signs in characteristic two. -/
def period (p : ℕ) : ℕ := if p = 2 then 1 else 2

variable {R : Type*} [CommRing R] {b : ℕ}

/-- The flattened differential in a homogeneous basis adapted to a free flag.
A matrix entry in row i of column j can be nonzero only in an earlier cell. -/
structure Flag (R : Type*) [CommRing R] (p b : ℕ) where
  D : Matrix (Fin b) (Fin b) R
  degree : Fin b → ZMod (period p)
  square : D * D = 0
  lowers : ∀ i j, D i j ≠ 0 → i < j
  graded : ∀ i j, D i j ≠ 0 → degree i = degree j - 1

/-- A bounded finite free complex in a homogeneous basis ordered by degree. -/
structure Bounded (R : Type*) [CommRing R] (b : ℕ) where
  D : Matrix (Fin b) (Fin b) R
  degree : Fin b → ℤ
  square : D * D = 0
  ordered : Monotone degree
  graded : ∀ i j, D i j ≠ 0 → degree i = degree j - 1

/-- Cycles modulo the boundaries in the cycles. For a square-zero map every
boundary is a cycle. This definition also applies to the total module. -/
abbrev Hom {M : Type*} [AddCommGroup M] [Module R M] (d : M →ₗ[R] M) :=
  LinearMap.ker d ⧸ (LinearMap.range d).comap (LinearMap.ker d).subtype

abbrev homology (D : Matrix (Fin b) (Fin b) R) := Hom D.mulVecLin

def h (D : Matrix (Fin b) (Fin b) R) : ℕ∞ := Module.length R (homology D)

def IsSupportedAtLeastHeight (D : Matrix (Fin b) (Fin b) R) (c : ℕ) : Prop :=
  IsLeast ((fun x : PrimeSpectrum R => x.asIdeal.height) '' Module.support R (homology D))
    (c : ℕ∞)

/-- The free flag rank assertion for a fixed characteristic. -/
def RankStatement (p : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CharP A p]
    (d n : ℕ), ringKrullDim A = d → ∀ P : Flag A p n,
    0 < h P.D → h P.D < ⊤ → p ^ d ≤ n ^ (p - 1)

/-- The bounded rank assertion at the least height in homology support. -/
def BoundedStatement (p : ℕ) : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CharP A p]
    (c n : ℕ) (U : Bounded A n), Nontrivial (homology U.D) →
      IsSupportedAtLeastHeight U.D c → p ^ c ≤ n ^ (p - 1)

variable {p : ℕ} [Fact p.Prime]

/-- Theorem 1.1. Let R be a commutative Noetherian local ring in Lean's
`Type` of dimension d and prime characteristic p. Suppose a complex with
a square-zero differential of degree −1 has a finite free flag and
nonzero finite-length homology. Its grading has period one for p = 2
and period two for odd p. The total free rank b satisfies p^d ≤ b^(p-1). -/
theorem total_rank :
    RankStatement p := by sorry

/-- Corollary 1.2. Let R be a commutative Noetherian local ring in Lean's
`Type` of prime characteristic p. For a bounded complex of finite free
modules with nonzero homology, let b be the sum of the ranks and c the
least height of a prime in the homology support. Then p^c ≤ b^(p-1). -/
theorem bounded_rank :
    BoundedStatement p := by sorry

end FreeFlags
