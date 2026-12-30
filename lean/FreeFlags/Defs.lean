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

end FreeFlags

namespace FreeFlags

section

open Filter
variable {p d b : ℕ}

theorem period_pos (p : ℕ) : 0 < period p := by
  unfold period
  split <;> decide

end

section

variable {R : Type} [CommRing R] {p b : ℕ}

/-- One total module with a square-zero differential. -/
structure Differential (R : Type) [CommRing R] where
  M : Type
  [group : AddCommGroup M]
  [moduleM : Module R M]
  d : M →ₗ[R] M
  square : ∀ x, d (d x) = 0

attribute [instance] Differential.group Differential.moduleM

/-- The cone of multiplication by x on Z. -/
def Differential.cone (Z : Differential R) (x : R) : Differential R where
  M := Z.M × Z.M
  d := ((Z.d.comp (LinearMap.fst R Z.M Z.M)) + x • LinearMap.snd R Z.M Z.M).prod
    (-(Z.d.comp (LinearMap.snd R Z.M Z.M)))
  square z := by
    change (Z.d (Z.d z.1 + x • z.2) + x • (-Z.d z.2), -Z.d (-Z.d z.2)) = 0
    simp [Z.square]

/-- Iterate cones in list order, with the head giving the outermost cone. -/
def Differential.koszul (Z : Differential R) : List R → Differential R
  | [] => Z
  | x :: xs => (Z.koszul xs).cone x

/-- The zero differential on M. -/
def Differential.zero (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    Differential R where
  M := M
  d := 0
  square _ := rfl

end

section

variable {R : Type*} [CommRing R] {p b n : ℕ}

/-- `V` is obtained from `U` by adjoining one last homogeneous cell. -/
structure Attaches (U : Flag R p n) (V : Flag R p (n + 1)) : Prop where
  D : ∀ i j : Fin n, V.D i.castSucc j.castSucc = U.D i j
  degree : ∀ i : Fin n, V.degree i.castSucc = U.degree i

end

section

open IsLocalRing

variable {R S : Type} [CommRing R] [CommRing S]

/-- Restriction of scalars indexed by the map itself, so that an endomorphism
can act on a separate copy of the original module. -/
def RestrictAlong (_f : R →+* S) (M : Type) : Type := M

variable (f : R →+* S) (M : Type) [AddCommGroup M] [Module S M]

instance : AddCommGroup (RestrictAlong f M) := ‹AddCommGroup M›

instance : Module R (RestrictAlong f M) := Module.compHom M f

end

section

variable {R : Type} [CommRing R] {A B C : Differential R}

/-- Boundaries viewed as a submodule of the cycles. -/
abbrev Differential.boundaries (A : Differential R) : Submodule R (LinearMap.ker A.d) :=
  (LinearMap.range A.d).comap (LinearMap.ker A.d).subtype

/-- The map on homology induced by a chain map. -/
def homMap (i : A.M →ₗ[R] B.M) (hi : ∀ x, B.d (i x) = i (A.d x)) :
    Hom A.d →ₗ[R] Hom B.d :=
  A.boundaries.mapQ B.boundaries (i.restrict (by
    intro x hx
    rw [LinearMap.mem_ker, hi, LinearMap.mem_ker.mp hx, map_zero])) (by
      intro x hx
      change x.val ∈ LinearMap.range A.d at hx
      obtain ⟨y, hy⟩ := hx
      change i x.val ∈ LinearMap.range B.d
      exact ⟨i y, by rw [hi, hy]⟩)

/-- The comparison from the cokernel of the injection to C is a quasi-isomorphism.
The projection q presents the cokernel and the factorization identifies the comparison. -/
structure CofiberSquare (A B C : Differential R) (i : A.M →ₗ[R] B.M)
    (j : B.M →ₗ[R] C.M) : Prop where
  i_chain : ∀ x, B.d (i x) = i (A.d x)
  j_chain : ∀ x, C.d (j x) = j (B.d x)
  injective : Function.Injective i
  comp_eq_zero : j.comp i = 0
  cokernel : ∃ (Q : Differential R) (q : B.M →ₗ[R] Q.M) (k : Q.M →ₗ[R] C.M)
      (hk : ∀ x, C.d (k x) = k (Q.d x)),
    (∀ x, Q.d (q x) = q (B.d x)) ∧ Function.Surjective q ∧ LinearMap.ker q = i.range ∧
      k.comp q = j ∧ Function.Bijective (homMap k hk)

end

section Generator

variable (R : Type) [CommRing R] (p : ℕ)

/-- The single free generator in degree zero. -/
def generator : Flag R p 1 where
  D := 0
  degree _ := 0
  square := zero_mul _
  lowers := by simp
  graded := by simp

end Generator

end FreeFlags

namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p b c e n : ℕ}

/-- A degree-zero chain map of folded flags. No preservation of the chosen
cell filtration is required. -/
@[ext] structure Morphism (P : Flag R p b) (Q : Flag R p c) where
  matrix : Matrix (Fin c) (Fin b) R
  graded : ∀ i j, matrix i j ≠ 0 → Q.degree i = P.degree j
  chain : matrix * P.D = Q.D * matrix

namespace Morphism

variable {P : Flag R p b} {Q : Flag R p c} {S : Flag R p e}

/-- Identity morphism in the homogeneous basis. -/
def id (P : Flag R p b) : Morphism P P where
  matrix := 1
  graded i j h := by
    by_cases hij : i = j
    · rw [hij]
    simp [hij] at h
  chain := by rw [Matrix.one_mul, Matrix.mul_one]

/-- Composition in column-vector order. -/
def comp (g : Morphism Q S) (f : Morphism P Q) : Morphism P S where
  matrix := g.matrix * f.matrix
  graded i j h := by
    by_contra hne
    apply h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hg : g.matrix i k = 0
    · rw [hg, zero_mul]
    by_cases hf : f.matrix k j = 0
    · rw [hf, mul_zero]
    exact False.elim (hne ((g.graded i k hg).trans (f.graded k j hf)))
  chain := by rw [Matrix.mul_assoc, f.chain, ← Matrix.mul_assoc, g.chain, Matrix.mul_assoc]

end Morphism

end FreeFlags.Flag

namespace FreeFlags

namespace Flag

variable {R : Type} [CommRing R] {p b c : ℕ}

namespace Morphism

variable (P : Flag R p b) (r : R)

/-- Multiplication by a scalar as a degree-zero chain endomorphism. -/
def scalar : Morphism P P where
  matrix := r • 1
  graded i j h := by
    by_cases hij : i = j
    · rw [hij]
    simp [hij] at h
  chain := by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

end Morphism

end Flag

section

open _root_.FreeFlags.Flag

variable {R : Type} [CommRing R] {p a b c : ℕ}

/-- Graded-split short exact sequences in a homogeneous basis adapted to
the injection. The two splitting matrices need not be chain maps. -/
def Adapted {U : Flag R p a} {P : Flag R p b} {Z : Flag R p c}
    (i : Morphism U P) (j : Morphism P Z) : Prop :=
  ∃ (χ : Fin b → Bool) (l : Matrix (Fin a) (Fin b) R) (r : Matrix (Fin b) (Fin c) R),
    (∀ s t, P.D s t ≠ 0 → χ s = true → χ t = true) ∧
      l * i.matrix = 1 ∧ j.matrix * r = 1 ∧
      i.matrix * l = Matrix.diagonal (fun k => if χ k = false then 1 else 0) ∧
      r * j.matrix = Matrix.diagonal (fun k => if χ k = true then 1 else 0)

end

section

variable {R : Type} [CommRing R] {p : ℕ}

/-- A functor on finite free flags. Parity is the identity at two.
For odd p it distinguishes the degrees when two is invertible in R.
Linearity on morphisms is not required. -/
structure FlagFunctor (R : Type) [CommRing R] (p : ℕ) where
  obj : ∀ {b}, Flag R p b → Differential R
  parity : ∀ {b} (P : Flag R p b), Module.End R (obj P).M
  involution : ∀ {b} (P : Flag R p b), parity P ^ 2 = 1
  two : ∀ {b} (P : Flag R p b), p = 2 → parity P = 1
  sign : ∀ {b} (P : Flag R p b), parity P * (obj P).d = -((obj P).d * parity P)
  map : ∀ {b c} {P : Flag R p b} {Q : Flag R p c},
    Flag.Morphism P Q → ((obj P).M →ₗ[R] (obj Q).M)
  chain : ∀ {b c} {P : Flag R p b} {Q : Flag R p c} (f : Flag.Morphism P Q) x,
    (obj Q).d (map f x) = map f ((obj P).d x)
  graded : ∀ {b c} {P : Flag R p b} {Q : Flag R p c} (f : Flag.Morphism P Q) x,
    map f (parity P x) = parity Q (map f x)
  id : ∀ {b} (P : Flag R p b), map (Flag.Morphism.id P) = LinearMap.id
  comp : ∀ {a b c} {U : Flag R p a} {P : Flag R p b} {Q : Flag R p c}
    (g : Flag.Morphism P Q) (f : Flag.Morphism U P), map (g.comp f) = (map g).comp (map f)

namespace FlagFunctor

variable (F : FlagFunctor R p)

def ScalarLaw (ρ : R →+* R) : Prop :=
  ∀ {b} (P : Flag R p b) (r : R) x, F.map (Flag.Morphism.scalar P r) x = ρ r • x

end FlagFunctor

end

section

open _root_.FreeFlags.Flag
variable {R : Type} [CommRing R] {p b c m : ℕ} {P : Flag R p b} {Q : Flag R p c}
  {Z : Flag R p m}

namespace FlagFunctor

variable (F : FlagFunctor R p)

/-- The map induced on total homology, without any additivity
assumption on the original functor. -/
def induced (f : Morphism P Q) : Hom (F.obj P).d →ₗ[R] Hom (F.obj Q).d :=
  homMap (A := F.obj P) (B := F.obj Q) (F.map f) (F.chain f)

end FlagFunctor

end

section

open _root_.FreeFlags.Flag
open scoped Matrix

variable {R : Type} [CommRing R] {p b c : ℕ}

/-- A quasi-isomorphism, stated as surjectivity and injectivity on cycles
modulo boundaries in a homogeneous basis. -/
def Flag.Morphism.Quasi {P : Flag R p b} {Q : Flag R p c} (f : Morphism P Q) : Prop :=
  (∀ y, Q.D *ᵥ y = 0 → ∃ x z, P.D *ᵥ x = 0 ∧ Q.D *ᵥ z = y - f.matrix *ᵥ x) ∧
  (∀ x, P.D *ᵥ x = 0 → (∃ y, Q.D *ᵥ y = f.matrix *ᵥ x) → ∃ u, P.D *ᵥ u = x)

def FlagFunctor.Inverts (F : FlagFunctor R p) : Prop :=
  ∀ {b c} {P : Flag R p b} {Q : Flag R p c} (f : Morphism P Q),
    f.Quasi → Function.Bijective (F.induced f)

end

end FreeFlags
