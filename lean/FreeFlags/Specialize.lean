-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.FiberHom
public import FreeFlags.Minor
public import FreeFlags.Nakayama
public import FreeFlags.RegularFiber

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Filter Polynomial
open scoped Pointwise

variable {k R A M : Type*} [Field k] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing A] [IsNoetherianRing A] [Algebra k A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Quotient of a module by a scalar. We keep its natural module structure
over the coefficient ring for measuring lengths. -/
abbrev Fiber (N : Type*) [AddCommGroup N] [Module A N] (r : A) :=
  N ⧸ (r • (⊤ : Submodule A N))

abbrev Truncate (R : Type*) [CommRing R] [IsLocalRing R]
    (N : Type*) [AddCommGroup N] [Module R N] (n : ℕ) :=
  N ⧸ ((IsLocalRing.maximalIdeal R) ^ n • (⊤ : Submodule R N))

/-- The two quantitative facts used in specialization. A finite presentation
over the polynomial ring gives a dimension formula for the truncated fibers.
The exceptional set for regularity is controlled by the associated primes
of the original module, before truncation. -/
theorem choose_fiber [Infinite k] [Module.Finite A M]
    (t : A) (h₀ : ℕ) (hzero : Module.length R (Fiber M t) ≤ h₀)
    (hfin : ∀ x : k, Module.Finite R (Fiber M (t - algebraMap k A x)))
    {m n : ℕ} (B : Matrix (Fin m) (Fin n) k[X])
    (hpres : ∀ x : k, Module.length R
      (Truncate R (Fiber M (t - algebraMap k A x)) (h₀+1)) =
        ((m - (B.map (Polynomial.eval x)).rank : ℕ) : ℕ∞)) :
    ∃ x : k, x ≠ 0 ∧ Function.Injective (fun z : M => (t - algebraMap k A x) • z) ∧
      Module.length R (Fiber M (t - algebraMap k A x)) ≤ h₀ := by
  have hgen := rank_eval_cofinite B 0
  have hreg := regular_cofinite (k := k) (M := M) t
  obtain ⟨x, hx, hinj, hrank⟩ :=
    ((eventually_cofinite_ne (0 : k)).and (hreg.and hgen)).exists
  refine ⟨x, hx, hinj, ?_⟩
  have := hfin x
  apply length_of_truncation h₀
  change Module.length R (Truncate R (Fiber M (t - algebraMap k A x)) (h₀+1)) ≤ _
  rw [hpres]
  have hle : ((m - (B.map (Polynomial.eval x)).rank : ℕ) : ℕ∞) ≤
      ((m - (B.map (Polynomial.eval 0)).rank : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_left hrank _)
  apply hle.trans
  rw [← hpres 0]
  have aux (a : A) (ha : a = t) :
      Module.length R (Truncate R (Fiber M a) (h₀+1)) ≤ (h₀ : ℕ∞) := by
    subst a
    exact (Module.length_le_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)).trans hzero
  exact aux _ (by rw [map_zero, sub_zero])

omit [IsLocalRing R] [IsNoetherianRing R] [IsNoetherianRing A] in
/-- Homology of the family specializes injectively, and bijectively if
the chosen scalar acts regularly on the homology of the family. -/
theorem fiber_length (d : M →ₗ[A] M) (hsq : ∀ x, d (d x) = 0) (r : A)
    (hr : Function.Injective (fun x : M => r • x))
    {N : Type*} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (e : N →ₗ[A] N) (f : M →ₗ[A] N) (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 ↔ ∃ y, r • y = x) (hd : ∀ x, e (f x) = f (d x)) :
    Module.length R (Fiber (Hom d) r) ≤ Module.length R (Hom e) ∧
    (Function.Injective (fun x : Hom d => r • x) →
      Module.length R (Hom e) ≤ Module.length R (Fiber (Hom d) r)) := by
  obtain ⟨g, hinj, hsurj⟩ := hom_specialize d hsq r hr e f hf hker hd
  exact ⟨Module.length_le_of_injective (g.restrictScalars R) hinj,
    fun hi => Module.length_le_of_surjective (g.restrictScalars R) (hsurj hi)⟩

end FreeFlags
