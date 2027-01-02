-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Regular.IsSMulRegular

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Filter Polynomial

theorem regular_cofinite {k A M : Type*} [Field k] [CommRing A] [Algebra k A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M] (t : A) :
    ∀ᶠ x : k in cofinite, Function.Injective (fun z : M => (t - algebraMap k A x) • z) := by
  rw [eventually_cofinite]
  have hsub : {x : k | ¬ Function.Injective (fun z : M => (t - algebraMap k A x) • z)} ⊆
      ⋃ p ∈ associatedPrimes A M, {x : k | t - algebraMap k A x ∈ p} := by
    intro x hx
    have hmem : t - algebraMap k A x ∈ ⋃ p ∈ associatedPrimes A M, (p : Set A) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]
      simpa [IsSMulRegular] using hx
    rcases Set.mem_iUnion₂.mp hmem with ⟨p, hp, hxp⟩
    exact Set.mem_iUnion₂.mpr ⟨p, hp, SetLike.mem_coe.mp hxp⟩
  refine Set.Finite.subset ?_ hsub
  refine (associatedPrimes.finite A M).biUnion fun p hp => ?_
  apply Set.Subsingleton.finite
  intro x hx y hy
  change t - algebraMap k A x ∈ p at hx
  change t - algebraMap k A y ∈ p at hy
  by_contra hxy
  have hsub_mem : algebraMap k A (y - x) ∈ p := by
    have h := sub_mem hx hy
    have heq : (t - algebraMap k A x) - (t - algebraMap k A y) = algebraMap k A (y - x) := by
      rw [map_sub]
      ring
    rwa [heq] at h
  have hone : (1 : A) ∈ p := by
    have h := p.mul_mem_left (algebraMap k A (y - x)⁻¹) hsub_mem
    rwa [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hxy)), map_one] at h
  have htop : p = ⊤ := by
    refine le_antisymm le_top ?_
    intro a _
    have h := p.mul_mem_left a hone
    rwa [mul_one] at h
  exact (IsAssociatedPrime.isPrime hp).ne_top htop

end FreeFlags
