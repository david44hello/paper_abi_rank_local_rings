-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

theorem finite_length_closed {R M : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hs : Module.support R M ⊆ {IsLocalRing.closedPoint R}) :
    IsFiniteLength R M := by
  revert hs
  induction ‹Module.Finite R M› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N => exact fun _ => .of_subsingleton
  | quotient N p e =>
    intro hs
    have hp : p ∈ Module.support R N := by
      rw [e.support_eq, Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
    have heq : p = IsLocalRing.closedPoint R := hs hp
    subst p
    have : IsSimpleModule R N := isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal R, IsLocalRing.maximalIdeal.isMaximal R, ⟨e⟩⟩
    rw [← Module.length_ne_top_iff, Module.length_eq_one]
    exact ENat.one_ne_top
  | exact N₁ N₂ N₃ f g hf hg hfg ih₁ ih₃ =>
    intro hs
    rw [← Module.length_ne_top_iff, Module.length_eq_add_of_exact f g hf hg hfg,
      ne_eq, ENat.add_eq_top, not_or]
    exact ⟨Module.length_ne_top_iff.mpr (ih₁ ((Module.support_subset_of_injective f hf).trans hs)),
      Module.length_ne_top_iff.mpr (ih₃ ((Module.support_subset_of_surjective g hg).trans hs))⟩

end FreeFlags
