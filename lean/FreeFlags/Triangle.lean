-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.RingTheory.Length

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

section

variable {R : Type*} [Ring R] {A B C : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]

/-- Exactness at the middle module bounds its length, even for infinite lengths. -/
theorem length_middle (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : Function.Exact f g) :
    Module.length R B ≤ Module.length R A + Module.length R C := by
  have hex : Function.Exact f.range.subtype g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype,
      LinearMap.exact_iff.mp hfg]
  rw [Module.length_eq_add_of_exact f.range.subtype g.rangeRestrict
    f.range.subtype_injective g.surjective_rangeRestrict hex]
  exact add_le_add (Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict)
    (Module.length_le_of_injective g.range.subtype g.range.subtype_injective)

/-- Length bounds for a cyclic exact sequence after summing over one period. -/
theorem triangle_lengths (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] A)
    (hfg : Function.Exact f g) (_hgh : Function.Exact g h) (hhf : Function.Exact h f) :
    Module.length R A ≤ Module.length R B + Module.length R C ∧
    Module.length R B ≤ Module.length R A + Module.length R C := by
  refine ⟨?_, length_middle f g hfg⟩
  rw [add_comm]
  exact length_middle h f hhf

end

/-- The lengths are realized by an exact sequence of modules at the middle term. -/
def LengthExact (R : Type) [CommRing R] (a b c : ℕ∞) : Prop :=
  ∃ (A B C : Type) (_ : AddCommGroup A) (_ : AddCommGroup B) (_ : AddCommGroup C)
    (_ : Module R A) (_ : Module R B) (_ : Module R C) (f : A →ₗ[R] B) (g : B →ₗ[R] C),
    Module.length R A = a ∧ Module.length R B = b ∧ Module.length R C = c ∧
    Function.Exact f g

theorem LengthExact.le {R : Type} [CommRing R] {a b c : ℕ∞} :
    LengthExact R a b c → b ≤ a + c := by
  rintro ⟨A, B, C, _, _, _, _, _, _, f, g, rfl, rfl, rfl, hfg⟩
  exact length_middle f g hfg

end FreeFlags
