-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

theorem hom_rescale {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M) (a : R) (ha : IsUnit a) :
    Nonempty (Hom (a • d) ≃ₗ[R] Hom d) := by
  obtain ⟨u, rfl⟩ := ha
  have hk : LinearMap.ker ((u : R) • d) = LinearMap.ker d := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.smul_apply]
    constructor
    · intro hx
      simpa [← mul_smul] using congrArg (fun z : M => (↑u⁻¹ : R) • z) hx
    · intro hx
      rw [hx, smul_zero]
  have hr : LinearMap.range ((u : R) • d) = LinearMap.range d := by
    refine le_antisymm (LinearMap.range_smul_le_range d _) ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨(↑u⁻¹ : R) • x, ?_⟩
    simp [← mul_smul]
  let Q := fun K B : Submodule R M => K ⧸ B.comap K.subtype
  have aux (K K' B B' : Submodule R M) (he : K = K') (hf : B = B') :
      Nonempty (Q K B ≃ₗ[R] Q K' B') := by
    subst K' B'
    exact ⟨LinearEquiv.refl R _⟩
  exact aux _ _ _ _ hk hr

end FreeFlags
