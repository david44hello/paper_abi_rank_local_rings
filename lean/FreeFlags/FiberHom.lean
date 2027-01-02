-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open scoped Pointwise

theorem hom_specialize {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d : M →ₗ[R] M) (hsq : ∀ x, d (d x) = 0) (r : R)
    (hr : Function.Injective (fun x : M => r • x))
    {N : Type*} [AddCommGroup N] [Module R N] (e : N →ₗ[R] N)
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 ↔ ∃ y, r • y = x) (hd : ∀ x, e (f x) = f (d x)) :
    ∃ g : (Hom d ⧸ (r • (⊤ : Submodule R (Hom d)))) →ₗ[R] Hom e,
      Function.Injective g ∧
      (Function.Injective (fun x : Hom d => r • x) → Function.Surjective g) := by
  -- A cycle in the kernel of f is r times a cycle.
  have lift_cycle (x : M) (hx : f x = 0) (hcycle : d x = 0) :
      ∃ y : LinearMap.ker d, r • y.val = x := by
    obtain ⟨y, hy⟩ := (hker x).mp hx
    refine ⟨⟨y, LinearMap.mem_ker.mpr (hr ?_)⟩, hy⟩
    change r • d y = r • (0 : M)
    rw [← map_smul, hy, hcycle, smul_zero]

  -- Restrict f to cycles and descend to homology.
  let B := (LinearMap.range d).comap (LinearMap.ker d).subtype
  let C := (LinearMap.range e).comap (LinearMap.ker e).subtype
  let F : LinearMap.ker d →ₗ[R] LinearMap.ker e := f.restrict (by
    intro x hx
    rw [LinearMap.mem_ker, hd, LinearMap.mem_ker.mp hx, map_zero])
  have hB : B ≤ C.comap F := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, d y = x.val := hx
    change f x.val ∈ LinearMap.range e
    exact ⟨f y, (hd y).trans (congrArg f hy)⟩
  let φ : Hom d →ₗ[R] Hom e := B.mapQ C F hB
  have hφ (x : LinearMap.ker d) : φ (B.mkQ x) = 0 ↔ ∃ z, e z = f x.val := by
    change C.mkQ (F x) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  let P := r • (⊤ : Submodule R (Hom d))
  have hP : P ≤ LinearMap.ker φ := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists a r ⊤).mp ha
    obtain ⟨x, rfl⟩ := B.mkQ_surjective b
    rw [LinearMap.mem_ker, ← map_smul, hφ]
    exact ⟨0, (map_zero e).trans ((hker _).mpr ⟨x.val, rfl⟩).symm⟩
  refine ⟨P.liftQ φ hP, LinearMap.ker_eq_bot.mp (P.ker_liftQ_eq_bot φ hP ?_), ?_⟩
  · -- Subtract a lifted boundary to put the representative in the kernel of f.
    intro a ha
    obtain ⟨x, rfl⟩ := B.mkQ_surjective a
    obtain ⟨z, hz⟩ := (hφ x).mp (LinearMap.mem_ker.mp ha)
    obtain ⟨w, rfl⟩ := hf z
    obtain ⟨y, hy⟩ := lift_cycle (x.val - d w)
      (by rw [map_sub, ← hd, hz, sub_self])
      (by rw [map_sub, LinearMap.mem_ker.mp x.property, hsq, sub_zero])
    refine (Submodule.mem_smul_pointwise_iff_exists _ r ⊤).mpr
      ⟨B.mkQ y, Submodule.mem_top, ?_⟩
    rw [← map_smul, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change x.val - r • y.val ∈ LinearMap.range d
    exact ⟨w, by rw [hy, sub_sub_cancel]⟩
  · -- The obstruction to lifting a cycle is a homology class killed by r.
    intro hinj a
    obtain ⟨u, rfl⟩ := C.mkQ_surjective a
    obtain ⟨x, hx⟩ := hf u.val
    obtain ⟨y, hy⟩ := lift_cycle (d x)
      (by rw [← hd, hx, LinearMap.mem_ker.mp u.property]) (hsq x)
    have hy0 : B.mkQ y = 0 := by
      apply hinj
      change r • B.mkQ y = r • (0 : Hom d)
      rw [smul_zero, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change r • y.val ∈ LinearMap.range d
      exact ⟨x, hy.symm⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy0
    obtain ⟨z, hz⟩ : ∃ z, d z = y.val := hy0
    let v : LinearMap.ker d := ⟨x - r • z, by
      rw [LinearMap.mem_ker, map_sub, map_smul, hz, hy, sub_self]⟩
    refine ⟨P.mkQ (B.mkQ v), ?_⟩
    change C.mkQ (F v) = C.mkQ u
    apply congrArg C.mkQ
    apply Subtype.ext
    change f (x - r • z) = u.val
    rw [map_sub, (hker _).mpr ⟨z, rfl⟩, sub_zero, hx]

end FreeFlags
