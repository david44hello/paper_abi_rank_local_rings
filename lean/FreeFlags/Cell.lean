-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs
public import FreeFlags.Triangle

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

theorem hom_length_subadditive {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (a : U →ₗ[R] U) (b : V →ₗ[R] V) (c : W →ₗ[R] W)
    (_ha : ∀ u, a (a u) = 0) (hb : ∀ v, b (b v) = 0) (_hc : ∀ w, c (c w) = 0)
    (i : U →ₗ[R] V) (j : V →ₗ[R] W) (hi : Function.Injective i)
    (hj : Function.Surjective j) (hex : Function.Exact i j)
    (ia : ∀ u, b (i u) = i (a u)) (jb : ∀ v, c (j v) = j (b v)) :
    Module.length R (Hom b) ≤ Module.length R (Hom a) + Module.length R (Hom c) := by
  let Ba : Submodule R (LinearMap.ker a) :=
    (LinearMap.range a).comap (LinearMap.ker a).subtype
  let Bb : Submodule R (LinearMap.ker b) :=
    (LinearMap.range b).comap (LinearMap.ker b).subtype
  let Bc : Submodule R (LinearMap.ker c) :=
    (LinearMap.range c).comap (LinearMap.ker c).subtype
  let iKer : LinearMap.ker a →ₗ[R] LinearMap.ker b :=
    { toFun := fun u => ⟨i u.1, by
        rw [LinearMap.mem_ker, ia, LinearMap.mem_ker.mp u.2, map_zero]⟩
      map_add' := fun u₁ u₂ => Subtype.ext (by simp [map_add])
      map_smul' := fun r u => Subtype.ext (by simp [map_smul]) }
  let jKer : LinearMap.ker b →ₗ[R] LinearMap.ker c :=
    { toFun := fun v => ⟨j v.1, by
        rw [LinearMap.mem_ker, jb, LinearMap.mem_ker.mp v.2, map_zero]⟩
      map_add' := fun v₁ v₂ => Subtype.ext (by simp [map_add])
      map_smul' := fun r v => Subtype.ext (by simp [map_smul]) }
  let fi : Hom a →ₗ[R] Hom b :=
    Submodule.mapQ Ba Bb iKer (by
      intro u hu
      simp [Ba] at hu
      rcases LinearMap.mem_range.mp hu with ⟨u₀, hu₀⟩
      simp [Bb, iKer]
      exact LinearMap.mem_range.mpr ⟨i u₀, by rw [ia u₀, hu₀]⟩)
  let fj : Hom b →ₗ[R] Hom c :=
    Submodule.mapQ Bb Bc jKer (by
      intro v hv
      simp [Bb] at hv
      rcases LinearMap.mem_range.mp hv with ⟨v₀, hv₀⟩
      simp [Bc, jKer]
      exact LinearMap.mem_range.mpr ⟨j v₀, by rw [jb v₀, hv₀]⟩)
  have hfi : ∀ u : LinearMap.ker a, fi (Ba.mkQ u) = Bb.mkQ (iKer u) := fun u => by
    simp only [fi, Submodule.mkQ_apply, Submodule.mapQ_apply]
  have hfj : ∀ v : LinearMap.ker b, fj (Bb.mkQ v) = Bc.mkQ (jKer v) := fun v => by
    simp only [fj, Submodule.mkQ_apply, Submodule.mapQ_apply]
  have h_exact_hom : Function.Exact fi fj := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective Bb x
    constructor
    · intro hv
      have hv_mem : jKer v ∈ Bc := by
        rw [← Submodule.ker_mkQ Bc, LinearMap.mem_ker, ← hfj v]
        exact hv
      simp [Bc, jKer] at hv_mem
      rcases LinearMap.mem_range.mp hv_mem with ⟨w, hw⟩
      rcases hj w with ⟨v₀, hv₀⟩
      have hj_res : j (v.1 - b v₀) = 0 := by
        rw [map_sub, ← jb v₀, hv₀, hw, sub_self]
      rcases Set.mem_range.mp ((hex (v.1 - b v₀)).mp hj_res) with ⟨u, hu⟩
      have hu_ker : a u = 0 := by
        apply hi
        rw [map_zero, ← ia u, hu, map_sub, LinearMap.mem_ker.mp v.2, hb v₀, sub_self]
      let u' : LinearMap.ker a := ⟨u, LinearMap.mem_ker.mpr hu_ker⟩
      refine Set.mem_range.mpr ⟨Ba.mkQ u', ?_⟩
      rw [hfi u', ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      simp [Bb, iKer, u']
      refine LinearMap.mem_range.mpr ⟨-v₀, ?_⟩
      rw [map_neg, hu]
      abel
    · intro hx
      rcases Set.mem_range.mp hx with ⟨y, hy⟩
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective Ba y
      rw [← hy, hfi u, hfj (iKer u)]
      have hji : jKer (iKer u) = 0 := by
        apply Subtype.ext
        simp [jKer, iKer]
        exact (hex (i u.1)).mpr (Set.mem_range.mpr ⟨u.1, rfl⟩)
      rw [hji, map_zero]
  exact length_middle fi fj h_exact_hom

end FreeFlags
