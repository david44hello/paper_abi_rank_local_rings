-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Split

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {A B C : Differential R}

@[simp] theorem homMap_mkQ (i : A.M →ₗ[R] B.M) (hi : ∀ x, B.d (i x) = i (A.d x))
    (x : LinearMap.ker A.d) :
    homMap i hi (A.boundaries.mkQ x) =
      B.boundaries.mkQ ⟨i x.val, by
        rw [LinearMap.mem_ker, hi, LinearMap.mem_ker.mp x.property, map_zero]⟩ :=
  rfl

@[simp] theorem homMap_id (A : Differential R) :
    homMap (A := A) (B := A) LinearMap.id (fun _ => rfl) = LinearMap.id :=
  A.boundaries.quot_hom_ext _ _ fun _ => rfl

theorem homMap_comp (j : B.M →ₗ[R] C.M) (i : A.M →ₗ[R] B.M)
    (hj : ∀ x, C.d (j x) = j (B.d x)) (hi : ∀ x, B.d (i x) = i (A.d x)) :
    homMap (j.comp i) (fun x => (hj (i x)).trans (congrArg j (hi x))) =
      (homMap j hj).comp (homMap i hi) :=
  A.boundaries.quot_hom_ext _ _ fun _ => rfl

private theorem hom_length_zero_iff (A : Differential R) :
    Module.length R (Hom A.d) = 0 ↔ ∀ x, A.d x = 0 → x ∈ LinearMap.range A.d := by
  rw [Module.length_eq_zero_iff, Submodule.Quotient.subsingleton_iff]
  constructor
  · intro h x hx
    change (⟨x, LinearMap.mem_ker.mpr hx⟩ : LinearMap.ker A.d) ∈ A.boundaries
    rw [Differential.boundaries, h]
    exact Submodule.mem_top
  · intro h
    exact top_unique fun x _ => h x.val (LinearMap.mem_ker.mp x.property)

namespace ExactModulo

variable {i : A.M →ₗ[R] B.M} {j : B.M →ₗ[R] C.M}

/-- If C is acyclic, every cycle modulo the image of i is a boundary modulo that image. -/
private theorem boundary_mod_range (h : ExactModulo A B C i j)
    (hj : ∀ x, C.d (j x) = j (B.d x)) (hC : Module.length R (Hom C.d) = 0)
    (x : B.M) (hx : B.d x ∈ i.range) : ∃ y, x - B.d y ∈ i.range := by
  have hcycle : C.d (j x) = 0 := by
    rw [hj]
    exact LinearMap.range_le_ker_iff.mpr h.2.2.1 hx
  obtain ⟨c, hc⟩ := (hom_length_zero_iff C).mp hC (j x) hcycle
  obtain ⟨b, hb⟩ := h.2.1 c
  have hk : j (x - B.d b) = 0 := by rw [map_sub, ← hj, hb, hc, sub_self]
  obtain ⟨y, _, hy⟩ := h.2.2.2 (x - B.d b) hk (by rw [map_sub, B.square, sub_zero]; exact hx)
  exact ⟨b + y, by rw [map_add, ← sub_sub]; exact hy⟩

/-- In an exact sequence modulo an acyclic subquotient, acyclicity of C makes
the map from A to B an isomorphism on homology. -/
theorem homMap_bijective (h : ExactModulo A B C i j)
    (hi : ∀ x, B.d (i x) = i (A.d x)) (hj : ∀ x, C.d (j x) = j (B.d x))
    (hC : Module.length R (Hom C.d) = 0) : Function.Bijective (homMap i hi) := by
  have lift := h.boundary_mod_range hj hC
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := A.boundaries.mkQ_surjective x
    rw [homMap_mkQ, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hx
    change i x.val ∈ LinearMap.range B.d at hx
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, a, ha⟩ := lift y ⟨x.val, hy.symm⟩
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    change x.val ∈ LinearMap.range A.d
    exact ⟨a, h.1 (by rw [← hi, ha, map_sub, B.square, sub_zero, hy])⟩
  · intro x
    obtain ⟨x, rfl⟩ := B.boundaries.mkQ_surjective x
    have hx := LinearMap.mem_ker.mp x.property
    obtain ⟨y, a, ha⟩ := lift x.val (by rw [hx]; exact i.range.zero_mem)
    have hcycle : A.d a = 0 := by
      apply h.1
      rw [← hi, ha, map_sub, hx, B.square, sub_self, map_zero]
    refine ⟨A.boundaries.mkQ ⟨a, LinearMap.mem_ker.mpr hcycle⟩, ?_⟩
    rw [homMap_mkQ]
    symm
    apply (Submodule.Quotient.eq B.boundaries).mpr
    change x.val - i a ∈ LinearMap.range B.d
    exact ⟨y, by rw [ha, sub_sub_cancel]⟩

/-- The map from B modulo the image of i to C induced by j. -/
def quotientMap (h : ExactModulo A B C i j) : (B.M ⧸ i.range) →ₗ[R] C.M :=
  i.range.liftQ j (LinearMap.range_le_ker_iff.mpr h.2.2.1)

/-- The quotient differential restricted to the kernel of the induced map to C. -/
def quotientKernel (h : ExactModulo A B C i j)
    (hi : ∀ x, B.d (i x) = i (A.d x)) (hj : ∀ x, C.d (j x) = j (B.d x)) :
    Differential R :=
  let δ := i.range.mapQ i.range B.d (by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.d x, (hi x).symm⟩)
  { M := LinearMap.ker h.quotientMap
    d := δ.restrict (by
      intro x hx
      obtain ⟨x, rfl⟩ := i.range.mkQ_surjective x
      change j x = 0 at hx
      change j (B.d x) = 0
      rw [← hj, hx, map_zero])
    square := by
      rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := i.range.mkQ_surjective x
      apply Subtype.ext
      change i.range.mkQ (B.d (B.d x)) = 0
      rw [B.square, map_zero] }

/-- Exactness modulo the image of i makes the quotient kernel acyclic. -/
theorem quotientKernel_acyclic (h : ExactModulo A B C i j)
    (hi : ∀ x, B.d (i x) = i (A.d x)) (hj : ∀ x, C.d (j x) = j (B.d x)) :
    Module.length R (Hom (h.quotientKernel hi hj).d) = 0 := by
  apply (hom_length_zero_iff _).mpr
  rintro ⟨x, hx⟩ hdx
  obtain ⟨x, rfl⟩ := i.range.mkQ_surjective x
  change j x = 0 at hx
  have hd : i.range.mkQ (B.d x) = 0 := congrArg Subtype.val hdx
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hd
  obtain ⟨y, hy, he⟩ := h.2.2.2 x hx hd
  refine ⟨⟨i.range.mkQ y, hy⟩, ?_⟩
  apply Subtype.ext
  exact ((Submodule.Quotient.eq i.range).mpr he).symm

end ExactModulo

end FreeFlags
