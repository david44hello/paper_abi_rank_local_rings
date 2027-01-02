-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Induced

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {A B C : Differential R}

/-- The differential on the cokernel of a chain map. -/
def quotientDifferential (i : A.M →ₗ[R] B.M) (hi : ∀ x, B.d (i x) = i (A.d x)) :
    Differential R where
  M := B.M ⧸ i.range
  d := i.range.mapQ i.range B.d (by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.d x, (hi x).symm⟩)
  square := by
    intro x
    obtain ⟨x, rfl⟩ := i.range.mkQ_surjective x
    change i.range.mkQ (B.d (B.d x)) = 0
    rw [B.square, map_zero]

@[simp] theorem quotientDifferential_mkQ (i : A.M →ₗ[R] B.M)
    (hi : ∀ x, B.d (i x) = i (A.d x)) (x : B.M) :
    (quotientDifferential i hi).d (i.range.mkQ x) = i.range.mkQ (B.d x) :=
  rfl

/-- A surjective chain map with acyclic kernel induces an isomorphism on homology. -/
theorem homMap_bijective_of_surjective (f : A.M →ₗ[R] C.M)
    (hf : ∀ x, C.d (f x) = f (A.d x)) (hs : Function.Surjective f)
    (hk : ∀ x, f x = 0 → A.d x = 0 → ∃ y, f y = 0 ∧ A.d y = x) :
    Function.Bijective (homMap f hf) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := A.boundaries.mkQ_surjective x
    rw [homMap_mkQ, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hx
    change f x.val ∈ LinearMap.range C.d at hx
    obtain ⟨z, hz⟩ := hx
    obtain ⟨y, hy⟩ := hs z
    obtain ⟨w, _, hw⟩ := hk (x.val - A.d y)
      (by rw [map_sub, ← hf, hy, hz, sub_self])
      (by rw [map_sub, LinearMap.mem_ker.mp x.property, A.square, sub_self])
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    change x.val ∈ LinearMap.range A.d
    exact ⟨w + y, by rw [map_add, hw, sub_add_cancel]⟩
  · intro x
    obtain ⟨x, rfl⟩ := C.boundaries.mkQ_surjective x
    obtain ⟨y, hy⟩ := hs x.val
    obtain ⟨w, hw, hd⟩ := hk (A.d y)
      (by rw [← hf, hy, LinearMap.mem_ker.mp x.property]) (A.square y)
    have hcycle : A.d (y - w) = 0 := by rw [map_sub, hd, sub_self]
    refine ⟨A.boundaries.mkQ ⟨y - w, LinearMap.mem_ker.mpr hcycle⟩, ?_⟩
    rw [homMap_mkQ]
    apply congrArg C.boundaries.mkQ
    apply Subtype.ext
    change f (y - w) = x.val
    rw [map_sub, hw, sub_zero, hy]

namespace ExactModulo

variable {i : A.M →ₗ[R] B.M} {j : B.M →ₗ[R] C.M}

theorem quotientMap_surjective (h : ExactModulo A B C i j) :
    Function.Surjective h.quotientMap := by
  intro x
  obtain ⟨y, rfl⟩ := h.2.1 x
  exact ⟨i.range.mkQ y, rfl⟩

theorem quotientMap_chain (h : ExactModulo A B C i j)
    (hi : ∀ x, B.d (i x) = i (A.d x)) (hj : ∀ x, C.d (j x) = j (B.d x))
    (x : (quotientDifferential i hi).M) :
    C.d (h.quotientMap x) = h.quotientMap ((quotientDifferential i hi).d x) := by
  obtain ⟨x, rfl⟩ := i.range.mkQ_surjective x
  exact hj x

/-- The map induced by j on the cokernel of i is a quasi-isomorphism. -/
theorem quotientMap_homMap_bijective (h : ExactModulo A B C i j)
    (hi : ∀ x, B.d (i x) = i (A.d x)) (hj : ∀ x, C.d (j x) = j (B.d x)) :
    Function.Bijective (homMap (A := quotientDifferential i hi) (B := C)
      h.quotientMap (h.quotientMap_chain hi hj)) := by
  apply homMap_bijective_of_surjective _ _ h.quotientMap_surjective
  intro x hx hd
  obtain ⟨x, rfl⟩ := i.range.mkQ_surjective x
  change i.range.mkQ (B.d x) = 0 at hd
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hd
  obtain ⟨y, hy, he⟩ := h.2.2.2 x hx hd
  exact ⟨i.range.mkQ y, hy, ((Submodule.Quotient.eq i.range).mpr he).symm⟩

/-- Exactness modulo the image gives the cofiber square for the two chain maps. -/
theorem cofiberSquare (h : ExactModulo A B C i j)
    (hi : ∀ x, B.d (i x) = i (A.d x)) (hj : ∀ x, C.d (j x) = j (B.d x)) :
    CofiberSquare A B C i j :=
  ⟨hi, hj, h.1, h.2.2.1, quotientDifferential i hi, i.range.mkQ, h.quotientMap,
    h.quotientMap_chain hi hj, quotientDifferential_mkQ i hi, i.range.mkQ_surjective,
    Submodule.ker_mkQ _,
    rfl, h.quotientMap_homMap_bijective hi hj⟩

end ExactModulo

/-- The Tate images of an adapted graded-split sequence form a cofiber square. -/
theorem tate_split_cofiberSquare {p a b c : ℕ} [Fact p.Prime] [CharP R p]
    {U : Flag R p a} {P : Flag R p b} {Z : Flag R p c}
    (i : Flag.Morphism U P) (j : Flag.Morphism P Z) (h : Adapted i j) :
    CofiberSquare U.rotationAction.total P.rotationAction.total Z.rotationAction.total
      i.rowMap j.rowMap :=
  (tate_split i j h).cofiberSquare (fun x => (i.rowMap_total x).symm)
    (fun x => (j.rowMap_total x).symm)

end FreeFlags
