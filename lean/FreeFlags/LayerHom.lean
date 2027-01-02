-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
namespace FreeFlags

namespace KoszulDegree

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

/-- For the empty list, M lies in degree zero. The second copy in each
cone is shifted up by one. -/
def component : (xs : List R) → ℤ → Submodule R ((Differential.zero R M).koszul xs).M
  | [], k => if k = 0 then ⊤ else ⊥
  | _ :: xs, k => (component xs k).prod (component xs (k - 1))

/-- Cycles homogeneous of degree k. -/
def cycles (xs : List R) (k : ℤ) : Submodule R ((Differential.zero R M).koszul xs).M :=
  component R M xs k ⊓ LinearMap.ker ((Differential.zero R M).koszul xs).d

/-- Boundaries from degree k + 1, viewed inside the degree-k cycles. -/
def boundaries (xs : List R) (k : ℤ) : Submodule R (cycles R M xs k) :=
  ((component R M xs (k + 1)).map ((Differential.zero R M).koszul xs).d).comap
    (cycles R M xs k).subtype

/-- Ordinary degree-k Koszul homology with coefficients in M. -/
abbrev Homology (xs : List R) (k : ℤ) :=
  (cycles R M xs k) ⧸ boundaries R M xs k

end KoszulDegree

end FreeFlags

namespace FreeFlags.KoszulDegree

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

local notation "K" => Differential.koszul (Differential.zero R M)

/-- Coordinate projection for the grading by the number of upper cone cells. -/
def project : (xs : List R) → ℤ → Module.End R (K xs).M
  | [], k => if k = 0 then LinearMap.id else 0
  | _ :: xs, k => (project xs k).prodMap (project xs (k - 1))

theorem project_mem (xs : List R) (k : ℤ) (z : (K xs).M) :
    project R M xs k z ∈ component R M xs k := by
  induction xs generalizing k with
  | nil => by_cases h : k = 0 <;> simp [project, component, h]
  | cons x xs ih =>
    change (K xs).M × (K xs).M at z
    exact ⟨ih k z.1, ih (k - 1) z.2⟩

theorem project_eq_self (xs : List R) (k : ℤ) (z : (K xs).M)
    (hz : z ∈ component R M xs k) : project R M xs k z = z := by
  induction xs generalizing k with
  | nil =>
    by_cases h : k = 0
    · simp [project, h]
    · simp [component, h] at hz
      simp [hz]
  | cons x xs ih =>
    change (K xs).M × (K xs).M at z
    exact Prod.ext (ih k z.1 hz.1) (ih (k - 1) z.2 hz.2)

/-- Different degrees have orthogonal projections. -/
theorem project_eq_zero (xs : List R) (k j : ℤ) (h : k ≠ j) (z : (K xs).M)
    (hz : z ∈ component R M xs j) : project R M xs k z = 0 := by
  induction xs generalizing k j with
  | nil =>
    by_cases hj : j = 0
    · subst j
      simp [project, h]
    · simp [component, hj] at hz
      simp [hz]
  | cons x xs ih =>
    change (K xs).M × (K xs).M at z
    exact Prod.ext (ih k j h z.1 hz.1) (ih (k - 1) (j - 1) (by omega) z.2 hz.2)

/-- No cone cell occurs below zero or above the number of factors. -/
theorem project_outside (xs : List R) (k : ℤ) (h : k < 0 ∨ xs.length < k)
    (z : (K xs).M) : project R M xs k z = 0 := by
  induction xs generalizing k with
  | nil =>
    simp only [List.length_nil] at h
    simp [project, show k ≠ 0 by omega]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    change (K xs).M × (K xs).M at z
    exact Prod.ext (ih k (by omega) z.1) (ih (k - 1) (by omega) z.2)

/-- The homogeneous coordinates reconstruct each element of the total module. -/
theorem sum_project (xs : List R) (z : (K xs).M) :
    ∑ i ∈ Finset.range (xs.length + 1), project R M xs i z = z := by
  induction xs with
  | nil => simp [project]
  | cons x xs ih =>
    change (K xs).M × (K xs).M at z
    change (∑ i ∈ Finset.range (xs.length + 1 + 1),
      (project R M xs i z.1, project R M xs (i - 1 : ℤ) z.2)) = z
    apply Prod.ext
    · rw [Prod.fst_sum, Finset.sum_range_succ]
      exact (congrArg₂ (· + ·) (ih z.1)
        (project_outside R M xs (↑(xs.length + 1 : ℕ)) (by omega) z.1)).trans (add_zero _)
    · rw [Prod.snd_sum, Finset.sum_range_succ']
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero, zero_sub,
        project_outside R M xs (-1) (by omega), add_zero, ih]

/-- Taking the differential shifts the projection index down by one. -/
theorem d_project (xs : List R) (k : ℤ) (z : (K xs).M) :
    (K xs).d (project R M xs k z) = project R M xs (k - 1) ((K xs).d z) := by
  induction xs generalizing k with
  | nil => exact (map_zero (project R M [] (k - 1))).symm
  | cons x xs ih =>
    let d := (K xs).d
    let P := project R M xs
    change (K xs).M × (K xs).M at z
    change (d (P k z.1) + x • P (k - 1) z.2, -d (P (k - 1) z.2)) =
      (P (k - 1) (d z.1 + x • z.2), P (k - 1 - 1) (-d z.2))
    simp only [d, P, ih, map_add, map_smul, map_neg]

/-- The differential is homogeneous of degree -1. -/
theorem d_mem (xs : List R) (k : ℤ) (z : (K xs).M) (hz : z ∈ component R M xs k) :
    (K xs).d z ∈ component R M xs (k - 1) := by
  have h := project_mem R M xs (k - 1) ((K xs).d z)
  rwa [← d_project, project_eq_self R M xs k z hz] at h

/-- The entire image from degree k + 1 lies in the degree-k cycles. -/
theorem image_le_cycles (xs : List R) (k : ℤ) :
    (component R M xs (k + 1)).map (K xs).d ≤ cycles R M xs k := by
  rintro _ ⟨z, hz, rfl⟩
  have h := d_mem R M xs (k + 1) z hz
  rw [add_sub_cancel_right] at h
  exact ⟨h, LinearMap.mem_ker.mpr ((K xs).square z)⟩

/-- Inclusion of the degree-k cycles in the total cycles. -/
def includeCycles (xs : List R) (k : ℤ) :
    cycles R M xs k →ₗ[R] LinearMap.ker (K xs).d :=
  Submodule.inclusion inf_le_right

/-- Inclusion on cycles induces the canonical map to total homology. -/
def inclusion (xs : List R) (k : ℤ) :
    Homology R M xs k →ₗ[R] Hom (K xs).d :=
  (boundaries R M xs k).mapQ (K xs).boundaries (includeCycles R M xs k) (by
    rintro z ⟨w, _, hw⟩
    exact ⟨w, hw⟩)

/-- The degree-k component of a total cycle is itself a cycle. -/
def projectCycles (xs : List R) (k : ℤ) :
    LinearMap.ker (K xs).d →ₗ[R] cycles R M xs k :=
  (project R M xs k).restrict (by
    intro z hz
    refine ⟨project_mem R M xs k z, LinearMap.mem_ker.mpr ?_⟩
    rw [d_project, LinearMap.mem_ker.mp hz, map_zero])

/-- A total boundary projects to a boundary from degree k + 1. -/
def retraction (xs : List R) (k : ℤ) :
    Hom (K xs).d →ₗ[R] Homology R M xs k :=
  (K xs).boundaries.mapQ (boundaries R M xs k) (projectCycles R M xs k) (by
    rintro z ⟨w, hw⟩
    change (K xs).d w = z.val at hw
    refine ⟨project R M xs (k + 1) w, project_mem R M xs (k + 1) w, ?_⟩
    change (K xs).d _ = project R M xs k z.val
    rw [d_project, add_sub_cancel_right, hw])

theorem retraction_inclusion (xs : List R) (k : ℤ) :
    Function.LeftInverse (retraction R M xs k) (inclusion R M xs k) := by
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    change (boundaries R M xs k).mkQ (projectCycles R M xs k (includeCycles R M xs k z)) =
      (boundaries R M xs k).mkQ z
    exact congrArg _ (Subtype.ext (project_eq_self R M xs k z.val z.property.1))

/-- Each ordinary Koszul homology group embeds linearly in total homology. -/
theorem inclusion_injective (xs : List R) (k : ℤ) :
    Function.Injective (inclusion R M xs k) :=
  (retraction_inclusion R M xs k).injective

/-- Transport the inclusion along a single-layer identification. -/
theorem exists_injective_of_equiv {N : Type} [AddCommGroup N] [Module R N]
    {xs : List R} {k : ℤ} (h : Nonempty (N ≃ₗ[R] Homology R M xs k)) :
    ∃ f : N →ₗ[R] Hom (K xs).d, Function.Injective f := by
  obtain ⟨e⟩ := h
  exact ⟨(inclusion R M xs k).comp e.toLinearMap,
    (inclusion_injective R M xs k).comp e.injective⟩

end FreeFlags.KoszulDegree
