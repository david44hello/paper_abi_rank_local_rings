-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Cone

/-!
The Koszul augmentation and its kernel give a short exact sequence both
on the underlying modules and on homology. With `FreeFlags.Koszul` open,
the arguments to `Flag.tensor_quotient` are

```
P.tensor_quotient (kernel xs) (complex xs) (quotient xs) (incl xs) (aug xs)
  (incl_injective xs) (aug_surjective xs) (exact_incl_aug xs) (d_incl xs) (d_aug xs)
```
-/

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags
namespace Koszul

variable {R : Type} [CommRing R]

abbrev complex (xs : List R) := (Differential.zero R R).koszul xs

abbrev ideal (xs : List R) : Ideal R := Ideal.span {x | x ∈ xs}

abbrev quotient (xs : List R) := Differential.zero R (R ⧸ ideal xs)

/-- Projection to degree zero, the first summand at every cone step. -/
def scalar : (xs : List R) → (complex xs).M →ₗ[R] R
  | [] => LinearMap.id
  | _ :: xs => (scalar xs).comp (LinearMap.fst R (complex xs).M (complex xs).M)

theorem scalar_d_mem (xs : List R) (z : (complex xs).M) :
    scalar xs ((complex xs).d z) ∈ ideal xs := by
  induction xs with
  | nil => exact (ideal ([] : List R)).zero_mem
  | cons x xs ih =>
    change scalar xs ((complex xs).d z.1 + x • z.2) ∈ ideal (x :: xs)
    rw [map_add, map_smul, smul_eq_mul]
    apply (ideal (x :: xs)).add_mem
    · have h : ideal xs ≤ ideal (x :: xs) :=
        Ideal.span_mono fun _ hy => List.mem_cons_of_mem x hy
      exact h (ih z.1)
    · exact (ideal (x :: xs)).mul_mem_right _ (Ideal.subset_span (List.mem_cons_self ..))

/-- Every scalar is the degree-zero coordinate of a cycle. -/
theorem lift_scalar (xs : List R) (r : R) :
    ∃ z, (complex xs).d z = 0 ∧ scalar xs z = r := by
  induction xs with
  | nil => exact ⟨r, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨z, hz, hr⟩ := ih
    refine ⟨(z, (0 : (complex xs).M)), ?_, hr⟩
    change ((complex xs).d z + x • (0 : (complex xs).M), -(complex xs).d 0) = 0
    simp [hz]

/-- The Koszul augmentation is projection to degree zero modulo the generators. -/
def aug (xs : List R) : (complex xs).M →ₗ[R] R ⧸ ideal xs :=
  (ideal xs).mkQ.comp (scalar xs)

theorem aug_d (xs : List R) (z : (complex xs).M) :
    aug xs ((complex xs).d z) = 0 := by
  rw [aug, LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact scalar_d_mem xs z

theorem lift_aug (xs : List R) (y : R ⧸ ideal xs) :
    ∃ z, (complex xs).d z = 0 ∧ aug xs z = y := by
  obtain ⟨r, rfl⟩ := (ideal xs).mkQ_surjective y
  obtain ⟨z, hz, hr⟩ := lift_scalar xs r
  exact ⟨z, hz, congrArg (ideal xs).mkQ hr⟩

/-- The differential on the kernel of the augmentation. -/
def kernel (xs : List R) : Differential R where
  M := LinearMap.ker (aug xs)
  d := (complex xs).d.restrict fun z _ => LinearMap.mem_ker.mpr (aug_d xs z)
  square z := Subtype.ext ((complex xs).square z.1)

def incl (xs : List R) : (kernel xs).M →ₗ[R] (complex xs).M :=
  (LinearMap.ker (aug xs)).subtype

theorem incl_injective (xs : List R) : Function.Injective (incl xs) :=
  (LinearMap.ker (aug xs)).subtype_injective

theorem aug_surjective (xs : List R) : Function.Surjective (aug xs) := by
  intro y
  obtain ⟨z, _, hz⟩ := lift_aug xs y
  exact ⟨z, hz⟩

theorem exact_incl_aug (xs : List R) : Function.Exact (incl xs) (aug xs) :=
  (aug xs).exact_subtype_ker_map

theorem d_incl (xs : List R) (z : (kernel xs).M) :
    (complex xs).d (incl xs z) = incl xs ((kernel xs).d z) := rfl

theorem d_aug (xs : List R) (z : (complex xs).M) :
    (quotient xs).d (aug xs z) = aug xs ((complex xs).d z) :=
  (aug_d xs z).symm

/-- Boundaries viewed as a submodule of cycles, as in `Hom`. -/
abbrev boundaries (Z : Differential R) := Z.d.range.comap Z.d.ker.subtype

def inclCycles (xs : List R) : (kernel xs).d.ker →ₗ[R] (complex xs).d.ker :=
  (incl xs).restrict (by
    intro z hz
    rw [LinearMap.mem_ker, d_incl, LinearMap.mem_ker.mp hz, map_zero])

/-- Inclusion of the augmentation kernel on homology. -/
def homIncl (xs : List R) : Hom (kernel xs).d →ₗ[R] Hom (complex xs).d :=
  (boundaries (kernel xs)).mapQ (boundaries (complex xs)) (inclCycles xs) (by
    rintro z ⟨u, hu⟩
    exact ⟨incl xs u, (d_incl xs u).trans (congrArg (incl xs) hu)⟩)

/-- Augmentation on homology, identifying the target with the quotient ring. -/
def homAug (xs : List R) : Hom (complex xs).d →ₗ[R] R ⧸ ideal xs :=
  (boundaries (complex xs)).liftQ ((aug xs).comp (complex xs).d.ker.subtype) (by
    rintro z ⟨v, hv⟩
    exact (congrArg (aug xs) hv).symm.trans (aug_d xs v))

theorem homIncl_injective (xs : List R) : Function.Injective (homIncl xs) := by
  rw [← LinearMap.ker_eq_bot, homIncl, Submodule.ker_mapQ, eq_bot_iff,
    Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
  rintro z ⟨v, hv⟩
  -- Subtract a cycle from v to put it in the kernel without changing its boundary.
  obtain ⟨w, hw, hw'⟩ := lift_aug xs (aug xs v)
  obtain ⟨u, hu⟩ := (exact_incl_aug xs (v - w)).mp (by rw [map_sub, hw', sub_self])
  refine ⟨u, incl_injective xs ?_⟩
  rw [← d_incl, hu, map_sub, hw, sub_zero]
  exact hv

theorem homAug_surjective (xs : List R) : Function.Surjective (homAug xs) := by
  intro y
  obtain ⟨z, hz, hy⟩ := lift_aug xs y
  exact ⟨(boundaries (complex xs)).mkQ ⟨z, hz⟩, hy⟩

theorem exact_homIncl_homAug (xs : List R) :
    Function.Exact (homIncl xs) (homAug xs) := by
  have h : Function.Exact (inclCycles xs) ((aug xs).comp (complex xs).d.ker.subtype) := by
    intro z
    constructor
    · intro hz
      obtain ⟨u, hu⟩ := (exact_incl_aug xs z.1).mp hz
      have hu' : (kernel xs).d u = 0 := incl_injective xs (by
        rw [← d_incl, hu, LinearMap.mem_ker.mp z.2, map_zero])
      exact ⟨⟨u, hu'⟩, Subtype.ext hu⟩
    · rintro ⟨u, rfl⟩
      exact (exact_incl_aug xs _).mpr ⟨u.1, rfl⟩
  rw [LinearMap.exact_iff, homAug, homIncl, Submodule.ker_liftQ,
    Submodule.range_mapQ, LinearMap.exact_iff.mp h]

/-- Splitting off the length of degree-zero homology, also for infinite lengths. -/
theorem len_eq (xs : List R) :
    (complex xs).len = (kernel xs).len + Module.length R (R ⧸ ideal xs) :=
  Module.length_eq_add_of_exact (homIncl xs) (homAug xs)
    (homIncl_injective xs) (homAug_surjective xs) (exact_homIncl_homAug xs)

end Koszul
end FreeFlags
