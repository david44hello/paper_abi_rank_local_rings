-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
namespace FreeFlags

/-- The ordinary internal grading, before folding into periodic degrees.
The module may already include all the horizontal rows. -/
structure GradedDifferential (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (n : ℕ) where
  proj : ℕ → M →ₗ[R] M
  above : ∀ i, n < i → ∀ x, proj i x = 0
  proj_proj : ∀ i j x, proj i (proj j x) = if i = j then proj j x else 0
  sum_proj : ∀ x, ∑ i ∈ Finset.range (n + 1), proj i x = x
  d : M →ₗ[R] M
  square : ∀ x, d (d x) = 0
  bottom : ∀ x, d (proj 0 x) = 0
  lower : ∀ i x, d (proj (i + 1) x) = proj i (d x)

namespace GradedDifferential

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (C : GradedDifferential R M n) {φ : M →ₗ[R] M}

/-- Every element has a unique decomposition into its homogeneous components. -/
theorem unique_decomposition (x : M) :
    ∃! u : ℕ → M, (∀ i, C.proj i (u i) = u i) ∧
      ∑ i ∈ Finset.range (n + 1), u i = x := by
  refine ⟨fun i => C.proj i x, ⟨fun i => by simp [C.proj_proj], C.sum_proj x⟩, ?_⟩
  rintro u ⟨hu, hs⟩
  funext i
  by_cases hi : i ≤ n
  · rw [← hs, map_sum, Finset.sum_eq_single_of_mem i
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)), hu]
    intro j _ hji
    rw [← hu j, C.proj_proj, ite_eq_right hji.symm]
  · rw [← hu i, C.above i (lt_of_not_ge hi), C.above i (lt_of_not_ge hi)]

/-- A cycle in degree i lifts to degree i + 1. At the top this forces it to vanish. -/
def ExactInDegrees : Prop :=
  ∀ i x, C.d (C.proj i x) = 0 → ∃ y, C.d (C.proj (i + 1) y) = C.proj i x

/-- The internal contraction need not respect the horizontal maps or the grading. -/
theorem exactInDegrees_of_contraction (s : M →ₗ[R] M)
    (hs : ∀ x, C.d (s x) + s (C.d x) = x) : C.ExactInDegrees := by
  intro i x hx
  refine ⟨s (C.proj i x), ?_⟩
  have h := hs (C.proj i x)
  rw [hx, map_zero, add_zero] at h
  rw [C.lower, h, C.proj_proj, ite_eq_left rfl]

/-- The horizontal map includes the internal degree sign. -/
structure Horizontal (φ : M →ₗ[R] M) : Prop where
  preserves : ∀ i x, C.proj i (φ x) = φ (C.proj i x)
  square : ∀ x, φ (φ x) = 0
  anticomm : ∀ x, C.d (φ x) + φ (C.d x) = 0

theorem total_square (hφ : C.Horizontal φ) (x : M) :
    (C.d + φ) ((C.d + φ) x) = 0 := by
  simp only [LinearMap.add_apply]
  rw [map_add, map_add, C.square, hφ.square, zero_add, add_zero, hφ.anticomm]

/-- After k steps the residual cycle has no components below k. -/
theorem eliminate (hd : C.ExactInDegrees) (hφ : C.Horizontal φ) (x : M)
    (hx : (C.d + φ) x = 0) (k : ℕ) :
    ∃ y, ∀ i, i < k → C.proj i (x - (C.d + φ) y) = 0 := by
  induction k with
  | zero => exact ⟨0, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    let z := x - (C.d + φ) y
    have hz : (C.d + φ) z = 0 := by
      unfold z
      rw [map_sub, hx, C.total_square hφ, sub_self]
    -- In degree k - 1 the horizontal contribution is already zero.
    have hc : C.d (C.proj k z) = 0 := by
      cases k with
      | zero => exact C.bottom z
      | succ j =>
        have h := congrArg (C.proj j) hz
        rw [LinearMap.add_apply, map_add, hφ.preserves,
          show C.proj j z = 0 from hy j (Nat.lt_succ_self j), map_zero, add_zero, map_zero] at h
        rw [C.lower, h]
    obtain ⟨w, hw⟩ := hd k z hc
    -- Subtracting this boundary changes only degrees k and k + 1.
    refine ⟨y + C.proj (k + 1) w, ?_⟩
    intro i hi
    rw [map_add, ← sub_sub]
    change C.proj i (z - (C.d + φ) (C.proj (k + 1) w)) = 0
    rw [map_sub, LinearMap.add_apply, hw, map_add, hφ.preserves, C.proj_proj i (k + 1),
      ite_eq_right hi.ne, map_zero, add_zero, C.proj_proj]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [ite_eq_right h.ne, show C.proj i z = 0 from hy i h, sub_self]
    · rw [ite_eq_left rfl, sub_self]

/-- Boundedness makes the successive eliminations exhaustive. -/
theorem total_exact (hd : C.ExactInDegrees) (hφ : C.Horizontal φ) :
    Function.Exact (C.d + φ) (C.d + φ) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := C.eliminate hd hφ x hx (n + 1)
    refine ⟨y, Eq.symm (sub_eq_zero.mp ?_)⟩
    rw [← C.sum_proj (x - (C.d + φ) y)]
    exact Finset.sum_eq_zero fun i hi => hy i (Finset.mem_range.mp hi)
  · rintro ⟨y, rfl⟩
    exact C.total_square hφ y

theorem hom_length_eq_zero (hd : C.ExactInDegrees) (hφ : C.Horizontal φ) :
    Module.length R (Hom (C.d + φ)) = 0 := by
  apply Module.length_eq_zero_iff.mpr
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply top_unique
  intro x _
  exact (C.total_exact hd hφ x.val).mp (LinearMap.mem_ker.mp x.property)

/-- Start with the module of horizontal rows in internal degree zero. -/
def inDegreeZero (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    GradedDifferential R M 0 where
  proj i := if i = 0 then LinearMap.id else 0
  above i hi x := by simp [hi.ne']
  proj_proj i j x := by cases i <;> cases j <;> simp
  sum_proj x := by simp
  d := 0
  square x := rfl
  bottom x := rfl
  lower i x := by simp

/-- Coordinates for a two-cell disk tensored on the left with C.
The copy indexed by the upper cell is shifted by one. -/
def diskProj : ℕ → (M × M) →ₗ[R] (M × M)
  | 0 => (C.proj 0).prodMap 0
  | i + 1 => (C.proj (i + 1)).prodMap (C.proj i)

/-- The Leibniz differential on the two copies, with the upper cell odd. -/
def diskD : (M × M) →ₗ[R] (M × M) :=
  (C.d.comp (LinearMap.fst R M M) + LinearMap.snd R M M).prod
    (-(C.d.comp (LinearMap.snd R M M)))

theorem diskD_apply (x : M × M) : C.diskD x = (C.d x.1 + x.2, -C.d x.2) := rfl

/-- Tensor on the left by a disk. Iterating from `inDegreeZero` grades disk
powers by the number of upper cells, independently of the horizontal rows. -/
def tensorDisk : GradedDifferential R (M × M) (n + 1) where
  proj := C.diskProj
  above i h x := by
    cases i with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ i =>
      have hi := Nat.lt_of_succ_lt_succ h
      simp [diskProj, C.above i hi, C.above (i + 1) (Nat.lt_succ_of_lt hi)]
  proj_proj i j x := by
    cases i <;> cases j <;> simp [diskProj, C.proj_proj]
    split <;> rfl
  sum_proj x := by
    have hf (i : ℕ) : (C.diskProj i x).1 = C.proj i x.1 := by cases i <;> rfl
    apply Prod.ext
    · rw [Prod.fst_sum, Finset.sum_range_succ]
      simp_rw [hf, C.sum_proj, C.above (n + 1) (Nat.lt_succ_self n), add_zero]
    · rw [Prod.snd_sum, Finset.sum_range_succ']
      simp [diskProj, C.sum_proj]
  d := C.diskD
  square x := by simp [diskD_apply, C.square]
  bottom x := by simp [diskD_apply, diskProj, C.bottom]
  lower i x := by cases i <;> simp [diskD_apply, diskProj, C.bottom, C.lower]

/-- Sending the lower copy to the upper copy contracts the internal differential. -/
theorem tensorDisk_exactInDegrees : C.tensorDisk.ExactInDegrees := by
  apply C.tensorDisk.exactInDegrees_of_contraction
    ((0 : (M × M) →ₗ[R] M).prod (LinearMap.fst R M M))
  rintro ⟨a, b⟩
  change (C.d 0 + a, -C.d a) + (0, C.d a + b) = (a, b)
  simp [Prod.mk_add_mk]

theorem tensorDisk_hom_length_eq_zero {ψ : (M × M) →ₗ[R] (M × M)}
    (hψ : C.tensorDisk.Horizontal ψ) :
    Module.length R (Hom (C.diskD + ψ)) = 0 :=
  C.tensorDisk.hom_length_eq_zero C.tensorDisk_exactInDegrees hψ

universe v

variable (R) (A : Type v) [AddCommGroup A] [Module R A]

/-- Coordinates of a disk power with row module A, e.g. R or R × R.
Each further disk splits the coordinates according to its lower and upper cell. -/
def diskSpace : ℕ → ModuleCat.{v} R
  | 0 => ModuleCat.of R A
  | k + 1 => ModuleCat.of R (diskSpace k × diskSpace k)

/-- Internal differential and projections of the k-fold disk power on all rows. -/
def diskPower : (k : ℕ) → GradedDifferential R (diskSpace R A k) k
  | 0 => inDegreeZero R A
  | k + 1 => (diskPower k).tensorDisk

theorem diskPower_exactInDegrees {k : ℕ} (hk : 0 < k) :
    (diskPower R A k).ExactInDegrees := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k => exact (diskPower R A k).tensorDisk_exactInDegrees

/-- For a positive disk power only the signed horizontal identities remain to check. -/
theorem diskPower_hom_length_eq_zero {k : ℕ} (hk : 0 < k)
    {ψ : diskSpace R A k →ₗ[R] diskSpace R A k} (hψ : (diskPower R A k).Horizontal ψ) :
    Module.length R (Hom ((diskPower R A k).d + ψ)) = 0 :=
  (diskPower R A k).hom_length_eq_zero (diskPower_exactInDegrees R A hk) hψ

end GradedDifferential
end FreeFlags
