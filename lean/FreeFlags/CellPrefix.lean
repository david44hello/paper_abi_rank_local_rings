-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
namespace FreeFlags

variable {R : Type*} [CommRing R] {p b n : ℕ}

/-- The first `n` cells form a subflag since the differential strictly lowers indices. -/
def Flag.prefix (P : Flag R p b) (n : ℕ) (hn : n ≤ b) : Flag R p n where
  D := P.D.submatrix (Fin.castLE hn) (Fin.castLE hn)
  degree i := P.degree (Fin.castLE hn i)
  square := by
    apply Matrix.ext
    intro i j
    trans (P.D * P.D) (Fin.castLE hn i) (Fin.castLE hn j)
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn)
        _ _ ?_ (fun _ => rfl)
      intro k hk
      -- Every intermediate index contributing to column j is already in the prefix.
      have h : P.D k (Fin.castLE hn j) = 0 := by
        by_contra hne
        have hkj : k.val < j.val := P.lowers _ _ hne
        exact hk ⟨⟨k.val, hkj.trans j.isLt⟩, rfl⟩
      rw [h, mul_zero]
    · rw [P.square]
      rfl
  lowers i j h := P.lowers (Fin.castLE hn i) (Fin.castLE hn j) h
  graded i j h := P.graded (Fin.castLE hn i) (Fin.castLE hn j) h

@[simp] theorem Flag.prefix_self (P : Flag R p b) : P.prefix b le_rfl = P := rfl

theorem Flag.prefix_attaches (P : Flag R p b) (hn : n + 1 ≤ b) :
    Attaches (P.prefix n (Nat.le_of_succ_le hn)) (P.prefix (n + 1) hn) where
  D _ _ := rfl
  degree _ := rfl

namespace Attaches

section
variable (R : Type*) [CommRing R] (n : ℕ)

/-- Extend by zero in the newly attached cell. -/
def incl : (Fin n → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun x := Fin.snoc x 0
  map_add' x y := by
    funext i
    cases i using Fin.lastCases <;> simp
  map_smul' r x := by
    funext i
    cases i using Fin.lastCases <;> simp

/-- The coordinate of the new cell, in degree `V.degree (Fin.last n)`. -/
def proj : (Fin (n + 1) → R) →ₗ[R] R := LinearMap.proj (Fin.last n)

@[simp] theorem incl_castSucc (x : Fin n → R) (i : Fin n) :
    incl R n x i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => R) 0 x i

@[simp] theorem incl_last (x : Fin n → R) : incl R n x (Fin.last n) = 0 :=
  Fin.snoc_last (α := fun _ => R) 0 x

@[simp] theorem proj_apply (x : Fin (n + 1) → R) : proj R n x = x (Fin.last n) := rfl

theorem incl_injective : Function.Injective (incl R n) := by
  intro x y h
  funext i
  simpa using congrFun h i.castSucc

theorem proj_surjective : Function.Surjective (proj R n) :=
  fun r => ⟨fun _ => r, rfl⟩

theorem incl_proj_exact : Function.Exact (incl R n) (proj R n) := by
  intro x
  constructor
  · intro hx
    refine ⟨Fin.init x, ?_⟩
    change x (Fin.last n) = 0 at hx
    change Fin.snoc (Fin.init x) (0 : R) = x
    rw [← hx, Fin.snoc_init_self]
  · rintro ⟨y, rfl⟩
    exact incl_last R n y

/-- The ordinary module quotient is free on the last cell. -/
def quotientEquiv : ((Fin (n + 1) → R) ⧸ LinearMap.range (incl R n)) ≃ₗ[R] R :=
  (incl_proj_exact R n).linearEquivOfSurjective (proj_surjective R n)

@[simp] theorem quotientEquiv_mk (x : Fin (n + 1) → R) :
    quotientEquiv R n (Submodule.Quotient.mk x) = x (Fin.last n) := rfl

end

variable {U : Flag R p n} {V : Flag R p (n + 1)}

theorem D_last (V : Flag R p (n + 1)) (x : Fin (n + 1) → R) :
    V.D.mulVecLin x (Fin.last n) = 0 := by
  have h : ∀ j, V.D (Fin.last n) j = 0 := by
    intro j
    by_contra hne
    exact Fin.ne_last_of_lt (V.lowers _ _ hne) rfl
  simp [Matrix.mulVec_apply_eq_sum, h]

/-- Inclusion intertwines the two differentials. -/
theorem incl_comm (h : Attaches U V) :
    V.D.mulVecLin.comp (incl R n) = (incl R n).comp U.D.mulVecLin := by
  apply LinearMap.ext
  intro x
  funext i
  cases i using Fin.lastCases
  · simp [D_last]
  · simp only [LinearMap.comp_apply, incl_castSucc, Matrix.mulVecLin_apply,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_castSucc, h.D, incl_last, mul_zero, add_zero]

/-- Projection intertwines the differential with zero on the last cell. -/
theorem proj_comp_D (V : Flag R p (n + 1)) : (proj R n).comp V.D.mulVecLin = 0 :=
  LinearMap.ext (D_last V)

theorem D_mem_range (V : Flag R p (n + 1)) (x : Fin (n + 1) → R) :
    V.D.mulVecLin x ∈ LinearMap.range (incl R n) :=
  (incl_proj_exact R n _).mp (D_last V x)

/-- The differential induced on the ordinary quotient is zero. -/
theorem quotient_D_eq_zero (V : Flag R p (n + 1)) :
    (LinearMap.range (incl R n)).mapQ (LinearMap.range (incl R n)) V.D.mulVecLin
      (fun x _ => D_mem_range V x) = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (Submodule.Quotient.mk_eq_zero _).mpr (D_mem_range V x)

end Attaches

end FreeFlags
