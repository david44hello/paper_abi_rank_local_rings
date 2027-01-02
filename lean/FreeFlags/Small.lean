-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type*} [CommRing R] {p b d : ℕ}

theorem positive_cells (P : Flag R p b) (hp : 0 < h P.D) : 0 < b := by
  by_contra! hle
  have hb := Nat.eq_zero_of_le_zero hle
  subst b
  exact hp.ne' (Module.length_eq_zero (R := R) (M := homology P.D))

theorem rank_zero_dim (P : Flag R p b) (hp : 0 < h P.D) : p^0 ≤ b^(p-1) := by
  rw [pow_zero]
  exact Nat.one_le_pow _ _ (positive_cells P hp)

/-- In rank one a strictly triangular matrix vanishes. -/
theorem zero_of_one_cell (P : Flag R p 1) : P.D = 0 := by
  ext i j
  by_contra hne
  exact (ne_of_lt (P.lowers i j hne)) (Subsingleton.elim i j)

theorem zero_length :
    h (0 : Matrix (Fin b) (Fin b) R) = Module.length R (Fin b → R) := by
  have hd : (0 : Matrix (Fin b) (Fin b) R).mulVecLin = 0 := by ext; simp
  let f := (0 : Matrix (Fin b) (Fin b) R).mulVecLin
  have hk : LinearMap.ker f = ⊤ := by rw [show f = 0 from hd, LinearMap.ker_zero]
  have he : (LinearMap.range f).comap (LinearMap.ker f).subtype = ⊥ := by
    ext x
    rw [Submodule.mem_comap, show LinearMap.range f = ⊥ by
      rw [show f = 0 from hd, LinearMap.range_zero]]
    simp
  exact ((Submodule.quotEquivOfEqBot _ he).trans
    ((LinearEquiv.ofEq _ _ hk).trans Submodule.topEquiv)).length_eq

theorem at_least_two [IsLocalRing R] [IsNoetherianRing R] (P : Flag R p b)
    (hd : 0 < ringKrullDim R) (hp : 0 < h P.D) (hf : h P.D < ⊤) : 2 ≤ b := by
  have hpos := positive_cells P hp
  by_contra! hlt
  have hb : b = 1 := by omega
  subst b
  rw [zero_of_one_cell, zero_length] at hf
  let f : R →ₗ[R] (Fin 1 → R) := LinearMap.pi fun _ => LinearMap.id
  have hi : Function.Injective f := fun _ _ he => congrFun he 0
  have hfin : Module.length R R < ⊤ := (Module.length_le_of_injective f hi).trans_lt hf
  have hart : IsArtinianRing R :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp hfin.ne)).2
  have hz : ringKrullDim R = 0 :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mp (isArtinianRing_iff_krullDimLE_zero.mp hart)
  exact hd.ne hz.symm

theorem rank_one_dim [IsLocalRing R] [IsNoetherianRing R] (prime : p.Prime)
    (P : Flag R p b) (hd : ringKrullDim R = 1) (hp : 0 < h P.D) (hf : h P.D < ⊤) :
    p^1 ≤ b^(p-1) := by
  rw [pow_one]
  have hb := at_least_two P (by rw [hd]; exact zero_lt_one) hp hf
  have hp' := prime.two_le
  have ht := Nat.lt_two_pow_self (n := p - 1)
  exact le_trans (by omega : p ≤ 2^(p-1)) (Nat.pow_le_pow_left hb _)

/-- One homogeneous cell over the prime field realizes equality in dimension zero. -/
def oneCell : Flag (ZMod 2) 2 1 where
  D := 0
  degree := fun _ => 0
  square := by simp
  lowers := by simp
  graded := by simp

theorem oneCell_test :
    ringKrullDim (ZMod 2) = 0 ∧ h oneCell.D = 1 ∧ 2^0 = (1 : ℕ)^(2-1) := by
  refine ⟨ringKrullDim_eq_zero_of_field _, ?_, rfl⟩
  rw [zero_of_one_cell, zero_length, Module.length_pi]
  simp

end FreeFlags
