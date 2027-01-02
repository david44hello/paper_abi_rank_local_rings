-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem lift_contraction {b : ℕ} (D : Matrix (Fin b) (Fin b) R) (hsq : D * D = 0)
    (S : Matrix (Fin b) (Fin b) (IsLocalRing.ResidueField R))
    (hc : (D.map (IsLocalRing.residue R)) * S + S * (D.map (IsLocalRing.residue R)) = 1) :
    ∃ T : Matrix (Fin b) (Fin b) R, D * T + T * D = 1 := by
  have hsurj : Function.Surjective (IsLocalRing.residue R) :=
    IsLocalRing.residue_surjective (R := R)
  let L : Matrix (Fin b) (Fin b) R := Matrix.of fun i j => (hsurj (S i j)).choose
  have hL : L.map (IsLocalRing.residue R) = S := by
    ext i j
    simp only [L, Matrix.map_apply, Matrix.of_apply]
    exact (hsurj (S i j)).choose_spec
  let H : Matrix (Fin b) (Fin b) R := D * L + L * D
  have hH_map : H.map (IsLocalRing.residue R) = 1 := by
    have hmap_add : ∀ A B : Matrix (Fin b) (Fin b) R,
        (A + B).map (IsLocalRing.residue R) =
          A.map (IsLocalRing.residue R) + B.map (IsLocalRing.residue R) := by
      intro A B
      ext i j
      simp [Matrix.map_apply, Matrix.add_apply, map_add]
    have hmap_mul : ∀ A B : Matrix (Fin b) (Fin b) R,
        (A * B).map (IsLocalRing.residue R) =
          A.map (IsLocalRing.residue R) * B.map (IsLocalRing.residue R) := by
      intro A B
      ext i j
      simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    dsimp only [H]
    rw [hmap_add, hmap_mul, hmap_mul, hL, hc]
  have hdet_map : IsLocalRing.residue R H.det = (H.map (IsLocalRing.residue R)).det := by
    simp [Matrix.det_apply, Units.smul_def, map_sum, map_prod, Matrix.map_apply]
  have hdet_res : IsLocalRing.residue R H.det = 1 := by
    rw [hdet_map, hH_map, Matrix.det_one]
  have hdet_unit : IsUnit H.det :=
    isUnit_of_map_unit (IsLocalRing.residue R) H.det (by rw [hdet_res]; exact isUnit_one)
  have hH_unit : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr hdet_unit
  obtain ⟨U, hU⟩ := hH_unit
  have hHU : H * U.inv = 1 := by
    rw [← hU]
    exact U.val_inv
  have hUH : U.inv * H = 1 := by
    rw [← hU]
    exact U.inv_val
  have hcomm : D * H = H * D := by
    calc
      D * H = D * (D * L + L * D) := rfl
      _ = D * D * L + D * L * D := by rw [mul_add, ← mul_assoc D D L, ← mul_assoc D L D]
      _ = D * L * D := by rw [hsq, zero_mul, zero_add]
      _ = D * L * D + L * (D * D) := by rw [hsq, mul_zero, add_zero]
      _ = (D * L + L * D) * D := by rw [← mul_assoc L D D, ← add_mul]
      _ = H * D := rfl
  have hcomm_inv : U.inv * D = D * U.inv := by
    calc
      U.inv * D = U.inv * D * 1 := by rw [mul_one]
      _ = U.inv * D * (H * U.inv) := by rw [hHU]
      _ = U.inv * (D * H) * U.inv := by rw [← mul_assoc (U.inv * D) H U.inv, mul_assoc U.inv D H]
      _ = U.inv * (H * D) * U.inv := by rw [hcomm]
      _ = U.inv * H * D * U.inv := by rw [← mul_assoc U.inv H D]
      _ = 1 * D * U.inv := by rw [hUH]
      _ = D * U.inv := by rw [one_mul]
  refine ⟨L * U.inv, ?_⟩
  calc
    D * (L * U.inv) + L * U.inv * D = D * L * U.inv + L * (U.inv * D) := by
      rw [← mul_assoc D L U.inv, mul_assoc L U.inv D]
    _ = D * L * U.inv + L * (D * U.inv) := by rw [hcomm_inv]
    _ = D * L * U.inv + L * D * U.inv := by rw [← mul_assoc L D U.inv]
    _ = (D * L + L * D) * U.inv := by rw [← add_mul]
    _ = H * U.inv := rfl
    _ = 1 := hHU

end FreeFlags
