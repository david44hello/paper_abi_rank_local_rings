-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Family
public import FreeFlags.Presentation
public import FreeFlags.Rescale
public import FreeFlags.Truncated

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Polynomial

variable {R : Type} [CommRing R] {n : ℕ}

private theorem h_rescale (D : Matrix (Fin n) (Fin n) R) (a : R) (ha : IsUnit a) :
    h (a • D) = h D := by
  have he : (a • D).mulVecLin = a • D.mulVecLin :=
    LinearMap.ext fun v => Matrix.smul_mulVec a D v
  obtain ⟨e⟩ := hom_rescale D.mulVecLin a ha
  unfold h homology
  rw [he]
  exact e.length_eq

variable {k : Type} [Field k] [Infinite k] [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]

/-- A length bound at zero persists at some nonzero regular fiber of the family. -/
private theorem exists_eval_le
    (hk : Function.Surjective (algebraMap k (IsLocalRing.ResidueField R)))
    (D : Matrix (Fin n) (Fin n) R[X]) (hsq : D * D = 0)
    (h₀ : ℕ) (hzero : h (D.map (Polynomial.eval 0)) ≤ h₀) :
    ∃ x : k, x ≠ 0 ∧ h (D.map (Polynomial.eval (algebraMap k R x))) ≤ h₀ := by
  have hbase := (fiber_length_eval D hsq 0).1.trans hzero
  rw [map_zero, sub_zero] at hbase
  have hfin (x : k) : Module.Finite R (Fiber (homology D) (X - algebraMap k R[X] x)) :=
    finite_fiber_eval D (algebraMap k R x)
  obtain ⟨U, _, _, _, _, _, hU⟩ := exists_truncated_fibers (M := homology D) hk (h₀ + 1)
  obtain ⟨m, l, B, hB⟩ := exists_matrix_specialization_length k U
  obtain ⟨x, hx, hreg, hlen⟩ :=
    choose_fiber (M := homology D) X h₀ hbase hfin B (fun x => (hU x).trans (hB x))
  exact ⟨x, hx, ((fiber_length_eval D hsq (algebraMap k R x)).2 hreg).trans hlen⟩

/-- Specialization (Lemma 5.1). For anticommuting square-zero matrices, some
unit multiple of the first can be added to the second without increasing
the finite homology length of the first. -/
theorem specialization
    (hk : Function.Surjective (algebraMap k (IsLocalRing.ResidueField R)))
    (δ φ : Matrix (Fin n) (Fin n) R) (hδ : δ * δ = 0) (hφ : φ * φ = 0)
    (hmix : δ * φ + φ * δ = 0) (hfinite : h δ < ⊤) :
    ∃ a : kˣ, h (algebraMap k R (a : k) • δ + φ) ≤ h δ := by
  let ι : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) R[X] := C.mapMatrix
  let D := ι δ + (X : R[X]) • ι φ
  have hsq : D * D = 0 := by
    simp only [D, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, ← map_mul,
      hδ, hφ, map_zero, smul_zero, zero_add, add_zero]
    rw [← smul_add, ← map_add, add_comm (φ * δ), hmix, map_zero, smul_zero]
  have heval (r : R) : D.map (Polynomial.eval r) = δ + r • φ := by
    ext i j
    change Polynomial.eval r (C (δ i j) + X * C (φ i j)) = δ i j + r * φ i j
    rw [eval_add, eval_mul, eval_X, eval_C, eval_C]
  let h₀ := (h δ).toNat
  have hlen : (h₀ : ℕ∞) = h δ := ENat.natCast_toNat hfinite.ne
  obtain ⟨x, hx, hbound⟩ := exists_eval_le hk D hsq h₀ (by rw [heval, zero_smul, add_zero, hlen])
  rw [heval, hlen] at hbound
  -- Rescale the differential by the inverse of the chosen parameter.
  let u := Units.mk0 x hx
  refine ⟨u⁻¹, ?_⟩
  have hinv : algebraMap k R (↑u⁻¹ : k) * algebraMap k R x = 1 := by
    rw [← map_mul, show (↑u⁻¹ : k) * x = 1 from u.inv_val, map_one]
  have heq := h_rescale (δ + algebraMap k R x • φ) _ (u⁻¹.isUnit.map (algebraMap k R))
  rw [smul_add, smul_smul, hinv, one_smul] at heq
  exact heq.le.trans hbound

end FreeFlags
