-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open Polynomial
open scoped Pointwise ENat
namespace FreeFlags

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k[X] M] [Module k M]
  [IsScalarTower k k[X] M]

/-- Evaluating the relations of a presentation presents the fiber at `x`. -/
private theorem specialization_equiv_cokernel {m n : ℕ}
    (π : (Fin m → k[X]) →ₗ[k[X]] M) (hπ : Function.Surjective π)
    (B : Matrix (Fin m) (Fin n) k[X]) (hB : B.mulVecLin.range = π.ker) (x : k) :
    Nonempty (((Fin m → k) ⧸ (B.map (eval x)).mulVecLin.range) ≃ₗ[k]
      M ⧸ ((X - C x) • (⊤ : Submodule k[X] M))) := by
  let S := (X - C x) • (⊤ : Submodule k[X] M)
  let f : (Fin m → k) →ₗ[k] M ⧸ S :=
    ((S.mkQ.comp π).restrictScalars k).comp ((Algebra.linearMap k k[X]).compLeft (Fin m))
  -- Modulo X - C x, each polynomial coordinate can be replaced by its value at x.
  have hf (v : Fin m → k[X]) : f (eval x ∘ v) = S.mkQ (π v) := by
    have hd (i : Fin m) : X - C x ∣ v i - C (eval x (v i)) := X_sub_C_dvd_sub_C_eval
    choose w hw using hd
    have he : v - C ∘ (eval x ∘ v) = (X - C x) • w := funext hw
    change S.mkQ (π (C ∘ (eval x ∘ v))) = S.mkQ (π v)
    symm
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← map_sub, he,
      map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := S.mkQ_surjective z
    obtain ⟨v, rfl⟩ := hπ y
    exact ⟨eval x ∘ v, hf v⟩
  have hmul (w : Fin n → k[X]) :
      eval x ∘ B.mulVecLin w = (B.map (eval x)).mulVecLin (eval x ∘ w) :=
    funext (RingHom.map_mulVec (evalRingHom x) B w)
  have hker : f.ker = (B.map (eval x)).mulVecLin.range := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hu
      -- Lift the multiple of X - C x and subtract it to obtain a relation over k[X].
      change S.mkQ (π (C ∘ u)) = 0 at hu
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
      obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
      obtain ⟨v, rfl⟩ := hπ y
      have hv : C ∘ u - (X - C x) • v ∈ B.mulVecLin.range := by
        rw [hB, LinearMap.mem_ker, map_sub, map_smul, hy, sub_self]
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hv
      refine ⟨eval x ∘ w, ?_⟩
      rw [← hmul, hw]
      funext i
      simp [smul_eq_mul]
    · rintro ⟨w, rfl⟩
      have hw : B.mulVecLin (C ∘ w) ∈ π.ker := by
        rw [← hB]
        exact LinearMap.mem_range_self _ _
      have he : eval x ∘ (C ∘ w) = w := by funext i; simp
      rw [← he, ← hmul, hf, LinearMap.mem_ker.mp hw, map_zero]
  rw [← hker]
  exact ⟨f.quotKerEquivOfSurjective hsurj⟩

/-- A single polynomial presentation computes the lengths of all fibers of a finite
`k[X]`-module by the ranks of its evaluated relation matrices. -/
theorem exists_matrix_specialization_length (k M : Type*) [Field k] [AddCommGroup M]
    [Module k[X] M] [Module k M] [IsScalarTower k k[X] M] [Module.Finite k[X] M] :
    ∃ m n : ℕ, ∃ B : Matrix (Fin m) (Fin n) k[X], ∀ x : k,
      Module.length k (M ⧸ ((X - C x) • (⊤ : Submodule k[X] M))) =
        ((m - (B.map (Polynomial.eval x)).rank : ℕ) : ℕ∞) := by
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' k[X] M
  obtain ⟨n, g, hg⟩ := (Submodule.fg_iff_exists_fin_linearMap k[X] _).mp
    (IsNoetherian.noetherian π.ker)
  refine ⟨m, n, g.toMatrix', fun x => ?_⟩
  obtain ⟨e⟩ := specialization_equiv_cokernel π hπ g.toMatrix'
    (by rw [LinearMap.mulVecLin_toMatrix', hg]) x
  rw [← e.length_eq, Module.length_eq_finrank, Submodule.finrank_quotient,
    Module.finrank_pi, Fintype.card_fin, Matrix.finrank_range_mulVecLin]

end FreeFlags
