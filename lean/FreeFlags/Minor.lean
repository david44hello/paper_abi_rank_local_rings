-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Filter Polynomial

/-- A minor nonzero at x stays nonzero off a finite set. We produce
the minor after two constant changes of basis. -/
theorem rank_eval_cofinite {k : Type*} [Field k] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) k[X]) (x : k) :
    ∀ᶠ y : k in cofinite, (A.map (Polynomial.eval x)).rank ≤
      (A.map (Polynomial.eval y)).rank := by
  classical
  let M : Matrix (Fin m) (Fin n) k := A.map (Polynomial.eval x)
  let W : Submodule k (Fin m → k) := LinearMap.range M.mulVecLin
  let bW := Module.finBasis k W
  let r : ℕ := Module.finrank k W
  have hc_ex : ∀ j : Fin r, ∃ v : Fin n → k, M.mulVecLin v = (bW j : Fin m → k) :=
    fun j => LinearMap.mem_range.mp (bW j).2
  let c : Fin r → Fin n → k := fun j => Classical.choose (hc_ex j)
  have hc : ∀ j : Fin r, M.mulVecLin (c j) = (bW j : Fin m → k) :=
    fun j => Classical.choose_spec (hc_ex j)
  let C : Matrix (Fin n) (Fin r) k := Matrix.of fun i j => c j i
  obtain ⟨q, hq⟩ := exists_isCompl W
  have hsup : W ⊔ q = ⊤ := hq.sup_eq_top
  have hinf : W ⊓ q = ⊥ := hq.inf_eq_bot
  have hdecomp : ∀ v : Fin m → k, ∃ w : W, v - (w : Fin m → k) ∈ q := by
    intro v
    have hv : v ∈ W ⊔ q := by rw [hsup]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with ⟨w, hw, u, hu, hwu⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    have : v - w = u := by rw [← hwu]; abel
    rw [this]
    exact hu
  have huniq : ∀ (v : Fin m → k) (w₁ w₂ : W),
      v - (w₁ : Fin m → k) ∈ q → v - (w₂ : Fin m → k) ∈ q → w₁ = w₂ := by
    intro v w₁ w₂ h1 h2
    apply Subtype.ext
    have hW : (w₁ : Fin m → k) - (w₂ : Fin m → k) ∈ W := W.sub_mem w₁.2 w₂.2
    have hq' : (w₁ : Fin m → k) - (w₂ : Fin m → k) ∈ q := by
      have : (w₁ : Fin m → k) - (w₂ : Fin m → k) = (v - w₂) - (v - w₁) := by abel
      rw [this]
      exact q.sub_mem h2 h1
    have hbot : (w₁ : Fin m → k) - (w₂ : Fin m → k) ∈ (⊥ : Submodule k (Fin m → k)) := by
      rw [← hinf]
      exact Submodule.mem_inf.mpr ⟨hW, hq'⟩
    have hmem : (w₁ : Fin m → k) - (w₂ : Fin m → k) ∈
        LinearMap.range (0 : (Fin m → k) →ₗ[k] (Fin m → k)) :=
      (bot_le : (⊥ : Submodule k (Fin m → k)) ≤
        LinearMap.range (0 : (Fin m → k) →ₗ[k] (Fin m → k))) hbot
    rcases LinearMap.mem_range.mp hmem with ⟨u, hu⟩
    exact sub_eq_zero.mp (by simpa using hu.symm)
  let projFun : (Fin m → k) → W := fun v => Classical.choose (hdecomp v)
  have hproj_spec : ∀ v : Fin m → k, v - (projFun v : Fin m → k) ∈ q :=
    fun v => Classical.choose_spec (hdecomp v)
  let proj : (Fin m → k) →ₗ[k] W :=
    { toFun := projFun
      map_add' := fun v₁ v₂ => by
        apply huniq (v₁ + v₂) _ (projFun v₁ + projFun v₂) (hproj_spec (v₁ + v₂))
        change v₁ + v₂ - ((projFun v₁ : Fin m → k) + (projFun v₂ : Fin m → k)) ∈ q
        have : v₁ + v₂ - ((projFun v₁ : Fin m → k) + (projFun v₂ : Fin m → k)) =
            (v₁ - projFun v₁) + (v₂ - projFun v₂) := by abel
        rw [this]
        exact q.add_mem (hproj_spec v₁) (hproj_spec v₂)
      map_smul' := fun a v => by
        dsimp only [RingHom.id_apply]
        apply huniq (a • v) _ (a • projFun v) (hproj_spec (a • v))
        change a • v - a • (projFun v : Fin m → k) ∈ q
        rw [← smul_sub]
        exact q.smul_mem a (hproj_spec v) }
  have hproj_left : ∀ w : W, proj (w : Fin m → k) = w := by
    intro w
    apply huniq (w : Fin m → k) (proj w) w (hproj_spec w)
    rw [sub_self]
    exact q.zero_mem
  let f : (Fin m → k) →ₗ[k] (Fin r → k) := bW.equivFun.toLinearMap.comp proj
  let B : Matrix (Fin r) (Fin m) k := Matrix.of fun i l => f (Pi.single l (1 : k)) i
  have hB : ∀ (v : Fin m → k) (i : Fin r), (B.mulVec v) i = f v i := by
    intro v i
    have hv : v = ∑ l : Fin m, v l • Pi.single l (1 : k) := by
      ext a
      simp [Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hBMC : B * M * C = 1 := by
    ext i j
    calc (B * M * C) i j
        = (B * (M * C)) i j := by rw [Matrix.mul_assoc]
      _ = (B.mulVec (M.mulVec (c j))) i := by
          simp [C, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ = (B.mulVec (bW j : Fin m → k)) i := by
          have hMc : M.mulVec (c j) = (bW j : Fin m → k) := by
            simpa [Matrix.mulVecLin_apply] using hc j
          rw [hMc]
      _ = f (bW j : Fin m → k) i := hB _ i
      _ = (1 : Matrix (Fin r) (Fin r) k) i j := by
          by_cases h : i = j
          · subst h
            simp [f, hproj_left]
          · simp [f, hproj_left, h, Ne.symm h]
  let Bpoly : Matrix (Fin r) (Fin m) k[X] := B.map Polynomial.C
  let Cpoly : Matrix (Fin n) (Fin r) k[X] := C.map Polynomial.C
  let P : Matrix (Fin r) (Fin r) k[X] := Bpoly * A * Cpoly
  let p : k[X] := P.det
  have hP_eval : ∀ y : k, P.map (Polynomial.eval y) = B * A.map (Polynomial.eval y) * C := by
    intro y
    have h1 : P.map (Polynomial.eval y) =
        Bpoly.map (Polynomial.eval y) * A.map (Polynomial.eval y) *
          Cpoly.map (Polynomial.eval y) := by
      change (Bpoly * A * Cpoly).map (Polynomial.evalRingHom y) =
        Bpoly.map (Polynomial.evalRingHom y) * A.map (Polynomial.evalRingHom y) *
          Cpoly.map (Polynomial.evalRingHom y)
      rw [Matrix.map_mul, Matrix.map_mul]
    have hB' : Bpoly.map (Polynomial.eval y) = B := by
      ext i j; simp [Bpoly]
    have hC' : Cpoly.map (Polynomial.eval y) = C := by
      ext i j; simp [Cpoly]
    rw [h1, hB', hC']
  have hp_eval : ∀ y : k, Polynomial.eval y p = (B * A.map (Polynomial.eval y) * C).det := by
    intro y
    calc Polynomial.eval y p
        = Polynomial.evalRingHom y P.det := rfl
      _ = (P.map (Polynomial.evalRingHom y)).det := (Polynomial.evalRingHom y).map_det P
      _ = (P.map (Polynomial.eval y)).det := rfl
      _ = (B * A.map (Polynomial.eval y) * C).det := by rw [hP_eval]
  have hp_ne : p ≠ 0 := by
    intro h0
    have hx : Polynomial.eval x p = 1 := by
      rw [hp_eval x, show B * A.map (Polynomial.eval x) * C = 1 from hBMC, Matrix.det_one]
    rw [h0, Polynomial.eval_zero] at hx
    exact zero_ne_one hx
  have h_ev : ∀ᶠ y : k in cofinite, Polynomial.eval y p ≠ 0 := by
    rw [Filter.eventually_cofinite]
    have hsub : {y : k | ¬ Polynomial.eval y p ≠ 0} ⊆ (p.roots.toFinset : Set k) := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_not] at hy
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      exact hy
    exact p.roots.toFinset.finite_toSet.subset hsub
  filter_upwards [h_ev] with y hy
  let Q : Matrix (Fin r) (Fin r) k := B * A.map (Polynomial.eval y) * C
  have hdet : Q.det ≠ 0 := by
    rw [← hp_eval y]
    exact hy
  have hQ_rank : Q.rank = r := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hle1 : Q.rank ≤ (B * A.map (Polynomial.eval y)).rank :=
    Matrix.rank_mul_le_left (B * A.map (Polynomial.eval y)) C
  have hle2 : (B * A.map (Polynomial.eval y)).rank ≤ (A.map (Polynomial.eval y)).rank :=
    Matrix.rank_mul_le_right B (A.map (Polynomial.eval y))
  have hr_eq : (A.map (Polynomial.eval x)).rank = r :=
    (Matrix.finrank_range_mulVecLin M).symm
  omega

end FreeFlags
