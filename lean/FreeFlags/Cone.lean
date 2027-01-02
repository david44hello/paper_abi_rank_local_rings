-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Powers

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {p b : ℕ}

variable [CharP R p]

theorem Flag.tensor_zero_len (P : Flag R p b) :
    (P.tensor (Differential.zero R R)).len = h P.D := by
  have hd : P.tensorMap (Differential.zero R R) = P.D.mulVecLin := by
    apply LinearMap.ext
    intro u
    funext i
    rw [tensorMap_apply]
    change P.D.mulVec u i + (P.sign i : R) * 0 = P.D.mulVec u i
    rw [mul_zero, add_zero]
  change Module.length R (Hom (P.tensorMap (Differential.zero R R))) = _
  rw [hd]
  rfl

/-- The signed projection onto the second summand has target differential
the negative of the original tensor differential. -/
theorem Flag.tensor_cone_bound (P : Flag R p b) (Z : Differential R) (x : R) :
    (P.tensor (Z.cone x)).len ≤ 2 * (P.tensor Z).len := by
  let ι : Z.M →ₗ[R] (Z.cone x).M := LinearMap.inl R Z.M Z.M
  let π : (Z.cone x).M →ₗ[R] Z.M := LinearMap.snd R Z.M Z.M
  let i : (Fin b → Z.M) →ₗ[R] (Fin b → (Z.cone x).M) :=
    LinearMap.pi fun k => ι.comp (LinearMap.proj k)
  let j : (Fin b → (Z.cone x).M) →ₗ[R] (Fin b → Z.M) :=
    LinearMap.pi fun k => (P.sign k : R) • π.comp (LinearMap.proj k)
  let c := (-1 : R) • P.tensorMap Z
  have hi : Function.Injective i := by
    intro u v huv
    funext k
    exact congrArg Prod.fst (congrFun huv k)
  have hj : Function.Surjective j := by
    intro w
    refine ⟨fun k => (0, (↑(P.sign k)⁻¹ : R) • w k), ?_⟩
    funext k
    change (P.sign k : R) • (↑(P.sign k)⁻¹ : R) • w k = w k
    simp [← mul_smul]
  have hex : Function.Exact i j := by
    intro v
    constructor
    · intro hv
      refine ⟨fun k => (v k).1, ?_⟩
      funext k
      have hk : (P.sign k : R) • (v k).2 = 0 := congrFun hv k
      have hk' : (v k).2 = 0 := by
        simpa [← mul_smul] using congrArg (fun z : Z.M => (↑(P.sign k)⁻¹ : R) • z) hk
      change ((v k).1, (0 : Z.M)) = v k
      rw [← hk']
      rfl
    · rintro ⟨u, rfl⟩
      funext k
      exact smul_zero (P.sign k : R)
  have hia (u : Fin b → Z.M) : P.tensorMap (Z.cone x) (i u) = i (P.tensorMap Z u) := by
    have hι (z : Z.M) : (Z.cone x).d (ι z) = ι (Z.d z) := by
      change (Z.d z + x • (0 : Z.M), -Z.d 0) = (Z.d z, 0)
      simp
    have hiu (k : Fin b) : i u k = ι (u k) := rfl
    funext k
    change P.tensorMap (Z.cone x) (i u) k = ι (P.tensorMap Z u k)
    simp only [tensorMap_apply, hiu, hι, map_add, map_sum, map_smul]
  have hjb (v : Fin b → (Z.cone x).M) : c (j v) = j (P.tensorMap (Z.cone x) v) := by
    have hπ (z : (Z.cone x).M) : π ((Z.cone x).d z) = -Z.d (π z) := rfl
    have hjv (k : Fin b) : j v k = (P.sign k : R) • π (v k) := rfl
    funext k
    change (-1 : R) • P.tensorMap Z (j v) k =
      (P.sign k : R) • π (P.tensorMap (Z.cone x) v k)
    simp only [tensorMap_apply, hjv, neg_one_smul, map_add, map_sum, map_smul,
      hπ, smul_add, smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : P.D k l = 0
    · simp [hkl]
    rw [smul_comm (P.sign k : R), eq_neg_of_add_eq_zero_left (P.sign_change k l hkl),
      neg_smul, smul_neg, neg_neg]
  have hc (w : Fin b → Z.M) : c (c w) = 0 := by
    simp [c, P.tensor_square]
  have hstep := hom_length_subadditive (P.tensorMap Z) (P.tensorMap (Z.cone x)) c
    (P.tensor_square Z) (P.tensor_square (Z.cone x)) hc i j hi hj hex hia hjb
  obtain ⟨e⟩ := hom_rescale (P.tensorMap Z) (-1 : R) (isUnit_one.neg)
  apply hstep.trans
  rw [two_mul]
  exact add_le_add le_rfl e.length_eq.le

theorem Flag.tensor_koszul_bound (P : Flag R p b) (xs : List R) :
    (P.tensor ((Differential.zero R R).koszul xs)).len ≤ (2 : ℕ∞)^xs.length * h P.D := by
  induction xs with
  | nil => simp [Differential.koszul, P.tensor_zero_len]
  | cons x xs ih =>
    rw [Differential.koszul, List.length_cons, pow_succ', mul_assoc]
    exact (P.tensor_cone_bound _ x).trans (by gcongr)

end FreeFlags
