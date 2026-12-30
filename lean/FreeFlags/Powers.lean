-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Tensor

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {p b : ℕ}

def Differential.len (Z : Differential R) := Module.length R (Hom Z.d)

def Flag.total (P : Flag R p b) : Differential R where
  M := Fin b → R
  d := P.D.mulVecLin
  square x := by
    change P.D.mulVec (P.D.mulVec x) = 0
    rw [Matrix.mulVec_mulVec, P.square, Matrix.zero_mulVec]

def Flag.sign (P : Flag R p b) (i : Fin b) : Rˣ :=
  if P.degree i = 0 then 1 else -1

theorem Flag.sign_change [CharP R p] (P : Flag R p b) (i j : Fin b)
    (hij : P.D i j ≠ 0) : (P.sign j : R) + (P.sign i : R) = 0 := by
  have hd := P.graded i j hij
  unfold sign
  rw [hd]
  by_cases hp : p = 2
  · subst p
    have hz : ∀ a : ZMod (period 2), a = 0 := fun a =>
      @Subsingleton.elim (ZMod 1) inferInstance a 0
    simp only [hz (P.degree j), hz (0 - 1), ite_true, Units.val_one]
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using (CharP.cast_eq_zero R 2)
  · have he : ∀ a : ZMod (period p), a = 0 ∨ a = 1 := by
      rw [show period p = 2 by simp [period,hp]]
      decide
    have hne : (1 : ZMod (period p)) ≠ 0 := by
      rw [show period p = 2 by simp [period,hp]]
      decide
    rcases he (P.degree j) with hj | hj <;> simp [hj, hne]

/-- The signed Leibniz differential on a tensor product in coordinates. -/
def Flag.tensorMap (P : Flag R p b) (Z : Differential R) :
    (Fin b → Z.M) →ₗ[R] (Fin b → Z.M) :=
  LinearMap.pi fun i =>
    (∑ j, P.D i j • LinearMap.proj j) +
    (P.sign i : R) • (Z.d.comp (LinearMap.proj i))

theorem Flag.tensorMap_apply (P : Flag R p b) (Z : Differential R) (x : Fin b → Z.M)
    (i : Fin b) : P.tensorMap Z x i =
      (∑ j, P.D i j • x j) + (P.sign i : R) • Z.d (x i) := by
  simp [tensorMap, LinearMap.sum_apply]

theorem Flag.tensor_square [CharP R p] (P : Flag R p b) (Z : Differential R)
    (x : Fin b → Z.M) : P.tensorMap Z (P.tensorMap Z x) = 0 := by
  ext i
  have hD : ∑ j, P.D i j • ∑ k, P.D j k • x k = 0 := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [← Finset.sum_smul, ← Matrix.mul_apply, P.square, Matrix.zero_apply, zero_smul]
  simp only [tensorMap_apply, smul_add, Finset.sum_add_distrib, hD, zero_add,
    map_add, map_sum, map_smul, Z.square, smul_zero, add_zero,
    Pi.zero_apply]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : P.D i j = 0
  · simp [hij]
  rw [smul_comm (P.sign i : R), ← smul_add, ← add_smul, P.sign_change i j hij,
    zero_smul, smul_zero]

variable [CharP R p]

def Flag.tensor (P : Flag R p b) (Z : Differential R) : Differential R where
  M := Fin b → Z.M
  d := P.tensorMap Z
  square := P.tensor_square Z

theorem Flag.tensor_bound (P : Flag R p b) (Z : Differential R) :
    (P.tensor Z).len ≤ (b : ℕ∞) * Z.len :=
  tensor_length _ _ P.sign P.D P.lowers (P.tensor_square Z) Z.square (P.tensorMap_apply Z)

/-- Index m denotes the tensor product with m additional copies of P. -/
def Flag.power (P : Flag R p b) : ℕ → Differential R
  | 0 => P.total
  | m+1 => P.tensor (P.power m)

theorem Flag.power_bound (P : Flag R p b) (m : ℕ) :
    (P.power m).len ≤ (b : ℕ∞)^m * h P.D := by
  induction m with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ m ih =>
    rw [Flag.power, pow_succ', mul_assoc]
    exact (P.tensor_bound _).trans (by gcongr)

end FreeFlags
