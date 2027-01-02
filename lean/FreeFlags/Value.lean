-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Action
public import FreeFlags.Rotation

@[expose] public section

noncomputable section
namespace FreeFlags

section Generator

variable (R : Type) [CommRing R] (p : ℕ)

@[simp] theorem generator_D : (generator R p).D = 0 := rfl

@[simp] theorem generator_degree (i : Fin 1) : (generator R p).degree i = 0 := rfl

private theorem generator_wordDiff {n : ℕ} (x : (Fin n → Fin 1) → R) (w : Fin n → Fin 1) :
    (generator R p).wordDiff x w = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Flag.wordDiff]
    simp [ih]

variable [CharP R p]

theorem generator_power_d (m : ℕ) : ((generator R p).power m).d = 0 := by
  apply LinearMap.ext
  intro x
  apply ((generator R p).powerCoords m).injective
  rw [Flag.powerCoords_d, LinearMap.zero_apply, map_zero]
  funext w
  exact generator_wordDiff R p _ _

theorem generator_sigma : (generator R p).sigma = 1 := by
  apply LinearMap.ext
  intro x
  apply ((generator R p).powerCoords (p-1)).injective
  rw [one_apply_eq_self]
  funext v
  cases v using Fin.consCases with
  | cons i w =>
    rw [Flag.powerCoords_sigma_cons]
    simp only [Flag.crossing, generator_degree, ite_true, Finset.prod_const_one, one_mul]
    exact congrArg _ (Subsingleton.elim _ _)

theorem generator_epsilon : (generator R p).epsilon = 1 := by
  apply LinearMap.ext
  intro x
  apply ((generator R p).powerCoords (p-1)).injective
  rw [Flag.powerCoords_epsilon, one_apply_eq_self]
  simp [Flag.wordSign, Flag.sign]

end Generator

section Tate

variable {R : Type} [CommRing R] {p : ℕ} [CharP R p] [Fact p.Prime]
  (A : TateAction ((generator R p).power (p-1)) p)

theorem generator_δ : A.δ = 0 := by
  unfold TateAction.δ Differential.rows
  cases decide (p = 2) with
  | true => exact generator_power_d R p _
  | false =>
    have hd := generator_power_d R p (p-1)
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun hd x.1) (LinearMap.congr_fun hd x.2)

variable (hσ : A.σ = (generator R p).sigma)
include hσ

theorem generator_norm : A.norm = 0 := by
  simp only [TateAction.norm, hσ, generator_sigma, one_pow, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]

theorem generator_sub_sigma : 1 - A.σ = 0 := by
  rw [hσ, generator_sigma, sub_self]

theorem generator_add_sigma_two (hp : p = 2) : 1 + A.σ = 0 := by
  subst p
  simpa [TateAction.norm, Finset.sum_range_succ] using generator_norm A hσ

theorem generator_φOdd : A.φOdd = 0 := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rw [TateAction.φOdd_apply, generator_norm A hσ, hσ, generator_sigma,
    one_apply_eq_self, sub_self, LinearMap.zero_apply, map_zero]
  rfl

/-- The norm and difference vanish before applying the parity operator. -/
theorem generator_φ : A.φ = 0 := by
  unfold TateAction.φ Differential.rows
  generalize hb : decide (p = 2) = b
  cases b with
  | false => exact generator_φOdd A hσ
  | true => exact generator_add_sigma_two A hσ (of_decide_eq_true hb)

theorem generator_total_d : A.total.d = 0 := by
  change A.δ + A.φ = 0
  rw [generator_δ, generator_φ A hσ, add_zero]

end Tate

/-! Scalar maps on the factors of any flag and on its Tate rows. -/

variable {R : Type} [CommRing R]

/-- Apply the same endomorphism separately to each resolution row. -/
def Differential.rowEnd (W : Differential R) (f : Module.End R W.M) :
    (oneRow : Bool) → Module.End R (W.rowComplex oneRow).M
  | true => f
  | false => f.prodMap f

theorem Differential.rowEnd_smul_one (W : Differential R) (r : R) (oneRow : Bool) :
    W.rowEnd (r • (1 : Module.End R W.M)) oneRow =
      r • (1 : Module.End R (W.rowComplex oneRow).M) := by
  cases oneRow <;> rfl

namespace Flag

variable {p b : ℕ} [CharP R p] (P : Flag R p b)

/-- Tensor the diagonal maps with entries s k i on basis vector i of factor k. -/
def powerDiagonal (m : ℕ) (s : Fin (m+1) → Fin b → R) : Module.End R (P.power m).M :=
  (P.powerCoords m).symm.conjRingEquiv {
    toFun := fun x w => (∏ k, s k (w k)) * x w
    map_add' := by intro x y; funext w; simp [mul_add]
    map_smul' := by intro c x; funext w; simp [mul_left_comm] }

theorem powerCoords_powerDiagonal (m : ℕ) (s : Fin (m+1) → Fin b → R)
    (x : (P.power m).M) (w : Fin (m+1) → Fin b) :
    P.powerCoords m (P.powerDiagonal m s x) w = (∏ k, s k (w k)) * P.powerCoords m x w :=
  congrFun ((P.powerCoords m).apply_symm_apply _) w

/-- Independent scalars on the factors act by their product. -/
theorem powerDiagonal_scalars (m : ℕ) (s : Fin (m+1) → R) :
    P.powerDiagonal m (fun k _ => s k) =
      (∏ k, s k) • (1 : Module.End R (P.power m).M) := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords m).injective
  funext w
  rw [powerCoords_powerDiagonal, LinearMap.smul_apply, one_apply_eq_self, map_smul]
  rfl

/-- Multiply by r on each factor of the p-fold power. -/
def powerScalar (r : R) : Module.End R (P.power (p-1)).M :=
  P.powerDiagonal (p-1) (fun _ _ => r)

/-- The map induced by the same scalar on each factor, applied row by row. -/
def rowsScalar (r : R) : Module.End R ((P.power (p-1)).rows p).M :=
  (P.power (p-1)).rowEnd (P.powerScalar r) (decide (p = 2))

theorem powerScalar_eq [NeZero p] (r : R) :
    P.powerScalar r = r ^ p • (1 : Module.End R (P.power (p-1)).M) := by
  rw [powerScalar, P.powerDiagonal_scalars (p-1) (fun _ => r)]
  simp [Nat.sub_add_cancel (NeZero.pos p)]

theorem rowsScalar_eq [NeZero p] (r : R) :
    P.rowsScalar r = r ^ p • (1 : Module.End R ((P.power (p-1)).rows p).M) := by
  rw [rowsScalar, powerScalar_eq, Differential.rowEnd_smul_one]

end Flag

end FreeFlags
