-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.ScalarAction

@[expose] public section

noncomputable section
namespace FreeFlags

variable {R : Type} [CommRing R] {p : ℕ}

/-- The second resolution row shifts the internal degree by one. -/
def Differential.rowParity (W : Differential R) (ε : Module.End R W.M) :
    (oneRow : Bool) → Module.End R (W.rowComplex oneRow).M
  | true => ε
  | false => ε.prodMap (-ε)

namespace TateAction

variable {W : Differential R} [Fact p.Prime] (A : TateAction W p)

/-- Parity of the total degree on the Tate rows. -/
def totalParity : Module.End R (W.rows p).M :=
  W.rowParity A.ε (decide (p = 2))

theorem totalParity_sq : A.totalParity ^ 2 = 1 := by
  rw [pow_two]
  unfold totalParity Differential.rows
  cases decide (p = 2) with
  | true => exact A.involution
  | false =>
    have h : (-A.ε) * (-A.ε) = 1 := by rw [neg_mul_neg, A.involution]
    exact LinearMap.ext fun x =>
      Prod.ext (LinearMap.congr_fun A.involution x.1) (LinearMap.congr_fun h x.2)

theorem totalParity_δ : A.totalParity * A.δ = -(A.δ * A.totalParity) := by
  have h : A.ε * W.d = -(W.d * A.ε) := eq_neg_of_add_eq_zero_right A.d_ε
  unfold totalParity δ Differential.rows
  cases decide (p = 2) with
  | true => exact h
  | false =>
    have h' : (-A.ε) * W.d = -(W.d * (-A.ε)) := by rw [neg_mul, mul_neg, h]
    exact LinearMap.ext fun x =>
      Prod.ext (LinearMap.congr_fun h x.1) (LinearMap.congr_fun h' x.2)

theorem totalParity_φ [CharP R p] : A.totalParity * A.φ = -(A.φ * A.totalParity) := by
  unfold totalParity φ Differential.rows
  generalize hb : decide (p = 2) = oneRow
  cases oneRow with
  | true =>
    obtain rfl := of_decide_eq_true hb
    change A.ε * (1 + A.σ) = -((1 + A.σ) * A.ε)
    rw [((Commute.one_right A.ε).add_right A.ε_comm).eq,
      ← neg_one_smul R, CharTwo.neg_eq, one_smul]
  | false =>
    apply LinearMap.ext
    rintro ⟨x, y⟩
    have hn : A.ε (A.norm y) = A.norm (A.ε y) :=
      LinearMap.congr_fun (A.commute_norm A.ε_comm).eq y
    have hs : A.ε (A.σ x) = A.σ (A.ε x) := LinearMap.congr_fun A.ε_comm.eq x
    change (A.ε (A.ε (A.norm y)), -A.ε (A.ε (x - A.σ x))) =
      (-A.ε (A.norm (-A.ε y)), -A.ε (A.ε x - A.σ (A.ε x)))
    rw [map_neg, map_neg, neg_neg, hn, map_sub, hs]

theorem totalParity_anticommute [CharP R p] :
    A.totalParity * (A.δ + A.φ) = -((A.δ + A.φ) * A.totalParity) := by
  rw [mul_add, add_mul, A.totalParity_δ, A.totalParity_φ, neg_add]

end TateAction

namespace Flag

variable {b c : ℕ} [CharP R p] [Fact p.Prime] (P : Flag R p b)

/-- The grading involution of the total Tate complex of a flag. -/
abbrev totalParity : Module.End R P.rotationAction.total.M :=
  P.rotationAction.totalParity

theorem totalParity_sq : P.totalParity ^ 2 = 1 := P.rotationAction.totalParity_sq

theorem totalParity_anticommute :
    P.totalParity * P.rotationAction.total.d = -(P.rotationAction.total.d * P.totalParity) :=
  P.rotationAction.totalParity_anticommute

theorem totalParity_d (x : P.rotationAction.total.M) :
    P.totalParity (P.rotationAction.total.d x) = -P.rotationAction.total.d (P.totalParity x) :=
  LinearMap.congr_fun P.totalParity_anticommute x

theorem totalParity_two (hp : p = 2) : P.totalParity = 1 := by
  subst p
  exact P.epsilon_two rfl

variable {P} {Q : Flag R p c}

/-- The tensor power map has degree zero on the total complex. -/
theorem Morphism.rowMap_totalParity (f : Morphism P Q) (x : P.rotationAction.total.M) :
    f.rowMap (P.totalParity x) = Q.totalParity (f.rowMap x) := by
  revert x
  change ∀ y : ((P.power (p-1)).rows p).M,
    f.rowMap (P.rotationAction.totalParity y) = Q.rotationAction.totalParity (f.rowMap y)
  unfold Morphism.rowMap TateAction.totalParity Differential.rows
  cases decide (p = 2) with
  | true => exact f.powerMap_epsilon
  | false =>
    intro y
    apply Prod.ext
    · exact f.powerMap_epsilon y.1
    · change f.powerMap (p-1) (-P.epsilon y.2) = -Q.epsilon (f.powerMap (p-1) y.2)
      rw [map_neg, f.powerMap_epsilon]

theorem Morphism.rowMap_comp_totalParity (f : Morphism P Q) :
    f.rowMap.comp P.totalParity = Q.totalParity.comp f.rowMap :=
  LinearMap.ext f.rowMap_totalParity

end Flag

/-! The generator has trivial internal parity. The order of the two
coordinates is the order of the summands in `finSumFinEquiv`. -/

private theorem rowsBasis_parity (W : Differential R) (p : ℕ)
    (b : Module.Basis (Fin 1) R W.M) :
    ∀ (x : (W.rows p).M) (i : Fin (period p * 1)),
      (W.rowsBasis p b).repr (W.rowParity 1 (decide (p = 2)) x) i =
        (if i.val = 0 then (1 : R) else -1) * (W.rowsBasis p b).repr x i := by
  by_cases hp : p = 2
  · subst p
    intro x i
    have hi : i.val = 0 := congrArg Fin.val (Fin.eq_zero (i : Fin 1))
    rw [ite_eq_left hi, one_mul]
    rfl
  · -- Remove the transports in rowsBasis before specializing the two index types.
    have hb : W.rowsBasis p b ≍ (b.prod b).reindex finSumFinEquiv := by
      simp only [Differential.rowsBasis, dite_eq_right hp, eq_mpr_eq_cast, cast_heq_iff_heq]
      rfl
    revert hb
    generalize W.rowsBasis p b = c
    revert c
    unfold Differential.rows
    rw [decide_eq_false hp, show period p = 2 by simp [period, hp]]
    intro c hc
    rw [eq_of_heq hc]
    intro x i
    rw [Module.Basis.repr_reindex_apply, Module.Basis.repr_reindex_apply]
    fin_cases i
    · change b.repr x.1 0 = (1 : R) * b.repr x.1 0
      rw [one_mul]
    · change b.repr (-x.2) 0 = (-1 : R) * b.repr x.2 0
      rw [map_neg, neg_apply, neg_one_mul]

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]

/-- In the generator coordinates the total sign is positive at zero and
negative on the other row, when present. -/
theorem generatorTotalEquiv_totalParity (x : (generator R p).rotationAction.total.M)
    (i : Fin (period p)) :
    generatorTotalEquiv R p ((generator R p).totalParity x) i =
      (if i.val = 0 then (1 : R) else -1) * generatorTotalEquiv R p x i := by
  let W := (generator R p).power (p-1)
  have h : (generator R p).totalParity = W.rowParity 1 (decide (p = 2)) := by
    change W.rowParity (generator R p).epsilon _ = _
    rw [generator_epsilon]
  rw [h]
  unfold generatorTotalEquiv
  exact rowsBasis_parity W p _ x ((finCongr (Nat.mul_one (period p))).symm i)

/-- The first generator row has sign +1 and the second has sign -1. -/
theorem generatorTotalEquiv_rowSigns (hp : p ≠ 2)
    (x : (generator R p).rotationAction.total.M) :
    let i : Fin (period p) := ⟨0, by simp [period, hp]⟩
    let j : Fin (period p) := ⟨1, by simp [period, hp]⟩
    generatorTotalEquiv R p ((generator R p).totalParity x) i = generatorTotalEquiv R p x i ∧
    generatorTotalEquiv R p ((generator R p).totalParity x) j = -generatorTotalEquiv R p x j := by
  simp [generatorTotalEquiv_totalParity]

end FreeFlags
