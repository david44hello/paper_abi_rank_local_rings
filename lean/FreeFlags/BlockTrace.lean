-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Weight

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p b : ℕ} [CharP R p]
  (P : Flag R p b) (χ : Fin b → Bool)
  (hχ : ∀ i j, P.D i j ≠ 0 → χ i = true → χ j = true)

private theorem block_diag_commute_d (g : (Fin ((p-1)+1) → Bool) → R) :
    Commute ((P.block χ hχ).diag χ g) ((P.block χ hχ).power (p-1)).d := by
  apply LinearMap.ext
  intro x
  apply ((P.block χ hχ).powerCoords (p-1)).injective
  rw [mul_apply_eq_comp, mul_apply_eq_comp, powerCoords_diag, powerCoords_d,
    powerCoords_d, powerCoords_diag]
  exact funext fun w => (P.block_wordDiff_mul_pattern χ hχ g _ w).symm

private theorem diag_commute_epsilon (g : (Fin ((p-1)+1) → Bool) → R) :
    Commute (P.diag χ g) P.epsilon := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [mul_apply_eq_comp, mul_apply_eq_comp, powerCoords_diag, powerCoords_epsilon,
    powerCoords_epsilon, powerCoords_diag]
  exact funext fun _ => mul_left_comm _ _ _

private theorem weightProj_commute_sigma (r : ℕ) :
    Commute (P.weightProj χ r) P.sigma := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [mul_apply_eq_comp, mul_apply_eq_comp, weightProj, powerCoords_diag, powerCoords_sigma,
    powerCoords_sigma, powerCoords_diag]
  funext w
  have hw : weight id (χ ∘ fun k => w (finRotate _ k)) = weight id (χ ∘ w) :=
    Equiv.sum_comp (finRotate _) (fun k => if χ (w k) then 1 else (0 : ℕ))
  rw [← hw]
  exact mul_left_comm _ _ _

variable [Fact p.Prime]

private theorem traceRowEnd_commute_total {W : Differential R} (A : TateAction W p)
    (E : Module.End R W.M) (hd : Commute E W.d) (hσ : Commute E A.σ)
    (hε : Commute E A.ε) (x : A.total.M) :
    A.total.d (A.traceRowEnd E x) = A.traceRowEnd E (A.total.d x) := by
  change A.δ (A.traceRowEnd E x) + A.φ (A.traceRowEnd E x) =
    A.traceRowEnd E (A.δ x + A.φ x)
  rw [map_add]
  symm
  apply congrArg₂ (· + ·)
  · exact Differential.mapRowComplex_d E (LinearMap.congr_fun hd.eq) _ x
  · exact A.mapRowComplex_horizontal A E (LinearMap.congr_fun hσ.eq)
      (LinearMap.congr_fun hε.eq) _ x

/-- Each mixed weight projection for the block differential is a nullhomotopic
cyclic trace. -/
theorem block_weightRows_nullhomotopic (r : ℕ) (hr : 0 < r) (hrp : r < p) :
    let Q := P.block χ hχ
    ∃ H : Module.End R Q.RowSpace,
      Q.rotationAction.total.d * H + H * Q.rotationAction.total.d = Q.weightRows χ r := by
  let Q := P.block χ hχ
  obtain ⟨g, hg⟩ := Q.exists_diag_trace χ r hr hrp
  have hQ : Q.rotationAction.Q (Q.diag χ g) = Q.weightProj χ r := hg
  have h := Q.rotationAction.Q_nullhomotopic (Q.diag χ g)
    (P.block_diag_commute_d χ hχ g) (Q.diag_commute_epsilon χ g)
  rw [hQ] at h
  exact h

/-- The block Tate differential preserves every weight, including both pure weights. -/
theorem block_weightRows_commute (r : ℕ) (x : (P.block χ hχ).RowSpace) :
    let Q := P.block χ hχ
    Q.rotationAction.total.d (Q.weightRows χ r x) =
      Q.weightRows χ r (Q.rotationAction.total.d x) := by
  let Q := P.block χ hχ
  exact traceRowEnd_commute_total Q.rotationAction (Q.weightProj χ r)
    (P.block_diag_commute_d χ hχ _) (Q.weightProj_commute_sigma χ r)
    (Q.diag_commute_epsilon χ _) x

end FreeFlags.Flag
