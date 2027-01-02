-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

theorem growth_of_recurrence (p t C : ℕ) (hp : 2 ≤ p) (ht : 0 < t)
    (f : ℕ → ℕ) (hf : ∀ e, f (e+1) ≤ p^t * f e + C * (p^e)^(t-1)) :
    ∃ B : ℕ, ∀ e, f e ≤ B * (p^e)^t := by
  refine ⟨f 0 + C, fun e => ?_⟩
  have gap : 1 + p^(t-1) ≤ p^t := by
    conv_rhs => rw [← Nat.sub_add_cancel ht, pow_succ]
    have hpos : 0 < p^(t-1) := by positivity
    nlinarith
  suffices f e + C * (p^e)^(t-1) ≤ (f 0 + C) * (p^e)^t by omega
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ p e, mul_pow, mul_pow]
    calc
      _ ≤ (p^t * f e + C * (p^e)^(t-1)) + C * ((p^e)^(t-1) * p^(t-1)) :=
        Nat.add_le_add_right (hf e) _
      _ = f e * p^t + C * (p^e)^(t-1) * (1 + p^(t-1)) := by ring
      _ ≤ f e * p^t + C * (p^e)^(t-1) * p^t :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ gap) _
      _ = (f e + C * (p^e)^(t-1)) * p^t := by ring
      _ ≤ _ := by rw [← mul_assoc (f 0 + C)]; exact Nat.mul_le_mul_right _ ih

end FreeFlags
