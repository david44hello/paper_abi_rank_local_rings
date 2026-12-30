-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

theorem rotation_free {p : ℕ} [Fact p.Prime] {α : Type*} (w : ZMod p → α)
    (hn : ∃ i j, w i ≠ w j) :
    Function.Injective (fun a : ZMod p => fun i : ZMod p => w (i + a)) := by
  intro a b hab
  by_contra hne
  have hd := sub_ne_zero.mpr hne
  have hstep (x : ZMod p) : w (x + (a-b)) = w x := by
    simpa only [show x - b + a = x + (a-b) by ring, sub_add_cancel] using congrFun hab (x-b)
  have hmany (x : ZMod p) (m : ℕ) : w (x + (m : ZMod p) * (a-b)) = w x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hstep, ih]
  obtain ⟨i, j, hij⟩ := hn
  apply hij
  have hw := hmany i ((j-i)/(a-b)).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd, add_sub_cancel] at hw
  exact hw.symm

end FreeFlags
