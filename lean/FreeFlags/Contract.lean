-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type*} [CommRing R]

theorem flag_contraction {b : ℕ} (D : Matrix (Fin b) (Fin b) R)
    (htri : ∀ i j, D i j ≠ 0 → i < j) (hsq : D * D = 0)
    (hacyc : ∀ z, D.mulVec z = 0 → ∃ w, D.mulVec w = z) :
    ∃ S : Matrix (Fin b) (Fin b) R, D * S + S * D = 1 := by
  have hmulVec : ∀ (v : Fin b → R) (i : Fin b), D.mulVec v i = ∑ k : Fin b, D i k * v k := by
    intro v i
    simp only [Matrix.mulVec, dotProduct]
  have hzero : ∀ i j : Fin b, j ≤ i → D i j = 0 := by
    intro i j hji
    by_contra hne
    exact absurd (htri i j hne) (not_lt.mpr hji)
  have hstep : ∀ n : ℕ, ∃ S : Matrix (Fin b) (Fin b) R,
      ∀ j : Fin b, j.val < n → ∀ i : Fin b,
        (D * S + S * D) i j = (1 : Matrix (Fin b) (Fin b) R) i j := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      intro j hj
      exact absurd hj (Nat.not_lt_zero j.val)
    | succ n ih =>
      rcases ih with ⟨S, hS⟩
      by_cases hn : n < b
      · let j₀ : Fin b := ⟨n, hn⟩
        let z : Fin b → R := fun i => (1 : Matrix (Fin b) (Fin b) R) i j₀ - (S * D) i j₀
        have hz : D.mulVec z = 0 := by
          funext i
          rw [Pi.zero_apply, hmulVec]
          have h1 : ∑ k : Fin b, D i k * z k = D i j₀ - ((D * S) * D) i j₀ := by
            simp only [z, mul_sub, Finset.sum_sub_distrib]
            congr 1
            · symm
              calc D i j₀ = (D * (1 : Matrix (Fin b) (Fin b) R)) i j₀ := by rw [mul_one]
                _ = ∑ k : Fin b, D i k * (1 : Matrix (Fin b) (Fin b) R) k j₀ := by
                    rw [Matrix.mul_apply]
            · symm
              calc ((D * S) * D) i j₀ = (D * (S * D)) i j₀ := by rw [mul_assoc]
                _ = ∑ k : Fin b, D i k * (S * D) k j₀ := by rw [Matrix.mul_apply]
          have h2 : ((D * S) * D) i j₀ = D i j₀ := by
            have hSDD : ((S * D) * D) i j₀ = 0 := by
              rw [mul_assoc, hsq, mul_zero, Matrix.zero_apply]
            have hsum : ((D * S + S * D) * D) i j₀ = D i j₀ := by
              calc ((D * S + S * D) * D) i j₀
                  = ∑ k : Fin b, (D * S + S * D) i k * D k j₀ := by rw [Matrix.mul_apply]
                _ = ∑ k : Fin b, (1 : Matrix (Fin b) (Fin b) R) i k * D k j₀ := by
                    apply Finset.sum_congr rfl
                    intro k _
                    by_cases hDk : D k j₀ = 0
                    · simp only [hDk, mul_zero]
                    · have hk : k.val < n := htri k j₀ hDk
                      rw [hS k hk i]
                _ = ((1 : Matrix (Fin b) (Fin b) R) * D) i j₀ := by rw [Matrix.mul_apply]
                _ = D i j₀ := by rw [one_mul]
            rw [add_mul, Matrix.add_apply, hSDD, add_zero] at hsum
            exact hsum
          rw [h1, h2, sub_self]
        rcases hacyc z hz with ⟨w, hw⟩
        let S' : Matrix (Fin b) (Fin b) R := Matrix.of fun i k => if k = j₀ then w i else S i k
        refine ⟨S', ?_⟩
        intro j hj i
        have hSD' : (S' * D) i j = (S * D) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k = j₀
          · rw [hk]
            have hjle : j ≤ j₀ := Nat.le_of_lt_succ hj
            simp only [hzero j₀ j hjle, mul_zero]
          · simp only [S', Matrix.of_apply, ite_eq_right hk]
        by_cases hjj₀ : j = j₀
        · rw [hjj₀] at hSD' ⊢
          rw [Matrix.add_apply, hSD']
          have hDS' : (D * S') i j₀ = D.mulVec w i := by
            rw [Matrix.mul_apply, hmulVec]
            apply Finset.sum_congr rfl
            intro k _
            simp [S']
          rw [hDS', hw]
          simp only [z, sub_add_cancel]
        · have hjlt : j.val < n := by
            have hne : j.val ≠ n := fun h => hjj₀ (Fin.ext h)
            exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne
          have hDS' : (D * S') i j = (D * S) i j := by
            rw [Matrix.mul_apply, Matrix.mul_apply]
            apply Finset.sum_congr rfl
            intro k _
            simp only [S', Matrix.of_apply, ite_eq_right hjj₀]
          rw [Matrix.add_apply, hDS', hSD']
          have hprev := hS j hjlt i
          rw [Matrix.add_apply] at hprev
          exact hprev
      · refine ⟨S, ?_⟩
        intro j _ i
        have hjlt : j.val < n := Nat.lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hn)
        exact hS j hjlt i
  rcases hstep b with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  apply Matrix.ext
  intro i j
  exact hS j j.isLt i

end FreeFlags
