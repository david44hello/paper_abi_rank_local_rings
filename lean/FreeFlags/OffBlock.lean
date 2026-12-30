-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Rotation

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p b n : ℕ} (P : Flag R p b) (χ : Fin b → Bool)
  (hχ : ∀ i j, P.D i j ≠ 0 → χ i = true → χ j = true)

/-- Retain the two diagonal blocks in the given cell order. -/
def block : Flag R p b where
  D := Matrix.of fun i j => if χ i = χ j then P.D i j else 0
  degree := P.degree
  square := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases hij : χ i = χ j
    · -- With equal endpoints each nonzero two-step path stays in the block.
      have hs : ∑ k, P.D i k * P.D k j = 0 := by
        rw [← Matrix.mul_apply, P.square, Matrix.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl ?_) hs
      intro k _
      by_cases hik : P.D i k = 0
      · simp [hik]
      by_cases hkj : P.D k j = 0
      · simp [hkj]
      have he : χ i = χ k := Bool.eq_iff_iff.mpr
        ⟨hχ i k hik, fun hk => hij.trans (hχ k j hkj hk)⟩
      rw [ite_eq_left he, ite_eq_left (he.symm.trans hij)]
    · apply Finset.sum_eq_zero
      intro k _
      by_cases he : χ i = χ k
      · have hne : χ k ≠ χ j := fun h => hij (he.trans h)
        simp [hne]
      · simp [he]
  lowers i j hij := P.lowers i j (fun h => hij (by simp [h]))
  graded i j hij := P.graded i j (fun h => hij (by simp [h]))

theorem block_D (i j : Fin b) :
    (P.block χ hχ).D i j = if χ i = χ j then P.D i j else 0 := rfl

@[simp] theorem block_degree : (P.block χ hχ).degree = P.degree := rfl

@[simp] theorem block_sign : (P.block χ hχ).sign = P.sign := rfl

/-- The block differential commutes with every multiplier depending only on
the Boolean pattern of the word. -/
theorem block_wordDiff_mul_pattern (g : (Fin n → Bool) → R)
    (v : (Fin n → Fin b) → R) (w : Fin n → Fin b) :
    (P.block χ hχ).wordDiff (fun t => g (χ ∘ t) * v t) w =
      g (χ ∘ w) * (P.block χ hχ).wordDiff v w := by
  induction n with
  | zero => simp [wordDiff]
  | succ n ih =>
    cases w using Fin.consCases with
    | cons i t =>
      rw [wordDiff_cons, wordDiff_cons, mul_add, Finset.mul_sum]
      simp only [Fin.comp_cons]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j _
        by_cases he : χ i = χ j
        · rw [he, mul_left_comm]
        · simp [block_D, he]
      · rw [ih (fun s => g (Fin.cons (χ i) s)) (fun u => v (Fin.cons i u)),
          mul_left_comm]

/-- Number of letters marked true by χ. -/
def wordWeight (w : Fin n → Fin b) : ℕ := ∑ i, if χ (w i) then 1 else 0

theorem wordWeight_cons (i : Fin b) (t : Fin n → Fin b) :
    wordWeight χ (Fin.cons i t) = (if χ i then 1 else 0) + wordWeight χ t := by
  simp only [wordWeight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- At a word with no coefficients of higher weight, only the diagonal
blocks contribute to the differential. -/
theorem wordDiff_eq_block (v : (Fin n → Fin b) → R) (w : Fin n → Fin b)
    (hv : ∀ u, wordWeight χ w < wordWeight χ u → v u = 0) :
    P.wordDiff v w = (P.block χ hχ).wordDiff v w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases w using Fin.consCases with
    | cons i t =>
      rw [wordDiff_cons, wordDiff_cons, block_sign]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j _
        rw [block_D]
        by_cases he : χ i = χ j
        · rw [ite_eq_left he]
        by_cases hij : P.D i j = 0
        · simp [hij]
        have hi : χ i = false := Bool.eq_false_iff.mpr fun h =>
          he (h.trans (hχ i j hij h).symm)
        have hj : χ j = true := by simpa [hi] using he
        have hz : v (Fin.cons j t) = 0 := hv _ (by
          simp [wordWeight_cons, hi, hj])
        simp [hz]
      · apply congrArg (_ * ·)
        apply ih (fun u => v (Fin.cons i u)) t
        intro u hu
        apply hv
        simpa only [wordWeight_cons, add_lt_add_iff_left] using hu

/-- The off-block part strictly lowers the weight filtration. -/
theorem wordDiff_sub_block_eq_zero (r : ℕ) (v : (Fin n → Fin b) → R)
    (hv : ∀ u, r < wordWeight χ u → v u = 0) (w : Fin n → Fin b)
    (hw : r ≤ wordWeight χ w) :
    P.wordDiff v w - (P.block χ hχ).wordDiff v w = 0 :=
  sub_eq_zero.mpr (P.wordDiff_eq_block χ hχ v w fun u hu => hv u (hw.trans_lt hu))

/-- The block differential preserves support in weights at most r. -/
theorem block_wordDiff_support (r : ℕ) (v : (Fin n → Fin b) → R)
    (hv : ∀ u, r < wordWeight χ u → v u = 0) (w : Fin n → Fin b)
    (hw : r < wordWeight χ w) : (P.block χ hχ).wordDiff v w = 0 := by
  let g : (Fin n → Bool) → R := fun s =>
    if r < (∑ i, if s i then 1 else 0 : ℕ) then 0 else 1
  have hg (u : Fin n → Fin b) : g (χ ∘ u) = if r < wordWeight χ u then 0 else 1 := rfl
  have he : (fun u => g (χ ∘ u) * v u) = v := by
    funext u
    rw [hg]
    split
    next hu => rw [hv u hu, mul_zero]
    next => exact one_mul _
  have h := P.block_wordDiff_mul_pattern χ hχ g v w
  rw [he, hg, ite_eq_left hw, zero_mul] at h
  exact h

end FreeFlags.Flag
