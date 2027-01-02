-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type*} [CommRing R] {b p : ℕ}

/-- If multiplication by `a` sends cycles to boundaries, each successive flag
column costs one factor of `a` in a nullhomotopy of scalar multiplication. -/
theorem flag_contraction_pow (D : Matrix (Fin b) (Fin b) R)
    (htri : ∀ i j, D i j ≠ 0 → i < j) (hsq : D * D = 0) (a : R)
    (hlift : ∀ z, D.mulVec z = 0 → ∃ w, D.mulVec w = a • z) :
    ∃ S : Matrix (Fin b) (Fin b) R, D * S + S * D = a ^ b • (1 : Matrix (Fin b) (Fin b) R) := by
  have hstep : ∀ n : ℕ, n ≤ b → ∃ S : Matrix (Fin b) (Fin b) R,
      ∀ j : Fin b, j.val < n → ∀ i : Fin b,
        (D * S + S * D) i j = (a ^ n • (1 : Matrix (Fin b) (Fin b) R)) i j := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ n ih =>
      intro hn
      obtain ⟨S, hS⟩ := ih (Nat.le_of_succ_le hn)
      let j : Fin b := ⟨n, hn⟩
      let T := a ^ n • (1 : Matrix (Fin b) (Fin b) R)
      -- Right multiplication by D only uses earlier columns for column j.
      have hz : D.mulVec ((T - S * D).col j) = 0 := by
        have heq : D * (T - S * D) = (T - (D * S + S * D)) * D := by
          simp only [T, mul_sub, sub_mul, add_mul, Matrix.mul_smul, Matrix.smul_mul,
            mul_one, one_mul, mul_assoc, hsq, mul_zero, add_zero]
        rw [← Matrix.col_mul_eq_mulVec_col, heq]
        funext i
        rw [Matrix.col_apply, Matrix.mul_apply, Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hk : D k j = 0
        · rw [hk, mul_zero]
        · rw [Matrix.sub_apply, hS k (htri k j hk) i, sub_self, zero_mul]
      obtain ⟨w, hw⟩ := hlift _ hz
      -- Scale the old homotopy and install a lift of the scaled residual.
      refine ⟨(a • S).updateCol j w, ?_⟩
      intro l hl i
      have hright : ((a • S).updateCol j w * D) i l = ((a • S) * D) i l := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : D k l = 0
        · rw [hk, mul_zero, mul_zero]
        · have hkj : k < j := lt_of_lt_of_le (htri k l hk) (Nat.le_of_lt_succ hl)
          rw [Matrix.updateCol_ne hkj.ne]
      rw [Matrix.add_apply, hright, Matrix.smul_mul, Matrix.mul_updateCol,
        Matrix.mul_smul, pow_succ', ← smul_smul]
      by_cases hlj : l = j
      · subst l
        simp only [Matrix.updateCol_self, hw, Pi.smul_apply, Matrix.col_apply, T,
          Matrix.sub_apply, Matrix.smul_apply, ← smul_add, sub_add_cancel]
      · have hlt : l.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hl)
          (fun h => hlj (Fin.ext h))
        rw [Matrix.updateCol_ne hlj, ← Matrix.add_apply, ← smul_add]
        simp only [Matrix.smul_apply, hS l hlt i]
  obtain ⟨S, hS⟩ := hstep b le_rfl
  exact ⟨S, Matrix.ext fun i j => hS j j.isLt i⟩

variable [IsLocalRing R]

/-- Each simple quotient is annihilated by the maximal ideal, giving one
exponent that works for all elements of the ideal. -/
private theorem exists_pow_smul_zero {M : Type*} [AddCommGroup M] [Module R M]
    (hM : IsFiniteLength R M) :
    ∃ s : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal R, ∀ m : M, x ^ s • m = 0 := by
  induction hM with
  | of_subsingleton => exact ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩
  | @of_simple_quotient M _ _ N _ _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s + 1, ?_⟩
    intro x hx m
    have hx' : x ∈ Module.annihilator R (M ⧸ N) := by
      rw [IsLocalRing.eq_maximalIdeal IsSimpleModule.annihilator_isMaximal]
      exact hx
    have hmem : x • m ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.mp hx' _
    rw [pow_succ, mul_smul]
    exact congrArg N.subtype (hs x hx ⟨x • m, hmem⟩)

/-- A single positive exponent gives nullhomotopies for all elements of the
maximal ideal of a local ring when the flag has finite length homology. -/
theorem Flag.exists_uniform_pow_nullhomotopy (P : Flag R p b) (hfin : h P.D < ⊤) :
    ∃ C : ℕ, 0 < C ∧ ∀ x ∈ IsLocalRing.maximalIdeal R,
      ∃ S : Matrix (Fin b) (Fin b) R,
        P.D * S + S * P.D = x ^ C • (1 : Matrix (Fin b) (Fin b) R) := by
  have hlen : IsFiniteLength R (homology P.D) := Module.length_ne_top_iff.mp hfin.ne
  obtain ⟨s, hs⟩ := exists_pow_smul_zero hlen
  -- The extra factor keeps the exponent positive even for the empty flag.
  refine ⟨s * b + 1, Nat.succ_pos _, ?_⟩
  intro x hx
  have hlift : ∀ z, P.D.mulVec z = 0 → ∃ w, P.D.mulVec w = x ^ s • z := by
    intro z hz
    let z' : LinearMap.ker P.D.mulVecLin := ⟨z, hz⟩
    have he := hs x hx (Submodule.Quotient.mk z')
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at he
    exact he
  obtain ⟨S, hS⟩ := flag_contraction_pow P.D P.lowers P.square (x ^ s) hlift
  refine ⟨x • S, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hS, pow_succ', pow_mul, mul_smul]

/-- A positive power of a given element of the maximal ideal acts nullhomotopically. -/
theorem Flag.exists_pow_nullhomotopy (P : Flag R p b) (hfin : h P.D < ⊤)
    (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R) :
    ∃ C : ℕ, 0 < C ∧ ∃ S : Matrix (Fin b) (Fin b) R,
      P.D * S + S * P.D = x ^ C • (1 : Matrix (Fin b) (Fin b) R) := by
  obtain ⟨C, hC, h⟩ := P.exists_uniform_pow_nullhomotopy hfin
  exact ⟨C, hC, h x hx⟩

end FreeFlags
