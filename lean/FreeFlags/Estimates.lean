-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs
public import FreeFlags.Recurrence

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Filter
variable {p d b : ℕ}

/-- A bound on length with one constant for every exponent. -/
def Growth (p t : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ C, ∀ e : ℕ, f e ≤ C * (p^e)^t

theorem Growth.of_le {t : ℕ} {f g : ℕ → ℕ} (hg : Growth p t g)
    (hfg : ∀ e, f e ≤ g e) : Growth p t f := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun e => (hfg e).trans (hC e)⟩

theorem Growth.add {t : ℕ} {f g : ℕ → ℕ} (hf : Growth p t f) (hg : Growth p t g) :
    Growth p t (fun e => f e + g e) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C+D, fun e => by rw [add_mul]; exact Nat.add_le_add (hC e) (hD e)⟩

theorem Growth.sum {t : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ)
    (hf : ∀ i ∈ s, Growth p t (f i)) : Growth p t (fun e => ∑ i ∈ s, f i e) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Prime filtration and the lower dimensional cokernels in the Frobenius
comparison suffice for Koszul growth. Here each index labels one module,
and zero cokernels have identically zero length function. -/
theorem koszul_growth {ι : Type*} (hp : 2 ≤ p) (dim : ι → ℕ) (f : ι → ℕ → ℕ)
    (decompose : ∀ i, ∃ s : Finset ι, (∀ e, f i e ≤ ∑ j ∈ s, f j e) ∧
      ∀ j ∈ s, dim j ≤ dim i ∧
        ∃ g : ℕ → ℕ, (∀ e, f j (e+1) ≤ p^(dim j) * f j e + g e) ∧
        ((∀ e, g e = 0) ∨ ∃ l, dim l < dim j ∧ g = f l)) :
    ∀ i, Growth p (dim i) (f i) := by
  suffices ∀ t, ∀ i, dim i ≤ t → Growth p t (f i) from fun i => this _ i le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro i hi
    obtain ⟨s, hsum, hs⟩ := decompose i
    refine (Growth.sum s f ?_).of_le hsum
    intro j hj
    obtain ⟨hji, g, hstep, hsmall⟩ := hs j hj
    have hdim := hji.trans hi
    by_cases ht : t = 0
    · subst t
      have hj0 := Nat.eq_zero_of_le_zero hdim
      have hg : ∀ e, g e = 0 := hsmall.resolve_right (by
        rintro ⟨l, hl, _⟩
        omega)
      refine ⟨f j 0, fun e => ?_⟩
      rw [pow_zero, mul_one]
      induction e with
      | zero => exact le_rfl
      | succ e he =>
        have h := hstep e
        rw [hj0, pow_zero, one_mul, hg, add_zero] at h
        exact h.trans he
    have hg : Growth p (t-1) g := by
      rcases hsmall with hzero | ⟨l, hl, rfl⟩
      · exact ⟨0, by simp [hzero]⟩
      · exact ih (t-1) (by omega) l (by omega)
    obtain ⟨C, hC⟩ := hg
    refine growth_of_recurrence p t C hp (by omega) (f j) fun e => (hstep e).trans ?_
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdim)) (hC e)

/-- From q^d ≤ A h + B q^(d-1) we get a uniform lower bound, clearing
all denominators. Only the single scale q above 2B matters. -/
theorem absorb_lower (hp : 2 ≤ p) (hd : 0 < d) (f : ℕ → ℕ) (A B : ℕ)
    (hl : ∀ᶠ e in atTop, (p^e)^d ≤ A * f e + B * (p^e)^(d-1)) :
    ∀ᶠ e in atTop, (p^e)^d ≤ (2*A) * f e := by
  filter_upwards [hl, eventually_ge_atTop (2*B)] with e he hlarge
  have hq : 2*B ≤ p^e :=
    hlarge.trans ((Nat.lt_two_pow_self (n := e)).le.trans (Nat.pow_le_pow_left hp e))
  have hpow : (p^e)^d = p^e * (p^e)^(d-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hh := Nat.mul_le_mul_right ((p^e)^(d-1)) hq
  rw [← hpow] at hh
  nlinarith

/-- Given the uniform lower comparison, choose the scalar separately at
each exponent. A one-unit gap in the integer rank bound would force
q ≤ A*C for all sufficiently large q. -/
theorem rank_of_growth {α : Type*} (hp : 2 ≤ p) (hd : 0 < d)
    (f : ℕ → ℕ) (T : ℕ → α → ℕ) (A C : ℕ)
    (hl : ∀ᶠ e in atTop, (p^e)^d ≤ A * f e)
    (hcomp : ∀ e a, period p * p^d * f e ≤ T e a + C * (p^e)^(d-1))
    (hspec : ∀ e, ∃ a, T e a ≤ period p * b^(p-1) * f e) :
    p^d ≤ b^(p-1) := by
  by_contra! hbad
  obtain ⟨e, he, hlarge⟩ := (hl.and (eventually_ge_atTop (A*C))).exists
  obtain ⟨a, ha⟩ := hspec e
  have hgap : period p * b^(p-1) + 1 ≤ period p * p^d := by
    exact Nat.mul_lt_mul_of_pos_left hbad (period_pos p)
  have hmul := Nat.mul_le_mul_right (f e) hgap
  rw [add_mul, one_mul] at hmul
  have hc := hcomp e a
  have hf : f e ≤ C * (p^e)^(d-1) := by omega
  have hle := he.trans (Nat.mul_le_mul_left A hf)
  rw [← mul_assoc] at hle
  have hpow : (p^e)^d = p^e * (p^e)^(d-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  rw [hpow] at hle
  have hq : A*C < p^e :=
    lt_of_le_of_lt hlarge ((Nat.lt_two_pow_self (n := e)).trans_le (Nat.pow_le_pow_left hp e))
  exact (Nat.mul_lt_mul_of_pos_right hq (by positivity : 0 < (p^e)^(d-1))).not_ge hle

end FreeFlags
