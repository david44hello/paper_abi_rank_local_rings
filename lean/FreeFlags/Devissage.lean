-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Estimates
public import FreeFlags.KFinite
public import FreeFlags.KFunctor

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

/-- The Frobenius comparison on each prime quotient, with a single
lower-dimensional error module valid for all exponents. -/
def KoszulStep (R : Type) [CommRing R] (p : ℕ) (xs : ℕ → List R) : Prop :=
  ∀ (P : PrimeSpectrum R) (t : ℕ), ringKrullDim (R ⧸ P.asIdeal) = t →
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module.Finite R Q),
      Module.supportDim R Q < t ∧ ∀ e : ℕ,
        (koszulOn R (R ⧸ P.asIdeal) (xs (e+1))).len ≤
          (↑(p^t : ℕ) : ℕ∞) * (koszulOn R (R ⧸ P.asIdeal) (xs e)).len +
            (koszulOn R Q (xs e)).len

variable {R : Type} [CommRing R]

private theorem koszulOn_len_zero (M : Type) [AddCommGroup M] [Module R M]
    [Subsingleton M] (ys : List R) : (koszulOn R M ys).len = 0 := by
  have : Subsingleton (koszulOn R M ys).M := by
    induction ys with
    | nil => exact ‹Subsingleton M›
    | cons _ ys ih =>
      exact inferInstanceAs (Subsingleton ((koszulOn R M ys).M × (koszulOn R M ys).M))
  rw [Differential.len, Module.length_eq_zero]

variable [IsNoetherianRing R] [IsLocalRing R] {p t : ℕ} {xs : ℕ → List R}

private theorem koszulOn_cast_len (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (ys : List R) (hy : IsLocalRing.maximalIdeal R ≤ (Ideal.span {x | x ∈ ys}).radical) :
    ((koszulOn R M ys).len.toNat : ℕ∞) = (koszulOn R M ys).len :=
  ENat.natCast_toNat (koszul_len_lt_top M ys hy).ne

/-- At a fixed dimension bound, growth passes from prime factors to the
whole module by subadditivity on the successive short exact sequences. -/
private theorem koszul_growth_of_primes
    (hxs : ∀ e, IsLocalRing.maximalIdeal R ≤ (Ideal.span {x | x ∈ xs e}).radical)
    (hprime : ∀ P : PrimeSpectrum R, ringKrullDim (R ⧸ P.asIdeal) ≤ t →
      Growth p t (fun e => (koszulOn R (R ⧸ P.asIdeal) (xs e)).len.toNat))
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.supportDim R M ≤ t → Growth p t (fun e => (koszulOn R M (xs e)).len.toNat) := by
  induction ‹Module.Finite R M› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    exact fun _ => ⟨0, by simp [koszulOn_len_zero]⟩
  | quotient N P f =>
    intro hN
    rw [Module.supportDim_eq_of_equiv f, Module.supportDim_quotient_eq_ringKrullDim] at hN
    simpa only [koszulOn_len_equiv f] using hprime P hN
  | exact A B C i j hi hj hex ihA ihC =>
    intro hB
    have hA := ihA ((Module.supportDim_le_of_injective i hi).trans hB)
    have hC := ihC ((Module.supportDim_le_of_surjective j hj).trans hB)
    refine (hA.add hC).of_le fun e => ENat.toNat_le_of_le_natCast ?_
    rw [Nat.cast_add, koszulOn_cast_len A _ (hxs e), koszulOn_cast_len C _ (hxs e)]
    exact koszulOn_len_subadditive i j hi hj hex (xs e)

/-- Lemma 2.1. Koszul homology lengths grow at most as the power of
`p^e` given by any natural upper bound on the dimension of the support. -/
theorem koszulOn_growth (hp : 2 ≤ p) (xs : ℕ → List R)
    (hxs : ∀ e, IsLocalRing.maximalIdeal R ≤ (Ideal.span {x | x ∈ xs e}).radical)
    (hstep : KoszulStep R p xs)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] (t : ℕ) :
    Module.supportDim R M ≤ (t : WithBot ℕ∞) →
      Growth p t (fun e => (koszulOn R M (xs e)).len.toNat) := by
  induction t using Nat.strong_induction_on generalizing M with
  | ind t ih =>
    refine koszul_growth_of_primes hxs ?_ M
    intro P hdim
    obtain ⟨u, hu, _⟩ := WithBot.coe_le_iff.mp
      (ringKrullDim_nonneg_of_nontrivial (R := R ⧸ P.asIdeal))
    rw [hu, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hdim
    obtain ⟨d, rfl, hdt⟩ := ENat.le_natCast_iff.mp hdim
    rw [WithBot.coe_natCast] at hu
    obtain ⟨Q, _, _, _, hQ, hrec⟩ := hstep P d hu
    let f := fun e => (koszulOn R (R ⧸ P.asIdeal) (xs e)).len.toNat
    have hbound (e : ℕ) : f (e+1) ≤ p^d * f e + (koszulOn R Q (xs e)).len.toNat := by
      apply ENat.toNat_le_of_le_natCast
      dsimp only [f]
      rw [Nat.cast_add, Nat.cast_mul, koszulOn_cast_len _ _ (hxs e),
        koszulOn_cast_len Q _ (hxs e)]
      exact hrec e
    cases t with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hdt
      rw [Nat.cast_zero, WithBot.lt_zero_iff_eq_bot, Module.supportDim_eq_bot_iff_subsingleton] at hQ
      refine ⟨f 0, fun e => ?_⟩
      rw [pow_zero, mul_one]
      induction e with
      | zero => exact le_rfl
      | succ e he =>
        have h := hbound e
        rw [koszulOn_len_zero Q, ENat.toNat_zero, add_zero, pow_zero, one_mul] at h
        exact h.trans he
    | succ t =>
      have hQt : Module.supportDim R Q ≤ t := by
        apply ENat.WithBot.lt_add_one_iff.mp
        exact hQ.trans_le (by exact_mod_cast hdt)
      obtain ⟨C, hC⟩ := ih t (Nat.lt_succ_self t) Q hQt
      refine growth_of_recurrence p (t+1) C hp (Nat.succ_pos t) f fun e => (hbound e).trans ?_
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hdt)) (hC e)

end FreeFlags
