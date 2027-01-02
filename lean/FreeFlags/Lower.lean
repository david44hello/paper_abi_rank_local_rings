-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Survival
public import FreeFlags.Parameters
public import FreeFlags.Estimates

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Filter IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] {p d b : ℕ}

def paramIdeal (x : Fin d → R) (n : ℕ) := Ideal.span (Set.range fun i => x i ^ n)

theorem param_le_max (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R) (n : ℕ) :
    paramIdeal x n ≤ maximalIdeal R ^ n := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Ideal.pow_mem_pow (hx i) n

omit [IsLocalRing R] in
theorem quotient_length_antitone {I J : Ideal R} (hij : I ≤ J) :
    Module.length R (R ⧸ J) ≤ Module.length R (R ⧸ I) :=
  Module.length_le_of_surjective (Ideal.Quotient.factorₐ R hij).toLinearMap
    (Ideal.Quotient.factor_surjective hij)

variable [Fact p.Prime] [CharP R p]

/-- The estimate on the small parameter quotient, including the comparison
of the two rings used to measure the length. -/
theorem small_quotient (P : Flag R p b) (hp : 0 < h P.D) (hd : 0 < d)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R) (C j e : ℕ)
    (hc : maximalIdeal R ^ C ≤ Ideal.span (Set.range x))
    (hj : C * d ≤ p ^ j) (he : j ≤ e) :
    Module.length R (R ⧸ (maximalIdeal R) ^ (p^(e-j))) ≤
      h ((P.D.map (iterateFrobenius R p e)).map (Ideal.Quotient.mk (paramIdeal x (p^(e-j))))) := by
  have hsize : C * (d * p^(e-j)) ≤ p^e := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hj).trans_eq (by rw [← pow_add, Nat.add_sub_of_le he])
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  have hle : maximalIdeal R ^ (p^e) ≤ paramIdeal x (p^(e-j)) :=
    parameters_power x hd _ hc (by positivity) hsize
  refine (quotient_length_antitone (param_le_max x hx _)).trans ?_
  let I := paramIdeal x (p^(e-j))
  have hlen : Module.length R (R ⧸ I) = Module.length (R ⧸ I) (R ⧸ I) :=
    Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := I))
  exact hlen.le.trans (frobenius_mod_ideal P hp e I hle)

/-- The length of the e-th Frobenius pullback as a natural number.
Use only with a finiteness proof. -/
def pullLength (P : Flag R p b) (e : ℕ) : ℕ :=
  (h (P.D.map (iterateFrobenius R p e))).toNat

/-- Clearing the fixed change of scale in the Hilbert–Samuel bound. -/
theorem lower_of_fiber (P : Flag R p b) (hp : 0 < h P.D) (hd : 0 < d)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R) (C j H : ℕ)
    (hc : maximalIdeal R ^ C ≤ Ideal.span (Set.range x)) (hj : C * d ≤ p ^ j)
    (hSamuel : ∀ᶠ n : ℕ in atTop,
      (n : ℕ∞)^d ≤ (H : ℕ∞) * Module.length R (R ⧸ maximalIdeal R ^ n))
    (err : ℕ → ℕ) (hg : Growth p (d-1) err)
    (hfiber : ∀ e : ℕ, j ≤ e →
      h ((P.D.map (iterateFrobenius R p e)).map (Ideal.Quotient.mk (paramIdeal x (p^(e-j))))) ≤
        ↑(2^d * pullLength P e + b * err (e-j))) :
    ∃ A : ℕ, ∀ᶠ e : ℕ in atTop, (p^e)^d ≤ A * pullLength P e := by
  obtain ⟨B, hB⟩ := hg
  have hprime := (Fact.out : p.Prime).two_le
  let a := (p^j)^d * H
  refine ⟨2*(a*2^d), absorb_lower hprime hd _ _ (a*b*B) ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 hSamuel
  filter_upwards [eventually_ge_atTop (N+j)] with e he
  have je : j ≤ e := by omega
  have hn : N ≤ p^(e-j) :=
    le_trans (by omega : N ≤ e-j) ((Nat.lt_two_pow_self (n := e-j)).le.trans
      (Nat.pow_le_pow_left hprime _))
  have hq := (small_quotient P hp hd x hx C j e hc hj je).trans (hfiber e je)
  have hl := (hN _ hn).trans (mul_le_mul_right hq (H : ℕ∞))
  have hnat : (p^(e-j))^d ≤ H * (2^d * pullLength P e + b * err (e-j)) := by
    exact_mod_cast hl
  have herr : err (e-j) ≤ B * (p^e)^(d-1) := by
    refine (hB _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hpow : p^e = p^j * p^(e-j) := by rw [← pow_add, Nat.add_sub_of_le je]
  calc
    _ = (p^j)^d * (p^(e-j))^d := by rw [← mul_pow, ← hpow]
    _ ≤ (p^j)^d * (H * (2^d * pullLength P e + b * (B * (p^e)^(d-1)))) := by
      gcongr
      exact hnat.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ herr) _))
    _ = _ := by unfold a; ring

end FreeFlags
