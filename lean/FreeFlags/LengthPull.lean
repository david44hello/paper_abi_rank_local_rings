-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.RingTheory.LocalRing.Length

@[expose] public section

noncomputable section
open scoped ENat
open IsLocalRing Filter
namespace FreeFlags

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
  [Algebra S R] [IsLocalHom (algebraMap S R)]

private theorem length_quotient_le_of_comap
    (hres : Function.Surjective (ResidueField.map (algebraMap S R)))
    {I : Ideal S} {J : Ideal R} (h : J.comap (algebraMap S R) ≤ I) :
    Module.length S (S ⧸ I) ≤ Module.length R (R ⧸ J) := by
  have hdeg : Module.length (ResidueField S) (ResidueField R) = 1 := by
    change Function.Surjective (algebraMap (ResidueField S) (ResidueField R)) at hres
    rw [Module.length_eq_of_surjective (M := ResidueField R) hres, Module.length_eq_one]
  calc
    Module.length S (S ⧸ I) ≤ Module.length S (S ⧸ J.comap (algebraMap S R)) :=
      Module.length_le_of_surjective (Submodule.factor h) (Submodule.factor_surjective h)
    _ ≤ Module.length S (R ⧸ J) :=
      Module.length_le_of_injective
        (Ideal.quotientMapₐ J (Algebra.ofId S R) le_rfl).toLinearMap
        (Ideal.quotientMap_injective (I := J) (f := algebraMap S R))
    _ = Module.length R (R ⧸ J) := by
      rw [IsLocalRing.length_restrictScalars S R, hdeg, mul_one]

/-- A linear bound on contractions of maximal ideal powers transfers a polynomial
lower bound on quotient lengths along a local map surjective on residue fields. -/
theorem length_pull
    (hres : Function.Surjective (ResidueField.map (algebraMap S R)))
    {d B : ℕ} (hd : 0 < d) (hB : 0 < B)
    (hcomap : ∀ n : ℕ, (maximalIdeal R ^ (B * n)).comap (algebraMap S R) ≤ maximalIdeal S ^ n)
    (hg : ∀ n : ℕ, (↑(n ^ d : ℕ) : ℕ∞) ≤ Module.length S (S ⧸ maximalIdeal S ^ (d * n))) :
    ∃ H : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℕ∞) ^ d ≤ (H : ℕ∞) * Module.length R (R ⧸ maximalIdeal R ^ n) := by
  let k := B * d
  have hk : 0 < k := Nat.mul_pos hB hd
  refine ⟨(2 * k) ^ d, eventually_atTop.2 ⟨k, ?_⟩⟩
  intro n hn
  let q := n / k
  have hpow : B * (d * q) ≤ n := by
    rw [← mul_assoc]
    exact Nat.mul_div_le n k
  have hlen : (↑(q ^ d : ℕ) : ℕ∞) ≤ Module.length R (R ⧸ maximalIdeal R ^ n) := by
    apply (hg q).trans
    apply length_quotient_le_of_comap hres
    exact (Ideal.comap_mono (Ideal.pow_le_pow_right hpow)).trans (hcomap (d * q))
  have hbound : n ≤ 2 * k * q := by
    have hrem : n % k ≤ k * q :=
      (Nat.mod_lt n hk).le.trans (Nat.le_mul_of_pos_right k (Nat.div_pos hn hk))
    calc
      n = n % k + k * q := (Nat.mod_add_div n k).symm
      _ ≤ k * q + k * q := Nat.add_le_add hrem le_rfl
      _ = 2 * k * q := by rw [mul_assoc 2 k q, two_mul]
  calc
    (n : ℕ∞) ^ d = ↑(n ^ d : ℕ) := (Nat.cast_pow n d).symm
    _ ≤ ↑((2 * k * q) ^ d : ℕ) := Nat.cast_le.mpr (Nat.pow_le_pow_left hbound d)
    _ = (↑((2 * k) ^ d : ℕ) : ℕ∞) * ↑(q ^ d : ℕ) := by rw [mul_pow (2 * k) q, Nat.cast_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlen zero_le

end FreeFlags
