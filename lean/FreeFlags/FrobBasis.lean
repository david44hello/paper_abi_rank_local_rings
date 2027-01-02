-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.LinearAlgebra.Dimension.Domain
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

noncomputable section

namespace FreeFlags

open MvPowerSeries

section

variable {t p : ℕ}

/-- The exponent vector of a monomial with all exponents less than `p`. -/
def digits (a : Fin t → Fin p) : Fin t →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

@[simp]
theorem digits_apply (a : Fin t → Fin p) (i : Fin t) : digits a i = (a i).val := rfl

theorem card_digits (t p : ℕ) : Fintype.card (Fin t → Fin p) = p ^ t := by
  simp

/-- Split each exponent into its quotient and its remainder modulo `p`. -/
theorem exists_smul_add_digits (hp : 0 < p) (d : Fin t →₀ ℕ) :
    ∃ (n : Fin t →₀ ℕ) (a : Fin t → Fin p), d = p • n + digits a := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => d i / p),
    fun i => ⟨d i % p, Nat.mod_lt _ hp⟩, ?_⟩
  ext i
  simpa [add_comm] using (Nat.mod_add_div (d i) p).symm

private theorem mod_smul_add_digits (n : Fin t →₀ ℕ) (a : Fin t → Fin p) (i : Fin t) :
    (p • n + digits a) i % p = (a i).val := by
  simp only [add_apply, smul_apply, smul_eq_mul, digits_apply]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a i).isLt]

variable {k : Type*} [CommRing k] [ExpChar k p]

/-- Only the summand indexed by `a` can contribute to this coefficient. -/
theorem coeff_frobSum (g : (Fin t → Fin p) → MvPowerSeries (Fin t) k)
    (n : Fin t →₀ ℕ) (a : Fin t → Fin p) :
    coeff (p • n + digits a) (∑ b, (g b) ^ p * monomial (digits b) 1) =
      (coeff n (g a)) ^ p := by
  have hp := expChar_ne_zero k p
  rw [map_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · rw [coeff_add_mul_monomial, mul_one, ← map_frobenius_expand p hp, coeff_map,
      coeff_expand_smul, frobenius_def]
  intro b _ hba
  rw [coeff_mul_monomial, mul_one]
  split_ifs with hle
  · rw [← map_frobenius_expand p hp, map_expand]
    by_contra h
    let u := MvPowerSeries.map (frobenius k p) (g b)
    have hs : p • n + digits a - digits b ∈ Function.support (expand p hp u) := h
    obtain ⟨m, _, hm⟩ := support_expand_subset p hp u hs
    have he : p • m + digits b = p • n + digits a :=
      (eq_tsub_iff_add_eq_of_le hle).mp hm
    apply hba
    funext i
    apply Fin.ext
    rw [← mod_smul_add_digits m b i, he, mod_smul_add_digits]
  · rfl

/-- Frobenius coordinates, obtained by taking the unique `p`th root of each
coefficient in the residue class `a`. -/
def frobCoords (p : ℕ) [ExpChar k p] [PerfectRing k p] (f : MvPowerSeries (Fin t) k)
    (a : Fin t → Fin p) : MvPowerSeries (Fin t) k :=
  fun n => (frobeniusEquiv k p).symm (coeff (p • n + digits a) f)

variable [PerfectRing k p]

theorem frobCoords_sum (g : (Fin t → Fin p) → MvPowerSeries (Fin t) k) :
    frobCoords p (∑ a, (g a) ^ p * monomial (digits a) 1) = g := by
  funext a
  apply MvPowerSeries.ext
  intro n
  rw [coeff_apply, frobCoords, coeff_frobSum, frobeniusEquiv_symm_pow]

theorem sum_frobCoords (f : MvPowerSeries (Fin t) k) :
    (∑ a, (frobCoords p f a) ^ p * monomial (digits a) 1) = f := by
  apply MvPowerSeries.ext
  intro d
  obtain ⟨n, a, rfl⟩ := exists_smul_add_digits (expChar_pos k p) d
  rw [coeff_frobSum, coeff_apply, frobCoords, frobeniusEquiv_symm_pow_p]

/-- Lemma 2.1. The digit monomials form a basis over the image of Frobenius. -/
theorem existsUnique_frobSum {K : Type*} [Field K] [PerfectField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (f : MvPowerSeries (Fin t) K) :
    ∃! g : (Fin t → Fin p) → MvPowerSeries (Fin t) K,
      f = ∑ a, (g a) ^ p * monomial (digits a) 1 := by
  refine ⟨frobCoords p f, (sum_frobCoords (p := p) f).symm, ?_⟩
  intro g hg
  rw [hg, frobCoords_sum]

end

variable (k : Type*) [CommRing k] (t p : ℕ) [ExpChar k p]

/-- Frobenius on the series ring, with characteristic inherited from the constants. -/
def seriesFrobenius : MvPowerSeries (Fin t) k →+* MvPowerSeries (Fin t) k :=
  letI : ExpChar (MvPowerSeries (Fin t) k) p :=
    expChar_of_injective_ringHom (f := MvPowerSeries.C) C_injective p
  frobenius _ p

@[simp]
theorem seriesFrobenius_apply (f : MvPowerSeries (Fin t) k) :
    seriesFrobenius k t p f = f ^ p := rfl

variable [PerfectRing k p]

/-- Linear combination of digit monomials over the subring of `p`th powers. -/
def frobLinearEquiv :
    ((Fin t → Fin p) → (seriesFrobenius k t p).range) ≃ₗ[(seriesFrobenius k t p).range]
      MvPowerSeries (Fin t) k :=
  { Fintype.linearCombination (seriesFrobenius k t p).range
      (fun a : Fin t → Fin p => monomial (digits a) (1 : k)) with
    invFun := fun f a => (seriesFrobenius k t p).rangeRestrict (frobCoords p f a)
    left_inv := by
      intro v
      choose g hg using fun a => (seriesFrobenius k t p).rangeRestrict_surjective (v a)
      rw [← funext hg]
      change (fun a => (seriesFrobenius k t p).rangeRestrict
        (frobCoords p (∑ b, (g b) ^ p * monomial (digits b) 1) a)) = _
      rw [frobCoords_sum]
    right_inv := fun f => sum_frobCoords (p := p) f }

/-- The Frobenius basis in the form of a Mathlib module basis. -/
def frobBasis : Module.Basis (Fin t → Fin p) (seriesFrobenius k t p).range
    (MvPowerSeries (Fin t) k) :=
  Module.Basis.ofEquivFun (frobLinearEquiv k t p).symm

@[simp]
theorem frobBasis_apply (a : Fin t → Fin p) :
    frobBasis k t p a = monomial (digits a) 1 := by
  rw [frobBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change Fintype.linearCombination (seriesFrobenius k t p).range
    (fun b : Fin t → Fin p => monomial (digits b) (1 : k)) (Pi.single a 1) = _
  rw [Fintype.linearCombination_apply_single, one_smul]

theorem frobBasis_repr (f : MvPowerSeries (Fin t) k) (a : Fin t → Fin p) :
    ((frobBasis k t p).repr f a : MvPowerSeries (Fin t) k) = (frobCoords p f a) ^ p := rfl

theorem finrank_frobRange [Nontrivial k] :
    Module.finrank (seriesFrobenius k t p).range (MvPowerSeries (Fin t) k) = p ^ t := by
  rw [Module.finrank_eq_card_basis (frobBasis k t p), card_digits]

end FreeFlags
