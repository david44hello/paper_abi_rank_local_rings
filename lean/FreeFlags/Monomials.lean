-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.ParameterRing

@[expose] public section

noncomputable section
open IsLocalRing MvPowerSeries
open scoped ENat

namespace FreeFlags.ParameterRing

variable {d n : ℕ}

/-- The exponent vector of a monomial with each exponent strictly below `n`. -/
def boxExponent (a : Fin d → Fin n) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

private theorem boxExponent_injective :
    Function.Injective (boxExponent (d := d) (n := n)) := by
  intro a b h
  funext i
  exact Fin.ext (DFunLike.congr_fun h i)

private theorem degree_boxExponent_lt (hd : 0 < d) (a : Fin d → Fin n) :
    (boxExponent a).degree < d * n := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ < ∑ _i : Fin d, n :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i _ => (a i).isLt
    _ = d * n := by simp

variable (k : Type) [Field k] (d n : ℕ)

local notation "S" => MvPowerSeries (Fin d) k

/-- Elements of the `n`th power of the maximal ideal have order at least `n`. -/
theorem le_order_of_mem_maximalIdeal_pow {f : S} (hf : f ∈ maximalIdeal S ^ n) :
    (n : ℕ∞) ≤ f.order := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro x hx y hy
      rw [maximalIdeal_eq_ker_constantCoeff, RingHom.mem_ker] at hy
      rw [Nat.cast_succ]
      exact (add_le_add (ih hx) (one_le_order_iff_constCoeff_eq_zero.mpr hy)).trans le_order_mul
    · intro x y hx hy
      exact (le_min hx hy).trans min_order_le_add

/-- Projection to the coefficients of the monomials with all exponents below `n`. -/
def monomialProjection (hd : 0 < d) :
    (S ⧸ maximalIdeal S ^ (d * n)) →ₗ[k] ((Fin d → Fin n) → k) :=
  ((maximalIdeal S ^ (d * n)).restrictScalars k).liftQ
    (LinearMap.pi fun a => coeff (boxExponent a)) <| by
      intro f hf
      rw [LinearMap.mem_ker]
      funext a
      exact coeff_of_lt_order ((Nat.cast_lt.mpr (degree_boxExponent_lt hd a)).trans_le
        (le_order_of_mem_maximalIdeal_pow k d (d * n) hf))

theorem monomialProjection_surjective (hd : 0 < d) :
    Function.Surjective (monomialProjection k d n hd) := by
  intro g
  obtain ⟨f, hf⟩ := boxExponent_injective.surjective_comp_right g
  exact ⟨Ideal.Quotient.mk (maximalIdeal S ^ (d * n)) f, hf⟩

/-- Counting the monomials in the box gives a lower bound on the length of the
quotient by the `(d * n)`th power of the maximal ideal. -/
theorem pow_le_length_quotient_maximalIdeal_pow (hd : 0 < d) :
    (↑(n ^ d : ℕ) : ℕ∞) ≤ Module.length S (S ⧸ maximalIdeal S ^ (d * n)) := by
  have hs : Function.Surjective (algebraMap (ResidueField k) (ResidueField S)) := by
    intro a
    obtain ⟨x, rfl⟩ := algebraMap_quotient_surjective k d a
    exact ⟨residue k x, rfl⟩
  have h := Module.length_le_of_surjective (monomialProjection k d n hd)
    (monomialProjection_surjective k d n hd)
  rw [Module.length_eq_finrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, length_restrictScalars k S,
    Module.length_eq_of_surjective (M := ResidueField S) hs,
    Module.length_eq_one (ResidueField S) (ResidueField S), mul_one] at h
  exact h

end FreeFlags.ParameterRing
