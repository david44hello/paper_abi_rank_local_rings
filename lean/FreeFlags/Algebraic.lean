-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.PointComparison
public import FreeFlags.ModBound
public import FreeFlags.ConeRetract

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing
variable {R : Type} [CommRing R] {p b d : ℕ} [Fact p.Prime] [CharP R p]
  [IsLocalRing R] [IsDomain R]

omit [IsLocalRing R] in
theorem dimension_mod (hd : ringKrullDim R = d) {z : R} (hz : z ≠ 0) :
    Module.supportDim R (R ⧸ Ideal.span {z}) < d := by
  apply supportDim_lt_of_isTorsion hd
  intro x
  refine ⟨⟨z, mem_nonZeroDivisors_iff_ne_zero.mpr hz⟩, ?_⟩
  change z • x = 0
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton z)), zero_mul]

omit [IsDomain R] in
theorem tate_length [PerfectRing (ResidueField R) p] (P : Flag R p b) (e : ℕ) (a : Rˣ) :
    Module.length R (FrobPush R p ((tateFunctor R p).H (P.input e a))) =
      h ((cyclicRows P e).matrix a) := by
  have : IsLocalHom (frobenius R p) := ⟨fun _ => (isUnit_pow_iff (expChar_ne_zero R p)).mp⟩
  obtain ⟨g⟩ := scaled_tate_homology P e a
  refine (RestrictAlong.length_eq (frobenius R p) _ ?_).trans g.length_eq
  intro y
  obtain ⟨z, hz⟩ := (PerfectRing.bijective_frobenius (R := ResidueField R) (p := p)).2 y
  obtain ⟨r, rfl⟩ := residue_surjective z
  refine ⟨residue R r, ?_⟩
  rw [ResidueField.map_residue, frobenius_def, map_pow]
  exact hz

variable [IsNoetherianRing R]

/-- For a free flag with finite homology over a local domain of prime
characteristic, the torsion killed by a fixed nonzero scalar on any
rescaled pullback is bounded by the Koszul estimate on the quotient. -/
theorem torsion_growth (P : Flag R p b) (hf : h P.D < ⊤) (hd : ringKrullDim R = d)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R) (bound : ModuleBound p x)
    (z : R) (hz : z ≠ 0) :
    ∃ C : ℕ, ∀ e a, Module.length R
      (LinearMap.ker (z • (LinearMap.id : Module.End R (homology (P.input e a).D)))) ≤
      (↑(C * (p^e)^(d-1) : ℕ) : ℕ∞) := by
  obtain ⟨c, hc, hnull⟩ := uniform_null P hf x hx
  let N := R ⧸ Ideal.span {z}
  obtain ⟨B, hB⟩ := bound N (dimension_mod hd hz) c hc
  refine ⟨b*B, fun e a => ?_⟩
  have hfin : h (P.input e a).D < ⊤ := by
    rw [P.input_D, scaled_length]
    exact P.h_iterateFrobenius_lt_top hf e
  have hl := (P.input e a).torsion_bound hfin z hz
  have hk := (P.input e a).tensor_le_koszul (Differential.zero R N)
    (paramList x (c*p^e)) (hnull e a)
  refine (hl.trans (hk.trans ((P.input e a).tensor_bound _))).trans ?_
  rw [mul_assoc, Nat.cast_mul]
  exact mul_le_mul_right (hB e) (b : ℕ∞)

/-- Lower comparison in Proposition 4.2. A generic basis of Frobenius
restriction gives natural maps on the homology of all flags. Their
kernels are killed by a fixed denominator to the power b. -/
theorem tate_lower [PerfectRing (ResidueField R) p] [Module.Finite R (FrobPush R p R)]
    (P : Flag R p b) (hf : h P.D < ⊤) (hd : ringKrullDim R = d)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (bound : ModuleBound p x) (hr : Module.finrank R (FrobPush R p R) = p^d) :
    ∃ C : ℕ, ∀ e a, (↑(period p * p^d * pullLength P e : ℕ) : ℕ∞) ≤
      h ((cyclicRows P e).matrix a) + ↑(C * (p^e)^(d-1) : ℕ) := by
  obtain ⟨z,hz,⟨A⟩⟩ := tate_comparison hr
  obtain ⟨C,hC⟩ := torsion_growth P hf hd x hx bound (z^b) (pow_ne_zero b hz)
  refine ⟨period p * p^d * C, fun e a => ?_⟩
  have hcomp := length_comparison (z^b) (A.map (P.input e a))
    (A.kill tate_attachment (P.input e a))
  have hcard : Fintype.card (CellIndex p (p^d)) = period p * p^d := by
    simp [CellIndex]
  have ht : Module.length R (homology (P.input e a).D) = pullLength P e := by
    change h (P.input e a).D = _
    rw [P.input_D, scaled_length, cast_pullLength P hf]
  rw [hcard, ht, tate_length] at hcomp
  rw [Nat.cast_mul, mul_assoc (period p * p^d) C, Nat.cast_mul (period p * p^d)]
  exact hcomp.trans (add_le_add le_rfl (mul_le_mul_right (hC e a) _))

end FreeFlags
