-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Rank
public import FreeFlags.SharpTwo
public import FreeFlags.FormalSmooth
public import FreeFlags.Coefficient
public import FreeFlags.Completion
public import FreeFlags.FieldChange
public import FreeFlags.HSFunction

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing

/-- Equicharacteristic Cohen structure theorem, in its quotient form
(Stacks Project, Theorem 10.160.8). -/
def CohenStructure (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CharP R p]
    [IsAdicComplete (maximalIdeal R) R],
    ∃ (k : Type) (_ : Field k) (_ : CharP k p) (n : ℕ) (f : MvPowerSeries (Fin n) k →+* R),
      Function.Surjective f

variable {p : ℕ} [Fact p.Prime]

/-- The coefficient section is lifted from the residue field by formal
smoothness over the prime field. Generators of the maximal ideal then
give a surjective power series presentation. -/
theorem cohen_structure : CohenStructure p := by
  intro R _ _ _ _ _
  let : Algebra (ZMod p) R := (ZMod.castHom dvd_rfl R).toAlgebra
  have : CharP (ResidueField R) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (ResidueField R)).injective p
  have : Algebra.FormallySmooth (ZMod p) (ResidueField R) :=
    prime_formallySmooth p (ResidueField R)
  exact exists_surjective_mvPowerSeries R p

theorem coefficient_extension :
    CoefficientExtension p := by
  intro R ringR localR noethR charR d hdim
  obtain ⟨B, _, _, _, _, _, f, hf, hmf, hB⟩ := exists_completion (p := p) R hdim
  obtain ⟨k, _, _, n, g, hg⟩ := cohen_structure (p := p) B
  let K := AlgebraicClosure k
  let J := RingHom.ker g
  let I := J.map (MvPowerSeries.map (algebraMap k K))
  let S := MvPowerSeries (Fin n) K ⧸ I
  obtain ⟨locS, noethS, compS, charS, hres, u, hu, hmu⟩ := fieldChange K p g hg
  have hK : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have hS : ringKrullDim S = d := by
    refine (HSFunction.ringKrullDim_quotient_map k K n J).symm.trans ?_
    exact (RingHom.quotientKerEquivOfSurjective hg).ringKrullDim.trans hB
  refine ⟨S, inferInstance, locS, noethS, charS, compS, K, inferInstance, inferInstance,
    inferInstance, hK, inferInstance, u.comp f, ?_, ?_, hS, hres⟩
  · exact ⟨fun x h => hf.map_nonunit _ (hu.map_nonunit _ h)⟩
  · rw [← Ideal.map_map, hmf, hmu]

/-- Theorem 1.1. Let R be a commutative Noetherian local ring in Lean's
`Type` of dimension d and prime characteristic p. Suppose a complex with
a square-zero differential of degree −1 has a finite free flag and
nonzero finite-length homology. Its grading has period one for p = 2
and period two for odd p. The total free rank b satisfies p^d ≤ b^(p-1). -/
theorem total_rank : RankStatement p :=
  rank_of_extension coefficient_extension

/-- Corollary 1.2. Let R be a commutative Noetherian local ring in Lean's
`Type` of prime characteristic p. For a bounded complex of finite free
modules with nonzero homology, let b be the sum of the ranks and c the
least height of a prime in the homology support. Then p^c ≤ b^(p-1). -/
theorem bounded_rank : BoundedStatement p :=
  bounded_of_main Fact.out (total_rank (p := p))

/-- Theorem 1.1 in characteristic two for a finite free flag with nonzero
finite-length homology over a Noetherian local ring of dimension d. -/
theorem rank_two
    (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CharP R 2]
    {d b : ℕ} (hd : ringKrullDim R = d) (P : Flag R 2 b) (hp : 0 < h P.D)
    (hf : h P.D < ⊤) : 2^d ≤ b := by
  simpa using total_rank (p := 2) R d b hd P hp hf

end FreeFlags
