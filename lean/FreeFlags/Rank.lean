-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Domain
public import FreeFlags.Positive

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing

/-- The reduction to an infinite perfect residue field, prior to taking
a prime quotient. No conditions on a complex occur in this input. -/
def CoefficientExtension (p : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CharP R p]
    (d : ℕ), ringKrullDim R = d →
    ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S) (_ : IsNoetherianRing S)
      (_ : CharP S p) (_ : IsAdicComplete (maximalIdeal S) S)
      (k : Type) (_ : Field k) (_ : Infinite k) (_ : PerfectField k) (_ : CharP k p)
      (_ : Algebra k S) (f : R →+* S), IsLocalHom f ∧
      (maximalIdeal R).map f = maximalIdeal S ∧ ringKrullDim S = d ∧
      Function.Surjective (algebraMap k (ResidueField S))

variable {p : ℕ} [Fact p.Prime]

/-- Over a complete Noetherian local ring of positive dimension d and
prime characteristic p with an infinite perfect coefficient field k,
pass to a prime quotient of dimension d. The bound for a free flag with
nonzero finite-length homology uses the comparison on homology. -/
theorem rank_after_extension
    {S k : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [CharP S p] [IsAdicComplete (maximalIdeal S) S]
    [Field k] [Infinite k] [PerfectField k] [CharP k p] [Algebra k S]
    {d b : ℕ} (hd : ringKrullDim S = d) (hd' : 0 < d)
    (hk : Function.Surjective (algebraMap k (ResidueField S)))
    (P : Flag S p b) (hp : 0 < h P.D) (hf : h P.D < ⊤) :
    p^d ≤ b^(p-1) := by
  obtain ⟨q, hdom, hcomp, hdim, hmap⟩ := exists_complete_local_domain_quotient hd
  let R := S ⧸ q.asIdeal
  let f := Ideal.Quotient.mk q.asIdeal
  have hl : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  have hc : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    simpa only [map_natCast, map_zero] using congrArg f (CharP.cast_eq_zero S p))
  have hres := primeQuotient_residue_surjective q hk
  have hperf : PerfectRing (ResidueField R) p := perfect_residue hres
  have hinf : Infinite (ResidueField R) :=
    Infinite.of_injective (algebraMap k (ResidueField R)) (algebraMap k _).injective
  exact complete_domain (P.baseChange f) (h_pos_of_local_hom P hp f)
    (P.h_map_lt_top hf f hmap) hdim hd' hres

/-- Theorem 1.1 given the coefficient extension. -/
theorem rank_of_extension (coeff : CoefficientExtension p) : RankStatement p := by
  intro R instR localR noethR charR d b hd P hp hf
  by_cases hd' : d = 0
  · subst d
    exact rank_zero_dim P hp
  by_cases h1 : d = 1
  · subst d
    exact rank_one_dim Fact.out P (by simpa using hd) hp hf
  obtain ⟨S, _, _, _, _, _, k, _, _, _, _, _, f, hl, hm, he, hk⟩ := coeff R d hd
  exact rank_after_extension he (Nat.pos_of_ne_zero hd') hk
    (P.baseChange f) (h_pos_of_local_hom P hp f) (P.h_map_lt_top hf f hm)

theorem bounded_of_extension (coeff : CoefficientExtension p) : BoundedStatement p :=
  bounded_of_main Fact.out (rank_of_extension coeff)

end FreeFlags
