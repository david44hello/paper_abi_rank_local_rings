-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing

/-- A system of parameters in a Noetherian local ring, with a uniform power
of the maximal ideal contained in the parameter ideal. -/
theorem exists_system_of_parameters (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {d : ℕ} (hdim : ringKrullDim R = d) :
    ∃ x : Fin d → R, (∀ i, x i ∈ maximalIdeal R) ∧
      ∃ C : ℕ, maximalIdeal R ^ C ≤ Ideal.span (Set.range x) := by
  obtain ⟨s, hp, hs⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  have hcard : s.card = d := by
    have h : (s.card : WithBot ℕ∞) = d := by
      rw [← WithBot.coe_natCast, hs, maximalIdeal_height_eq_ringKrullDim, hdim]
    exact_mod_cast h
  let e := (Finset.equivFinOfCardEq hcard).symm
  refine ⟨Subtype.val ∘ e, fun i ↦ hp.le (Ideal.subset_span (e i).property), ?_⟩
  rw [e.surjective.range_comp, Subtype.range_val]
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun _ ⟨hJ, hprime⟩ ↦ hp.2 ⟨hprime, hJ⟩ (le_maximalIdeal hprime.ne_top)

/-- For a finite algebra of dimension `d` over a Noetherian local domain whose
maximal ideal has `d` generators, the structure map is injective and the base
also has dimension `d`. -/
theorem algebraMap_injective_and_ringKrullDim_eq (S R : Type) [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [IsDomain S] [CommRing R] [IsLocalRing R]
    [Algebra S R] [Module.Finite S R] {d : ℕ} (y : Fin d → S)
    (hy : maximalIdeal S = Ideal.span (Set.range y)) (hdim : ringKrullDim R = d) :
    Function.Injective (algebraMap S R) ∧ ringKrullDim S = d := by
  have hS : ringKrullDim S ≤ d := by
    have hproper : Ideal.span (Set.range y) ≠ ⊤ := by
      rw [← hy]
      exact Ideal.IsPrime.ne_top'
    rw [← maximalIdeal_height_eq_ringKrullDim, hy, ← WithBot.coe_natCast, WithBot.coe_le_coe]
    refine (Ideal.height_span_le_encard_of_span_ne_top hproper).trans ?_
    simpa using Set.encard_image_le y Set.univ
  -- Incomparability contracts prime chains strictly into the zero locus of the kernel.
  let K := RingHom.ker (algebraMap S R)
  have hq : ringKrullDim R ≤ ringKrullDim (S ⧸ K) := by
    rw [ringKrullDim_quotient]
    refine Order.krullDim_le_of_strictMono
      (fun p : PrimeSpectrum R ↦
        ⟨PrimeSpectrum.comap (algebraMap S R) p, Ideal.ker_le_comap (K := p.asIdeal) _⟩) ?_
    intro p q hpq
    exact Ideal.IsIntegral.under_lt_under (R := S) ((p.asIdeal_lt_asIdeal q).mpr hpq)
  have hlower := hdim.ge.trans hq
  refine ⟨?_, hS.antisymm (hlower.trans (ringKrullDim_quotient_le K))⟩
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro x hx
  show x = 0
  by_contra hne
  have hdrop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk K)
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr hne)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  exact hlower.not_gt (ENat.WithBot.add_one_le_natCast_iff.mp (hdrop.trans hS))

end FreeFlags
