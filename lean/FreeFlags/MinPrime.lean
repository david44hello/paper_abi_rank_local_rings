-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

theorem minimal_support {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (P : PrimeSpectrum R)
    (hs : P ∈ Module.support R M) {c : ℕ} (hc : P.asIdeal.height = c)
    (hl : ∀ Q ∈ Module.support R M, (c : ℕ∞) ≤ Q.asIdeal.height) :
    Module.support (Localization.AtPrime P.asIdeal) (LocalizedModule P.asIdeal.primeCompl M) ⊆
      {IsLocalRing.closedPoint (Localization.AtPrime P.asIdeal)} := by
  have hmin : Minimal (· ∈ Module.support R M) P := by
    refine ⟨hs, ?_⟩
    intro Q hQ hle
    exact (Q.asIdeal.eq_of_le_of_height_le hle (hc.le.trans (hl Q hQ))).ge
  intro q hq
  let S := Localization.AtPrime P.asIdeal
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso S P.asIdeal
  let Q := (e q).val
  have hQ : Q ∈ Module.support R M := by
    obtain ⟨z, hz⟩ := Module.mem_support_iff'.mp hq
    induction z using LocalizedModule.induction_on with
    | h m s =>
      refine Module.mem_support_iff'.mpr ⟨m, ?_⟩
      intro r hr hrm
      apply hz (algebraMap R S r) hr
      rw [algebraMap_smul, LocalizedModule.smul'_mk, hrm, LocalizedModule.zero_mk]
  have heq : Q.asIdeal = P.asIdeal :=
    congrArg PrimeSpectrum.asIdeal (hmin.eq_of_le hQ (e q).property)
  exact Set.mem_singleton_iff.mpr (PrimeSpectrum.ext
    (Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp heq))

end FreeFlags
