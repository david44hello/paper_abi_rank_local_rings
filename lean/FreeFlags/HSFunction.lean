-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.FieldChange
public import FreeFlags.ScalarExtension

@[expose] public section

noncomputable section
open IsLocalRing MvPowerSeries

namespace FreeFlags.HSFunction

-- Contract the power along the quotient map to compute the length in the ambient ring.
private theorem length_quotient_pow {A : Type} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [IsLocalRing (A ⧸ I)] (m : ℕ) :
    Module.length (A ⧸ I) ((A ⧸ I) ⧸ (maximalIdeal (A ⧸ I)) ^ m) =
      Module.length A (A ⧸ (I ⊔ (maximalIdeal A) ^ m)) := by
  rw [Module.length_quotient, Module.length_quotient,
    ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow,
    ← Ideal.coheight_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    Ideal.comap_map_quotientMk]

variable (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ)

local notation "R" => MvPowerSeries (Fin n) k
local notation "B" => MvPowerSeries (Fin n) K
local notation "ι" => MvPowerSeries.map (σ := Fin n) (algebraMap k K)

/-- Extending the coefficient field preserves properness. -/
theorem map_ne_top (J : Ideal R) (hJ : J ≠ ⊤) : J.map ι ≠ ⊤ := by
  apply ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top
  rw [← FieldChange.map_maximalIdeal k K n]
  exact Ideal.map_mono (le_maximalIdeal hJ)

/-- The two quotient rings have the same Hilbert–Samuel function at every exponent. -/
theorem length_quotient_pow_map (J : Ideal R) [IsLocalRing (R ⧸ J)]
    [IsLocalRing (B ⧸ J.map ι)] (m : ℕ) :
    Module.length (R ⧸ J) ((R ⧸ J) ⧸ (maximalIdeal (R ⧸ J)) ^ m) =
      Module.length (B ⧸ J.map ι) ((B ⧸ J.map ι) ⧸ (maximalIdeal (B ⧸ J.map ι)) ^ m) := by
  rw [length_quotient_pow, length_quotient_pow, ScalarExtension.length_quotient_map k K n,
    Ideal.map_sup, Ideal.map_pow, FieldChange.map_maximalIdeal]

section Dimension

variable {A C : Type} [CommRing A] [CommRing C] (f : A →+* C)

-- Saturating L + pC away from p preserves the contraction property above p.
-- Clearing a denominator a reduces the assertion for I to the one for p + aI.
private theorem saturate_above (p : Ideal A) [hp : p.IsPrime] (L : Ideal C)
    (hL : ∀ I : Ideal A, p ≤ I → (L ⊔ I.map f).comap f ≤ I) :
    ∃ N : Ideal C, (∀ a ∉ p, ∀ b, f a * b ∈ L ⊔ p.map f → b ∈ N) ∧
      ∀ I : Ideal A, p ≤ I → (N ⊔ I.map f).comap f ≤ I := by
  let S := p.primeCompl.map f
  let g := algebraMap C (Localization S)
  let N := ((L ⊔ p.map f).map g).comap g
  have hN (b : C) : b ∈ N ↔ ∃ s ∈ S, s * b ∈ L ⊔ p.map f :=
    IsLocalization.algebraMap_mem_map_algebraMap_iff S (Localization S) _ b
  refine ⟨N, fun a ha b hb => (hN b).mpr ⟨f a, ⟨a, ha, rfl⟩, hb⟩, ?_⟩
  intro I hpI x hx
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp (Ideal.mem_comap.mp hx)
  obtain ⟨_, ⟨a, ha, rfl⟩, hay⟩ := (hN y).mp hy
  have hax : a * x ∈ p ⊔ Ideal.span {a} * I := by
    apply hL _ le_sup_left
    rw [Ideal.mem_comap, map_mul, ← he, mul_add, Ideal.map_sup, ← sup_assoc,
      Ideal.map_mul, Ideal.map_span, Set.image_singleton]
    exact Submodule.add_mem_sup hay (Ideal.mem_span_singleton_mul.mpr ⟨z, hz, rfl⟩)
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hax
  obtain ⟨w, hw, rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  have h : a * (x - w) ∈ p := by
    rw [mul_sub, ← huv, add_sub_cancel_right]
    exact hu
  exact (I.sub_mem_iff_left hw).mp (hpI ((hp.mem_or_mem h).resolve_left ha))

-- Lift the tail first with the saturated ideal as an extra constraint. This
-- makes it possible to choose a prime over the head inside the lifted tail.
private theorem lift_chain (s : LTSeries (PrimeSpectrum A)) (L : Ideal C)
    (hL : ∀ I : Ideal A, s.head.asIdeal ≤ I → (L ⊔ I.map f).comap f ≤ I) :
    ∃ t : LTSeries (PrimeSpectrum C), t.length = s.length ∧
      t.head.asIdeal.comap f = s.head.asIdeal ∧ L ≤ t.head.asIdeal := by
  induction s using RelSeries.inductionOn generalizing L with
  | singleton p =>
    obtain ⟨P, hle, hP, hc⟩ := Ideal.exists_ideal_comap_le_prime p.asIdeal _ (hL _ le_rfl)
    exact ⟨RelSeries.singleton _ ⟨P, hP⟩, rfl,
      le_antisymm hc (Ideal.map_le_iff_le_comap.mp (le_sup_right.trans hle)),
      le_sup_left.trans hle⟩
  | cons s p hps ih =>
    have hlt : p.asIdeal < s.head.asIdeal := hps
    obtain ⟨N, hsat, hN⟩ := saturate_above f p.asIdeal L hL
    obtain ⟨t, ht, hc, hNt⟩ := ih N fun I h => hN I (hlt.le.trans h)
    let S := p.asIdeal.primeCompl.map f ⊔ t.head.asIdeal.primeCompl
    have hd : Disjoint ((L ⊔ p.asIdeal.map f : Ideal C) : Set C) S := by
      refine Set.disjoint_left.mpr fun x hx hxs => ?_
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := Submonoid.mem_sup.mp hxs
      exact hb (hNt (hsat a ha b hx))
    obtain ⟨P, hP, hle, hdP⟩ := Ideal.exists_le_prime_disjoint _ S hd
    have hPt : P ≤ t.head.asIdeal := by
      intro x hx
      by_contra h
      exact Set.disjoint_left.mp hdP hx (Submonoid.mem_sup_right h)
    have hPc : P.comap f = p.asIdeal := by
      refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp (le_sup_right.trans hle))
      intro a ha
      by_contra h
      exact Set.disjoint_left.mp hdP ha (Submonoid.mem_sup_left ⟨a, h, rfl⟩)
    have hlt' : P < t.head.asIdeal := by
      refine lt_of_le_of_ne hPt fun he => hlt.ne ?_
      rw [he, hc] at hPc
      exact hPc.symm
    exact ⟨t.cons ⟨P, hP⟩ hlt', by simp [ht], hPc, le_sup_left.trans hle⟩

private theorem dim_le_of_comap_map (hf : ∀ I : Ideal A, (I.map f).comap f = I) :
    ringKrullDim A ≤ ringKrullDim C := by
  refine iSup_le fun s : LTSeries (PrimeSpectrum A) => ?_
  obtain ⟨t, ht, _⟩ := lift_chain f s ⊥ (fun I _ => by rw [bot_sup_eq, hf])
  rw [← ht]
  exact Order.LTSeries.length_le_krullDim t

private theorem dim_le_of_map_maximalIdeal [IsLocalRing A] [IsLocalRing C]
    [IsNoetherianRing A] [IsNoetherianRing C]
    (hm : (maximalIdeal A).map f = maximalIdeal C) : ringKrullDim C ≤ ringKrullDim A := by
  let := f.toAlgebra
  have hm' : (maximalIdeal A).map (algebraMap A C) = maximalIdeal C := hm
  have : IsLocalHom (algebraMap A C) := ((local_hom_tfae _).out 1 3).mpr hm'.le
  have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal A) (maximalIdeal C)
  rw [hm', Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim,
    WithBot.coe_le_coe]
  exact h

end Dimension

/-- Dimension is unchanged by extension of coefficients, by prime chain lifting
and the height bound for a local map with zero-dimensional closed fiber. -/
theorem ringKrullDim_quotient_map (J : Ideal R) :
    ringKrullDim (R ⧸ J) = ringKrullDim (B ⧸ J.map ι) := by
  by_cases hJ : J = ⊤
  · rw [hJ, Ideal.map_top, ringKrullDim_eq_bot_of_subsingleton,
      ringKrullDim_eq_bot_of_subsingleton]
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : Nontrivial (B ⧸ J.map ι) := Ideal.Quotient.nontrivial_iff.mpr (map_ne_top k K n J hJ)
  have : IsLocalRing (R ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsLocalRing (B ⧸ J.map ι) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (J.map ι)) Ideal.Quotient.mk_surjective
  let g := Ideal.quotientMap (J.map ι) ι (Ideal.le_comap_map (I := J))
  have hg : g.comp (Ideal.Quotient.mk J) = (Ideal.Quotient.mk (J.map ι)).comp ι :=
    Ideal.quotientMap_comp_mk _
  refine le_antisymm (dim_le_of_comap_map g ?_) (dim_le_of_map_maximalIdeal g ?_)
  · intro L
    obtain ⟨I, rfl⟩ := Ideal.map_surjective_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective L
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    rw [Ideal.comap_comap, Ideal.map_map, hg, ← Ideal.comap_comap, ← Ideal.map_map,
      Ideal.comap_map_quotientMk, ← Ideal.map_sup, ScalarExtension.comap_map,
      Ideal.comap_map_quotientMk]
  · rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
      Ideal.map_map, hg, ← Ideal.map_map, FieldChange.map_maximalIdeal]
    exact map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective

end FreeFlags.HSFunction
