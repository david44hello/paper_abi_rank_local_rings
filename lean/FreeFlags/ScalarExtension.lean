-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.ParameterRing

@[expose] public section

noncomputable section
open IsLocalRing MvPowerSeries

namespace FreeFlags.ScalarExtension

section LocalRings

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

-- A simple factor of a chain of ideals is killed by the maximal ideal.
private theorem maximalIdeal_mul_le_of_covBy {I J : Ideal R} (h : I ⋖ J) :
    maximalIdeal R * J ≤ I := by
  let N := Submodule.comap J.subtype I
  have : IsSimpleModule R (J ⧸ N) := (covBy_iff_quot_is_simple h.le).mp h
  have he : Module.annihilator R (J ⧸ N) = maximalIdeal R :=
    eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal (R := R) (M := J ⧸ N))
  rw [← he, Submodule.annihilator_quotient, Ideal.mul_le]
  intro a ha x hx
  exact Submodule.mem_colon.mp ha (⟨x, hx⟩ : J) (Set.mem_univ _)

-- After extension the factor is still cyclic, killed by the new maximal ideal,
-- and nonzero by strict monotonicity.
private theorem map_covBy (f : R →+* S) (hs : StrictMono (Ideal.map f))
    (hm : (maximalIdeal R).map f = maximalIdeal S) {I J : Ideal R} (h : I ⋖ J) :
    I.map f ⋖ J.map f := by
  obtain ⟨x, hx, hxi⟩ := not_le_iff_exists_mem_notMem.mp h.lt.not_ge
  have hgen : Ideal.span {x} ⊔ I = J :=
    (SetLike.covBy_iff.mp h).2 _ x le_sup_right
      (sup_le ((Ideal.span_singleton_le_iff_mem J).mpr hx) h.le) hxi
      (Submodule.mem_sup_left (Ideal.mem_span_singleton_self x))
  have hgen' : Ideal.span {f x} ⊔ I.map f = J.map f := by
    rw [← hgen, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have hkill : maximalIdeal S * J.map f ≤ I.map f := by
    rw [← hm, ← Ideal.map_mul]
    exact Ideal.map_mono (maximalIdeal_mul_le_of_covBy h)
  refine SetLike.covBy_iff.mpr ⟨hs h.lt, ?_⟩
  intro L y hIL hLJ hyi hy
  have hy' := hLJ hy
  rw [← hgen', Ideal.mem_span_singleton_sup] at hy'
  obtain ⟨a, b, hb, rfl⟩ := hy'
  have ha : IsUnit a := by
    apply notMem_maximalIdeal.mp
    exact fun ha => hyi ((I.map f).add_mem
      (hkill (Ideal.mul_mem_mul ha (Ideal.mem_map_of_mem f hx))) hb)
  refine le_antisymm hLJ ?_
  rw [← hgen', sup_le_iff, Ideal.span_singleton_le_iff_mem]
  exact ⟨(L.unit_mul_mem_iff_mem ha).mp ((L.add_mem_iff_left (hIL hb)).mp hy), hIL⟩

/-- If ideal extension is strictly increasing and takes the maximal ideal to the
maximal ideal, then it preserves lengths of all cyclic quotients. -/
theorem length_quotient_map_of_strictMono (f : R →+* S) (hs : StrictMono (Ideal.map f))
    (hm : (maximalIdeal R).map f = maximalIdeal S) (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length S (S ⧸ I.map f) := by
  by_cases h : IsFiniteLength R (R ⧸ I)
  · obtain ⟨s, h₀, h₁⟩ := isFiniteLength_iff_exists_compositionSeries.mp h
    let F : Submodule R (R ⧸ I) → Submodule S (S ⧸ I.map f) :=
      fun p => Submodule.map (I.map f).mkQ (Ideal.map f (p.comap I.mkQ))
    have hF (p) : (F p).comap (I.map f).mkQ = Ideal.map f (p.comap I.mkQ) := by
      unfold F
      rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (Ideal.map_mono (I.le_comap_mkQ p))]
    have step {p q} (hpq : p ⋖ q) : F p ⋖ F q := by
      have hc := map_covBy f hs hm
        (Submodule.comap_covBy_of_surjective I.mkQ_surjective hpq)
      rw [← hF, ← hF] at hc
      have hsurj := (I.map f).mkQ_surjective
      exact ⟨(Submodule.comap_lt_comap_iff_of_surjective hsurj).mp hc.lt,
        fun _ h₁ h₂ => hc.2 (Submodule.comap_strictMono_of_surjective hsurj h₁)
          (Submodule.comap_strictMono_of_surjective hsurj h₂)⟩
    rw [← Module.length_compositionSeries s h₀ h₁]
    exact Module.length_compositionSeries (s.map ⟨F, step⟩)
      (by simp [h₀, F]) (by simp [h₁, F, Ideal.map_top])
  · rw [← Module.length_ne_top_iff, not_ne_iff] at h
    have hle : Module.length R (R ⧸ I) ≤ Module.length S (S ⧸ I.map f) := by
      rw [Module.length_quotient, Module.length_quotient]
      exact Order.coheight_le_coheight_apply_of_strictMono _ hs I
    exact le_antisymm hle (h.symm ▸ le_top)

end LocalRings

variable (k K : Type) [Field k] [Field K] [Algebra k K] (d : ℕ)

local notation "R" => MvPowerSeries (Fin d) k
local notation "B" => MvPowerSeries (Fin d) K
local notation "ι" => MvPowerSeries.map (σ := Fin d) (algebraMap k K)

/-- A linear functional on the coefficient field taking 1 to 1 gives a
coefficientwise retraction that takes every extended ideal into the original. -/
theorem comap_map (I : Ideal R) : (I.map ι).comap ι = I := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  let P : B →+ R :=
    { toFun := fun g m => l (coeff m g)
      map_zero' := MvPowerSeries.ext fun m => by
        change l (coeff m 0) = coeff m 0
        simp
      map_add' := fun g h => MvPowerSeries.ext fun m => by
        change l (coeff m (g + h)) = l (coeff m g) + l (coeff m h)
        simp }
  have hmul (g : B) (x : R) : P (g * ι x) = P g * x := by
    apply MvPowerSeries.ext
    intro m
    change l (coeff m (g * ι x)) = coeff m (P g * x)
    simp only [coeff_mul, coeff_map, map_sum, LinearMap.map_mul_algebraMap,
      Algebra.algebraMap_self_apply]
    rfl
  have hleft (x : R) : P (ι x) = x := by
    apply MvPowerSeries.ext
    intro m
    change l (algebraMap k K (coeff m x)) = coeff m x
    simpa [hl] using l.map_mul_algebraMap (1 : K) (coeff m x)
  have hP {g : B} (hg : g ∈ I.map ι) : P g ∈ I := by
    refine Submodule.closure_induction ?_ ?_ ?_ hg
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact I.add_mem hx hy
    · rintro a _ ⟨x, hx, rfl⟩
      rw [smul_eq_mul, hmul]
      exact I.mul_mem_left _ hx
  refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
  simpa only [hleft] using hP (Ideal.mem_comap.mp hx)

/-- Extending the coefficient field preserves quotient length. In particular
this applies whenever the ideal contains a power of the maximal ideal. -/
theorem length_quotient_map (I : Ideal R) :
    Module.length R (R ⧸ I) = Module.length B (B ⧸ I.map ι) := by
  refine length_quotient_map_of_strictMono ι ?_ ?_ I
  · intro J L h
    refine lt_of_le_not_ge (Ideal.map_mono h.le) fun h' => h.not_ge ?_
    rw [Ideal.map_le_iff_le_comap, comap_map] at h'
    exact h'
  · rw [ParameterRing.maximalIdeal_eq_span_X, ParameterRing.maximalIdeal_eq_span_X,
      Ideal.map_span, ← Set.range_comp']
    simp

end FreeFlags.ScalarExtension
