-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing

/-- A surjection carrying one finitely generated ideal onto another induces
a surjection on the corresponding adic completions. -/
private theorem exists_surjective_completion_map {P R : Type} [CommRing P] [CommRing R]
    (I : Ideal P) (J : Ideal R) (hI : I.FG) (hJ : J.FG)
    (f : P →+* R) (hf : Function.Surjective f) (hIJ : I.map f = J) :
    ∃ g : AdicCompletion I P →+* AdicCompletion J R, Function.Surjective g := by
  let q (n : ℕ) : P ⧸ I ^ n →+* R ⧸ J ^ n :=
    Ideal.quotientMap _ f (by rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hIJ])
  let F (n : ℕ) := (q n).comp (AdicCompletion.evalₐ I n).toRingHom
  have hF : ∀ {m n : ℕ} (h : m ≤ n), (Ideal.Quotient.factorPow J h).comp (F n) = F m := by
    intro m n h
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I P x
    simp only [F, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AdicCompletion.evalₐ_mk, ← AdicCompletion.Ideal.mk_eq_mk I h a]
    rfl
  let g := AdicCompletion.liftRingHom J F hF
  have hg (x : P) : g (algebraMap P (AdicCompletion I P) x) =
      algebraMap R (AdicCompletion J R) (f x) := by
    apply AdicCompletion.ext_evalₐ
    intro n
    unfold g
    rw [AdicCompletion.evalₐ_liftRingHom J F hF]
    simp [F, q, AdicCompletion.algebraMap_apply]
  let K := I.map (algebraMap P (AdicCompletion I P))
  have hK : K.map g = J.map (algebraMap R (AdicCompletion J R)) := by
    have hcomp : g.comp (algebraMap P (AdicCompletion I P)) =
        (algebraMap R (AdicCompletion J R)).comp f := RingHom.ext hg
    unfold K
    rw [Ideal.map_map, hcomp, ← Ideal.map_map, hIJ]
  have : IsAdicComplete K (AdicCompletion I P) := AdicCompletion.isAdicComplete_self I hI
  have : IsAdicComplete (K.map g) (AdicCompletion J R) := by
    rw [hK]
    exact AdicCompletion.isAdicComplete_self J hJ
  -- It suffices to lift residues modulo the extended ideal.
  refine ⟨g, surjective_of_mk_map_comp_surjective (I := K) g ?_⟩
  rw [hK, ← AdicCompletion.ker_evalOneₐ_eq_map J hJ]
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ J y)
  obtain ⟨x, rfl⟩ := hf r
  refine ⟨algebraMap P (AdicCompletion I P) x, ?_⟩
  rw [RingHom.comp_apply, hg, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hr

/-- Completing a Noetherian ring at an ideal gives a quotient of a formal
power series ring, with one variable for each chosen generator. -/
theorem isNoetherianRing_adicCompletion {R : Type} [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) : IsNoetherianRing (AdicCompletion J R) := by
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp J.fg_of_isNoetherianRing
  let I := MvPolynomial.idealOfVars (Fin n) R
  let f : MvPolynomial (Fin n) R →+* R := MvPolynomial.eval x
  have hf : Function.Surjective f := fun r ↦ ⟨MvPolynomial.C r, MvPolynomial.eval_C r⟩
  have hIJ : I.map f = J := by
    unfold I
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    have h : f ∘ MvPolynomial.X = x := funext fun i ↦ MvPolynomial.eval_X i
    rw [h]
    exact hx
  obtain ⟨g, hg⟩ := exists_surjective_completion_map I J (MvPolynomial.fg_idealOfVars _ _)
    J.fg_of_isNoetherianRing f hf hIJ
  have : IsNoetherianRing (AdicCompletion I (MvPolynomial (Fin n) R)) :=
    isNoetherianRing_of_ringEquiv _ (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
  exact isNoetherianRing_of_surjective _ _ g hg

/-- The completion is flat and its closed fiber is a field, so the maximal
ideal has the same height before and after completion. -/
theorem ringKrullDim_completion (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim (AdicCompletion (maximalIdeal R) R) = ringKrullDim R := by
  let B := AdicCompletion (maximalIdeal R) R
  have : IsNoetherianRing B := isNoetherianRing_adicCompletion _
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal R) (maximalIdeal B)
  rw [← AdicCompletion.maximalIdeal_eq_map, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, h]

/-- Pass to the maximal-ideal completion while preserving characteristic,
Krull dimension, and the extension of the maximal ideal. -/
theorem exists_completion (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {p : ℕ} [CharP R p] {d : ℕ} (hdim : ringKrullDim R = d) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B)
      (_ : CharP B p) (_ : IsAdicComplete (maximalIdeal B) B) (f : R →+* B),
      IsLocalHom f ∧ (maximalIdeal R).map f = maximalIdeal B ∧ ringKrullDim B = d := by
  let B := AdicCompletion (maximalIdeal R) R
  have hinj : Function.Injective (algebraMap R B) :=
    AdicCompletion.of_injective (maximalIdeal R) R
  exact ⟨B, inferInstance, inferInstance, isNoetherianRing_adicCompletion _,
    charP_of_injective_algebraMap hinj p, inferInstance, algebraMap R B, inferInstance,
    AdicCompletion.maximalIdeal_eq_map.symm, (ringKrullDim_completion R).trans hdim⟩

end FreeFlags
