-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Action
public import FreeFlags.Augment
public import FreeFlags.ConeInverse
public import FreeFlags.KFinite

@[expose] public section

noncomputable section
open scoped ENat Matrix
namespace FreeFlags

open IsLocalRing

/-- Fold the Koszul complex into a free flag. At each cone, the unshifted
copy precedes the shifted copy, and we use the same coordinates on both. -/
def Koszul.foldTwo {R : Type} [CommRing R] (xs : List R) :
    Σ P : Flag R 2 (2 ^ xs.length),
      {e : (Fin (2 ^ xs.length) → R) ≃ₗ[R] (complex xs).M //
        ∀ v, e (P.D.mulVecLin v) = (complex xs).d (e v)} := by
  induction xs with
  | nil =>
    rw [List.length_nil, pow_zero]
    refine ⟨generator R 2, LinearEquiv.funUnique (Fin 1) R R, fun v => ?_⟩
    change LinearEquiv.funUnique (Fin 1) R R ((0 : Matrix (Fin 1) (Fin 1) R) *ᵥ v) = (0 : R)
    rw [Matrix.zero_mulVec, map_zero]
  | cons x xs ih =>
    obtain ⟨P, e, he⟩ := ih
    rw [List.length_cons, pow_succ, mul_two]
    let n := 2 ^ xs.length
    let f := Flag.Morphism.scalar P x
    let split := LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) R R
    let blocks := (LinearEquiv.funCongrLeft R R finSumFinEquiv).trans split
    refine ⟨f.cone, blocks.trans (e.prodCongr e), fun z => ?_⟩
    change e.prodCongr e (split ((f.cone.D *ᵥ z) ∘ finSumFinEquiv)) = _
    simp only [Flag.Morphism.cone, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
      Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, f.coneMatrix_mulVec]
    let u := (blocks z).1
    let v := (blocks z).2
    change (e (P.D.mulVecLin u + (x • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ v),
      e (-(P.D.mulVecLin v))) =
      ((complex xs).d (e u) + x • e v, -(complex xs).d (e v))
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, map_add, map_smul, map_neg, he, he]

/-- Sharpness of Theorem 1.1 at two. The folded Koszul complex on any system
of parameters has rank exactly two to the dimension and nonzero finite-length
homology. The radical condition expresses that the parameter ideal is primary
for the maximal ideal. -/
theorem sharp_two (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CharP R 2]
    {d : ℕ} (_hd : ringKrullDim R = d) (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hprimary : (Ideal.span (Set.range x)).radical = maximalIdeal R) :
    ∃ (P : Flag R 2 (2 ^ d)) (e : (Fin (2 ^ d) → R) ≃ₗ[R] (Koszul.complex (List.ofFn x)).M),
      (∀ v, e (P.D.mulVecLin v) = (Koszul.complex (List.ofFn x)).d (e v)) ∧
      0 < h P.D ∧ h P.D < ⊤ := by
  have fold := Koszul.foldTwo (List.ofFn x)
  rw [List.length_ofFn] at fold
  obtain ⟨P, e, he⟩ := fold
  refine ⟨P, e, he, ?_⟩
  have hlen : h P.D = (Koszul.complex (List.ofFn x)).len :=
    (TateAction.homEquiv _ _ e he).length_eq
  have hi : Koszul.ideal (List.ofFn x) = Ideal.span (Set.range x) := by
    unfold Koszul.ideal
    congr 1
    ext
    simp [List.mem_ofFn]
  rw [hlen]
  constructor
  · have hproper : Ideal.span (Set.range x) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      exact Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
    have : Nontrivial (R ⧸ Ideal.span (Set.range x)) :=
      Ideal.Quotient.nontrivial_iff.mpr hproper
    rw [Koszul.len_eq, hi]
    exact lt_of_lt_of_le Module.length_pos le_add_self
  · apply koszul_len_lt_top R (List.ofFn x)
    change maximalIdeal R ≤ (Koszul.ideal (List.ofFn x)).radical
    rw [hi, hprimary]

end FreeFlags
