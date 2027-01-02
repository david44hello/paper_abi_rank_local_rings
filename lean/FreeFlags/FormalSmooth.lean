-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section
namespace FreeFlags

open IntermediateField Polynomial

namespace FormalSmooth

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra (ZMod p) L]
  {A : Type} [CommRing A] [Algebra (ZMod p) A] {I : Ideal A}

/-- A lift on an intermediate field, ordered below by extension. -/
private structure PartialLift (f : L →ₐ[ZMod p] A ⧸ I) where
  K : IntermediateField (ZMod p) L
  g : K →ₐ[ZMod p] A
  red : ∀ z : K, Ideal.Quotient.mk I (g z) = f z

variable {f : L →ₐ[ZMod p] A ⧸ I}

private instance : Preorder (PartialLift f) where
  le s t := s.K ≤ t.K ∧ ∀ x (hs : x ∈ s.K) (ht : x ∈ t.K), s.g ⟨x, hs⟩ = t.g ⟨x, ht⟩
  le_refl _ := ⟨le_rfl, fun _ _ _ => rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, fun x hx hz =>
    (h.2 x hx (h.1 hx)).trans (k.2 x (h.1 hx) hz)⟩

/-- Over a chain the maps agree on intersections, so they glue on the union of the fields. -/
private theorem maximalLift (s : PartialLift f) :
    ∃ t : PartialLift f, s ≤ t ∧ IsMax t := by
  refine zorn_le_nonempty_Ici₀ s ?_ s le_rfl
  intro c _ hc u hu
  have : Nonempty c := ⟨⟨u, hu⟩⟩
  let K (i : c) := i.val.K
  have dir : Directed (· ≤ ·) K := by
    intro i j
    rcases hc.total i.property j.property with h | h
    · exact ⟨j, h.1, le_rfl⟩
    · exact ⟨i, le_rfl, h.1⟩
  let B (i : c) := (K i).toSubalgebra
  let g (i : c) : B i →ₐ[ZMod p] A := i.val.g
  have agree (i j : c) (h : B i ≤ B j) : g i = (g j).comp (Subalgebra.inclusion h) := by
    refine AlgHom.ext fun x => ?_
    rcases hc.total i.property j.property with hij | hji
    · exact hij.2 x x.property (h x.property)
    · exact (hji.2 x (h x.property) x.property).symm
  let T := iSup K
  have hT : T.toSubalgebra ≤ iSup B := (toSubalgebra_iSup_of_directed dir).le
  let G : T →ₐ[ZMod p] A := Subalgebra.iSupLift B dir g agree T.toSubalgebra hT
  have hG (x : T) (i : c) (hx : (x : L) ∈ K i) : G x = i.val.g ⟨x, hx⟩ :=
    Subalgebra.iSupLift_of_mem B x hx
  have red (x : T) : Ideal.Quotient.mk I (G x) = f x := by
    have hx : (x : L) ∈ (↑(iSup K) : Set L) := x.property
    rw [coe_iSup_of_directed dir, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    rw [hG x i hi]
    exact i.val.red ⟨x, hi⟩
  refine ⟨⟨T, G, red⟩, fun v hv => ⟨le_iSup K ⟨v, hv⟩, ?_⟩⟩
  exact fun x hx ht => (hG ⟨x, ht⟩ ⟨v, hv⟩ hx).symm

private def primeFrob (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    [Algebra (ZMod p) R] [CharP R p] : R →ₐ[ZMod p] R where
  __ := frobenius R p
  commutes' := RingHom.congr_fun (Subsingleton.elim
    ((frobenius R p).comp (algebraMap (ZMod p) R)) (algebraMap (ZMod p) R))

variable [CharP L p]

/-- Frobenius kills the square-zero ideal. Its factorization through the quotient
sends each residue class to the p-th power of any representative. -/
private theorem liftPowers [CharP A p] (hI : I ^ 2 = ⊥) (f : L →ₐ[ZMod p] A ⧸ I) :
    ∃ s : PartialLift f, ∀ (x : L) (a : A), Ideal.Quotient.mk I a = f x →
      ∃ hx : x ^ p ∈ s.K, s.g ⟨x ^ p, hx⟩ = a ^ p := by
  let F := primeFrob p L
  let D : A ⧸ I →ₐ[ZMod p] A := Ideal.Quotient.liftₐ I (primeFrob p A)
    (fun _ ha => Ideal.pow_eq_zero_of_mem hI (Fact.out : p.Prime).two_le ha)
  let e := F.equivFieldRange
  let g := (D.comp f).comp e.symm.toAlgHom
  have hg (x : L) (a : A) (ha : Ideal.Quotient.mk I a = f x) : g (e x) = a ^ p := by
    change D (f (e.symm (e x))) = a ^ p
    rw [e.symm_apply_apply, ← ha]
    rfl
  have red (z : F.fieldRange) : Ideal.Quotient.mk I (g z) = f z := by
    obtain ⟨x, rfl⟩ := e.surjective z
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f x)
    rw [hg x a ha, map_pow, ha, ← map_pow]
    rfl
  exact ⟨⟨F.fieldRange, g, red⟩, fun x a ha => ⟨(e x).property, hg x a ha⟩⟩

/-- An element outside the current field with p-th power in it has degree p.
A chosen representative satisfying the same equation therefore extends the lift. -/
private theorem extendLift (s : PartialLift f) (x : L) (hx : x ∉ s.K)
    (a : A) (ha : Ideal.Quotient.mk I a = f x)
    (hp : x ^ p ∈ s.K) (he : s.g ⟨x ^ p, hp⟩ = a ^ p) :
    ∃ t : PartialLift f, s ≤ t ∧ x ∈ t.K := by
  let b : s.K := ⟨x ^ p, hp⟩
  have irr : Irreducible (X ^ p - C b) := by
    refine irreducible_X_pow_sub_C_of_prime (Fact.out : p.Prime) ?_
    intro y hy
    have h : (y : L) = x := frobenius_inj L p (congrArg Subtype.val hy)
    exact hx (h ▸ y.property)
  have mon := monic_X_pow_sub_C b (Fact.out : p.Prime).ne_zero
  have root : aeval x (X ^ p - C b) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    rfl
  have hi : IsIntegral s.K x := ⟨_, mon, root⟩
  let : Algebra s.K A := s.g.toAlgebra
  have hr : aeval a (minpoly s.K (adjoin.powerBasis hi).gen) = 0 := by
    rw [adjoin.powerBasis_gen, minpoly_gen,
      ← minpoly.eq_of_irreducible_of_monic irr root mon,
      map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    exact he.symm
  let G := (adjoin.powerBasis hi).lift a hr
  let r : s.K⟮x⟯ →ₐ[s.K] A ⧸ I :=
    { __ := f.toRingHom.comp (algebraMap s.K⟮x⟯ L)
      commutes' := fun z => (s.red z).symm }
  have hrG : (Ideal.Quotient.mkₐ s.K I).comp G = r := by
    apply (adjoin.powerBasis hi).algHom_ext
    rw [AlgHom.comp_apply, show G (adjoin.powerBasis hi).gen = a from
      (adjoin.powerBasis hi).lift_gen a hr]
    exact ha
  let t : PartialLift f :=
    { K := s.K⟮x⟯.restrictScalars (ZMod p)
      g := G.restrictScalars (ZMod p)
      red := fun z => DFunLike.congr_fun hrG z }
  refine ⟨t, ⟨?_, ?_⟩, mem_adjoin_simple_self s.K x⟩
  · exact fun z hz => IntermediateField.algebraMap_mem s.K⟮x⟯ ⟨z, hz⟩
  · exact fun z hz _ => (G.commutes ⟨z, hz⟩).symm

end FormalSmooth

open FormalSmooth in
/-- Every field of characteristic p is formally smooth over the prime field. -/
theorem prime_formallySmooth (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [Algebra (ZMod p) L] [CharP L p] : Algebra.FormallySmooth (ZMod p) L := by
  refine Algebra.FormallySmooth.of_comp_surjective fun A _ _ I hI f => ?_
  cases subsingleton_or_nontrivial A with
  | inl h => exact ⟨default, Subsingleton.elim _ _⟩
  | inr h =>
    have : CharP A p := charP_of_injective_algebraMap (algebraMap (ZMod p) A).injective p
    obtain ⟨s, hs⟩ := liftPowers hI f
    obtain ⟨t, hst, ht⟩ := maximalLift s
    have htop : t.K = ⊤ := by
      refine top_unique fun x _ => ?_
      by_contra hx
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f x)
      obtain ⟨hp, he⟩ := hs x a ha
      have he' := (hst.2 _ hp (hst.1 hp)).symm.trans he
      obtain ⟨u, htu, hu⟩ := extendLift t x hx a ha (hst.1 hp) he'
      exact hx ((ht htu).1 hu)
    let e := (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
    exact ⟨t.g.comp e.symm.toAlgHom, AlgHom.ext fun x => t.red (e.symm x)⟩

end FreeFlags
