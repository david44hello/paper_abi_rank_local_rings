-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Direct

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R]

/-- In an exact pair starting with an endomorphism of a finite-length module,
the image of the second map has the same length as the first kernel. -/
private theorem length_ker_eq_length_range {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : Module.End R M) (g : M →ₗ[R] N)
    (hf : Module.length R M < ⊤) (hex : Function.Exact f g) :
    Module.length R f.ker = Module.length R g.range := by
  have h₁ : Function.Exact f.ker.subtype f.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  have h₂ : Function.Exact f.range.subtype g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype,
      LinearMap.exact_iff.mp hex]
  have hr := (Module.length_le_of_injective f.range.subtype f.range.subtype_injective).trans_lt hf
  apply ENat.add_left_injective_of_ne_top hr.ne
  dsimp only
  rw [← Module.length_eq_add_of_exact _ _ f.ker.subtype_injective f.surjective_rangeRestrict h₁,
    add_comm, ← Module.length_eq_add_of_exact _ _ f.range.subtype_injective
      g.surjective_rangeRestrict h₂]

/-- Reduction modulo a scalar regular on the underlying module induces a map
on homology with kernel equal to the scalar multiples of homology. -/
private theorem exact_smul_homMap {A B : Differential R} (z : R)
    (reg : ∀ x : A.M, z • x = 0 → x = 0) (q : A.M →ₗ[R] B.M)
    (comm : ∀ x, B.d (q x) = q (A.d x)) (surj : Function.Surjective q)
    (hq : ∀ x, q x = 0 ↔ ∃ u, z • u = x) :
    Function.Exact (z • (LinearMap.id : Module.End R (Hom A.d))) (homMap q comm) := by
  intro t
  constructor
  · intro ht
    obtain ⟨x, rfl⟩ := A.boundaries.mkQ_surjective t
    rw [homMap_mkQ, ← LinearMap.mem_ker, Submodule.ker_mkQ] at ht
    change q x.val ∈ LinearMap.range B.d at ht
    obtain ⟨y, hy⟩ := ht
    obtain ⟨y, rfl⟩ := surj y
    obtain ⟨u, hu⟩ := (hq (x.val - A.d y)).mp (by rw [map_sub, ← comm, hy, sub_self])
    have hdu : A.d u = 0 := by
      apply reg
      rw [← map_smul, hu, map_sub, LinearMap.mem_ker.mp x.property, A.square, sub_self]
    let u' : LinearMap.ker A.d := ⟨u, LinearMap.mem_ker.mpr hdu⟩
    refine ⟨A.boundaries.mkQ u', ?_⟩
    change z • A.boundaries.mkQ u' = A.boundaries.mkQ x
    rw [← map_smul]
    symm
    apply (Submodule.Quotient.eq A.boundaries).mpr
    change x.val - z • u ∈ LinearMap.range A.d
    exact ⟨y, by rw [hu, sub_sub_cancel]⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨x, rfl⟩ := A.boundaries.mkQ_surjective s
    change homMap q comm (z • A.boundaries.mkQ x) = 0
    rw [← map_smul, homMap_mkQ, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    change q (z • x.val) ∈ LinearMap.range B.d
    rw [(hq _).mpr ⟨x.val, rfl⟩]
    exact Submodule.zero_mem _

variable [IsDomain R] {p b : ℕ} [CharP R p]

/-- The torsion killed by a nonzero scalar in finite-length flag homology
has length at most the homology length after reduction modulo that scalar. -/
theorem Flag.torsion_bound (P : Flag R p b) (hf : h P.D < ⊤) (z : R) (hz : z ≠ 0) :
    Module.length R (LinearMap.ker (z • (LinearMap.id : Module.End R (homology P.D)))) ≤
      (P.tensor (Differential.zero R (R ⧸ Ideal.span {z}))).len := by
  let I : Ideal R := Ideal.span {z}
  let B := P.tensor (Differential.zero R (R ⧸ I))
  let q : (Fin b → R) →ₗ[R] (Fin b → R ⧸ I) :=
    LinearMap.pi fun i => I.mkQ.comp (LinearMap.proj i)
  have comm (x : Fin b → R) : B.d (q x) = q (P.D.mulVecLin x) := by
    funext i
    refine (P.tensorMap_apply (Differential.zero R (R ⧸ I)) (q x) i).trans ?_
    change (∑ j, P.D i j • I.mkQ (x j)) + (P.sign i : R) • (0 : R ⧸ I) =
      I.mkQ (∑ j, P.D i j • x j)
    rw [smul_zero, add_zero, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul I.mkQ (P.D i j) (x j)).symm
  have surj : Function.Surjective q := by
    intro y
    choose x hx using fun i => I.mkQ_surjective (y i)
    exact ⟨x, funext hx⟩
  have hq (x : Fin b → R) : q x = 0 ↔ ∃ u, z • u = x := by
    have hcoord (r : R) : I.mkQ r = 0 ↔ z ∣ r := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Ideal.mem_span_singleton
    constructor
    · intro hx
      have hxi (i : Fin b) : ∃ u, x i = z * u := (hcoord _).mp (congrFun hx i)
      choose u hu using hxi
      exact ⟨u, funext fun i => (hu i).symm⟩
    · rintro ⟨u, rfl⟩
      exact funext fun i => (hcoord _).mpr (dvd_mul_right z (u i))
  have reg (x : Fin b → R) (hx : z • x = 0) : x = 0 := by
    funext i
    exact (mul_eq_zero.mp (show z * x i = 0 from congrFun hx i)).resolve_left hz
  let g := homMap (A := P.total) (B := B) q comm
  have hex := exact_smul_homMap (A := P.total) (B := B) z reg q comm surj hq
  exact (length_ker_eq_length_range _ g hf hex).le.trans
    (Module.length_le_of_injective g.range.subtype g.range.subtype_injective)

end FreeFlags
