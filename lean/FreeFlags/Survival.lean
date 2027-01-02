-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs
public import FreeFlags.Contract
public import FreeFlags.LiftContraction

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Matrix
variable {R S k : Type*} [CommRing R] [CommRing S] [Field k] {b p : ℕ}

theorem zero_hom_of_contraction (D T : Matrix (Fin b) (Fin b) R)
    (hc : D * T + T * D = 1) : h D = 0 := by
  apply Module.length_eq_zero_iff.mpr
  have hz : ∀ z : homology D, z = 0 := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ x =>
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨T *ᵥ x.val, ?_⟩
      have hx : D *ᵥ x.val = 0 := x.property
      change D *ᵥ (T *ᵥ x.val) = x.val
      have he := congrArg (fun A => A *ᵥ x.val) hc
      simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero, one_mulVec] using he
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- A nonzero homology class over a field can be detected by a row
annihilating the differential. The normalization is convenient for base change. -/
theorem detect_cycle (D : Matrix (Fin b) (Fin b) k) (v : Fin b → k)
    (hv : ¬ ∃ w, D *ᵥ w = v) :
    ∃ l : Fin b → k, l ᵥ* D = 0 ∧ l ⬝ᵥ v = 1 := by
  let B := LinearMap.range D.mulVecLin
  have hx : B.mkQ v ≠ 0 := by
    exact fun he => hv ((Submodule.Quotient.mk_eq_zero B).mp he)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hx
  let g := f.comp B.mkQ
  let l := fun i => g (Pi.single i 1)
  have hl (x : Fin b → k) : l ⬝ᵥ x = g x := by
    have hsum : ∑ i, x i • (Pi.single i 1 : Fin b → k) = x := by
      ext i
      simp [Pi.single_apply]
    conv_rhs => rw [← hsum, map_sum]
    simp only [dotProduct, map_smul, smul_eq_mul, l, mul_comm]
  refine ⟨l, ?_, (hl v).trans hf⟩
  ext i
  rw [← dotProduct_single_one (l ᵥ* D) i, ← dotProduct_mulVec, hl]
  have hz : B.mkQ (D *ᵥ Pi.single i 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero B).mpr ⟨_, rfl⟩
  exact (congrArg f hz).trans (map_zero f)

theorem length_lower_of_pair (D : Matrix (Fin b) (Fin b) R) (v l : Fin b → R)
    (hv : D *ᵥ v = 0) (hl : l ᵥ* D = 0) (hone : l ⬝ᵥ v = 1) :
    Module.length R R ≤ h D := by
  let K := LinearMap.ker D.mulVecLin
  let B := (LinearMap.range D.mulVecLin).comap K.subtype
  let z : K := ⟨v, hv⟩
  let f : R →ₗ[R] homology D := (LinearMap.id : R →ₗ[R] R).smulRight (B.mkQ z)
  apply Module.length_le_of_injective f
  apply (injective_iff_map_eq_zero f).mpr
  intro x he
  change x • B.mkQ z = 0 at he
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  obtain ⟨w, hw⟩ := he
  change D *ᵥ w = x • v at hw
  have ht := congrArg (fun y => l ⬝ᵥ y) hw
  simpa only [dotProduct_mulVec, hl, zero_dotProduct, dotProduct_smul, hone, smul_eq_mul,
    mul_one] using ht.symm

/-- An alternative to splitting off disks. A residue-field cycle and its
detecting row give a free summand after any scalar extension of the residue field. -/
theorem residue_survival [IsLocalRing R] (P : Flag R p b) (hp : 0 < h P.D)
    (f : IsLocalRing.ResidueField R →+* S) :
    Module.length S S ≤ h (P.D.map (f.comp (IsLocalRing.residue R))) := by
  let r := IsLocalRing.residue R
  let A := P.D.map r
  have hex : ¬ ∀ z, A *ᵥ z = 0 → ∃ w, A *ᵥ w = z := by
    intro hacyc
    have hs : A * A = 0 := by
      unfold A
      rw [← Matrix.map_mul, P.square]
      ext; simp
    have ht : ∀ i j, A i j ≠ 0 → i < j :=
      fun i j hne => P.lowers i j (fun he => hne (by simp [A, he]))
    obtain ⟨T, hT⟩ := flag_contraction A ht hs hacyc
    obtain ⟨U, hU⟩ := lift_contraction P.D P.square T hT
    exact hp.ne' (zero_hom_of_contraction _ _ hU)
  rw [not_forall] at hex
  obtain ⟨v, hneg⟩ := hex
  obtain ⟨hv, hn⟩ := not_imp.mp hneg
  obtain ⟨l, hl, hone⟩ := detect_cycle A v hn
  change Module.length S S ≤ h (A.map f)
  refine length_lower_of_pair _ (f ∘ v) (f ∘ l) ?_ ?_ ?_
  · ext i
    rw [← f.map_mulVec, hv]; simp
  · ext i
    rw [← f.map_vecMul, hl]; simp
  · rw [← f.map_dotProduct, hone, map_one]

/-- At the smaller Koszul scale the Frobenius map into the quotient
factors through the residue field. -/
theorem frobenius_mod_ideal [IsLocalRing R] [Fact p.Prime] [CharP R p]
    (P : Flag R p b) (hp : 0 < h P.D) (e : ℕ) (I : Ideal R)
    (hi : (IsLocalRing.maximalIdeal R) ^ (p^e) ≤ I) :
    Module.length (R ⧸ I) (R ⧸ I) ≤
      h ((P.D.map (iterateFrobenius R p e)).map (Ideal.Quotient.mk I)) := by
  let f := (Ideal.Quotient.mk I).comp (iterateFrobenius R p e)
  have hf : ∀ r ∈ IsLocalRing.maximalIdeal R, f r = 0 := by
    intro r hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hi (Ideal.pow_mem_pow hr (p^e)))
  exact residue_survival P hp (Ideal.Quotient.lift _ f hf)

end FreeFlags
