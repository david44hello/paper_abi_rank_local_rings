-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Cone

@[expose] public section

noncomputable section
open IsLocalRing
namespace FreeFlags

variable {R S : Type} [CommRing R] [CommRing S]

variable (f : R →+* S) (M : Type) [AddCommGroup M] [Module S M]

/-- Restrict the scalar action, keeping the same additive differential. -/
def Differential.restrictAlong (Z : Differential S) : Differential R where
  M := RestrictAlong f Z.M
  d := { toFun := Z.d
         map_add' := Z.d.map_add
         map_smul' := fun r x => Z.d.map_smul (f r) x }
  square := Z.square

/-- The identity on each pair of summands intertwines the cone operators.
Thus restriction commutes with the entire iterated cone. -/
theorem Differential.koszul_restrictAlong (Z : Differential S) (xs : List R) :
    (Z.restrictAlong f).koszul xs = (Z.koszul (xs.map f)).restrictAlong f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [koszul, ih, List.map_cons, koszul]
    rfl

section Local

variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom f]

/-- An isomorphism on residue fields makes the residue degree factor one. -/
theorem RestrictAlong.length_eq (hf : Function.Surjective (ResidueField.map f)) :
    Module.length R (RestrictAlong f M) = Module.length S M := by
  let : Algebra R S := f.toAlgebra
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  let : Module R M := Module.compHom M f
  have : IsScalarTower R S M := IsScalarTower.of_compHom R S M
  have h : Function.Surjective (algebraMap (ResidueField R) (ResidueField S)) := hf
  change Module.length R M = Module.length S M
  rw [IsLocalRing.length_restrictScalars R S M,
    Module.length_eq_of_surjective (M := ResidueField S) h,
    Module.length_eq_one (ResidueField S) (ResidueField S), mul_one]

/-- Cycles, boundaries and their quotient have the same underlying additive
groups after restriction, with the action on the quotient given by f. -/
theorem Differential.len_restrictAlong (Z : Differential S)
    (hf : Function.Surjective (ResidueField.map f)) :
    (Z.restrictAlong f).len = Z.len :=
  RestrictAlong.length_eq f (Hom Z.d) hf

/-- Koszul homology length under a local map inducing an isomorphism on
residue fields. No finiteness assumption on the map or module is needed. -/
theorem Differential.koszul_restrict_len (hf : Function.Surjective (ResidueField.map f))
    (xs : List R) :
    ((Differential.zero R (RestrictAlong f M)).koszul xs).len =
      ((Differential.zero S M).koszul (xs.map f)).len := by
  change (((Differential.zero S M).restrictAlong f).koszul xs).len = _
  rw [koszul_restrictAlong, len_restrictAlong f _ hf]

end Local

/-- Frobenius pushforward, with scalar x acting by x^p. -/
abbrev FrobPush (R : Type) [CommRing R] (p : ℕ) [ExpChar R p] (M : Type) :=
  RestrictAlong (frobenius R p) M

/-- Moving Frobenius from the coefficients to the Koszul parameters
preserves homology length over a local ring with perfect residue field. -/
theorem Differential.koszul_frobenius_len [IsLocalRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] [PerfectRing (ResidueField R) p] (M : Type) [AddCommGroup M] [Module R M]
    (xs : List R) :
    ((Differential.zero R (FrobPush R p M)).koszul xs).len =
      ((Differential.zero R M).koszul (xs.map (fun x => x ^ p))).len := by
  have : IsLocalHom (frobenius R p) := ⟨fun _ => (isUnit_pow_iff (expChar_ne_zero R p)).mp⟩
  refine koszul_restrict_len (frobenius R p) M ?_ xs
  intro y
  obtain ⟨z, hz⟩ := (PerfectRing.bijective_frobenius (R := ResidueField R) (p := p)).2 y
  obtain ⟨x, rfl⟩ := residue_surjective z
  refine ⟨residue R x, ?_⟩
  rw [ResidueField.map_residue, frobenius_def, map_pow]
  exact hz

end FreeFlags
