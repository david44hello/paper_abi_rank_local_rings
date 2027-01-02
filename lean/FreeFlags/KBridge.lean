-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.KPositive
public import FreeFlags.KRestrict

@[expose] public section

noncomputable section
open IsLocalRing
namespace FreeFlags

variable {R S : Type} [CommRing R] [CommRing S] [Algebra S R]

/-- Restriction along the algebra map agrees with the given scalar action. -/
def RestrictAlong.algebraMapEquiv (S R M : Type) [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M] :
    RestrictAlong (algebraMap S R) M ≃ₗ[S] M where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' s m := algebraMap_smul R s (show M from m)

variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap S R)]

/-- The degree-zero quotients have equal lengths under restriction of scalars. -/
theorem Koszul.quotient_len_restrict
    (hres : Function.Surjective (ResidueField.map (algebraMap S R))) (xs : List S) :
    Module.length R (R ⧸ ideal (xs.map (algebraMap S R))) =
      Module.length S (R ⧸ (ideal xs • (⊤ : Submodule S R))) := by
  have hmap : (ideal xs).map (algebraMap S R) = ideal (xs.map (algebraMap S R)) := by
    unfold ideal
    rw [Ideal.map_span]
    congr 1
    ext x
    exact List.mem_map.symm
  let I := ideal (xs.map (algebraMap S R))
  rw [Ideal.smul_top_eq_map, hmap, (Submodule.Quotient.restrictScalarsEquiv S I).length_eq]
  exact (RestrictAlong.length_eq (algebraMap S R) (R ⧸ I) hres).symm.trans
    (RestrictAlong.algebraMapEquiv S R (R ⧸ I)).length_eq

/-- Restricting scalars preserves the length of positive Koszul homology.
The support hypothesis makes the common degree-zero length cancellable. -/
theorem Koszul.kernel_len_eq_posHom [IsNoetherianRing S] [Module.Finite S R]
    (hres : Function.Surjective (ResidueField.map (algebraMap S R))) (xs : List S)
    (h : maximalIdeal S ≤ (ideal xs).radical) :
    (kernel (xs.map (algebraMap S R))).len = Module.length S (PosHom S R xs) := by
  have htotal : (complex (xs.map (algebraMap S R))).len = (koszulOn S R xs).len :=
    (Differential.koszul_restrict_len (algebraMap S R) R hres xs).symm.trans
      (koszulOn_len_equiv (RestrictAlong.algebraMapEquiv S R R) xs)
  have hfin : (koszulOn S R xs).len < ⊤ := koszul_len_lt_top R xs h
  rw [len_eq, quotient_len_restrict hres, koszulOn_len_eq] at htotal
  rw [koszulOn_len_eq] at hfin
  exact ENat.add_left_injective_of_ne_top (ne_of_lt (lt_of_le_of_lt le_add_self hfin)) htotal

end FreeFlags
