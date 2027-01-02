-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.KPositive
public import FreeFlags.KRegular
public import FreeFlags.Generic

@[expose] public section

noncomputable section
namespace FreeFlags

variable {S : Type} [CommRing S]

private theorem koszulScalar_self (xs : List S) (z : (koszulOn S S xs).M) :
    koszulScalar S S xs z = Koszul.scalar xs z := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih z.1

/-- For finite free coefficients, a cycle with zero scalar is a boundary
because its homology class vanishes in each coordinate. -/
theorem Koszul.exact_pi_of_scalar_eq_zero (ι : Type) [Fintype ι] (xs : List S)
    (hreg : Koszul.SuffixRegular xs) (z : (koszulOn S (ι → S) xs).M)
    (hz : (koszulOn S (ι → S) xs).d z = 0) (hs : koszulScalar S (ι → S) xs z = 0) :
    ∃ w, (koszulOn S (ι → S) xs).d w = z := by
  let c : (koszulOn S (ι → S) xs).d.ker := ⟨z, hz⟩
  suffices (Submodule.Quotient.mk c : Hom (koszulOn S (ι → S) xs).d) = 0 by
    rw [Submodule.Quotient.mk_eq_zero] at this
    exact this
  apply (koszulHomPiEquiv S S xs ι).injective
  rw [map_zero]
  funext i
  let p : (ι → S) →ₗ[S] S := LinearMap.proj i
  change (Submodule.Quotient.mk (koszulCyclesMap p xs c) : Hom (koszulOn S S xs).d) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  have hsi : Koszul.scalar xs (koszulMap p xs z) = 0 := by
    rw [← koszulScalar_self, koszulScalar_map, hs, map_zero]
  exact Koszul.exact_of_scalar_eq_zero xs hreg (koszulMap p xs z)
    (koszulCyclesMap p xs c).property hsi

/-- A single lower-dimensional quotient bounds positive Koszul homology
for every suffix-regular list. -/
theorem exists_posHom_length_le (S R : Type) [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] [IsDomain S] [AddCommGroup R] [Module S R] [Module.Finite S R]
    {d : ℕ} (hd : ringKrullDim S = d) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module S Q) (_ : Module.Finite S Q),
      Module.supportDim S Q < d ∧ ∀ xs : List S, Koszul.SuffixRegular xs →
        Module.length S (PosHom S R xs) ≤ (koszulOn S Q xs).len := by
  obtain ⟨f, hf, hdim⟩ := exists_generic_free_submodule (M := R) hd rfl
  refine ⟨R ⧸ f.range, inferInstance, inferInstance, inferInstance, hdim, ?_⟩
  intro xs hreg
  exact posHom_length_le f f.range.mkQ hf f.range.mkQ_surjective f.exact_map_mkQ_range xs
    (Koszul.exact_pi_of_scalar_eq_zero _ xs hreg)

end FreeFlags
