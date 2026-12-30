-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.KoszulGrowth
public import FreeFlags.KBridge
public import FreeFlags.PositiveFree

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing

variable {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [IsDomain S] [Algebra S R] [Module.Finite S R]
  [IsLocalHom (algebraMap S R)] {p d : ℕ}

/-- The full-rank free submodule is chosen once. Its cokernel controls
the positive Koszul homology at every exponent. -/
theorem positive_bound_of_regular
    (hs : ringKrullDim S = d) (hres : Function.Surjective (ResidueField.map (algebraMap S R)))
    (y : Fin d → S) (hgen : maximalIdeal S = Ideal.span (Set.range y))
    (hreg : ∀ n, Koszul.SuffixRegular (paramList y n)) (hmod : ModuleBound p y) :
    PositiveBound p ((algebraMap S R) ∘ y) := by
  obtain ⟨Q, _, _, _, hdim, hle⟩ := exists_posHom_length_le S R hs
  obtain ⟨B, hB⟩ := hmod Q hdim 1 (by decide)
  refine ⟨B, fun e => ?_⟩
  have hprim := primary_scaled y 1 (p^e) (by rw [pow_one, hgen])
  have he : paramList (algebraMap S R ∘ y) (p^e) =
      (paramList y (p^e)).map (algebraMap S R) := by
    simp [paramList, List.map_ofFn, Function.comp_def]
  rw [he, Koszul.kernel_len_eq_posHom hres _ hprim]
  exact (hle _ (hreg _)).trans (by simpa only [one_mul] using hB e)

end FreeFlags
