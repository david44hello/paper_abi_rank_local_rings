-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Survival

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] {b p : ℕ}

/-- Applying a ring homomorphism entrywise preserves a contraction. -/
theorem map_contraction (f : R →+* S) (D T : Matrix (Fin b) (Fin b) R)
    (hc : D * T + T * D = 1) :
    D.map f * T.map f + T.map f * D.map f = 1 := by
  have hm := congrArg f.mapMatrix hc
  rw [map_add, map_mul, map_mul, map_one] at hm
  exact hm

/-- If homology has length zero, every cycle is a boundary. -/
theorem acyclic_of_h_eq_zero (D : Matrix (Fin b) (Fin b) R) (hD : h D = 0) :
    ∀ z, D *ᵥ z = 0 → ∃ w, D *ᵥ w = z := by
  intro z hz
  have : Subsingleton (homology D) := Module.length_eq_zero_iff.mp hD
  let x : LinearMap.ker D.mulVecLin := ⟨z, hz⟩
  have hx : (Submodule.Quotient.mk x : homology D) = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp hx

/-- Positive homology length of a free flag persists under a local homomorphism. -/
theorem h_pos_of_local_hom [IsLocalRing R] [IsLocalRing S]
    (P : Flag R p b) (hp : 0 < h P.D) (f : R →+* S) [IsLocalHom f] :
    0 < h (P.D.map f) := by
  rw [pos_iff_ne_zero]
  intro hzero
  have htri : ∀ i j, (P.D.map f) i j ≠ 0 → i < j :=
    fun i j hne => P.lowers i j (fun he => hne (by simp [he]))
  have hsq : P.D.map f * P.D.map f = 0 := by
    rw [← Matrix.map_mul, P.square]
    exact map_zero f.mapMatrix
  obtain ⟨T, hT⟩ := flag_contraction _ htri hsq (acyclic_of_h_eq_zero _ hzero)
  have hc := map_contraction (IsLocalRing.residue S) _ T hT
  have hs := residue_survival P hp (IsLocalRing.ResidueField.map f)
  rw [IsLocalRing.ResidueField.map_comp_residue] at hs
  exact (lt_of_lt_of_le Module.length_pos hs).ne' (zero_hom_of_contraction _ _ hc)

end FreeFlags
