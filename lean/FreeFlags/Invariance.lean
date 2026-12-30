-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Descent
public import FreeFlags.ConeInverse

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open _root_.FreeFlags.Flag
open scoped Matrix

variable {R : Type} [CommRing R] {p b c : ℕ}

/-- A functor that carries graded-split attachments to exact sequences
up to acyclic subquotients and kills the two-cell disks inverts all
quasi-isomorphisms between finite free flags. -/
theorem FlagFunctor.inverts (F : FlagFunctor R p) (he : F.ExactOnCells)
    (hd : F.KillsDisks) : F.Inverts := by
  intro b c P Q f hf
  obtain ⟨g, ⟨U, hU, hu⟩, ⟨V, hV, hv⟩⟩ := f.homotopy_inverse_of_quasiIso hf.1 hf.2
  have h₁ := F.homotopy he hd (g.comp f) (Morphism.id P) U hU hu
  have h₂ := F.homotopy he hd (f.comp g) (Morphism.id Q) V hV hv
  rw [F.induced_comp, F.induced_id] at h₁ h₂
  have l : Function.LeftInverse (F.induced g) (F.induced f) :=
    fun x => DFunLike.congr_fun h₁ x
  have r : Function.RightInverse (F.induced g) (F.induced f) :=
    fun x => DFunLike.congr_fun h₂ x
  exact ⟨l.injective, r.surjective⟩

theorem tate_inverts [Fact p.Prime] [CharP R p] : (tateFunctor R p).Inverts :=
  FlagFunctor.inverts _ tate_exact tate_disk

end FreeFlags
