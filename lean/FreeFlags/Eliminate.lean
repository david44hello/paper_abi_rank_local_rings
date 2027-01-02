-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

namespace Filtration
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-- Coordinates with at most r factors from the complementary summand. -/
def Below (π : ℕ → Module.End R M) (r : ℕ) (x : M) : Prop :=
  ∀ j, r < j → π j x = 0

/-- Eliminate mixed terms in descending order. D is the actual differential
and B is the one obtained by deleting the off-diagonal block. For a cycle
modulo weight zero, the result is a boundary modulo weight zero. -/
theorem eliminate (D B : Module.End R M) (π : ℕ → Module.End R M) (p : ℕ)
    (hsq : ∀ x, D (D x) = 0)
    (proj : ∀ i x, π i (π i x) = π i x)
    (orth : ∀ i j x, i ≠ j → π i (π j x) = 0)
    (diag : ∀ i x, B (π i x) = π i (B x))
    (lower : ∀ r x, Below π r x → ∀ i, r ≤ i → π i (D x) = π i (B x))
    (contract : ∀ r, 0 < r → r < p → ∃ H : Module.End R M, B * H + H * B = π r)
    (r : ℕ) (hr : r < p) (x : M) (h : Below π r x) (hx : Below π 0 (D x)) :
    ∃ y, Below π r y ∧ Below π 0 (x - D y) := by
  induction r generalizing x with
  | zero => exact ⟨0, fun j _ => map_zero _, by simpa using h⟩
  | succ r ih =>
    let t := r+1
    obtain ⟨H, hH⟩ := contract t (Nat.succ_pos _) hr
    have hz : B (π t x) = 0 := by
      rw [diag, ← lower t x h t le_rfl]
      exact hx t (Nat.succ_pos _)
    let z := π t (H (π t x))
    have hB : B z = π t x := by
      have hw : B (H (π t x)) + H (B (π t x)) = π t (π t x) :=
        DFunLike.congr_fun hH _
      rw [hz, map_zero, add_zero, proj] at hw
      unfold z
      rw [diag, hw, proj]
    have hz' : Below π t z := fun j hj => orth j t _ (ne_of_gt hj)
    have hv : Below π r (x - D z) := by
      intro j hj
      rw [map_sub, lower t z hz' j hj, hB]
      rcases eq_or_lt_of_le (show t ≤ j from hj) with he | he
      · rw [← he, proj, sub_self]
      · rw [h j he, orth j t x (ne_of_gt he), sub_self]
    obtain ⟨w, hw, he⟩ := ih (by omega) _ hv (by rw [map_sub, hsq, sub_zero]; exact hx)
    refine ⟨z+w, ?_, ?_⟩
    · intro j hj
      rw [map_add, hz' j hj, hw j (by omega), zero_add]
    · rw [map_add D, ← sub_sub]
      exact he

end Filtration
end FreeFlags
