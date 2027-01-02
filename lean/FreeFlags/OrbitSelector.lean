-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Rotation
public import FreeFlags.Orbits

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p b n : ℕ}

/-- Number of letters in the word marked by χ. -/
def weight {α : Type*} (χ : α → Bool) (w : Fin n → α) : ℕ :=
  ∑ i, if χ (w i) then 1 else 0

private def shift (u : Fin (n+1) → Bool) (a : Fin (n+1)) : Fin (n+1) → Bool :=
  fun j => u (j + a)

private theorem weight_shift (u : Fin (n+1) → Bool) (a : Fin (n+1)) :
    weight id (shift u a) = weight id u :=
  Equiv.sum_comp (Equiv.addRight a) (fun j => if u j then 1 else (0 : ℕ))

private theorem range_shift (u : Fin (n+1) → Bool) (a : Fin (n+1)) :
    Set.range (shift (shift u a)) = Set.range (shift u) := by
  have h : shift (shift u a) = shift u ∘ Equiv.addRight a := by
    funext b j
    exact congrArg u (add_assoc j b a)
  rw [h, (Equiv.addRight a).surjective.range_comp]

/-- Choose from the set of translates, which is the same for every member of the orbit. -/
private theorem exists_selector [Fact (n+1).Prime] (r : ℕ) (hr : 0 < r) (hrp : r < n+1) :
    ∃ g : (Fin (n+1) → Bool) → R, ∀ u : Fin (n+1) → Bool,
      (∑ a, g (shift u a)) = if weight id u = r then 1 else 0 := by
  classical
  let pick (s : Set (Fin (n+1) → Bool)) := Classical.epsilon (· ∈ s)
  refine ⟨fun u => if weight id u = r ∧ u = pick (Set.range (shift u)) then 1 else 0, ?_⟩
  intro u
  by_cases hu : weight id u = r
  · have hn : ∃ i j, u i ≠ u j := by
      by_contra! h
      have hc : u = fun _ => u 0 := funext fun i => h i 0
      rw [hc] at hu
      cases h0 : u 0 <;> simp [weight, h0] at hu <;> omega
    have hf : Function.Injective (shift u) := rotation_free (p := n+1) u hn
    have hm : pick (Set.range (shift u)) ∈ Set.range (shift u) :=
      Classical.epsilon_spec (Set.range_nonempty (shift u))
    obtain ⟨a, ha⟩ := hm
    simp [weight_shift, range_shift, hu, ← ha, hf.eq_iff]
  · simp [weight_shift, hu]

variable (P : Flag R p b) [CharP R p] (χ : Fin b → Bool)

/-- Multiply a word coordinate by the value of g on its pattern of marked letters. -/
def diag (g : (Fin ((p-1)+1) → Bool) → R) : Module.End R (P.power (p-1)).M :=
  (P.powerCoords (p-1)).symm.conjRingEquiv {
    toFun := fun x w => g (χ ∘ w) * x w
    map_add' := by intro x y; funext w; simp [mul_add]
    map_smul' := by intro c x; funext w; simp [mul_left_comm] }

theorem powerCoords_diag (g : (Fin ((p-1)+1) → Bool) → R) (x : (P.power (p-1)).M) :
    P.powerCoords (p-1) (P.diag χ g x) =
      fun w => g (χ ∘ w) * P.powerCoords (p-1) x w :=
  (P.powerCoords (p-1)).apply_symm_apply _

private theorem powerCoords_sigma_pow (m : ℕ) (x : (P.power (p-1)).M) :
    P.powerCoords (p-1) ((P.sigma ^ m) x) =
      (P.wordRotate (p-1) ^ m) (P.powerCoords (p-1) x) := by
  rw [sigma, ← map_pow]
  exact (P.powerCoords (p-1)).apply_symm_apply _

open scoped Fin.CommRing

/-- The weight-r projection is the cyclic trace of a pattern diagonal. -/
theorem exists_diag_trace [Fact p.Prime] (r : ℕ) (hr : 0 < r) (hrp : r < p) :
    ∃ g : (Fin ((p-1)+1) → Bool) → R,
      (∑ i : Fin p, P.sigma ^ (p-i.val) * P.diag χ g * P.sigma ^ i.val) =
        P.diag χ (fun pattern => if weight id pattern = r then 1 else 0) := by
  cases p with
  | zero => omega
  | succ n =>
    obtain ⟨g, hg⟩ := exists_selector (R := R) (n := n) r hr hrp
    refine ⟨g, ?_⟩
    apply LinearMap.ext
    intro x
    apply (P.powerCoords (n+1-1)).injective
    funext w
    simp only [LinearMap.sum_apply, map_sum, Finset.sum_apply, P.powerCoords_diag]
    erw [← hg (χ ∘ w), Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
    intro i
    have hi : ((n+1-i.val : ℕ) : Fin (n+1)) = -i := by
      rw [Nat.cast_sub i.isLt.le, Fin.natCast_self, Fin.cast_val_eq_self, zero_sub]
    -- Pull the diagonal scalar past the sign, leaving a full turn on x.
    have hturn : (P.sigma ^ (n+1-i.val)) ((P.sigma ^ i.val) x) = x := by
      rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel i.isLt.le, sigma_pow,
        one_apply_eq_self]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, P.powerCoords_sigma_pow, wordRotate_pow_apply]
    simp only [P.powerCoords_diag]
    rw [mul_left_comm, ← wordRotate_pow_apply, ← P.powerCoords_sigma_pow, hturn]
    change g (shift (χ ∘ w) ((n+1-i.val : ℕ) : Fin (n+1))) * _ = _
    rw [hi, Equiv.neg_apply]

end FreeFlags.Flag
