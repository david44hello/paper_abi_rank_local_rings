-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Cell
public import FreeFlags.Rescale

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private def shiftRight {n : ℕ} : (Fin n → M) →ₗ[R] (Fin (n+1) → M) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; cases i using Fin.cases <;> simp
  map_smul' c x := by ext i; cases i using Fin.cases <;> simp

/-- A differential that is triangular by cells, with diagonal a unit
multiple of a fixed differential on the other factor. -/
def ByCells {n : ℕ} (D : (Fin n → M) →ₗ[R] (Fin n → M)) (d : M →ₗ[R] M)
    (u : Fin n → Rˣ) : Prop :=
  ∀ (i : Fin n) (x : Fin n → M), (∀ j, i < j → x j = 0) →
    D x i = (u i : R) • d (x i)

/-- The cell estimate, including infinite lengths. -/
theorem length_by_cells {n : ℕ} (D : (Fin n → M) →ₗ[R] (Fin n → M)) (d : M →ₗ[R] M)
    (u : Fin n → Rˣ) (hs : ∀ x, D (D x) = 0) (_hd : ∀ x, d (d x) = 0)
    (ht : ByCells D d u) :
    Module.length R (Hom D) ≤ (n : ℕ∞) * Module.length R (Hom d) := by
  induction n with
  | zero =>
    rw [Module.length_eq_zero]
    exact bot_le
  | succ n ih =>
    let i : M →ₗ[R] (Fin (n+1) → M) := LinearMap.single R (fun _ : Fin (n+1) => M) 0
    let j : (Fin (n+1) → M) →ₗ[R] (Fin n → M) := LinearMap.pi fun k => LinearMap.proj k.succ
    let s : (Fin n → M) →ₗ[R] (Fin (n+1) → M) := shiftRight
    let a := (u 0 : R) • d
    let c := j.comp (D.comp s)
    have hi : Function.Injective i := by
      intro x y hxy
      simpa [i] using congrFun hxy 0
    have hjs (x : Fin n → M) : j (s x) = x := by
      ext k
      change (Fin.cons (α := fun _ : Fin (n+1) => M) 0 x) k.succ = x k
      simp
    have hj : Function.Surjective j := fun x => ⟨_, hjs x⟩
    have hji (x : M) : j (i x) = 0 := by
      ext k
      change i x k.succ = 0
      simp [i]
    have hex : Function.Exact i j := by
      intro x
      constructor
      · intro hx
        refine ⟨x 0, ?_⟩
        ext k
        cases k using Fin.cases with
        | zero => simp [i]
        | succ k =>
          have hk : x k.succ = 0 := congrFun hx k
          simp [i, hk]
      · rintro ⟨y, rfl⟩
        exact hji y
    have hia (x : M) : D (i x) = i (a x) := by
      ext k
      rw [ht k (i x) (by
        intro t ht'
        have hne : t ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le k) ht')
        simp [i, Pi.single_eq_of_ne hne])]
      cases k using Fin.cases <;> simp [i, a]
    have hjD (x : Fin (n+1) → M) : c (j x) = j (D x) := by
      obtain ⟨y, hy⟩ := (hex (s (j x) - x)).mp (by rw [map_sub, hjs, sub_self])
      have haux := congrArg (fun z => j (D z)) hy
      change j (D (s (j x))) = j (D x)
      rw [hia, hji, map_sub, map_sub] at haux
      exact sub_eq_zero.mp haux.symm
    have hc : ∀ x, c (c x) = 0 := by
      intro x
      obtain ⟨y, rfl⟩ := hj x
      rw [hjD, hjD, hs, map_zero]
    have ha : ∀ x, a (a x) = 0 := by
      intro x
      apply hi
      rw [← hia, ← hia, hs, map_zero]
    have htail : ByCells c d (fun k => u k.succ) := by
      intro k x hx
      change D (s x) k.succ = _
      rw [ht k.succ (s x) (by
        intro l hl
        cases l using Fin.cases with
        | zero => exact False.elim (not_lt.mpr (Fin.zero_le _) hl)
        | succ l => exact (congrFun (hjs x) l).trans (hx l (Fin.succ_lt_succ_iff.mp hl)))]
      rw [show s x k.succ = x k from congrFun (hjs x) k]
    have ht' := ih c (fun k => u k.succ) hc htail
    have hstep := hom_length_subadditive a D c ha hs hc i j hi hj hex hia hjD
    obtain ⟨e⟩ := hom_rescale d (u 0 : R) (u 0).isUnit
    apply hstep.trans
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    exact add_le_add ht' e.length_eq.le

/-- In the tensor differential the off-diagonal entries come from the
strictly triangular flag differential. The diagonal signs are units. -/
theorem tensor_length {n : ℕ} (D : (Fin n → M) →ₗ[R] (Fin n → M)) (d : M →ₗ[R] M)
    (u : Fin n → Rˣ) (A : Matrix (Fin n) (Fin n) R)
    (ht : ∀ i j, A i j ≠ 0 → i < j)
    (hs : ∀ x, D (D x) = 0) (hd : ∀ x, d (d x) = 0)
    (hf : ∀ x i, D x i = (∑ j, A i j • x j) + (u i : R) • d (x i)) :
    Module.length R (Hom D) ≤ (n : ℕ∞) * Module.length R (Hom d) := by
  apply length_by_cells D d u hs hd
  intro i x hx
  rw [hf, Finset.sum_eq_zero, zero_add]
  intro j _
  by_cases he : A i j = 0
  · rw [he, zero_smul]
  · rw [hx _ (ht _ _ he), smul_zero]

end FreeFlags
