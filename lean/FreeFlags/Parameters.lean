-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.RingTheory.Ideal.Operations

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

theorem parameters_power {R : Type*} [CommRing R] {d n C q : ℕ} (x : Fin d → R) (hd : 0 < d)
    (I : Ideal R) (h : I ^ C ≤ Ideal.span (Set.range x)) (_hn : 0 < n)
    (hsize : C * (d * n) ≤ q) :
    I ^ q ≤ Ideal.span (Set.range (fun i => x i ^ n)) := by
  have hmul_left : ∀ A B : Ideal R, A * B ≤ A := fun A B =>
    Submodule.mul_le.mpr fun a ha b _ => by
      rw [mul_comm]
      exact A.mul_mem_left b ha
  have hmul_right : ∀ A B : Ideal R, A * B ≤ B := fun A B =>
    Submodule.mul_le.mpr fun a _ b hb => B.mul_mem_left a hb
  have hpow_anti : ∀ {A : Ideal R} {a b : ℕ}, a ≤ b → A ^ b ≤ A ^ a := by
    intro A a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add]
    exact hmul_left (A ^ a) (A ^ k)
  have hpow_mono : ∀ {A B : Ideal R} (k : ℕ), A ≤ B → A ^ k ≤ B ^ k := by
    intro A B k hAB
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul (ih ha) (hAB hb)
  have hadd : ∀ A B : Ideal R, A + B = A ⊔ B := by
    intro A B
    rw [Submodule.add_eq_sup]
  have hspan_union : ∀ s t : Set R, Ideal.span (s ∪ t) = Ideal.span s ⊔ Ideal.span t := fun s t =>
    le_antisymm
      (Ideal.span_le.mpr (Set.union_subset
        (fun _ hx => (le_sup_left : Ideal.span s ≤ Ideal.span s ⊔ Ideal.span t) (Ideal.subset_span hx))
        (fun _ hx => (le_sup_right : Ideal.span t ≤ Ideal.span s ⊔ Ideal.span t) (Ideal.subset_span hx))))
      (sup_le (Ideal.span_mono Set.subset_union_left) (Ideal.span_mono Set.subset_union_right))
  have hspan_single : ∀ (a : R) (k : ℕ), Ideal.span {a} ^ k ≤ Ideal.span {a ^ k} := by
    intro a k
    induction k with
    | zero =>
      intro r _
      rw [pow_zero]
      exact Ideal.mem_span_singleton.mpr (one_dvd r)
    | succ k ih =>
      rw [pow_succ]
      refine Submodule.mul_le.mpr fun u hu v hv => ?_
      rcases Ideal.mem_span_singleton.mp (ih hu) with ⟨r, rfl⟩
      rcases Ideal.mem_span_singleton.mp hv with ⟨s, rfl⟩
      exact Ideal.mem_span_singleton.mpr ⟨r * s, by ring⟩
  have hsum_le : ∀ (s : Finset ℕ) (f : ℕ → Ideal R) (T : Ideal R),
      (∀ m ∈ s, f m ≤ T) → s.sum f ≤ T := by
    intro s f T
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, Submodule.zero_eq_bot]
      exact bot_le
    | @insert a s ha ih =>
      intro hf
      rw [Finset.sum_insert ha, Submodule.add_eq_sup]
      exact sup_le (hf a (Finset.mem_insert_self a s))
        (ih fun m hm => hf m (Finset.mem_insert_of_mem hm))
  have hspan_pow : ∀ (k : ℕ) (y : Fin (k + 1) → R),
      Ideal.span (Set.range y) ^ ((k + 1) * n) ≤
        Ideal.span (Set.range (fun i => y i ^ n)) := by
    intro k
    induction k with
    | zero =>
      intro y
      have hrange_one : ∀ (f : Fin 1 → R), Set.range f = {f 0} := by
        intro f
        ext r
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          rw [Fin.eq_zero i]
        · rintro rfl
          exact ⟨0, rfl⟩
      rw [hrange_one y, hrange_one (fun i => y i ^ n), zero_add, one_mul]
      exact hspan_single (y 0) n
    | succ k ih =>
      intro y
      have hrange_split : ∀ (f : Fin (k + 1 + 1) → R),
          Set.range f = {f 0} ∪ Set.range (fun j : Fin (k + 1) => f j.succ) := by
        intro f
        ext r
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hi : i.val = 0
          · left
            have hi0 : i = 0 := Fin.ext (by simp [hi])
            rw [hi0]
          · right
            refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
            congr 1
            apply Fin.ext
            simp only [Fin.val_succ]
            omega
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      rw [hrange_split y, hrange_split (fun i => y i ^ n), hspan_union, hspan_union]
      rw [← hadd (Ideal.span {y 0}), add_pow]
      refine hsum_le _ _ _ fun m _ => ?_
      refine (hmul_left _ _).trans ?_
      by_cases hm : n ≤ m
      · exact (hmul_left _ _).trans
          ((hpow_anti hm).trans
            ((hspan_single (y 0) n).trans le_sup_left))
      · have hsub : (k + 1) * n ≤ (k + 1 + 1) * n - m := by
          have hmul : (k + 1 + 1) * n = (k + 1) * n + n := by ring
          rw [hmul]
          omega
        exact (hmul_right _ _).trans
          ((hpow_anti hsub).trans
            ((ih (fun j => y j.succ)).trans le_sup_right))
  cases d with
  | zero => exact absurd hd (Nat.lt_irrefl 0)
  | succ d =>
    calc
      I ^ q ≤ I ^ (C * ((d + 1) * n)) := hpow_anti hsize
      _ = (I ^ C) ^ ((d + 1) * n) := pow_mul I C ((d + 1) * n)
      _ ≤ Ideal.span (Set.range x) ^ ((d + 1) * n) := hpow_mono ((d + 1) * n) h
      _ ≤ Ideal.span (Set.range (fun i => x i ^ n)) := hspan_pow d x

end FreeFlags
