-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.KFunctor
public import FreeFlags.QuotientIso

@[expose] public section

noncomputable section
namespace FreeFlags

variable {R : Type} [CommRing R]

/-- A surjective chain map whose kernel has a primitive for every cycle. -/
private def HasReduction (A B : Differential R) : Prop :=
  ∃ f : A.M →ₗ[R] B.M, (∀ a, B.d (f a) = f (A.d a)) ∧ Function.Surjective f ∧
    ∀ a, f a = 0 → A.d a = 0 → ∃ u, f u = 0 ∧ A.d u = a

private theorem HasReduction.cone {A B : Differential R} (h : HasReduction A B) (x : R) :
    HasReduction (A.cone x) (B.cone x) := by
  obtain ⟨f, hf, hs, hk⟩ := h
  refine ⟨f.prodMap f, ?_, hs.prodMap hs, ?_⟩
  · rintro ⟨a, b⟩
    change (B.d (f a) + x • f b, -B.d (f b)) = (f (A.d a + x • b), f (-A.d b))
    rw [hf, hf, map_add, map_smul, map_neg]
  · rintro ⟨a, b⟩ hker hd
    change (f a, f b) = (0, 0) at hker
    change (A.d a + x • b, -A.d b) = (0, 0) at hd
    obtain ⟨ha, hb⟩ := Prod.mk.inj hker
    obtain ⟨hda, hdb⟩ := Prod.mk.inj hd
    -- Lift the second coordinate first, then correct the first by its cone term.
    obtain ⟨v, hv, hdv⟩ := hk b hb (neg_eq_zero.mp hdb)
    obtain ⟨u, hu, hdu⟩ := hk (a + x • v)
      (by rw [map_add, map_smul, ha, hv, smul_zero, add_zero])
      (by rw [map_add, map_smul, hdv, hda])
    refine ⟨(u, -v), ?_, ?_⟩
    · change (f u, f (-v)) = (0, 0)
      rw [hu, map_neg, hv, neg_zero]
    · change (A.d u + x • (-v), -A.d (-v)) = (a, b)
      rw [hdu, smul_neg, add_neg_cancel_right, map_neg, neg_neg, hdv]

variable [IsDomain R]

/-- Projection onto the first coordinate modulo z reduces the innermost cone. -/
private theorem reduce_singleton (z : R) (hz : z ≠ 0) :
    HasReduction (koszulOn R R [z]) (koszulOn R (R ⧸ Ideal.span {z}) []) := by
  let I : Ideal R := Ideal.span {z}
  refine ⟨I.mkQ.comp (LinearMap.fst R R R), ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    change R at b
    change 0 = I.mkQ (0 + z * b)
    rw [zero_add, eq_comm, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right z b)
  · intro y
    obtain ⟨a, rfl⟩ := I.mkQ_surjective y
    exact ⟨(a, 0), rfl⟩
  · rintro ⟨a, b⟩ ha hd
    change R at a b
    change I.mkQ a = 0 at ha
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at ha
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    change (0 + z * b, -(0 : R)) = (0, 0) at hd
    have hb : 0 + z * b = 0 := congrArg Prod.fst hd
    rw [zero_add] at hb
    refine ⟨(0, u), map_zero I.mkQ, ?_⟩
    change (0 + z * u, -(0 : R)) = (z * u, b)
    rw [zero_add, neg_zero, (mul_eq_zero.mp hb).resolve_left hz]

/-- Removing the final nonzero element and reducing coefficients by it preserves
the length of Koszul homology. -/
theorem koszul_reduce_last_eq (xs : List R) (z : R) (hz : z ≠ 0) :
    (koszulOn R R (xs ++ [z])).len = (koszulOn R (R ⧸ Ideal.span {z}) xs).len := by
  have h : HasReduction (koszulOn R R (xs ++ [z])) (koszulOn R (R ⧸ Ideal.span {z}) xs) := by
    induction xs with
    | nil => exact reduce_singleton z hz
    | cons x xs ih => exact ih.cone x
  obtain ⟨f, hf, hs, hk⟩ := h
  exact (LinearEquiv.ofBijective (homMap f hf)
    (homMap_bijective_of_surjective f hf hs hk)).length_eq

theorem koszul_reduce_last (xs : List R) (z : R) (hz : z ≠ 0) :
    (koszulOn R R (xs ++ [z])).len ≤ (koszulOn R (R ⧸ Ideal.span {z}) xs).len :=
  (koszul_reduce_last_eq xs z hz).le

end FreeFlags
