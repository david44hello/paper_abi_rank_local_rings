-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Powers

@[expose] public section

noncomputable section
namespace FreeFlags
namespace Differential

variable {R : Type} [CommRing R] (Z : Differential R)

/-- The inclusion into the first summand of the cone has kernel on homology
equal to the image of multiplication by the cone parameter. -/
private theorem cone_hom_kernel (z : R) :
    ∃ f : Hom Z.d →ₗ[R] Hom (Z.cone z).d,
      LinearMap.ker f = LinearMap.range (z • (LinearMap.id : Module.End R (Hom Z.d))) := by
  let i : Z.M →ₗ[R] (Z.cone z).M := LinearMap.inl R Z.M Z.M
  have hi (a : Z.M) : (Z.cone z).d (i a) = i (Z.d a) := by
    change (Z.d a + z • (0 : Z.M), -Z.d 0) = (Z.d a, 0)
    simp
  let f := homMap i hi
  have hf (x : LinearMap.ker Z.d) : f (Z.boundaries.mkQ x) =
      (Z.cone z).boundaries.mkQ ⟨i x.val, by
        rw [LinearMap.mem_ker, hi, LinearMap.mem_ker.mp x.property, map_zero]⟩ := rfl
  refine ⟨f, ?_⟩
  ext u
  obtain ⟨x, rfl⟩ := Z.boundaries.mkQ_surjective u
  rw [LinearMap.mem_ker, hf, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  change (∃ w : Z.M × Z.M, (Z.d w.1 + z • w.2, -Z.d w.2) = (x.val, 0)) ↔ _
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    let v : LinearMap.ker Z.d := ⟨b, neg_eq_zero.mp hb⟩
    refine ⟨Z.boundaries.mkQ v, ?_⟩
    change z • Z.boundaries.mkQ v = Z.boundaries.mkQ x
    rw [← map_smul]
    symm
    apply (Submodule.Quotient.eq Z.boundaries).mpr
    change x.val - z • b ∈ LinearMap.range Z.d
    exact ⟨a, eq_sub_iff_add_eq.mpr ha⟩
  · rintro ⟨u, hu⟩
    obtain ⟨b, rfl⟩ := Z.boundaries.mkQ_surjective u
    change z • Z.boundaries.mkQ b = Z.boundaries.mkQ x at hu
    rw [← map_smul] at hu
    obtain ⟨a, ha⟩ := (Submodule.Quotient.eq Z.boundaries).mp hu.symm
    change Z.d a = x.val - z • b.val at ha
    refine ⟨(a, b.val), ?_⟩
    exact Prod.ext (eq_sub_iff_add_eq.mp ha) (neg_eq_zero.mpr (LinearMap.mem_ker.mp b.property))

private theorem coker_le_cone (z : R) :
    Module.length R (Hom Z.d ⧸ LinearMap.range (z • (LinearMap.id : Module.End R (Hom Z.d)))) ≤
      (Z.cone z).len := by
  obtain ⟨f, hf⟩ := Z.cone_hom_kernel z
  rw [← hf, f.quotKerEquivRange.length_eq]
  exact Module.length_le_of_injective f.range.subtype f.range.subtype_injective

private theorem len_le_cone_of_kill (y : R) (hy : ∀ x : Hom Z.d, y • x = 0) :
    Z.len ≤ (Z.cone y).len := by
  obtain ⟨f, hf⟩ := Z.cone_hom_kernel y
  have hz : y • (LinearMap.id : Module.End R (Hom Z.d)) = 0 := LinearMap.ext hy
  apply Module.length_le_of_injective f
  rw [← LinearMap.ker_eq_bot, hf, hz, LinearMap.range_zero]

private theorem kill_hom_iff (y : R) :
    (∀ x : Hom Z.d, y • x = 0) ↔
      ∀ a : Z.M, Z.d a = 0 → ∃ b, Z.d b = y • a := by
  have h (x : LinearMap.ker Z.d) :
      y • Z.boundaries.mkQ x = 0 ↔ y • x.val ∈ LinearMap.range Z.d := by
    rw [← map_smul, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    rfl
  constructor
  · intro hy a ha
    exact (h ⟨a, ha⟩).mp (hy _)
  · intro hy u
    obtain ⟨x, rfl⟩ := Z.boundaries.mkQ_surjective u
    exact (h x).mpr (hy x.val x.property)

/-- One multiplication clears the second component modulo boundaries.
The second multiplication clears the remaining cycle in the first summand. -/
private theorem sq_kills_cone (z y : R) (hy : ∀ x : Hom Z.d, y • x = 0) :
    ∀ x : Hom (Z.cone z).d, y ^ 2 • x = 0 := by
  rw [kill_hom_iff] at hy ⊢
  intro w hw
  change Z.M × Z.M at w
  obtain ⟨a, b⟩ := w
  change (Z.d a + z • b, -Z.d b) = (0, 0) at hw
  obtain ⟨ha, hb⟩ := Prod.mk.inj hw
  obtain ⟨c, hc⟩ := hy b (neg_eq_zero.mp hb)
  have hcycle : Z.d (y • a + z • c) = 0 := by
    rw [map_add, map_smul, map_smul, hc, smul_comm z y, ← smul_add, ha, smul_zero]
  obtain ⟨e, he⟩ := hy _ hcycle
  refine ⟨(e, -(y • c)), ?_⟩
  change (Z.d e + z • (-(y • c)), -Z.d (-(y • c))) = (y ^ 2 • a, y ^ 2 • b)
  rw [he, smul_add, smul_neg, smul_comm z y, add_neg_cancel_right, map_neg, neg_neg,
    map_smul, hc, pow_two, mul_smul, mul_smul]

/-- Each cone doubles a sufficient annihilating exponent. -/
private theorem pow_kills_koszul (y : R) (hy : ∀ x : Hom Z.d, y • x = 0)
    (ys : List R) (n : ℕ) (hn : ys.length ≤ n) :
    ∀ x : Hom (Z.koszul ys).d, y ^ (2 ^ n : ℕ) • x = 0 := by
  induction n generalizing ys with
  | zero =>
    have hys : ys = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst ys
    rw [koszul, pow_zero, pow_one]
    exact hy
  | succ n ih =>
    rw [pow_succ, pow_mul]
    cases ys with
    | nil =>
      intro x
      rw [pow_two, mul_smul, ih [] (by simp) x, smul_zero]
    | cons a ys =>
      rw [koszul]
      exact (Z.koszul ys).sq_kills_cone a _ (ih ys (Nat.le_of_succ_le_succ hn))

private theorem coker_le_koszul_pow (z : R) (xs : List R)
    (hs : ∀ y ∈ xs, ∀ x : Hom Z.d, y • x = 0) (n : ℕ) (hn : xs.length ≤ n) :
    Module.length R (Hom Z.d ⧸ LinearMap.range (z • (LinearMap.id : Module.End R (Hom Z.d)))) ≤
      (Z.koszul ((xs.map (fun y => y ^ (2 ^ n : ℕ))) ++ [z])).len := by
  induction xs with
  | nil => exact Z.coker_le_cone z
  | cons y xs ih =>
    rw [List.map_cons, List.cons_append, koszul]
    refine (ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
      ((Nat.le_succ _).trans hn)).trans ?_
    apply len_le_cone_of_kill
    apply Z.pow_kills_koszul y (hs y (List.mem_cons_self ..))
    simpa using hn

/-- Start with the cone of z and then add powered homology annihilators.
The initial cokernel embeds in the homology at every stage. -/
theorem coker_le_koszul (z : R) (xs : List R)
    (hs : ∀ y ∈ xs, ∀ x : Hom Z.d, y • x = 0) :
    Module.length R (Hom Z.d ⧸ LinearMap.range (z • (LinearMap.id : Module.End R (Hom Z.d)))) ≤
      (Z.koszul ((xs.map (fun y => y ^ (2 ^ (xs.length + 1) : ℕ))) ++ [z])).len :=
  Z.coker_le_koszul_pow z xs hs _ (Nat.le_succ _)

end Differential
end FreeFlags
