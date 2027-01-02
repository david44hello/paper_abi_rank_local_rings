-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Direct
public import FreeFlags.Graph

@[expose] public section

noncomputable section
open scoped Matrix
namespace FreeFlags

open _root_.FreeFlags.Flag

variable {R : Type} [CommRing R] {p n : ℕ}

private theorem flag_eq_of_D_degree {P Q : Flag R p n}
    (hd : P.D = Q.D) (hg : P.degree = Q.degree) : P = Q := by
  cases P
  cases Q
  congr

/-- The last column is a cycle in the prefix. Shifting its source by one
recovers the degree of the last cell in the cone. -/
private theorem as_point_cone (V : Flag R p (n + 1)) :
    ∃ (j : ZMod (period p)) (U : Flag R p n) (w : Morphism (point R p j) U),
      V = w.cone := by
  let U := V.prefix n (Nat.le_succ n)
  let j := V.degree (Fin.last n) - 1
  have hlast (t : Fin (n + 1)) : V.D (Fin.last n) t = 0 := by
    by_contra h
    exact Fin.ne_last_of_lt (V.lowers _ _ h) rfl
  let w : Morphism (point R p j) U := {
    matrix := Matrix.of fun i _ => V.D i.castSucc (Fin.last n)
    graded := fun i _ h => V.graded i.castSucc (Fin.last n) h
    chain := by
      rw [show (point R p j).D = 0 from rfl, Matrix.mul_zero]
      ext i t
      have h := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R =>
        M i.castSucc (Fin.last n)) V.square
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, hlast, mul_zero, add_zero,
        Matrix.zero_apply] at h
      rw [Matrix.mul_apply]
      exact h.symm }
  refine ⟨j, U, w, flag_eq_of_D_degree ?_ ?_⟩
  · ext i t
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective t
    change V.D _ _ = w.coneMatrix (finSumFinEquiv.symm (finSumFinEquiv i))
      (finSumFinEquiv.symm (finSumFinEquiv t))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases t with t | t
    · rfl
    · rw [Subsingleton.elim t 0]
      rfl
    · rw [Subsingleton.elim i 0]
      exact hlast _
    · rw [Subsingleton.elim i 0]
      change V.D (Fin.last n) _ = -(0 : R)
      rw [hlast, neg_zero]
  · funext i
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    change V.degree _ = Sum.elim U.degree (fun _ => j + 1)
      (finSumFinEquiv.symm (finSumFinEquiv i))
    rw [Equiv.symm_apply_apply]
    rcases i with i | i
    · rfl
    · rw [Subsingleton.elim i 0]
      exact (sub_add_cancel (V.degree (Fin.last n)) 1).symm

/-- The graph section takes a class in the target of the arrow back to
the graph. On functor homology it is inverse to the graph retraction. -/
private theorem cone_inclusion_exact {b : ℕ} {P : Flag R p b} {U : Flag R p n}
    (w : Morphism P U) :
    ∃ i : Morphism U w.cone, (∀ y, i.matrix *ᵥ y = Fin.append y 0) ∧
      ∀ F : FlagFunctor R p, F.ExactH → F.Inverts →
        Function.Exact (F.induced w) (F.induced i) := by
  obtain ⟨G, a, d, r, s, had, hra, hrs, hi, hr⟩ := w.graph_factorization_section
  refine ⟨d.comp s, hi, ?_⟩
  intro F he hv
  have hex := he a d had
  have hleft : Function.LeftInverse (F.induced r) (F.induced s) := by
    intro x
    change ((F.induced r).comp (F.induced s)) x = x
    rw [← F.induced_comp, hrs, F.induced_id, LinearMap.id_apply]
  have hw : F.induced w = (F.induced r).comp (F.induced a) := by
    rw [← F.induced_comp, hra]
  rw [F.induced_comp, hw]
  intro x
  simp only [LinearMap.comp_apply]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hex _).mp hx
    exact ⟨y, (congrArg (F.induced r) hy).trans (hleft x)⟩
  · rintro ⟨y, rfl⟩
    apply (hex _).mpr
    exact ⟨y, (hv r hr).1 (hleft _).symm⟩

private def cycleClass (P : Flag R p n) (x : Fin n → R) (hx : P.D *ᵥ x = 0) :
    homology P.D :=
  Submodule.Quotient.mk (⟨x, hx⟩ : LinearMap.ker P.D.mulVecLin)

private theorem exists_cycle (P : Flag R p n) (a : homology P.D) :
    ∃ (x : Fin n → R) (hx : P.D *ᵥ x = 0), cycleClass P x hx = a := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := P.total.boundaries.mkQ_surjective a
  exact ⟨x, hx, rfl⟩

private theorem cycleClass_zero_iff {P : Flag R p n} {x : Fin n → R} {hx : P.D *ᵥ x = 0} :
    cycleClass P x hx = 0 ↔ ∃ y, P.D *ᵥ y = x := by
  rw [cycleClass, Submodule.Quotient.mk_eq_zero]
  rfl

private theorem onH_cycleClass {b : ℕ} {P : Flag R p b} {Q : Flag R p n}
    (f : Morphism P Q) (x : Fin b → R) (hx : P.D *ᵥ x = 0) :
    f.onH (cycleClass P x hx) = cycleClass Q (f.matrix *ᵥ x) (by
      rw [Matrix.mulVec_mulVec, ← f.chain, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]) :=
  rfl

variable {j : ZMod (period p)} {U : Flag R p n} (w : Morphism (point R p j) U)

omit [CommRing R] in
private theorem split_last (v : Fin (n + 1) → R) :
    ∃ (y : Fin n → R) (z : Fin 1 → R), v = Fin.append y z :=
  ⟨_, _, Fin.append_castAdd_natAdd.symm⟩

/-- Projection to the shifted point in the cone. -/
private theorem cone_projection (w : Morphism (point R p j) U) :
    ∃ q : Morphism w.cone (point R p (j + 1)),
      ∀ (y : Fin n → R) (z : Fin 1 → R), q.matrix *ᵥ Fin.append y z = z := by
  let A : Matrix (Fin 1) (Fin (n + 1)) R :=
    Matrix.of fun _ => Fin.append (0 : Fin n → R) (fun _ : Fin 1 => 1)
  have hA (y : Fin n → R) (z : Fin 1 → R) : A *ᵥ Fin.append y z = z := by
    funext i
    rw [Subsingleton.elim i 0, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]
    simp [A]
  refine ⟨⟨A, ?_, ?_⟩, hA⟩
  · intro i t h
    cases t using Fin.addCases <;> simp [A, Morphism.cone, point] at h ⊢
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨y, z, rfl⟩ := split_last v
    rw [← Matrix.mulVec_mulVec, w.coneD_append, hA]
    simp [point]

private theorem cone_exact_onH (i : Morphism U w.cone)
    (hi : ∀ y, i.matrix *ᵥ y = Fin.append y 0)
    (q : Morphism w.cone (point R p (j + 1)))
    (hq : ∀ (y : Fin n → R) (z : Fin 1 → R), q.matrix *ᵥ Fin.append y z = z) :
    Function.Exact i.onH q.onH := by
  intro a
  constructor
  · intro ha
    obtain ⟨v, hv, rfl⟩ := exists_cycle _ a
    obtain ⟨y, z, rfl⟩ := split_last v
    rw [onH_cycleClass, cycleClass_zero_iff, hq] at ha
    obtain ⟨u, hu⟩ := ha
    have hz : z = 0 := by simpa [point] using hu.symm
    clear hu
    subst z
    have hy : U.D *ᵥ y = 0 := by
      rw [w.coneD_append] at hv
      funext k
      simpa using congrFun hv (Fin.castAdd 1 k)
    refine ⟨cycleClass U y hy, ?_⟩
    rw [onH_cycleClass]
    congr 1
    exact hi y
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy, rfl⟩ := exists_cycle _ a
    rw [onH_cycleClass, onH_cycleClass, cycleClass_zero_iff, hi, hq]
    exact ⟨0, Matrix.mulVec_zero _⟩

/-- Attach the final cell along the last differential column of the flag.
Exactness on the graph gives functor exactness at the prefix. -/
theorem attach_arrow (V : Flag R p (n + 1)) :
    ∃ (j k : ZMod (period p)) (U : Flag R p n) (w : Morphism (point R p j) U)
      (i : Morphism U V) (q : Morphism V (point R p k)),
      Function.Exact i.onH q.onH ∧ (∀ x, i.onH (w.onH x) = 0) ∧
      ∀ F : FlagFunctor R p, F.ExactH → F.Inverts →
        Function.Exact (F.induced w) (F.induced i) := by
  obtain ⟨j, U, w, rfl⟩ := as_point_cone V
  obtain ⟨i, hi, he⟩ := cone_inclusion_exact w
  obtain ⟨q, hq⟩ := cone_projection w
  refine ⟨j, j + 1, U, w, i, q, cone_exact_onH w i hi q hq, ?_, he⟩
  intro a
  obtain ⟨x, hx, rfl⟩ := exists_cycle _ a
  rw [onH_cycleClass, onH_cycleClass, cycleClass_zero_iff, hi]
  exact ⟨Fin.append 0 x, by simp [w.coneD_append, hx]⟩

/-- Shift the prefix up one degree and reverse the sign of its differential. -/
private def shiftFlag (U : Flag R p n) : Flag R p n where
  D := -U.D
  degree a := U.degree a + 1
  square := by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, U.square]
  lowers a b h := U.lowers a b (neg_ne_zero.mp h)
  graded a b h := by
    rw [U.graded a b (neg_ne_zero.mp h), sub_add_cancel, add_sub_cancel_right]

private def shiftArrow (w : Morphism (point R p j) U) :
    Morphism (point R p (j + 1)) (shiftFlag U) where
  matrix := w.matrix
  graded a b h := congrArg (· + 1) (w.graded a b h)
  chain := by
    change w.matrix * (0 : Matrix (Fin 1) (Fin 1) R) = -U.D * w.matrix
    rw [Matrix.neg_mul, ← w.chain]
    simp [point]

/-- A lift of the last coordinate is a cycle exactly when the prefix
coordinate witnesses that the shifted column is a boundary. -/
private theorem cone_cycle_iff (y : Fin n → R) (z : Fin 1 → R) :
    w.cone.D *ᵥ Fin.append y z = 0 ↔
      (shiftFlag U).D *ᵥ y = (shiftArrow w).matrix *ᵥ z := by
  rw [w.coneD_append, show (point R p j).D = 0 from rfl, Matrix.zero_mulVec, neg_zero]
  change _ ↔ (-U.D) *ᵥ y = w.matrix *ᵥ z
  rw [Matrix.neg_mulVec]
  constructor
  · intro h
    have hsum : U.D *ᵥ y + w.matrix *ᵥ z = 0 := by
      funext a
      simpa only [Fin.append_left, Pi.zero_apply] using congrFun h (Fin.castAdd 1 a)
    exact (eq_neg_of_add_eq_zero_right hsum).symm
  · intro h
    rw [← h, add_neg_cancel]
    funext a
    cases a using Fin.addCases <;> simp

private theorem rotate_exact_onH (q : Morphism w.cone (point R p (j + 1)))
    (hq : ∀ (y : Fin n → R) (z : Fin 1 → R), q.matrix *ᵥ Fin.append y z = z) :
    Function.Exact q.onH (shiftArrow w).onH := by
  intro a
  constructor
  · intro ha
    obtain ⟨z, hz, rfl⟩ := exists_cycle _ a
    rw [onH_cycleClass, cycleClass_zero_iff] at ha
    obtain ⟨y, hy⟩ := ha
    refine ⟨cycleClass _ _ ((cone_cycle_iff w y z).mpr hy), ?_⟩
    rw [onH_cycleClass]
    congr 1
    exact hq y z
  · rintro ⟨a, rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_cycle _ a
    obtain ⟨y, z, rfl⟩ := split_last v
    rw [onH_cycleClass, onH_cycleClass, cycleClass_zero_iff, hq]
    exact ⟨y, (cone_cycle_iff w y z).mp hv⟩

/-- Rotate the last attachment. The shifted column is the connecting map,
and its composite with the quotient is homotopic to zero. -/
theorem rotate_arrow (V : Flag R p (n + 1)) :
    ∃ (k : ZMod (period p)) (U W : Flag R p n) (i : Morphism U V)
      (q : Morphism V (point R p k)) (t : Morphism (point R p k) W),
      Function.Exact q.onH t.onH ∧
      ∀ F : FlagFunctor R p, F.ExactOnCells → F.KillsDisks → F.ExactH → F.Inverts →
        Function.Exact (F.induced i) (F.induced q) ∧
          ∀ x, F.induced t (F.induced q x) = 0 := by
  obtain ⟨j, U, w, rfl⟩ := as_point_cone V
  obtain ⟨i, hi, _⟩ := cone_inclusion_exact w
  obtain ⟨q, hq⟩ := cone_projection w
  obtain ⟨had, H, hH, hdeg⟩ := w.cone_splitting i q hi hq
  let t := shiftArrow w
  refine ⟨j + 1, U, shiftFlag U, i, q, t, rotate_exact_onH w q hq, ?_⟩
  intro F hc hd he _
  have hex := he i q had
  refine ⟨hex, ?_⟩
  -- Factor the zero map through the exact pair so its image vanishes
  -- without any assumption on the functor's action on scalars.
  let e : Morphism w.cone U := {
    matrix := 0
    graded := by simp
    chain := by simp }
  have hom : F.induced (t.comp q) = F.induced (t.comp (q.comp (i.comp e))) := by
    apply F.homotopy hc hd _ _ H
    · simp only [Morphism.comp_matrix, show e.matrix = 0 from rfl, Matrix.mul_zero, sub_zero]
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      obtain ⟨y, z, rfl⟩ := split_last v
      rw [← Matrix.mulVec_mulVec, hq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hH, w.coneD_append, hH]
      change w.matrix *ᵥ z = (-U.D) *ᵥ y + (U.D *ᵥ y + w.matrix *ᵥ z)
      rw [Matrix.neg_mulVec, neg_add_cancel_left]
    · intro a d h
      exact congrArg (· + 1) (hdeg a d h)
  have hzero (y) : F.induced q (F.induced i y) = 0 := (hex _).mpr ⟨y, rfl⟩
  intro x
  change ((F.induced t).comp (F.induced q)) x = 0
  rw [← F.induced_comp, hom]
  simp only [F.induced_comp, LinearMap.comp_apply, hzero, map_zero]

end FreeFlags
