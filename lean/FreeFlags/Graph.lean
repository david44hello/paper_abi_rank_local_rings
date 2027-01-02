-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.ConeInverse
public import FreeFlags.Split

@[expose] public section

noncomputable section
open scoped Matrix
namespace FreeFlags.Flag.Morphism

variable {R : Type} [CommRing R] {p a b c : ℕ}

/- Work with the same cell order as the cone, using Fin.append for vectors. -/
private def rows (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin c) R) :
    Matrix (Fin (a + b)) (Fin c) R :=
  Matrix.of fun i j => Fin.append (fun k => A k j) (fun k => B k j) i

private def cols (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin a) (Fin c) R) :
    Matrix (Fin a) (Fin (b + c)) R :=
  Matrix.of fun i => Fin.append (A i) (B i)

private theorem rows_mulVec (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin c) R)
    (x : Fin c → R) :
    rows A B *ᵥ x = Fin.append (A *ᵥ x) (B *ᵥ x) := by
  funext i
  cases i using Fin.addCases <;> simp [rows, Matrix.mulVec_apply_eq_sum]

private theorem cols_mulVec (A : Matrix (Fin a) (Fin b) R) (B : Matrix (Fin a) (Fin c) R)
    (x : Fin b → R) (y : Fin c → R) :
    cols A B *ᵥ Fin.append x y = A *ᵥ x + B *ᵥ y := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]
  simp [cols, Matrix.mulVec_apply_eq_sum]

private theorem splitVec {α : Type*} (v : Fin (b + c) → α) :
    ∃ x y, v = Fin.append x y :=
  ⟨_, _, Fin.append_castAdd_natAdd.symm⟩

private theorem append_zero :
    Fin.append (0 : Fin b → R) (0 : Fin c → R) = 0 := by
  funext i
  cases i using Fin.addCases <;> simp

variable {P : Flag R p b} {Q : Flag R p c} (f : Morphism P Q)

theorem coneD_append (y : Fin c → R) (z : Fin b → R) :
    f.cone.D *ᵥ Fin.append y z =
      Fin.append (Q.D *ᵥ y + f.matrix *ᵥ z) (-(P.D *ᵥ z)) := by
  have happ (u : Fin c → R) (v : Fin b → R) :
      Fin.append u v ∘ finSumFinEquiv = Sum.elim u v := Fin.append_comp_sumElim
  simp only [cone, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
    Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Equiv.comp_symm_eq, happ,
    f.coneMatrix_mulVec]
  rfl

/-- The two blocks of the cone form an adapted sequence. The graded
projection to Q is also the matrix used to contract the next composite. -/
theorem cone_splitting {W : Flag R p b} (i : Morphism Q f.cone) (q : Morphism f.cone W)
    (hi : ∀ y, i.matrix *ᵥ y = Fin.append y 0)
    (hq : ∀ (y : Fin c → R) (z : Fin b → R), q.matrix *ᵥ Fin.append y z = z) :
    Adapted i q ∧ ∃ H : Matrix (Fin c) (Fin (c + b)) R,
      (∀ (y : Fin c → R) (z : Fin b → R), H *ᵥ Fin.append y z = y) ∧
      ∀ a d, H a d ≠ 0 → Q.degree a = f.cone.degree d := by
  let χ : Fin (c + b) → Bool := Fin.append (fun _ => false) (fun _ => true)
  refine ⟨⟨χ, cols 1 0, rows 0 1, ?_, ?_, ?_, ?_, ?_⟩, cols 1 0, ?_, ?_⟩
  · intro s t h hs
    cases s using Fin.addCases <;> cases t using Fin.addCases <;>
      simp [χ, cone, coneMatrix] at hs h ⊢
  · apply Matrix.ext_iff_mulVec.mpr
    intro y
    simp [← Matrix.mulVec_mulVec, hi, cols_mulVec]
  · apply Matrix.ext_iff_mulVec.mpr
    intro z
    simp [← Matrix.mulVec_mulVec, rows_mulVec, hq]
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨y, z, rfl⟩ := splitVec v
    rw [← Matrix.mulVec_mulVec, cols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero, hi]
    funext k
    cases k using Fin.addCases <;> simp [χ, Matrix.mulVec_diagonal]
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨y, z, rfl⟩ := splitVec v
    rw [← Matrix.mulVec_mulVec, hq, rows_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec]
    funext k
    cases k using Fin.addCases <;> simp [χ, Matrix.mulVec_diagonal]
  · intro y z
    simp [cols_mulVec]
  · intro a d h
    cases d using Fin.addCases <;> simp [cols, cone, Matrix.one_apply] at h ⊢
    rw [h.1]

private def graphD : Matrix (Fin (b + (c + b))) (Fin (b + (c + b))) R :=
  rows (cols P.D (cols (0 : Matrix (Fin b) (Fin c) R) (-1))) (cols 0 f.cone.D)

private theorem graphD_mulVec (x : Fin b → R) (y : Fin c → R) (z : Fin b → R) :
    f.graphD *ᵥ Fin.append x (Fin.append y z) =
      Fin.append (P.D *ᵥ x - z) (f.cone.D *ᵥ Fin.append y z) := by
  simp only [graphD, rows_mulVec, cols_mulVec, Matrix.zero_mulVec, zero_add,
    Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]

private theorem graphD_square : f.graphD * f.graphD = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨x, u, rfl⟩ := splitVec v
  obtain ⟨y, z, rfl⟩ := splitVec u
  rw [← Matrix.mulVec_mulVec, graphD_mulVec, coneD_append, graphD_mulVec,
    ← coneD_append, Matrix.mulVec_mulVec, f.cone.square]
  simp [Matrix.mulVec_sub, Matrix.mulVec_mulVec, P.square, append_zero]

/-- The graph flag has cells P, Q, P[1]. Its upper right block is minus the
projection from the cone onto P[1]. -/
private def graph : Flag R p (b + (c + b)) where
  D := f.graphD
  degree := Fin.append P.degree f.cone.degree
  square := f.graphD_square
  lowers i j h := by
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [graphD, rows, cols, Matrix.of_apply, Fin.append_left, Fin.append_right] at h
    · exact P.lowers _ _ h
    · rename_i i j
      change i.val < b + j.val
      omega
    · exact (h rfl).elim
    · exact Nat.add_lt_add_left (f.cone.lowers _ _ h) _
  graded i j h := by
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [graphD, rows, cols, Matrix.of_apply, Fin.append_left, Fin.append_right] at h ⊢
    · exact P.graded _ _ h
    · rename_i i j
      cases j using Fin.addCases
      · simp at h
      · simp [Matrix.one_apply] at h
        obtain ⟨rfl, _⟩ := h
        simp [cone]
    · exact (h rfl).elim
    · exact f.cone.graded _ _ h

private def graphInl : Morphism P f.graph where
  matrix := rows 1 0
  graded i j h := by
    cases i using Fin.addCases <;> simp [graph, rows, Matrix.one_apply] at h ⊢
    rw [h.1]
  chain := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simp only [graph, graphD, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero]

private def graphProj : Morphism f.graph f.cone where
  matrix := cols 0 1
  graded i j h := by
    cases j using Fin.addCases <;> simp [graph, cols, Matrix.one_apply] at h ⊢
    rw [h.1]
  chain := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨x, u, rfl⟩ := splitVec v
    simp only [graph, graphD, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]

private def graphRet : Morphism f.graph Q where
  matrix := cols f.matrix (cols 1 0)
  graded i j h := by
    cases j using Fin.addCases <;>
      simp only [graph, cols, Matrix.of_apply, Fin.append_left, Fin.append_right] at h ⊢
    · exact f.graded _ _ h
    · rename_i j
      cases j using Fin.addCases <;> simp [cone, Matrix.one_apply] at h ⊢
      rw [h.1]
  chain := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨x, u, rfl⟩ := splitVec v
    obtain ⟨y, z, rfl⟩ := splitVec u
    simp only [graph, ← Matrix.mulVec_mulVec, graphD_mulVec, coneD_append, cols_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, Matrix.mulVec_sub, Matrix.mulVec_add]
    rw [Matrix.mulVec_mulVec, f.chain, ← Matrix.mulVec_mulVec]
    abel

private theorem graph_adapted : Adapted f.graphInl f.graphProj := by
  let χ : Fin (b + (c + b)) → Bool := Fin.append (fun _ => false) (fun _ => true)
  refine ⟨χ, cols 1 0, rows 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h hs
    cases s using Fin.addCases <;> cases t using Fin.addCases <;>
      simp [χ, graph, graphD, rows, cols] at hs h ⊢
  · apply Matrix.ext_iff_mulVec.mpr
    intro x
    simp [graphInl, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec]
  · apply Matrix.ext_iff_mulVec.mpr
    intro u
    simp [graphProj, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec]
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨x, u, rfl⟩ := splitVec v
    simp only [graphInl, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    funext i
    cases i using Fin.addCases <;> simp [χ, Matrix.mulVec_diagonal]
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨x, u, rfl⟩ := splitVec v
    simp only [graphProj, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec,
      Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]
    funext i
    cases i using Fin.addCases <;> simp [χ, Matrix.mulVec_diagonal]

/-- The middle summand splits the graph retraction. -/
private def graphSection : Morphism Q f.graph where
  matrix := rows 0 (rows 1 0)
  graded i j h := by
    cases i using Fin.addCases <;> simp [graph, rows] at h ⊢
    rename_i i
    cases i using Fin.addCases <;> simp [cone, Matrix.one_apply] at h ⊢
    rw [h.1]
  chain := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    simp [graph, ← Matrix.mulVec_mulVec, rows_mulVec, graphD_mulVec, coneD_append]

/-- The graph retraction is a quasi-isomorphism. Projecting its section
to the cone gives the inclusion of the first summand of the cone. -/
theorem graph_factorization_section :
    ∃ (V : Flag R p (b + (c + b))) (i : Morphism P V) (j : Morphism V f.cone)
      (r : Morphism V Q) (s : Morphism Q V), Adapted i j ∧ r.comp i = f ∧
      r.comp s = id Q ∧ (∀ y, (j.comp s).matrix *ᵥ y = Fin.append y 0) ∧ r.Quasi := by
  refine ⟨f.graph, f.graphInl, f.graphProj, f.graphRet, f.graphSection,
    f.graph_adapted, ?_, ?_, ?_, ?_, ?_⟩
  · ext1
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simp [graphRet, graphInl, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec]
  · ext1
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    simp [graphRet, graphSection, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec]
  · intro y
    simp [graphProj, graphSection, ← Matrix.mulVec_mulVec, rows_mulVec, cols_mulVec]
  · intro y hy
    refine ⟨Fin.append 0 (Fin.append y 0), 0, ?_, ?_⟩
    · simp [graph, graphD_mulVec, coneD_append, hy, append_zero]
    · simp [graphRet, cols_mulVec]
  · rintro v hv ⟨w, hw⟩
    obtain ⟨x, u, rfl⟩ := splitVec v
    obtain ⟨y, z, rfl⟩ := splitVec u
    simp only [graph, graphD_mulVec] at hv
    have hx : P.D *ᵥ x = z := by
      apply sub_eq_zero.mp
      funext i
      simpa only [Fin.append_left, Pi.zero_apply] using congrFun hv (Fin.castAdd (c + b) i)
    simp only [graphRet, cols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hw
    -- The cycle equation gives z = D x, so (0, w, -x) fills the whole cycle.
    refine ⟨Fin.append 0 (Fin.append w (-x)), ?_⟩
    simp [graph, graphD_mulVec, coneD_append, Matrix.mulVec_neg, hw, hx,
      add_comm (f.matrix *ᵥ x) y]

/-- Every morphism factors through an adapted injection whose quotient is
its cone. The map back to Q induces a bijection on cycles modulo boundaries. -/
theorem graph_factorization :
    ∃ (V : Flag R p (b + (c + b))) (i : Morphism P V) (j : Morphism V f.cone)
      (r : Morphism V Q), Adapted i j ∧ r.comp i = f ∧
      (∀ y, Q.D *ᵥ y = 0 → ∃ x z, V.D *ᵥ x = 0 ∧ Q.D *ᵥ z = y - r.matrix *ᵥ x) ∧
      (∀ x, V.D *ᵥ x = 0 → (∃ y, Q.D *ᵥ y = r.matrix *ᵥ x) → ∃ u, V.D *ᵥ u = x) := by
  obtain ⟨V, i, j, r, _, hij, hf, _, _, hr⟩ := f.graph_factorization_section
  exact ⟨V, i, j, r, hij, hf, hr⟩

end FreeFlags.Flag.Morphism
