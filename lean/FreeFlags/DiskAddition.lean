-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Split
public import FreeFlags.DiskPower

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

open Matrix

variable {R : Type} [CommRing R] {p b : ℕ} (P : Flag R p b) (j : ZMod (period p))

/-- Adjoin a disk with lower degree j after the cells of P. -/
def addDisk : Flag R p (b + 2) where
  D := reindex finSumFinEquiv finSumFinEquiv (fromBlocks P.D 0 0 (disk R p j).D)
  degree := Fin.append P.degree (disk R p j).degree
  square := by
    simp [fromBlocks_multiply, P.square, (disk R p j).square]
  lowers s t h := by
    cases s using Fin.addCases <;> cases t using Fin.addCases <;> simp at h
    · exact Fin.strictMono_castAdd 2 (P.lowers _ _ h)
    · exact Fin.strictMono_natAdd b ((disk R p j).lowers _ _ h)
  graded s t h := by
    cases s using Fin.addCases <;> cases t using Fin.addCases <;> simp at h ⊢
    · exact P.graded _ _ h
    · exact (disk R p j).graded _ _ h

private theorem eq_of_one_entry {n : ℕ} {s t : Fin n}
    (h : (1 : Matrix (Fin n) (Fin n) R) s t ≠ 0) : s = t := by
  by_contra hne
  exact h (Matrix.one_apply_ne hne)

/-- The inclusion of P and projection onto the disk split by degree-zero chain maps. -/
theorem addDisk_split :
    ∃ (i : Morphism P (P.addDisk j)) (r : Morphism (P.addDisk j) P)
      (f : Morphism (disk R p j) (P.addDisk j)) (q : Morphism (P.addDisk j) (disk R p j)),
      Adapted i q ∧ r.matrix * i.matrix = 1 ∧ q.matrix * f.matrix = 1 ∧
      r.matrix * f.matrix = 0 ∧ q.matrix * i.matrix = 0 ∧
      i.matrix * r.matrix + f.matrix * q.matrix = 1 := by
  let e : Fin (b + 2) ≃ Fin b ⊕ Fin 2 := finSumFinEquiv.symm
  let i : Morphism P (P.addDisk j) := {
    matrix := (fromRows 1 0).submatrix e id
    graded := by
      intro s t h
      cases s using Fin.addCases <;> simp [e] at h
      simp [addDisk, eq_of_one_entry h]
    chain := by
      rw [← submatrix_id_id P.D, ← submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [addDisk, e, fromBlocks_mul_fromRows] }
  let r : Morphism (P.addDisk j) P := {
    matrix := (fromCols 1 0).submatrix id e
    graded := by
      intro s t h
      cases t using Fin.addCases <;> simp [e] at h
      simp [addDisk, eq_of_one_entry h]
    chain := by
      rw [← submatrix_id_id P.D, ← submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [addDisk, e, fromCols_mul_fromBlocks] }
  let f : Morphism (disk R p j) (P.addDisk j) := {
    matrix := (fromRows 0 1).submatrix e id
    graded := by
      intro s t h
      cases s using Fin.addCases <;> simp [e] at h
      simp [addDisk, eq_of_one_entry h]
    chain := by
      rw [← submatrix_id_id (disk R p j).D, ← submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [addDisk, e, fromBlocks_mul_fromRows] }
  let q : Morphism (P.addDisk j) (disk R p j) := {
    matrix := (fromCols 0 1).submatrix id e
    graded := by
      intro s t h
      cases t using Fin.addCases <;> simp [e] at h
      simp [addDisk, eq_of_one_entry h]
    chain := by
      rw [← submatrix_id_id (disk R p j).D, ← submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [addDisk, e, fromCols_mul_fromBlocks] }
  let χ := Fin.append (fun _ : Fin b => false) (fun _ : Fin 2 => true)
  have hri : r.matrix * i.matrix = 1 := by simp [r, i, fromCols_mul_fromRows]
  have hqf : q.matrix * f.matrix = 1 := by simp [q, f, fromCols_mul_fromRows]
  have hir : i.matrix * r.matrix = diagonal (fun k => if χ k = false then 1 else 0) := by
    dsimp only [i, r]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols,
      submatrix_equiv_eq_diagonal_iff]
    ext (s | s) (t | t) <;> simp [χ, e, diagonal_apply, Matrix.one_apply]
  have hfq : f.matrix * q.matrix = diagonal (fun k => if χ k = true then 1 else 0) := by
    dsimp only [f, q]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols,
      submatrix_equiv_eq_diagonal_iff]
    ext (s | s) (t | t) <;> simp [χ, e, diagonal_apply, Matrix.one_apply]
  refine ⟨i, r, f, q, ⟨χ, r.matrix, f.matrix, ?_, hri, hqf, hir, hfq⟩, hri, hqf, ?_, ?_, ?_⟩
  · intro s t
    cases s using Fin.addCases <;> cases t using Fin.addCases <;> simp [addDisk, χ]
  · simp [r, f, fromCols_mul_fromRows]
  · simp [q, i, fromCols_mul_fromRows]
  · rw [hir, hfq, diagonal_add, diagonal_eq_one]
    funext k
    cases χ k <;> simp

end FreeFlags.Flag
