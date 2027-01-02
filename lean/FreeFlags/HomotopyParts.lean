-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.DiskPower
public import FreeFlags.Functor

@[expose] public section

noncomputable section
namespace FreeFlags

variable {R : Type} [CommRing R] {p b c : ℕ} {P : Flag R p b} {Q : Flag R p c}

/-- The difference of two maps factors through one two-cell disk. -/
def DiskStep (f g : Flag.Morphism P Q) : Prop :=
  ∃ j, ∃ (i : Flag.Morphism P (Flag.disk R p j)) (k : Flag.Morphism (Flag.disk R p j) Q),
    f.matrix - g.matrix = k.matrix * i.matrix

/-- Read coordinate t on the lower cell and coordinate t of the differential
on the upper cell. -/
private def coordToDisk (P : Flag R p b) (t : Fin b) :
    Flag.Morphism P (Flag.disk R p (P.degree t)) where
  matrix := Matrix.of fun a j => if a = 0 then (if t = j then 1 else 0) else P.D t j
  graded a j h := by
    fin_cases a
    · by_cases ht : t = j
      · simp [Flag.disk, ht]
      simp [ht] at h
    · simpa [Flag.disk] using eq_sub_iff_add_eq.mp (P.graded t j (by simpa using h))
  chain := by
    ext a j
    fin_cases a <;> simp [Flag.disk, Matrix.mul_apply, Fin.sum_univ_two, ite_mul]
    exact congrArg (fun M => M t j) P.square

/-- Send the upper cell to column t of H and the lower cell to its differential. -/
private def columnFromDisk (H : Matrix (Fin c) (Fin b) R)
    (hH : ∀ i j, H i j ≠ 0 → Q.degree i = P.degree j + 1) (t : Fin b) :
    Flag.Morphism (Flag.disk R p (P.degree t)) Q where
  matrix := Matrix.of fun i a => if a = 0 then (Q.D * H) i t else H i t
  graded i a h := by
    fin_cases a
    · have hne : (Q.D * H) i t ≠ 0 := by simpa using h
      rw [Matrix.mul_apply] at hne
      obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      simp [Flag.disk, Q.graded i s (left_ne_zero_of_mul hs), hH s t (right_ne_zero_of_mul hs)]
    · simpa [Flag.disk] using hH i t (by simpa using h)
  chain := by
    ext i a
    fin_cases a <;> simp [Flag.disk, Matrix.mul_apply]
    change 0 = (Q.D * (Q.D * H)) i t
    rw [← Matrix.mul_assoc, Q.square, Matrix.zero_mul]
    rfl

private theorem diskSteps_of_sum (j : Fin b → ZMod (period p))
    (i : ∀ t, Flag.Morphism P (Flag.disk R p (j t)))
    (k : ∀ t, Flag.Morphism (Flag.disk R p (j t)) Q)
    (s : Finset (Fin b)) (f g : Flag.Morphism P Q)
    (h : f.matrix - g.matrix = ∑ t ∈ s, (k t).matrix * (i t).matrix) :
    Relation.ReflTransGen DiskStep f g := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty, sub_eq_zero] at h
    rw [Flag.Morphism.ext h]
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht] at h
    let u := (k t).comp (i t)
    let v : Flag.Morphism P Q := {
      matrix := f.matrix - u.matrix
      graded a d had := by
        by_cases hf : f.matrix a d = 0
        · exact u.graded a d (by simpa [hf] using had)
        exact f.graded a d hf
      chain := by rw [Matrix.sub_mul, Matrix.mul_sub, f.chain, u.chain] }
    refine Relation.ReflTransGen.head (b := v) ⟨j t, i t, k t, ?_⟩ (ih v ?_)
    · simp [v, u]
    · simp only [v, u, Flag.Morphism.comp_matrix, sub_right_comm _ _ g.matrix, h,
        add_sub_cancel_left]

/-- A homogeneous homotopy gives a finite chain of single-disk steps, one
for each column of the homotopy matrix. -/
theorem diskSteps_of_homotopy (f g : Flag.Morphism P Q) (H : Matrix (Fin c) (Fin b) R)
    (h : f.matrix - g.matrix = Q.D * H + H * P.D)
    (hH : ∀ i j, H i j ≠ 0 → Q.degree i = P.degree j + 1) :
    Relation.ReflTransGen DiskStep f g := by
  apply diskSteps_of_sum P.degree (coordToDisk P) (columnFromDisk H hH) Finset.univ
  rw [h]
  ext i j
  simp [coordToDisk, columnFromDisk, Matrix.mul_apply, Fin.sum_univ_two,
    Finset.sum_add_distrib, mul_ite]

end FreeFlags
