-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Disk
public import FreeFlags.Functor

@[expose] public section

noncomputable section
namespace FreeFlags

variable {R : Type} [CommRing R] {p n : ℕ}

namespace Flag

/-- The two-cell disk with lower cell in degree j. -/
def disk (R : Type) [CommRing R] (p : ℕ) (j : ZMod (period p)) : Flag R p 2 where
  D := Matrix.of fun a b => if a = 0 ∧ b = 1 then 1 else 0
  degree a := if a = 0 then j else j + 1
  square := by
    ext a b
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  lowers a b h := by
    by_cases hab : a = 0 ∧ b = 1
    · rw [hab.1, hab.2]
      decide
    · simp [hab] at h
  graded a b h := by
    by_cases hab : a = 0 ∧ b = 1
    · simp [hab.1, hab.2]
    · simp [hab] at h

/-- Number of upper cells, before reduction modulo the period. -/
def upperCount (w : Fin n → Fin 2) : ℕ := ∑ k, (w k).val

theorem upperCount_le (w : Fin n → Fin 2) : upperCount w ≤ n := by
  calc
    _ ≤ ∑ _k : Fin n, 1 := Finset.sum_le_sum fun k _ => Nat.le_of_lt_succ (w k).isLt
    _ = n := by simp

theorem upperCount_cons (a : Fin 2) (w : Fin n → Fin 2) :
    upperCount (Fin.cons a w) = a.val + upperCount w := by
  simp [upperCount, Fin.sum_univ_succ]

variable (R) (p) (j : ZMod (period p))

/-- At an output word of count k the differential only reads inputs of count k+1. -/
theorem disk_wordDiff_weight (f : ℕ → R) (x : (Fin n → Fin 2) → R) (w : Fin n → Fin 2) :
    (disk R p j).wordDiff (fun v => f (upperCount v) * x v) w =
      f (upperCount w + 1) * (disk R p j).wordDiff x w := by
  induction n generalizing f with
  | zero => simp [wordDiff]
  | succ n ih =>
    cases w using Fin.consCases with
    | cons a w =>
      rw [wordDiff_cons, wordDiff_cons, mul_add]
      simp only [upperCount_cons]
      apply congrArg₂ (· + ·)
      · fin_cases a <;> simp [disk, Nat.add_comm 1]
      · rw [ih (fun k => f (a.val + k)) (fun t => x (Fin.cons a t)) w,
          Nat.add_assoc, mul_left_comm]

/-- Raise the first cell, leaving the other factors unchanged. -/
def raiseFirst (n : ℕ) : Module.End R ((Fin (n+1) → Fin 2) → R) where
  toFun x w := if w 0 = 1 then x (Fin.cons 0 (Fin.tail w)) else 0
  map_add' x y := by funext w; by_cases h : w 0 = 1 <;> simp [h]
  map_smul' c x := by funext w; by_cases h : w 0 = 1 <;> simp [h]

theorem raiseFirst_cons (x : (Fin (n+1) → Fin 2) → R) (a : Fin 2) (w : Fin n → Fin 2) :
    raiseFirst R n x (Fin.cons a w) = if a = 1 then x (Fin.cons 0 w) else 0 := by
  simp [raiseFirst]

theorem disk_wordDiff_proj (i : ℕ) (x : (Fin n → Fin 2) → R) (w : Fin n → Fin 2) :
    (disk R p j).wordDiff (fun v => if upperCount v = i then x v else 0) w =
      if upperCount w + 1 = i then (disk R p j).wordDiff x w else 0 := by
  simpa [ite_mul] using disk_wordDiff_weight R p j (fun k => if k = i then 1 else 0) x w

variable [CharP R p]

theorem disk_word_contraction (x : (Fin (n+1) → Fin 2) → R) :
    (disk R p j).wordDiff (raiseFirst R n x) +
      raiseFirst R n ((disk R p j).wordDiff x) = x := by
  have hz (w : Fin n → Fin 2) : (disk R p j).wordDiff (fun _ => 0) w = 0 := by
    simpa using (disk R p j).wordDiff_mul 0 (fun _ => 0) w
  have hs : ((disk R p j).sign 1 : R) + ((disk R p j).sign 0 : R) = 0 := by
    nontriviality R
    exact (disk R p j).sign_change 0 1 (by simp [disk])
  have hD (a b : Fin 2) : (disk R p j).D a b = if a = 0 ∧ b = 1 then 1 else 0 := rfl
  funext v
  cases v using Fin.consCases with
  | cons a w =>
    fin_cases a <;> simp [wordDiff_cons, raiseFirst_cons, hD, hz]
    rw [eq_neg_of_add_eq_zero_left hs]
    ring

/-- Projection to the summand with exactly i upper cells in m+1 factors. -/
def diskProj (m i : ℕ) : Module.End R ((disk R p j).power m).M :=
  ((disk R p j).powerCoords m).symm.conjRingEquiv {
    toFun := fun x w => if upperCount w = i then x w else 0
    map_add' := by intro x y; funext w; by_cases h : upperCount w = i <;> simp [h]
    map_smul' := by intro c x; funext w; by_cases h : upperCount w = i <;> simp [h] }

theorem powerCoords_diskProj (m i : ℕ) (x : ((disk R p j).power m).M) :
    (disk R p j).powerCoords m (diskProj R p j m i x) =
      fun w => if upperCount w = i then (disk R p j).powerCoords m x w else 0 :=
  ((disk R p j).powerCoords m).apply_symm_apply _

/-- The ordinary grading on a power of a disk, relative to its lowest degree. -/
def diskGrading (m : ℕ) : GradedDifferential R ((disk R p j).power m).M (m+1) where
  proj := diskProj R p j m
  above i hi x := by
    apply ((disk R p j).powerCoords m).injective
    rw [powerCoords_diskProj, map_zero]
    funext w
    exact ite_eq_right (lt_of_le_of_lt (upperCount_le w) hi).ne
  proj_proj i k x := by
    apply ((disk R p j).powerCoords m).injective
    split
    · subst i
      rw [powerCoords_diskProj, powerCoords_diskProj]
      funext w
      by_cases h : upperCount w = k <;> simp [h]
    · rename_i hik
      rw [powerCoords_diskProj, powerCoords_diskProj, map_zero]
      funext w
      by_cases h : upperCount w = i <;> simp [h, hik]
  sum_proj x := by
    apply ((disk R p j).powerCoords m).injective
    rw [map_sum]
    funext w
    have h := Nat.lt_succ_of_le (upperCount_le w)
    simp [Finset.sum_apply, powerCoords_diskProj, h]
  d := ((disk R p j).power m).d
  square := ((disk R p j).power m).square
  bottom x := by
    apply ((disk R p j).powerCoords m).injective
    rw [powerCoords_d, powerCoords_diskProj, map_zero]
    funext w
    simp [disk_wordDiff_proj]
  lower i x := by
    apply ((disk R p j).powerCoords m).injective
    rw [powerCoords_d, powerCoords_diskProj, powerCoords_diskProj, powerCoords_d]
    funext w
    simp [disk_wordDiff_proj]

theorem diskGrading_exactInDegrees (m : ℕ) : (diskGrading R p j m).ExactInDegrees := by
  let P := disk R p j
  let s := (P.powerCoords m).symm.conjRingEquiv (raiseFirst R m)
  have hs (x : (P.power m).M) :
      P.powerCoords m (s x) = raiseFirst R m (P.powerCoords m x) :=
    (P.powerCoords m).apply_symm_apply _
  apply (diskGrading R p j m).exactInDegrees_of_contraction s
  intro x
  change (P.power m).d (s x) + s ((P.power m).d x) = x
  apply (P.powerCoords m).injective
  rw [map_add, powerCoords_d, hs, hs, powerCoords_d]
  exact disk_word_contraction R p j _

theorem diskProj_sigma (i : ℕ) (x : ((disk R p j).power (p-1)).M) :
    diskProj R p j (p-1) i ((disk R p j).sigma x) =
      (disk R p j).sigma (diskProj R p j (p-1) i x) := by
  apply ((disk R p j).powerCoords (p-1)).injective
  rw [powerCoords_diskProj, powerCoords_sigma, powerCoords_sigma, powerCoords_diskProj]
  funext w
  have h : upperCount (fun k => w (finRotate _ k)) = upperCount w :=
    Equiv.sum_comp (finRotate _) (fun k => (w k).val)
  simp only [finRotate_apply] at h
  simp [wordRotate, h, mul_ite]

theorem diskProj_epsilon (i : ℕ) (x : ((disk R p j).power (p-1)).M) :
    diskProj R p j (p-1) i ((disk R p j).epsilon x) =
      (disk R p j).epsilon (diskProj R p j (p-1) i x) := by
  apply ((disk R p j).powerCoords (p-1)).injective
  rw [powerCoords_diskProj, powerCoords_epsilon, powerCoords_epsilon, powerCoords_diskProj]
  funext w
  simp [mul_ite]

end Flag

namespace Differential

variable (W : Differential R) (C : GradedDifferential R W.M n) (hd : C.d = W.d)

/-- Give each resolution row the same ordinary internal grading. -/
def rowGrading (oneRow : Bool) : GradedDifferential R (W.rowComplex oneRow).M n where
  proj i := mapRowComplex W W (C.proj i) oneRow
  above i hi x := by
    cases oneRow with
    | true => exact C.above i hi x
    | false => exact Prod.ext (C.above i hi x.1) (C.above i hi x.2)
  proj_proj i k x := by
    cases oneRow with
    | true => exact C.proj_proj i k x
    | false =>
      change (C.proj i (C.proj k x.1), C.proj i (C.proj k x.2)) =
        if i = k then (C.proj k x.1, C.proj k x.2) else (0, 0)
      rw [C.proj_proj, C.proj_proj]
      split <;> rfl
  sum_proj x := by
    cases oneRow with
    | true => exact C.sum_proj x
    | false =>
      change ∑ i ∈ Finset.range (n+1), (C.proj i x.1, C.proj i x.2) = x
      apply Prod.ext
      · rw [Prod.fst_sum]
        exact C.sum_proj x.1
      · rw [Prod.snd_sum]
        exact C.sum_proj x.2
  d := (W.rowComplex oneRow).d
  square := (W.rowComplex oneRow).square
  bottom x := by
    have h := C.bottom
    rw [hd] at h
    cases oneRow with
    | true => exact h x
    | false => exact Prod.ext (h x.1) (h x.2)
  lower i x := by
    have h := C.lower i
    rw [hd] at h
    cases oneRow with
    | true => exact h x
    | false => exact Prod.ext (h x.1) (h x.2)

theorem rowGrading_exactInDegrees (h : C.ExactInDegrees) (oneRow : Bool) :
    (W.rowGrading C hd oneRow).ExactInDegrees := by
  unfold GradedDifferential.ExactInDegrees at h
  rw [hd] at h
  intro i x hx
  cases oneRow with
  | true => exact h i x hx
  | false =>
    obtain ⟨y, hy⟩ := h i x.1 (congrArg Prod.fst hx)
    obtain ⟨z, hz⟩ := h i x.2 (congrArg Prod.snd hx)
    exact ⟨(y, z), Prod.ext hy hz⟩

end Differential

variable [Fact p.Prime] [CharP R p]

/-- An exact bounded internal grading that is preserved by rotation and
parity makes the total Tate complex acyclic. -/
theorem TateAction.hom_length_eq_zero_of_grading {W : Differential R} (A : TateAction W p)
    (C : GradedDifferential R W.M n) (hd : C.d = W.d) (he : C.ExactInDegrees)
    (hσ : ∀ i x, C.proj i (A.σ x) = A.σ (C.proj i x))
    (hε : ∀ i x, C.proj i (A.ε x) = A.ε (C.proj i x)) :
    Module.length R (Hom A.total.d) = 0 := by
  apply (W.rowGrading C hd (decide (p = 2))).hom_length_eq_zero (φ := A.φ)
    (W.rowGrading_exactInDegrees C hd he _)
  exact {
    preserves := fun i x => A.mapRowComplex_horizontal A (C.proj i) (hσ i) (hε i) _ x
    square := fun x => LinearMap.congr_fun A.φ_square x
    anticomm := fun x => LinearMap.congr_fun A.anticommute x }

/-- The total Tate differential of a free two-cell disk has zero homology. -/
theorem Flag.disk_hom_length_eq_zero (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (j : ZMod (period p)) :
    Module.length R (Hom (Flag.disk R p j).rotationAction.total.d) = 0 :=
  (Flag.disk R p j).rotationAction.hom_length_eq_zero_of_grading
    (Flag.diskGrading R p j (p-1)) rfl (Flag.diskGrading_exactInDegrees R p j (p-1))
    (Flag.diskProj_sigma R p j) (Flag.diskProj_epsilon R p j)

end FreeFlags
