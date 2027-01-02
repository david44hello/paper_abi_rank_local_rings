-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Rotation
public import FreeFlags.Action

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p b c e n : ℕ}

/-! The tensor power matrix makes sense on all rectangular matrices, including
at length zero. Its rows and columns are indexed by output and input words. -/

/-- Each letter contributes one matrix entry. -/
def wordMatrix (A : Matrix (Fin c) (Fin b) R) (n : ℕ) :
    Matrix (Fin n → Fin c) (Fin n → Fin b) R :=
  Matrix.of fun w v => ∏ k, A (w k) (v k)

theorem wordMatrix_apply (A : Matrix (Fin c) (Fin b) R) (w : Fin n → Fin c)
    (v : Fin n → Fin b) : wordMatrix A n w v = ∏ k, A (w k) (v k) := rfl

/-- Permuting the positions of both words leaves the coefficient unchanged. -/
theorem wordMatrix_reindex (A : Matrix (Fin c) (Fin b) R) (w : Fin n → Fin c)
    (v : Fin n → Fin b) (π : Equiv.Perm (Fin n)) :
    wordMatrix A n (fun k => w (π k)) (fun k => v (π k)) = wordMatrix A n w v :=
  Equiv.prod_comp π (fun k => A (w k) (v k))

@[simp] theorem wordMatrix_one (n : ℕ) :
    wordMatrix (1 : Matrix (Fin b) (Fin b) R) n = 1 := by
  ext w v
  simp [wordMatrix_apply, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]

theorem wordMatrix_mul (B : Matrix (Fin e) (Fin c) R) (A : Matrix (Fin c) (Fin b) R)
    (n : ℕ) : wordMatrix (B * A) n = wordMatrix B n * wordMatrix A n := by
  ext w v
  simp only [wordMatrix_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ : Fin n => Fin c) fun k j => B (w k) j * A j (v k)

/-- The tensor power on coefficient functions in the word basis. -/
def wordMap (A : Matrix (Fin c) (Fin b) R) (n : ℕ) :
    ((Fin n → Fin b) → R) →ₗ[R] ((Fin n → Fin c) → R) :=
  (wordMatrix A n).mulVecLin

theorem wordMap_apply (A : Matrix (Fin c) (Fin b) R) (x : (Fin n → Fin b) → R)
    (w : Fin n → Fin c) :
    wordMap A n x w = ∑ v, wordMatrix A n w v * x v := rfl

@[simp] theorem wordMap_id (n : ℕ) :
    wordMap (1 : Matrix (Fin b) (Fin b) R) n = LinearMap.id := by
  rw [wordMap, wordMatrix_one, Matrix.mulVecLin_one]

theorem wordMap_comp (B : Matrix (Fin e) (Fin c) R) (A : Matrix (Fin c) (Fin b) R)
    (n : ℕ) : wordMap (B * A) n = (wordMap B n).comp (wordMap A n) := by
  rw [wordMap, wordMatrix_mul, Matrix.mulVecLin_mul]
  rfl

theorem wordMap_zero (A : Matrix (Fin c) (Fin b) R) (x : (Fin 0 → Fin b) → R)
    (w : Fin 0 → Fin c) (v : Fin 0 → Fin b) : wordMap A 0 x w = x v := by
  rw [wordMap_apply, Fintype.sum_unique, Subsingleton.elim (default : Fin 0 → Fin b) v]
  simp [wordMatrix_apply]

theorem wordMap_cons (A : Matrix (Fin c) (Fin b) R) (x : (Fin (n+1) → Fin b) → R)
    (i : Fin c) (w : Fin n → Fin c) :
    wordMap A (n+1) x (Fin.cons i w) =
      ∑ j, A i j * wordMap A n (fun t => x (Fin.cons j t)) w := by
  rw [wordMap_apply, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin b)),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, wordMatrix_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, wordMap_apply, Finset.mul_sum, mul_assoc]

theorem wordDiff_sum (P : Flag R p b) {ι : Type} [Fintype ι]
    (x : ι → (Fin n → Fin b) → R) (w : Fin n → Fin b) :
    P.wordDiff (fun v => ∑ i, x i v) w = ∑ i, P.wordDiff (x i) w := by
  induction n with
  | zero => simp [wordDiff]
  | succ n ih =>
    cases w using Fin.consCases with
    | cons a w =>
      simp only [wordDiff_cons, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm, ih (fun i t => x i (Fin.cons a t)) w, Finset.mul_sum]

namespace Morphism

variable {P : Flag R p b} {Q : Flag R p c} {S : Flag R p e}

@[simp] theorem id_matrix (P : Flag R p b) :
    (id P).matrix = 1 := rfl

@[simp] theorem comp_matrix (g : Morphism Q S) (f : Morphism P Q) :
    (g.comp f).matrix = g.matrix * f.matrix := rfl

@[simp] theorem id_comp (f : Morphism P Q) : (id Q).comp f = f := by
  ext1
  simp

@[simp] theorem comp_id (f : Morphism P Q) : f.comp (id P) = f := by
  ext1
  simp

theorem comp_assoc {a : ℕ} {T : Flag R p a} (h : Morphism S T) (g : Morphism Q S)
    (f : Morphism P Q) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext1
  simp only [comp_matrix, Matrix.mul_assoc]

variable (f : Morphism P Q)

/-- A nonzero tensor entry matches degrees in every position, even over a
ring with zero divisors. -/
theorem wordMatrix_graded {w : Fin n → Fin c} {v : Fin n → Fin b}
    (h : wordMatrix f.matrix n w v ≠ 0) (k : Fin n) : Q.degree (w k) = P.degree (v k) := by
  apply f.graded
  intro hk
  exact h (Finset.prod_eq_zero (Finset.mem_univ k) hk)

theorem wordSign_eq {w : Fin n → Fin c} {v : Fin n → Fin b}
    (h : wordMatrix f.matrix n w v ≠ 0) : Q.wordSign w = P.wordSign v := by
  apply Finset.prod_congr rfl
  intro k _
  simp only [sign, f.wordMatrix_graded h k]

theorem rotationSign_eq {w : Fin n → Fin c} {v : Fin n → Fin b}
    (h : wordMatrix f.matrix n w v ≠ 0) (k : Fin n) :
    Q.rotationSign w k = P.rotationSign v k := by
  apply Finset.prod_congr rfl
  intro l _
  simp only [crossing, sign, f.wordMatrix_graded h k, f.wordMatrix_graded h l]

theorem wordMap_parity (x : (Fin n → Fin b) → R) :
    wordMap f.matrix n (fun v => P.wordSign v * x v) =
      fun w => Q.wordSign w * wordMap f.matrix n x w := by
  funext w
  rw [wordMap_apply, wordMap_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : wordMatrix f.matrix n w v = 0
  · simp [h]
  rw [f.wordSign_eq h, mul_left_comm]

theorem wordMap_rotate (x : (Fin (n+1) → Fin b) → R) :
    wordMap f.matrix (n+1) (P.wordRotate n x) =
      Q.wordRotate n (wordMap f.matrix (n+1) x) := by
  funext w
  change _ = Q.rotationSign w 0 * wordMap f.matrix (n+1) x (fun k => w (finRotate _ k))
  rw [wordMap_apply, wordMap_apply, Finset.mul_sum]
  refine Fintype.sum_equiv ((finRotate (n+1)).symm.arrowCongr (Equiv.refl (Fin b))) _ _ ?_
  intro v
  change wordMatrix f.matrix (n+1) w v *
      (P.rotationSign v 0 * x (fun k => v (finRotate _ k))) =
    Q.rotationSign w 0 * (wordMatrix f.matrix (n+1) (fun k => w (finRotate _ k))
      (fun k => v (finRotate _ k)) * x (fun k => v (finRotate _ k)))
  rw [wordMatrix_reindex]
  by_cases h : wordMatrix f.matrix (n+1) w v = 0
  · simp [h]
  rw [f.rotationSign_eq h, mul_left_comm]

theorem chain_apply (x : Fin b → R) (i : Fin c) :
    (∑ j, f.matrix i j * ∑ k, P.D j k * x k) =
    ∑ j, Q.D i j * ∑ k, f.matrix j k * x k := by
  change f.matrix.mulVec (P.D.mulVec x) i = Q.D.mulVec (f.matrix.mulVec x) i
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.chain]

/-- Naturality of the folded Leibniz differential in all tensor lengths. -/
theorem wordMap_d (x : (Fin n → Fin b) → R) :
    wordMap f.matrix n (P.wordDiff x) = Q.wordDiff (wordMap f.matrix n x) := by
  induction n with
  | zero =>
    rw [show P.wordDiff x = 0 from funext fun _ => rfl, map_zero]
    rfl
  | succ n ih =>
    funext u
    cases u using Fin.consCases with
    | cons i w =>
      let X (j : Fin b) (t : Fin n → Fin b) := x (Fin.cons j t)
      have hx (j : Fin b) : (fun t => P.wordDiff x (Fin.cons j t)) =
          (∑ k, P.D j k • X k) + (P.sign j : R) • P.wordDiff (X j) := by
        funext t
        simp only [wordDiff_cons, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, X]
      rw [wordMap_cons, wordDiff_cons]
      simp only [hx, map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_add, Finset.sum_add_distrib, wordMap_cons]
      apply congrArg₂ (· + ·)
      · exact f.chain_apply (fun j => wordMap f.matrix n (X j) w) i
      · rw [Q.wordDiff_sum (fun j t => f.matrix i j * wordMap f.matrix n (X j) t) w,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [ih, wordDiff_mul]
        by_cases h : f.matrix i j = 0
        · simp [h]
        simp only [sign, f.graded i j h, mul_left_comm (f.matrix i j)]

section Powers

variable [CharP R p]

/-- The tensor power map in the nested modules of `Flag.power`. The index
`m` counts additional factors, so the word length is `m+1`. -/
def powerMap (m : ℕ) : (P.power m).M →ₗ[R] (Q.power m).M :=
  (Q.powerCoords m).symm.toLinearMap.comp
    ((wordMap f.matrix (m+1)).comp (P.powerCoords m).toLinearMap)

theorem powerCoords_powerMap (m : ℕ) (x : (P.power m).M) :
    Q.powerCoords m (f.powerMap m x) = wordMap f.matrix (m+1) (P.powerCoords m x) :=
  (Q.powerCoords m).apply_symm_apply _

/-- With one factor the map recovers the original rectangular matrix. -/
theorem powerMap_zero (x : Fin b → R) (i : Fin c) :
    (f.powerMap 0 x : Fin c → R) i = f.matrix.mulVec x i := by
  let w : Fin 0 → Fin c := Fin.elim0
  let v : Fin 0 → Fin b := Fin.elim0
  have h := congrFun (f.powerCoords_powerMap 0 x) (Fin.cons i w)
  rw [wordMap_cons] at h
  simp only [powerCoords_zero, Fin.cons_zero, wordMap_zero _ _ _ v] at h
  exact h

/-- In nested coordinates the first factor acts by its matrix and the
remaining factors by the smaller tensor power. -/
theorem powerMap_succ (m : ℕ) (x : (P.power (m+1)).M) (i : Fin c) :
    (f.powerMap (m+1) x : Fin c → (Q.power m).M) i =
      ∑ j, f.matrix i j • f.powerMap m ((x : Fin b → (P.power m).M) j) := by
  apply (Q.powerCoords m).injective
  funext w
  rw [← Q.powerCoords_cons m (f.powerMap (m+1) x), powerCoords_powerMap, wordMap_cons]
  simp only [powerCoords_cons, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, powerCoords_powerMap]

@[simp] theorem powerMap_id (P : Flag R p b) (m : ℕ) :
    (id P).powerMap m = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords m).injective
  rw [powerCoords_powerMap, id_matrix, wordMap_id]
  rfl

theorem powerMap_comp (g : Morphism Q S) (f : Morphism P Q) (m : ℕ) :
    (g.comp f).powerMap m = (g.powerMap m).comp (f.powerMap m) := by
  apply LinearMap.ext
  intro x
  apply (S.powerCoords m).injective
  rw [powerCoords_powerMap, comp_matrix, wordMap_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, powerCoords_powerMap, powerCoords_powerMap]

theorem powerMap_d (m : ℕ) (x : (P.power m).M) :
    f.powerMap m ((P.power m).d x) = (Q.power m).d (f.powerMap m x) := by
  apply (Q.powerCoords m).injective
  rw [powerCoords_powerMap, powerCoords_d, powerCoords_d, powerCoords_powerMap, f.wordMap_d]

theorem powerMap_sigma (x : (P.power (p-1)).M) :
    f.powerMap (p-1) (P.sigma x) = Q.sigma (f.powerMap (p-1) x) := by
  apply (Q.powerCoords (p-1)).injective
  rw [powerCoords_powerMap, powerCoords_sigma, powerCoords_sigma, powerCoords_powerMap,
    f.wordMap_rotate]

theorem powerMap_epsilon (x : (P.power (p-1)).M) :
    f.powerMap (p-1) (P.epsilon x) = Q.epsilon (f.powerMap (p-1) x) := by
  apply (Q.powerCoords (p-1)).injective
  rw [powerCoords_powerMap, powerCoords_epsilon, powerCoords_epsilon, powerCoords_powerMap,
    f.wordMap_parity]

end Powers

end Morphism

/-- The signed cyclic action and the internal parity of the p-fold power. -/
def rotationAction [CharP R p] [Fact p.Prime] (P : Flag R p b) :
    TateAction (P.power (p-1)) p where
  σ := P.sigma
  ε := P.epsilon
  order := P.sigma_pow
  involution := by rw [← pow_two, P.epsilon_sq]
  d_comm := P.sigma_commute.symm
  ε_comm := P.epsilon_commute_sigma
  d_ε := by rw [P.epsilon_anticommute, add_neg_cancel]

end FreeFlags.Flag

namespace FreeFlags

variable {R : Type} [CommRing R] {p : ℕ} {U V W : Differential R}

namespace Differential

/-- Use the given linear map on each resolution row. -/
def mapRowComplex (U V : Differential R) (L : U.M →ₗ[R] V.M) :
    (oneRow : Bool) → (U.rowComplex oneRow).M →ₗ[R] (V.rowComplex oneRow).M
  | true => L
  | false => L.prodMap L

@[simp] theorem mapRowComplex_id (U : Differential R) (oneRow : Bool) :
    mapRowComplex U U LinearMap.id oneRow = LinearMap.id := by
  cases oneRow <;> rfl

theorem mapRowComplex_comp (K : V.M →ₗ[R] W.M) (L : U.M →ₗ[R] V.M) (oneRow : Bool) :
    mapRowComplex U W (K.comp L) oneRow =
      (mapRowComplex V W K oneRow).comp (mapRowComplex U V L oneRow) := by
  cases oneRow <;> rfl

theorem mapRowComplex_d (L : U.M →ₗ[R] V.M) (hd : ∀ x, L (U.d x) = V.d (L x))
    (oneRow : Bool) (x : (U.rowComplex oneRow).M) :
    mapRowComplex U V L oneRow ((U.rowComplex oneRow).d x) =
      (V.rowComplex oneRow).d (mapRowComplex U V L oneRow x) := by
  cases oneRow with
  | true => exact hd x
  | false => exact Prod.ext (hd x.1) (hd x.2)

end Differential

namespace TateAction

variable [Fact p.Prime] (A : TateAction U p) (B : TateAction V p)

theorem map_norm (L : U.M →ₗ[R] V.M) (hσ : ∀ x, L (A.σ x) = B.σ (L x)) (x : U.M) :
    L (A.norm x) = B.norm (L x) := by
  have hp (j : ℕ) : L ((A.σ ^ j) x) = (B.σ ^ j) (L x) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hσ, ih]
  simp only [norm, LinearMap.sum_apply, map_sum, hp]

/-- Intertwining rotation and parity suffices for both horizontal operators. -/
theorem mapRowComplex_horizontal (L : U.M →ₗ[R] V.M)
    (hσ : ∀ x, L (A.σ x) = B.σ (L x)) (hε : ∀ x, L (A.ε x) = B.ε (L x))
    (oneRow : Bool) (x : (U.rowComplex oneRow).M) :
    Differential.mapRowComplex U V L oneRow (A.rowHorizontal oneRow x) =
      B.rowHorizontal oneRow (Differential.mapRowComplex U V L oneRow x) := by
  cases oneRow with
  | true =>
    change L (x + A.σ x) = L x + B.σ (L x)
    rw [map_add, hσ]
  | false =>
    change (L (A.ε (A.norm x.2)), L (A.ε (x.1 - A.σ x.1))) =
      (B.ε (B.norm (L x.2)), B.ε (L x.1 - B.σ (L x.1)))
    rw [hε, hε, A.map_norm B L hσ, map_sub, hσ]

end TateAction

namespace Flag.Morphism

variable {b c e : ℕ} [CharP R p] {P : Flag R p b} {Q : Flag R p c} {S : Flag R p e}
    (f : Morphism P Q)

/-- Apply the p-fold tensor power once at two and separately on both rows
in odd characteristic. -/
def rowMap : ((P.power (p-1)).rows p).M →ₗ[R] ((Q.power (p-1)).rows p).M :=
  Differential.mapRowComplex _ _ (f.powerMap (p-1)) (decide (p = 2))

@[simp] theorem rowMap_id (P : Flag R p b) :
    (id P).rowMap = LinearMap.id := by
  rw [rowMap, powerMap_id, Differential.mapRowComplex_id]

theorem rowMap_comp (g : Morphism Q S) (f : Morphism P Q) :
    (g.comp f).rowMap = g.rowMap.comp f.rowMap := by
  rw [rowMap, powerMap_comp, Differential.mapRowComplex_comp]
  rfl

variable [Fact p.Prime]

theorem rowMap_delta (x : ((P.power (p-1)).rows p).M) :
    f.rowMap (P.rotationAction.δ x) = Q.rotationAction.δ (f.rowMap x) :=
  Differential.mapRowComplex_d (f.powerMap (p-1)) (f.powerMap_d (p-1)) _ x

theorem rowMap_phi (x : ((P.power (p-1)).rows p).M) :
    f.rowMap (P.rotationAction.φ x) = Q.rotationAction.φ (f.rowMap x) :=
  P.rotationAction.mapRowComplex_horizontal Q.rotationAction (f.powerMap (p-1))
    f.powerMap_sigma f.powerMap_epsilon _ x

theorem rowMap_deform (t : R) (x : ((P.power (p-1)).rows p).M) :
    f.rowMap ((P.rotationAction.deform t).d x) =
      (Q.rotationAction.deform t).d (f.rowMap x) := by
  change f.rowMap (P.rotationAction.δ x + t • P.rotationAction.φ x) =
    Q.rotationAction.δ (f.rowMap x) + t • Q.rotationAction.φ (f.rowMap x)
  rw [map_add, map_smul, f.rowMap_delta, f.rowMap_phi]

/-- Naturality for the total Tate differential, with the Koszul signs
included on the odd-characteristic horizontal maps. -/
theorem rowMap_total (x : ((P.power (p-1)).rows p).M) :
    f.rowMap (P.rotationAction.total.d x) = Q.rotationAction.total.d (f.rowMap x) := by
  change f.rowMap (P.rotationAction.δ x + P.rotationAction.φ x) =
    Q.rotationAction.δ (f.rowMap x) + Q.rotationAction.φ (f.rowMap x)
  rw [map_add, f.rowMap_delta, f.rowMap_phi]

end Flag.Morphism

end FreeFlags
