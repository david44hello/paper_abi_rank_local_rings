-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Powers

@[expose] public section

noncomputable section
namespace FreeFlags.Flag

variable {R : Type} [CommRing R] {p b n : ℕ} (P : Flag R p b)

/-! A word records the basis indices in tensor order. We allow the empty word
in the coordinate formulas, so the two ends satisfy the same Leibniz rule. -/

/-- The parity sign of a tensor basis vector. -/
def wordSign (w : Fin n → Fin b) : R := ∏ k, (P.sign (w k) : R)

theorem wordSign_cons (i : Fin b) (w : Fin n → Fin b) :
    P.wordSign (Fin.cons i w) = (P.sign i : R) * P.wordSign w := by
  simp [wordSign, Fin.prod_univ_succ]

theorem wordSign_snoc (i : Fin b) (w : Fin n → Fin b) :
    P.wordSign (Fin.snoc w i) = P.wordSign w * (P.sign i : R) := by
  simp [wordSign, Fin.prod_univ_castSucc]

theorem wordSign_mul_self (w : Fin n → Fin b) :
    P.wordSign w * P.wordSign w = 1 := by
  unfold wordSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ => by unfold sign; split <;> simp

/-- The signed Leibniz differential on coefficient functions. -/
def wordDiff : {n : ℕ} → ((Fin n → Fin b) → R) → (Fin n → Fin b) → R
  | 0, _, _ => 0
  | n + 1, x, w =>
    (∑ j, P.D (w 0) j * x (Fin.cons j (Fin.tail w))) +
    (P.sign (w 0) : R) * wordDiff (n := n) (fun t => x (Fin.cons (w 0) t)) (Fin.tail w)

theorem wordDiff_cons (x : (Fin (n+1) → Fin b) → R) (i : Fin b) (w : Fin n → Fin b) :
    P.wordDiff x (Fin.cons i w) =
      (∑ j, P.D i j * x (Fin.cons j w)) +
      (P.sign i : R) * P.wordDiff (fun t => x (Fin.cons i t)) w := by
  rw [wordDiff]
  simp only [Fin.cons_zero, Fin.tail_cons]

theorem wordDiff_snoc (x : (Fin (n+1) → Fin b) → R) (w : Fin n → Fin b) (i : Fin b) :
    P.wordDiff x (Fin.snoc w i) =
      P.wordDiff (fun t => x (Fin.snoc t i)) w +
      P.wordSign w * ∑ j, P.D i j * x (Fin.snoc w j) := by
  induction n with
  | zero =>
    have he (j : Fin b) : (Fin.cons j w : Fin 1 → Fin b) = Fin.snoc w j := by
      funext k
      rw [show k = 0 by omega, Fin.cons_zero, Fin.snoc_zero]
    rw [← he, wordDiff_cons]
    simp only [wordDiff, wordSign, Fin.prod_univ_zero, he, mul_zero, add_zero, zero_add, one_mul]
  | succ n ih =>
    cases w using Fin.consCases with
    | cons a t =>
      rw [← Fin.cons_snoc_eq_snoc_cons, wordDiff_cons, wordDiff_cons, wordSign_cons, ih]
      simp only [Fin.cons_snoc_eq_snoc_cons, mul_add, mul_assoc, add_assoc]

theorem wordDiff_mul (c : R) (x : (Fin n → Fin b) → R) (w : Fin n → Fin b) :
    P.wordDiff (fun t => c * x t) w = c * P.wordDiff x w := by
  induction n with
  | zero => simp [wordDiff]
  | succ n ih =>
    cases w using Fin.consCases with
    | cons i t =>
      rw [wordDiff_cons, wordDiff_cons, ih (fun s => x (Fin.cons i s)), mul_add,
        Finset.mul_sum]
      simp only [mul_left_comm c]

section
variable [CharP R p]

theorem wordDiff_parity (x : (Fin n → Fin b) → R) (w : Fin n → Fin b) :
    P.wordDiff (fun t => P.wordSign t * x t) w = -(P.wordSign w * P.wordDiff x w) := by
  induction n with
  | zero => simp [wordDiff]
  | succ n ih =>
    cases w using Fin.consCases with
    | cons i t =>
      rw [wordDiff_cons, wordDiff_cons]
      simp only [wordSign_cons, mul_assoc]
      rw [wordDiff_mul, ih (fun s => x (Fin.cons i s)), mul_add, mul_add, neg_add, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro j _
        by_cases h : P.D i j = 0
        · simp [h]
        rw [eq_neg_of_add_eq_zero_left (P.sign_change i j h)]
        ring
      · ring

def firstCoords : (Fin b → R) ≃ₗ[R] ((Fin 1 → Fin b) → R) where
  toFun x w := x (w 0)
  invFun y i := y (fun _ => i)
  left_inv _ := rfl
  right_inv y := funext fun w => congrArg y (funext fun k => congrArg w (Subsingleton.elim 0 k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nextCoords {M : Type} [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] ((Fin n → Fin b) → R)) :
    (Fin b → M) ≃ₗ[R] ((Fin (n+1) → Fin b) → R) where
  toFun x w := e (x (w 0)) (Fin.tail w)
  invFun y i := e.symm (fun t => y (Fin.cons i t))
  left_inv x := by funext i; simp
  right_inv y := by funext w; simp
  map_add' x y := by funext w; simp
  map_smul' c x := by funext w; simp

/-- Read the nested coordinates of a tensor power in tensor order. -/
def powerCoords : (m : ℕ) → (P.power m).M ≃ₗ[R] ((Fin (m+1) → Fin b) → R)
  | 0 => firstCoords
  | m+1 => nextCoords (powerCoords m)

theorem powerCoords_zero (x : (P.power 0).M) (w : Fin 1 → Fin b) :
    P.powerCoords 0 x w = (x : Fin b → R) (w 0) := rfl

theorem powerCoords_cons (m : ℕ) (x : (P.power (m+1)).M)
    (i : Fin b) (w : Fin (m+1) → Fin b) :
    P.powerCoords (m+1) x (Fin.cons i w) =
      P.powerCoords m ((x : Fin b → (P.power m).M) i) w := by
  change P.powerCoords m ((x : Fin b → (P.power m).M) ((Fin.cons i w : Fin (m+2) → Fin b) 0))
    (Fin.tail (α := fun _ => Fin b) (Fin.cons i w)) = _
  simp

theorem powerCoords_d (m : ℕ) (x : (P.power m).M) :
    P.powerCoords m ((P.power m).d x) = P.wordDiff (P.powerCoords m x) := by
  induction m with
  | zero =>
    funext w
    cases w using Fin.consCases with
    | cons i t =>
      simp only [powerCoords_zero, Fin.cons_zero, wordDiff, mul_zero, add_zero]
      rfl
  | succ m ih =>
    funext w
    cases w using Fin.consCases with
    | cons i t =>
      simp only [wordDiff_cons, powerCoords_cons]
      let y : Fin b → (P.power m).M := x
      change P.powerCoords m (P.tensorMap (P.power m) y i) t = _
      simp only [tensorMap_apply, map_add, map_sum, map_smul,
        Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ih]
      rfl

end

/-! Moving the last factor to the front crosses it with each other factor.
On coefficients this pulls back by the left shift of the indexing word. -/

/-- Koszul sign for interchanging two basis vectors. -/
def crossing (i j : Fin b) : R := if P.degree i = 0 then 1 else (P.sign j : R)

theorem crossing_comm (i j : Fin b) : P.crossing i j = P.crossing j i := by
  by_cases hi : P.degree i = 0 <;> by_cases hj : P.degree j = 0 <;>
    simp [crossing, sign, hi, hj]

theorem crossing_cancel (i j : Fin b) : P.crossing i j * P.crossing j i = 1 := by
  rw [P.crossing_comm j i]
  unfold crossing sign
  split_ifs <;> simp

theorem crossing_change [CharP R p] (i j k : Fin b) (h : P.D i j ≠ 0) :
    P.crossing j k = P.crossing i k * (P.sign k : R) := by
  rw [P.crossing_comm j k, P.crossing_comm i k]
  by_cases hk : P.degree k = 0
  · simp [crossing, sign, hk]
  simp only [crossing, ite_eq_right hk, eq_neg_of_add_eq_zero_left (P.sign_change i j h)]
  simp [sign, hk]

/-- The sign incurred by moving position k past all other positions. -/
def rotationSign (w : Fin n → Fin b) (k : Fin n) : R :=
  ∏ l, if k = l then 1 else P.crossing (w k) (w l)

theorem rotationSign_cons (i : Fin b) (w : Fin n → Fin b) :
    P.rotationSign (Fin.cons i w) 0 = ∏ k, P.crossing i (w k) := by
  simp [rotationSign, Fin.prod_univ_succ, Ne.symm (Fin.succ_ne_zero _)]

theorem rotationSign_change [CharP R p] (w : Fin n → Fin b) (i j : Fin b) (h : P.D i j ≠ 0) :
    P.rotationSign (Fin.cons j w) 0 = P.rotationSign (Fin.cons i w) 0 * P.wordSign w := by
  simp only [rotationSign_cons, P.crossing_change i j _ h, Finset.prod_mul_distrib, wordSign]

def wordRotate (m : ℕ) : Module.End R ((Fin (m+1) → Fin b) → R) where
  toFun x w := P.rotationSign w 0 * x (fun k => w (finRotate _ k))
  map_add' x y := by funext w; simp [mul_add]
  map_smul' c x := by funext w; simp [mul_left_comm]

theorem wordRotate_cons (x : (Fin (n+1) → Fin b) → R) (i : Fin b) (w : Fin n → Fin b) :
    P.wordRotate n x (Fin.cons i w) =
      P.rotationSign (Fin.cons i w) 0 * x (Fin.snoc w i) := by
  rw [Fin.snoc_eq_cons_rotate]
  rfl

/-- In a full turn every pair of distinct positions crosses twice. -/
theorem prod_rotationSign (w : Fin n → Fin b) : ∏ k, P.rotationSign w k = 1 := by
  unfold rotationSign
  rw [← Fintype.prod_prod_type']
  apply Finset.prod_ninvolution Prod.swap
  · rintro ⟨i, j⟩
    by_cases h : i = j
    · simp [h]
    simp [h, Ne.symm h, crossing_cancel]
  · rintro ⟨i, j⟩ h he
    have hij : j = i := congrArg Prod.fst he
    simp [hij] at h
  · exact fun _ => Finset.mem_univ _
  · exact fun _ => rfl

theorem rotationSign_shift (w : Fin (n+1) → Fin b) (k : Fin (n+1)) :
    P.rotationSign (fun i => w (i + k)) 0 = P.rotationSign w k := by
  unfold rotationSign
  refine Fintype.prod_equiv (Equiv.addRight k) _ _ ?_
  intro i
  simp [eq_comm]

section
open scoped Fin.CommRing

theorem wordRotate_pow_apply (m : ℕ) (x : (Fin (n+1) → Fin b) → R) (w : Fin (n+1) → Fin b) :
    (P.wordRotate n ^ m) x w =
      (∏ k ∈ Finset.range m, P.rotationSign w k) * x (fun i => w (i + (m : Fin (n+1)))) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, Finset.prod_range_succ, mul_assoc]
    change _ * (P.rotationSign (fun i => w (i + (m : Fin (n+1)))) 0 *
      x (fun i => w (finRotate _ i + (m : Fin (n+1))))) = _
    rw [rotationSign_shift]
    simp only [finRotate_apply, Nat.cast_succ, add_assoc, add_comm (1 : Fin (n+1))]

theorem wordRotate_pow (n : ℕ) : P.wordRotate n ^ (n+1) = 1 := by
  apply LinearMap.ext
  intro x
  funext w
  rw [wordRotate_pow_apply, Finset.prod_range]
  simp only [Fin.cast_val_eq_self, prod_rotationSign, Fin.natCast_self, add_zero, one_mul,
    one_apply_eq_self]

end

variable [CharP R p]

private theorem wordDiff_crossing (i : Fin b) (x : (Fin n → Fin b) → R) (w : Fin n → Fin b) :
    (P.sign i : R) * P.wordDiff (fun t => P.rotationSign (Fin.cons i t) 0 * x t) w =
      P.rotationSign (Fin.cons i w) 0 * P.wordDiff x w := by
  by_cases hi : P.degree i = 0
  · simp [rotationSign_cons, crossing, sign, hi]
  simp only [rotationSign_cons, crossing, ite_eq_right hi]
  change (P.sign i : R) * P.wordDiff (fun t => P.wordSign t * x t) w =
    P.wordSign w * P.wordDiff x w
  rw [wordDiff_parity]
  simp [sign, hi]

theorem wordRotate_d (x : (Fin (n+1) → Fin b) → R) :
    P.wordRotate n (P.wordDiff x) = P.wordDiff (P.wordRotate n x) := by
  funext v
  cases v using Fin.consCases with
  | cons i w =>
    rw [wordRotate_cons, wordDiff_snoc, wordDiff_cons]
    simp only [wordRotate_cons]
    rw [P.wordDiff_crossing i (fun t => x (Fin.snoc t i)), mul_add, add_comm,
      Finset.mul_sum, Finset.mul_sum]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : P.D i j = 0
    · simp [h]
    rw [P.rotationSign_change w i j h]
    ring

/-! Endomorphisms of the given p-fold power. -/

/-- Signed cyclic rotation, moving the last tensor factor to the front. -/
def sigma : Module.End R (P.power (p-1)).M :=
  (P.powerCoords (p-1)).symm.conjRingEquiv (P.wordRotate (p-1))

theorem powerCoords_sigma (x : (P.power (p-1)).M) :
    P.powerCoords (p-1) (P.sigma x) = P.wordRotate (p-1) (P.powerCoords (p-1) x) :=
  (P.powerCoords (p-1)).apply_symm_apply _

/-- At the output word beginning with i, read the input word ending in i. -/
theorem powerCoords_sigma_cons (x : (P.power (p-1)).M) (i : Fin b) (w : Fin (p-1) → Fin b) :
    P.powerCoords (p-1) (P.sigma x) (Fin.cons i w) =
      (∏ k, P.crossing i (w k)) * P.powerCoords (p-1) x (Fin.snoc w i) := by
  rw [powerCoords_sigma, wordRotate_cons, rotationSign_cons]

theorem sigma_pow : P.sigma ^ p = 1 := by
  cases p with
  | zero => exact pow_zero _
  | succ n =>
    change ((P.powerCoords n).symm.conjRingEquiv (P.wordRotate n)) ^ (n+1) = 1
    rw [← map_pow, wordRotate_pow, map_one]

theorem sigma_commute : Commute P.sigma (P.power (p-1)).d := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [mul_apply_eq_comp, mul_apply_eq_comp, powerCoords_sigma, powerCoords_d, powerCoords_d,
    powerCoords_sigma, wordRotate_d]

/-- Multiplication by the sign of the total internal degree. -/
def epsilon : Module.End R (P.power (p-1)).M :=
  (P.powerCoords (p-1)).symm.conjRingEquiv {
    toFun := fun x w => P.wordSign w * x w
    map_add' := by intro x y; funext w; simp [mul_add]
    map_smul' := by intro c x; funext w; simp [mul_left_comm] }

theorem powerCoords_epsilon (x : (P.power (p-1)).M) :
    P.powerCoords (p-1) (P.epsilon x) =
      fun w => P.wordSign w * P.powerCoords (p-1) x w :=
  (P.powerCoords (p-1)).apply_symm_apply _

theorem epsilon_sq : P.epsilon ^ 2 = 1 := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [pow_two, mul_apply_eq_comp, one_apply_eq_self, powerCoords_epsilon, powerCoords_epsilon]
  funext w
  rw [← mul_assoc, wordSign_mul_self, one_mul]

theorem epsilon_anticommute :
    P.epsilon * (P.power (p-1)).d = -((P.power (p-1)).d * P.epsilon) := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [mul_apply_eq_comp, LinearMap.neg_apply, mul_apply_eq_comp, map_neg, powerCoords_epsilon,
    powerCoords_d, powerCoords_d, powerCoords_epsilon]
  funext w
  rw [Pi.neg_apply, wordDiff_parity, neg_neg]

theorem epsilon_commute_sigma : Commute P.epsilon P.sigma := by
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [mul_apply_eq_comp, mul_apply_eq_comp, powerCoords_epsilon, powerCoords_sigma,
    powerCoords_sigma, powerCoords_epsilon]
  funext v
  cases v using Fin.consCases with
  | cons i w =>
    rw [wordRotate_cons, wordRotate_cons, wordSign_cons, wordSign_snoc]
    ring

theorem epsilon_two (hp : p = 2) : P.epsilon = 1 := by
  subst p
  have hz (i : Fin b) : P.degree i = 0 :=
    @Subsingleton.elim (ZMod 1) inferInstance _ _
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (2-1)).injective
  rw [powerCoords_epsilon, one_apply_eq_self]
  simp [wordSign, sign, hz]

/-- In characteristic two rotation is ordinary transposition in the nested coordinates. -/
theorem sigma_two_apply [CharP R 2] (P : Flag R 2 b) (x : (P.power 1).M) (i j : Fin b) :
    (P.sigma x : Fin b → Fin b → R) i j = (x : Fin b → Fin b → R) j i := by
  have hz : P.degree i = 0 := @Subsingleton.elim (ZMod 1) inferInstance _ _
  have h := P.powerCoords_sigma_cons x i (fun _ => j)
  simp only [crossing, hz, ite_true, Finset.prod_const_one, one_mul] at h
  exact h

end FreeFlags.Flag
