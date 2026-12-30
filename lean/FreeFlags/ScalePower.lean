-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Functor
public import FreeFlags.Rotation
public import FreeFlags.Weight

@[expose] public section

noncomputable section
namespace FreeFlags

/-- An equivalence intertwining two differentials induces an equivalence on homology.
This uses only the cycles and boundaries, without a square-zero hypothesis. -/
theorem hom_congr_differential {R M N : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (d : M →ₗ[R] M) (d' : N →ₗ[R] N) (e : M ≃ₗ[R] N)
    (he : ∀ x, e (d x) = d' (e x)) : Nonempty (Hom d ≃ₗ[R] Hom d') :=
  ⟨TateAction.homEquiv d d' e he⟩

namespace Flag

variable {R : Type} [CommRing R] {p b n : ℕ} (P : Flag R p b) (a : Rˣ)

/-- Multiply the differential by a unit, retaining the graded flag. -/
def rescale : Flag R p b where
  D := (a : R) • P.D
  degree := P.degree
  square := by
    rw [smul_mul_assoc, mul_smul_comm, P.square, smul_zero, smul_zero]
  lowers i j hij := P.lowers i j (fun h => hij (by simp [h]))
  graded i j hij := P.graded i j (fun h => hij (by simp [h]))

theorem rescale_D (i j : Fin b) : (P.rescale a).D i j = (a : R) * P.D i j := rfl

@[simp] theorem rescale_degree : (P.rescale a).degree = P.degree := rfl

@[simp] theorem rescale_sign : (P.rescale a).sign = P.sign := rfl

@[simp] theorem rescale_wordSign (w : Fin n → Fin b) :
    (P.rescale a).wordSign w = P.wordSign w := rfl

@[simp] theorem rescale_wordRotate (m : ℕ) :
    (P.rescale a).wordRotate m = P.wordRotate m := rfl

/-- Each summand of the Leibniz differential contains one copy of the flag differential. -/
theorem rescale_wordDiff (x : (Fin n → Fin b) → R) (w : Fin n → Fin b) :
    (P.rescale a).wordDiff x w = (a : R) * P.wordDiff x w := by
  induction n with
  | zero => simp [wordDiff]
  | succ n ih =>
    rw [wordDiff, wordDiff, ih, rescale_sign, mul_add, Finset.mul_sum]
    simp only [rescale_D, mul_assoc, mul_left_comm (a : R)]

variable [CharP R p]

theorem powerCoords_changeCells (Q : Flag R p b) (x : P.Space) :
    Q.powerCoords (p-1) (P.changeCells Q x) = P.powerCoords (p-1) x :=
  (Q.powerCoords (p-1)).apply_symm_apply _

theorem changeCells_rescale_d (x : P.Space) :
    P.changeCells (P.rescale a) ((a : R) • (P.power (p-1)).d x) =
      ((P.rescale a).power (p-1)).d (P.changeCells (P.rescale a) x) := by
  apply ((P.rescale a).powerCoords (p-1)).injective
  rw [powerCoords_changeCells, map_smul, powerCoords_d, powerCoords_d, powerCoords_changeCells]
  funext w
  exact (P.rescale_wordDiff a _ w).symm

theorem changeCells_rescale_sigma (x : P.Space) :
    P.changeCells (P.rescale a) (P.sigma x) =
      (P.rescale a).sigma (P.changeCells (P.rescale a) x) := by
  apply ((P.rescale a).powerCoords (p-1)).injective
  rw [powerCoords_changeCells, powerCoords_sigma, powerCoords_sigma, powerCoords_changeCells,
    rescale_wordRotate]

theorem changeCells_rescale_epsilon (x : P.Space) :
    P.changeCells (P.rescale a) (P.epsilon x) =
      (P.rescale a).epsilon (P.changeCells (P.rescale a) x) := by
  apply ((P.rescale a).powerCoords (p-1)).injective
  rw [powerCoords_changeCells, powerCoords_epsilon, powerCoords_epsilon, powerCoords_changeCells]
  rfl

private theorem rowEquiv_smul_d {U V : Differential R} (e : U.M ≃ₗ[R] V.M) (c : R)
    (hd : ∀ x, e (c • U.d x) = V.d (e x)) (oneRow : Bool) (x : (U.rowComplex oneRow).M) :
    rowEquiv U V e oneRow (c • (U.rowComplex oneRow).d x) =
      (V.rowComplex oneRow).d (rowEquiv U V e oneRow x) := by
  cases oneRow with
  | true => exact hd x
  | false => exact Prod.ext (hd x.1) (hd x.2)

theorem rowEquiv_apply (U V : Differential R) (e : U.M ≃ₗ[R] V.M)
    (oneRow : Bool) (x : (U.rowComplex oneRow).M) :
    rowEquiv U V e oneRow x = Differential.mapRowComplex U V e.toLinearMap oneRow x := by
  cases oneRow <;> rfl

variable [Fact p.Prime]

theorem changeRows_rescale_delta (x : P.RowSpace) :
    P.changeRows (P.rescale a) ((a : R) • P.rotationAction.δ x) =
      (P.rescale a).rotationAction.δ (P.changeRows (P.rescale a) x) :=
  rowEquiv_smul_d (P.changeCells (P.rescale a)) (a : R) (P.changeCells_rescale_d a) _ x

theorem changeRows_rescale_phi (x : P.RowSpace) :
    P.changeRows (P.rescale a) (P.rotationAction.φ x) =
      (P.rescale a).rotationAction.φ (P.changeRows (P.rescale a) x) := by
  unfold changeRows
  erw [rowEquiv_apply, rowEquiv_apply]
  exact P.rotationAction.mapRowComplex_horizontal (P.rescale a).rotationAction
    (P.changeCells (P.rescale a)).toLinearMap (P.changeCells_rescale_sigma a)
    (P.changeCells_rescale_epsilon a) _ x

/-- Rescaling the flag scales the internal differential and preserves the horizontal one. -/
theorem changeRows_rescale (x : P.RowSpace) :
    P.changeRows (P.rescale a) (((a : R) • P.rotationAction.δ + P.rotationAction.φ) x) =
      (P.rescale a).rotationAction.total.d (P.changeRows (P.rescale a) x) :=
  (map_add (P.changeRows (P.rescale a)) ((a : R) • P.rotationAction.δ x)
    (P.rotationAction.φ x)).trans
      (congrArg₂ (· + ·) (P.changeRows_rescale_delta a x) (P.changeRows_rescale_phi a x))

theorem changeRows_rescale_conj :
    (P.changeRows (P.rescale a)).conjRingEquiv
      ((a : R) • P.rotationAction.δ + P.rotationAction.φ) =
        (P.rescale a).rotationAction.total.d := by
  apply LinearMap.ext
  intro y
  let e := P.changeRows (P.rescale a)
  exact (P.changeRows_rescale a (e.symm y)).trans
    (congrArg (P.rescale a).rotationAction.total.d (e.apply_symm_apply y))

theorem hom_rescale_power :
    Nonempty (Hom ((a : R) • P.rotationAction.δ + P.rotationAction.φ) ≃ₗ[R]
      Hom (P.rescale a).rotationAction.total.d) :=
  hom_congr_differential _ _ (P.changeRows (P.rescale a)) (P.changeRows_rescale a)

end Flag
end FreeFlags
