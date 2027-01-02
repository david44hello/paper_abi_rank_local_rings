-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Direct

@[expose] public section

noncomputable section
open scoped Matrix
namespace FreeFlags

open _root_.FreeFlags.Flag

variable {R : Type} [CommRing R] {p b c : ℕ} {P : Flag R p b} {Q : Flag R p c}

/-- Evaluation at the unique coordinate identifies the homology of a point with R. -/
def pointEquiv (R : Type) [CommRing R] (p : ℕ) (j : ZMod (period p)) :
    homology (point R p j).D ≃ₗ[R] R :=
  let P := point R p j
  let ev : LinearMap.ker P.D.mulVecLin →ₗ[R] R :=
    (LinearMap.proj 0).comp (LinearMap.ker P.D.mulVecLin).subtype
  let e : homology P.D →ₗ[R] R := P.total.boundaries.liftQ ev (by
    intro x hx
    change x.val ∈ LinearMap.range P.D.mulVecLin at hx
    obtain ⟨y, hy⟩ := hx
    change x.val 0 = 0
    rw [← hy]
    simp [P, point])
  { e with
    invFun := fun r => P.total.boundaries.mkQ ⟨fun _ => r, by
      change P.D.mulVecLin (fun _ => r) = 0
      simp [P, point]⟩
    left_inv := by
      intro x
      obtain ⟨x, rfl⟩ := P.total.boundaries.mkQ_surjective x
      apply congrArg P.total.boundaries.mkQ
      apply Subtype.ext
      funext i
      fin_cases i
      rfl
    right_inv := fun _ => rfl }

namespace DirectYoneda

/-- Project a vector to degree j and make it the sole column of a matrix. -/
def column (P : Flag R p b) (j : ZMod (period p)) (x : Fin b → R) :
    Matrix (Fin b) (Fin 1) R :=
  Matrix.of fun i _ => if P.degree i = j then x i else 0

theorem column_graded (j : ZMod (period p)) (x : Fin b → R) (i : Fin b) (t : Fin 1)
    (h : column P j x i t ≠ 0) : P.degree i = j := by
  by_contra hne
  simp [column, hne] at h

/-- Moving the degree projection through a homogeneous matrix shifts the degree. -/
theorem mul_column (M : Matrix (Fin c) (Fin b) R) (s : ZMod (period p))
    (hM : ∀ i k, M i k ≠ 0 → Q.degree i + s = P.degree k)
    (j : ZMod (period p)) (x : Fin b → R) :
    M * column P (j + s) x = column Q j (M *ᵥ x) := by
  ext i t
  have h (k : Fin b) : M i k * column P (j + s) x k t =
      if Q.degree i = j then M i k * x k else 0 := by
    by_cases hk : M i k = 0
    · simp [hk]
    · simp [column, ← hM i k hk, mul_ite]
  rw [Matrix.mul_apply]
  simp_rw [h]
  by_cases hi : Q.degree i = j <;> simp [column, hi, Matrix.mulVec_apply_eq_sum]

theorem D_column (P : Flag R p b) (j : ZMod (period p)) (x : Fin b → R) :
    P.D * column P (j + 1) x = column P j (P.D *ᵥ x) :=
  mul_column P.D 1 (fun i k h => eq_sub_iff_add_eq.mp (P.graded i k h)) j x

/-- A cycle gives one chain map from each point, by homogeneous projection. -/
def fromPoint (P : Flag R p b) (j : ZMod (period p)) (x : LinearMap.ker P.D.mulVecLin) :
    Morphism (point R p j) P where
  matrix := column P j x.val
  graded := column_graded j x.val
  chain := by
    have hx : P.D *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
    have h := D_column P (j - 1) x.val
    rw [sub_add_cancel, hx] at h
    change column P j x.val * 0 = P.D * column P j x.val
    rw [Matrix.mul_zero, h]
    ext i t
    simp [column]

theorem fromPoint_add (j : ZMod (period p)) (x y : LinearMap.ker P.D.mulVecLin) :
    fromPoint P j (x + y) = (fromPoint P j x).plus (fromPoint P j y) := by
  apply Morphism.ext
  ext i t
  by_cases hi : P.degree i = j <;> simp [fromPoint, column, Morphism.plus, hi]

theorem fromPoint_smul (j : ZMod (period p)) (r : R) (x : LinearMap.ker P.D.mulVecLin) :
    fromPoint P j (r • x) = (fromPoint P j x).comp (Morphism.scalar (point R p j) r) := by
  apply Morphism.ext
  change column P j (r • x.val) = column P j x.val * (r • 1)
  rw [Matrix.mul_smul, Matrix.mul_one]
  ext i t
  by_cases hi : P.degree i = j <;> simp [column, hi]

def push (f : Morphism P Q) (x : LinearMap.ker P.D.mulVecLin) : LinearMap.ker Q.D.mulVecLin :=
  ⟨f.matrix *ᵥ x.val, by
    have hx : P.D *ᵥ x.val = 0 := LinearMap.mem_ker.mp x.property
    change Q.D *ᵥ (f.matrix *ᵥ x.val) = 0
    rw [Matrix.mulVec_mulVec, ← f.chain, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]⟩

theorem fromPoint_push (f : Morphism P Q) (j : ZMod (period p))
    (x : LinearMap.ker P.D.mulVecLin) :
    fromPoint Q j (push f x) = f.comp (fromPoint P j x) := by
  apply Morphism.ext
  change column Q j (f.matrix *ᵥ x.val) = f.matrix * column P j x.val
  symm
  simpa only [add_zero] using mul_column (P := P) (Q := Q) f.matrix 0
    (fun i k h => (add_zero _).trans (f.graded i k h)) j x.val

theorem fromPoint_self (j : ZMod (period p))
    (x : LinearMap.ker (point R p j).D.mulVecLin) :
    fromPoint (point R p j) j x = Morphism.scalar (point R p j) (x.val 0) := by
  apply Morphism.ext
  ext i t
  fin_cases i
  fin_cases t
  simp [fromPoint, column, point]

theorem fromPoint_other {j k : ZMod (period p)} (h : k ≠ j)
    (x : LinearMap.ker (point R p j).D.mulVecLin) :
    fromPoint (point R p j) k x = fromPoint (point R p j) k 0 := by
  apply Morphism.ext
  ext i t
  simp [fromPoint, column, point, Ne.symm h]

end DirectYoneda

namespace FlagFunctor

open DirectYoneda

variable (F : FlagFunctor R p) {ρ : R →+* R}

theorem induced_scalar (hs : F.ScalarLaw ρ) (P : Flag R p b) (r : R) (x : F.H P) :
    F.induced (Morphism.scalar P r) x = ρ r • x := by
  obtain ⟨x, rfl⟩ := (F.obj P).boundaries.mkQ_surjective x
  rw [induced, homMap_mkQ, ← map_smul]
  apply congrArg (F.obj P).boundaries.mkQ
  exact Subtype.ext (hs P r x.val)

/-- Evaluation on the degree-j part is linear for the input action on the target. -/
def yonedaComponent (ha : F.Adds) (hs : F.ScalarLaw ρ) (w : ∀ j, F.H (point R p j))
    (P : Flag R p b) (j : ZMod (period p)) :
    LinearMap.ker P.D.mulVecLin →ₗ[R] RestrictAlong ρ (F.H P) where
  toFun x := F.induced (fromPoint P j x) (w j)
  map_add' x y := by
    rw [fromPoint_add, ha, LinearMap.add_apply]
    rfl
  map_smul' r x := by
    rw [fromPoint_smul, F.induced_comp, LinearMap.comp_apply, F.induced_scalar hs, map_smul]
    rfl

/-- Project a boundary witness to degree j+1 for the required nullhomotopy. -/
theorem induced_fromPoint_boundary (he : F.ExactOnCells) (hd : F.KillsDisks)
    (P : Flag R p b) (j : ZMod (period p)) (x : LinearMap.ker P.D.mulVecLin)
    (hx : x ∈ P.total.boundaries) :
    F.induced (fromPoint P j x) = F.induced (fromPoint P j 0) := by
  change x.val ∈ LinearMap.range P.D.mulVecLin at hx
  obtain ⟨y, hy⟩ := hx
  change P.D *ᵥ y = x.val at hy
  apply F.homotopy he hd _ _ (column P (j + 1) y)
  · change column P j x.val - column P j 0 =
      P.D * column P (j + 1) y + column P (j + 1) y * 0
    rw [D_column, hy, Matrix.mul_zero, add_zero]
    ext i t
    simp [column]
  · exact column_graded (j + 1) y

variable (he : F.ExactOnCells) (hd : F.KillsDisks) (ha : F.Adds) (hs : F.ScalarLaw ρ)
  (w : ∀ j, F.H (point R p j))

/-- The degree-j evaluation descends to cycles modulo boundaries. -/
def yonedaDegree (P : Flag R p b) (j : ZMod (period p)) :
    homology P.D →ₗ[R] RestrictAlong ρ (F.H P) :=
  P.total.boundaries.liftQ (F.yonedaComponent ha hs w P j) (by
    intro x hx
    change LinearMap.ker P.D.mulVecLin at x
    change F.induced (fromPoint P j x) (w j) = 0
    rw [F.induced_fromPoint_boundary he hd P j x hx]
    exact map_zero (F.yonedaComponent ha hs w P j))

local instance (p : ℕ) : NeZero (period p) := ⟨(period_pos p).ne'⟩

/-- Evaluate the maps from all points on the chosen classes and sum over the grading. -/
def yoneda (P : Flag R p b) : homology P.D →ₗ[R] RestrictAlong ρ (F.H P) :=
  ∑ j, F.yonedaDegree he hd ha hs w P j

theorem yoneda_mkQ (P : Flag R p b) (x : LinearMap.ker P.D.mulVecLin) :
    F.yoneda he hd ha hs w P (P.total.boundaries.mkQ x) =
      (∑ j, F.induced (fromPoint P j x) (w j) : F.H P) := by
  exact LinearMap.sum_apply Finset.univ (F.yonedaDegree he hd ha hs w P)
    (P.total.boundaries.mkQ x : homology P.D)

/-- Taking homogeneous components commutes with every degree-zero chain map. -/
theorem yoneda_natural (f : Morphism P Q) (x : homology P.D) :
    F.yoneda he hd ha hs w Q (f.onH x) =
      F.induced f (F.yoneda he hd ha hs w P x) := by
  obtain ⟨x, rfl⟩ := P.total.boundaries.mkQ_surjective x
  change LinearMap.ker P.D.mulVecLin at x
  refine (F.yoneda_mkQ he hd ha hs w Q (push f x)).trans ?_
  refine Eq.trans ?_ (congrArg (F.induced f) (F.yoneda_mkQ he hd ha hs w P x)).symm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [fromPoint_push, F.induced_comp, LinearMap.comp_apply]

/-- At a point only its own degree contributes, acting by the input scalar law. -/
theorem yoneda_point (j : ZMod (period p)) (x : homology (point R p j).D) :
    F.yoneda he hd ha hs w (point R p j) x =
      (ρ (pointEquiv R p j x) • w j : F.H (point R p j)) := by
  obtain ⟨x, rfl⟩ := (point R p j).total.boundaries.mkQ_surjective x
  change LinearMap.ker (point R p j).D.mulVecLin at x
  refine (F.yoneda_mkQ he hd ha hs w (point R p j) x).trans ?_
  change (∑ k, F.induced (fromPoint (point R p j) k x) (w k)) = ρ (x.val 0) • w j
  rw [Finset.sum_eq_single j]
  · rw [fromPoint_self, F.induced_scalar hs]
  · intro k _ hk
    rw [fromPoint_other hk]
    exact map_zero (F.yonedaComponent ha hs w (point R p j) k)
  · simp

include he hd ha hs in
/-- A family of homology classes on points gives a natural linear comparison. -/
theorem exists_yoneda :
    ∃ α : ∀ {n} (U : Flag R p n), homology U.D →ₗ[R] RestrictAlong ρ (F.H U),
      (∀ {m n} {U : Flag R p m} {V : Flag R p n} (f : Morphism U V) (x : homology U.D),
        α V (f.onH x) = F.induced f (α U x)) ∧
      (∀ j (x : homology (point R p j).D),
        α (point R p j) x = (ρ (pointEquiv R p j x) • w j : F.H (point R p j))) :=
  ⟨fun U => F.yoneda he hd ha hs w U, F.yoneda_natural he hd ha hs w,
    F.yoneda_point he hd ha hs w⟩

end FlagFunctor
end FreeFlags
