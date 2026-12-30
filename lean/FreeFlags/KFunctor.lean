-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Cone

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

/-- The Koszul differential with coefficients in M. -/
def koszulOn (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (xs : List R) :=
  (Differential.zero R M).koszul xs

variable {R A B C : Type} [CommRing R]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]

/-- A coefficient map acts on both summands at each cone step. -/
def koszulMap (f : A →ₗ[R] B) : (xs : List R) →
    (koszulOn R A xs).M →ₗ[R] (koszulOn R B xs).M
  | [] => f
  | _ :: xs => (koszulMap f xs).prodMap (koszulMap f xs)

theorem koszulMap_comm (f : A →ₗ[R] B) (xs : List R) (z : (koszulOn R A xs).M) :
    (koszulOn R B xs).d (koszulMap f xs z) = koszulMap f xs ((koszulOn R A xs).d z) := by
  induction xs with
  | nil => exact (map_zero f).symm
  | cons x xs ih =>
    let F := koszulMap f xs
    let a := (koszulOn R A xs).d
    let b := (koszulOn R B xs).d
    change (koszulOn R A xs).M × (koszulOn R A xs).M at z
    change (b (F z.1) + x • F z.2, -b (F z.2)) = (F (a z.1 + x • z.2), F (-a z.2))
    simp only [F, a, b, ih, map_add, map_smul, map_neg]

theorem koszulMap_injective (f : A →ₗ[R] B) (hf : Function.Injective f) (xs : List R) :
    Function.Injective (koszulMap f xs) := by
  induction xs with
  | nil => exact hf
  | cons _ _ ih => exact ih.prodMap ih

theorem koszulMap_surjective (f : A →ₗ[R] B) (hf : Function.Surjective f) (xs : List R) :
    Function.Surjective (koszulMap f xs) := by
  induction xs with
  | nil => exact hf
  | cons _ _ ih => exact ih.prodMap ih

theorem koszulMap_exact (i : A →ₗ[R] B) (j : B →ₗ[R] C) (hex : Function.Exact i j)
    (xs : List R) : Function.Exact (koszulMap i xs) (koszulMap j xs) := by
  induction xs with
  | nil => exact hex
  | cons _ xs ih =>
    let I := koszulMap i xs
    let J := koszulMap j xs
    change Function.Exact (I.prodMap I) (J.prodMap J)
    rw [LinearMap.exact_iff, LinearMap.ker_prodMap, LinearMap.range_prodMap]
    rw [LinearMap.exact_iff.mp ih]

/-- A short exact sequence of coefficients gives a subadditive bound on Koszul homology. -/
theorem koszulOn_len_subadditive (i : A →ₗ[R] B) (j : B →ₗ[R] C) (hi : Function.Injective i)
    (hj : Function.Surjective j) (hex : Function.Exact i j) (xs : List R) :
    (koszulOn R B xs).len ≤ (koszulOn R A xs).len + (koszulOn R C xs).len :=
  hom_length_subadditive _ _ _ (koszulOn R A xs).square (koszulOn R B xs).square
    (koszulOn R C xs).square (koszulMap i xs) (koszulMap j xs)
    (koszulMap_injective i hi xs) (koszulMap_surjective j hj xs) (koszulMap_exact i j hex xs)
    (koszulMap_comm i xs) (koszulMap_comm j xs)

@[simp]
theorem koszulMap_id (xs : List R) :
    koszulMap (LinearMap.id : A →ₗ[R] A) xs = LinearMap.id := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun f => f.prodMap f) ih

theorem koszulMap_comp (g : B →ₗ[R] C) (f : A →ₗ[R] B) (xs : List R) :
    koszulMap (g.comp f) xs = (koszulMap g xs).comp (koszulMap f xs) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun h => h.prodMap h) ih

theorem koszulMap_add (f g : A →ₗ[R] B) (xs : List R) :
    koszulMap (f + g) xs = koszulMap f xs + koszulMap g xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun h => h.prodMap h) ih

theorem koszulMap_smul (r : R) (f : A →ₗ[R] B) (xs : List R) :
    koszulMap (r • f) xs = r • koszulMap f xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun h => h.prodMap h) ih

/-- The restriction of the coefficient map to Koszul cycles. -/
def koszulCyclesMap (f : A →ₗ[R] B) (xs : List R) :
    LinearMap.ker (koszulOn R A xs).d →ₗ[R] LinearMap.ker (koszulOn R B xs).d :=
  (koszulMap f xs).restrict fun z hz => by
    rw [LinearMap.mem_ker, koszulMap_comm, LinearMap.mem_ker.mp hz, map_zero]

/-- The map on Koszul homology depends linearly on the coefficient map. -/
def koszulHomMap (xs : List R) :
    (A →ₗ[R] B) →ₗ[R] Hom (koszulOn R A xs).d →ₗ[R] Hom (koszulOn R B xs).d where
  toFun f := Submodule.mapQ _ _ (koszulCyclesMap f xs) (by
    intro z hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hz
    exact LinearMap.mem_range.mpr ⟨koszulMap f xs w, by rw [koszulMap_comm, hw]; rfl⟩)
  map_add' f g := by
    apply Submodule.quot_hom_ext
    intro z
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact DFunLike.congr_fun (koszulMap_add f g xs) z.val
  map_smul' r f := by
    apply Submodule.quot_hom_ext
    intro z
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    exact DFunLike.congr_fun (koszulMap_smul r f xs) z.val

@[simp]
theorem koszulHomMap_id (xs : List R) :
    koszulHomMap xs (LinearMap.id : A →ₗ[R] A) = LinearMap.id := by
  apply Submodule.quot_hom_ext
  intro z
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact DFunLike.congr_fun (koszulMap_id (A := A) xs) z.val

theorem koszulHomMap_comp (xs : List R) (g : B →ₗ[R] C) (f : A →ₗ[R] B) :
    koszulHomMap xs (g.comp f) = (koszulHomMap xs g).comp (koszulHomMap xs f) := by
  apply Submodule.quot_hom_ext
  intro z
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact DFunLike.congr_fun (koszulMap_comp g f xs) z.val

/-- A coefficient equivalence induces an equivalence of Koszul homology. -/
def koszulHomEquiv (e : A ≃ₗ[R] B) (xs : List R) :
    Hom (koszulOn R A xs).d ≃ₗ[R] Hom (koszulOn R B xs).d :=
  LinearEquiv.ofLinearMap (koszulHomMap xs e.toLinearMap) (koszulHomMap xs e.symm.toLinearMap)
    (by rw [← koszulHomMap_comp, e.comp_symm, koszulHomMap_id])
    (by rw [← koszulHomMap_comp, e.symm_comp, koszulHomMap_id])

theorem koszulOn_len_equiv (e : A ≃ₗ[R] B) (xs : List R) :
    (koszulOn R A xs).len = (koszulOn R B xs).len :=
  (koszulHomEquiv e xs).length_eq

variable (R A)

/-- Projections and inclusions split the homology of a finite power coordinatewise. -/
def koszulHomPiEquiv (xs : List R) (ι : Type) [Fintype ι] :
    Hom (koszulOn R (ι → A) xs).d ≃ₗ[R] (ι → Hom (koszulOn R A xs).d) := by
  classical
  let p : ι → (ι → A) →ₗ[R] A := fun i => LinearMap.proj i
  let s := LinearMap.single R (fun _ : ι => A)
  refine LinearEquiv.ofLinearMap (LinearMap.pi fun i => koszulHomMap xs (p i))
    (∑ i, (koszulHomMap xs (s i)).comp (LinearMap.proj i)) ?_ ?_
  · apply LinearMap.ext
    intro z
    funext i
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.id_apply, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [← LinearMap.comp_apply, ← koszulHomMap_comp, show (p i).comp (s i) = LinearMap.id from
        LinearMap.proj_comp_single_same R _ i, koszulHomMap_id, LinearMap.id_apply]
    · intro j _ hji
      rw [← LinearMap.comp_apply, ← koszulHomMap_comp, show (p i).comp (s j) = 0 from
        LinearMap.proj_comp_single_ne R _ i j hji.symm, map_zero, LinearMap.zero_apply]
    · simp
  · have split : ∑ i, (s i).comp (p i) = LinearMap.id :=
      LinearMap.lsum_single R (fun _ : ι => A) R
    have h := congrArg (koszulHomMap xs) split
    rw [map_sum, koszulHomMap_id] at h
    apply LinearMap.ext
    intro z
    simpa only [koszulHomMap_comp, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.pi_apply] using DFunLike.congr_fun h z

/-- Taking n copies of the coefficient module multiplies Koszul homology length by n. -/
theorem koszulOn_len_fin (xs : List R) (n : ℕ) :
    (koszulOn R (Fin n → A) xs).len = (n : ℕ∞) * (koszulOn R A xs).len := by
  unfold Differential.len
  rw [(koszulHomPiEquiv R A xs (Fin n)).length_eq, Module.length_pi]
  simp

end FreeFlags
