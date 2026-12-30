-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.GenericCells
public import FreeFlags.Additive
public import FreeFlags.DirectYoneda
public import FreeFlags.AttachArrow

@[expose] public section

noncomputable section
namespace FreeFlags

variable {R : Type} [CommRing R] {p r : ℕ}

/-- Extend all the columns of a comparison on points to all free flags.
Only additivity on homology is needed. -/
theorem compare_on_points {ι : Type} [Fintype ι] (F : FlagFunctor R p)
    (he : F.ExactOnCells) (hd : F.KillsDisks) (ρ : R →+* R) (hs : F.ScalarLaw ρ)
    (z : R) (hg : ∀ j : ZMod (period p),
      ∃ g : (ι → R) →ₗ[R] RestrictAlong ρ (F.H (point R p j)),
        Function.Injective g ∧ ∀ y, ∃ x, g x = z • y) :
    Nonempty (ComparisonMap F ρ ι z) := by
  classical
  choose g hi hl using hg
  let w (i : ι) (j : ZMod (period p)) : F.H (point R p j) := g j (Pi.single i 1)
  have ha : F.Adds := F.adds (F.exactH he) ρ hs
  let T (i : ι) {n} (U : Flag R p n) := F.yoneda he hd ha hs (w i) U
  let L {n} (U : Flag R p n) : (ι → homology U.D) →ₗ[R] RestrictAlong ρ (F.H U) :=
    ∑ i, (T i U).comp (LinearMap.proj i)
  have hL (j) (x : ι → homology (point R p j).D) :
      L (point R p j) x = g j (fun i => pointEquiv R p j (x i)) := by
    let a := fun i => pointEquiv R p j (x i)
    have hsum : ∑ i, a i • Pi.single i (1 : R) = a := by
      funext t
      simp [Finset.sum_apply, Pi.single_apply]
    change L (point R p j) x = g j a
    conv_rhs => rw [← hsum, map_sum]
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact F.yoneda_point he hd ha hs (w i) j (x i)
  refine ⟨⟨@L, ?_, ?_, ?_⟩⟩
  · intro n m P Q f x
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact F.yoneda_natural he hd ha hs (w i) f (x i)
  · intro j x y h
    rw [hL, hL] at h
    exact funext fun i => (pointEquiv R p j).injective (congrFun (hi j h) i)
  · intro j y
    obtain ⟨x, hx⟩ := hl j y
    refine ⟨fun i => (pointEquiv R p j).symm (x i), ?_⟩
    simpa only [hL, LinearEquiv.apply_symm_apply] using hx

variable [Fact p.Prime] [CharP R p]

theorem tate_attachment {n} (V : Flag R p (n+1)) : HasAttachment (tateFunctor R p) V := by
  obtain ⟨j,k,U,w,i,q,h₁,h₂,h₃⟩ := attach_arrow V
  exact ⟨j,k,U,w,i,q,h₁,h₂,h₃ _ (FlagFunctor.exactH _ tate_exact) tate_inverts⟩

theorem tate_comparison [IsDomain R] [Module.Finite R (FrobPush R p R)]
    (hr : Module.finrank R (FrobPush R p R) = r) :
    ∃ z : R, z ≠ 0 ∧ Nonempty (ComparisonMap (tateFunctor R p)
      (frobenius R p) (CellIndex p r) z) := by
  obtain ⟨z,hz,hg⟩ := tate_generic_cells hr
  exact ⟨z,hz,compare_on_points _ tate_exact tate_disk _ tate_scalars z hg⟩

end FreeFlags
