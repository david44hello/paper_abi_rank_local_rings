-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Direct

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {p b c : ℕ} {ι : Type}

/-- Apply a linear map to a tuple of classes. -/
def tupleMap {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) : (ι → M) →ₗ[R] (ι → N) :=
  LinearMap.pi fun i => f.comp (LinearMap.proj i)

def pushMap (ρ : R →+* R) {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) :
    RestrictAlong ρ M →ₗ[R] RestrictAlong ρ N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := f.map_smul (ρ r) x

/-- A natural homology comparison which on all one-cell flags is injective
and has cokernel killed by the same scalar z. -/
structure ComparisonMap (F : FlagFunctor R p) (ρ : R →+* R) (ι : Type) (z : R) where
  map : ∀ {n} (P : Flag R p n), (ι → homology P.D) →ₗ[R] RestrictAlong ρ (F.H P)
  natural : ∀ {n m} {P : Flag R p n} {Q : Flag R p m} (f : Flag.Morphism P Q) x,
    map Q (tupleMap f.onH x) = pushMap ρ (F.induced f) (map P x)
  inj : ∀ j, Function.Injective (map (point R p j))
  lift : ∀ j y, ∃ x, map (point R p j) x = z • y

def HasAttachment (F : FlagFunctor R p) {n} (V : Flag R p (n+1)) : Prop :=
  ∃ (j k : ZMod (period p)) (U : Flag R p n) (w : Flag.Morphism (point R p j) U)
    (i : Flag.Morphism U V) (q : Flag.Morphism V (point R p k)),
      Function.Exact i.onH q.onH ∧ (∀ x, i.onH (w.onH x) = 0) ∧
      Function.Exact (F.induced w) (F.induced i)

namespace ComparisonMap

variable {F : FlagFunctor R p} {ρ : R →+* R} {z : R}

/-- The cost of a flag of length b is at most b powers of the common
denominator. Exactness is needed only at the two middle objects. -/
theorem kill (A : ComparisonMap F ρ ι z)
    (step : ∀ {n} (V : Flag R p (n+1)), HasAttachment F V)
    (P : Flag R p b) (x : ι → homology P.D) (hx : A.map P x = 0) :
    z^b • x = 0 := by
  induction b with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨j, k, U, w, i, q, hex, hiw, hw⟩ := step P
    have hq : tupleMap q.onH x = 0 := by
      apply A.inj k
      rw [A.natural, hx, map_zero, map_zero]
    choose y hy using fun t => (hex (x t)).mp (congrFun hq t)
    have hy' : tupleMap i.onH y = x := funext hy
    have hu : pushMap ρ (F.induced i) (A.map U y) = 0 := by
      rw [← A.natural, hy', hx]
    obtain ⟨v, hv⟩ := (hw (A.map U y)).mp hu
    change RestrictAlong ρ (F.H (point R p j)) at v
    obtain ⟨a, ha⟩ := A.lift j v
    have hv' : pushMap ρ (F.induced w) v = A.map U y := hv
    have hyz : A.map U (z • y - tupleMap w.onH a) = 0 := by
      rw [map_sub, map_smul, A.natural, ha, map_smul, hv', sub_self]
    have hpush : tupleMap i.onH (tupleMap w.onH a) = 0 := funext fun t => hiw (a t)
    have hkill := congrArg (tupleMap (ι := ι) i.onH) (ih U _ hyz)
    rwa [map_smul, map_sub, map_smul, hy', hpush, sub_zero, smul_smul,
      ← pow_succ, map_zero] at hkill

end ComparisonMap

/-- Estimate a map of finite powers by the torsion in one summand. -/
theorem length_comparison {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [Fintype ι] (z : R) (f : (ι → X) →ₗ[R] Y)
    (hk : ∀ x, f x = 0 → z • x = 0) :
    (Fintype.card ι : ℕ∞) * Module.length R X ≤ Module.length R Y +
      (Fintype.card ι : ℕ∞) * Module.length R (LinearMap.ker (z • (LinearMap.id : Module.End R X))) := by
  let K := LinearMap.ker (z • (LinearMap.id : Module.End R X))
  let incl : (LinearMap.ker f) →ₗ[R] (ι → K) :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp (LinearMap.ker f).subtype).codRestrict K
      (fun x => LinearMap.mem_ker.mpr (congrFun (hk x.val x.property) i))
  have hinj : Function.Injective incl :=
    fun x y e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  have he : Function.Exact (LinearMap.ker f).subtype f := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  have hl := (length_middle _ _ he).trans
    (add_le_add (Module.length_le_of_injective incl hinj) le_rfl)
  rw [add_comm] at hl
  simpa only [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K] using hl

end FreeFlags
