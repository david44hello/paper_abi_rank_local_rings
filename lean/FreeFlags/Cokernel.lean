-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Algebraic

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {p b : ℕ} {ι : Type}
  {F : FlagFunctor R p} {ρ : R →+* R} {z : R}

namespace ComparisonMap

def loss : ℕ → ℕ
  | 0 => 0
  | n+1 => loss n + (n+1)

/-- Use the last-cell projection and the shifted attaching map. The kernel
estimate on the shifted prefix makes the obstruction to lifting vanish
after multiplication by z to the power n. -/
theorem cover (A : ComparisonMap F ρ ι z) (he : F.ExactOnCells) (hd : F.KillsDisks)
    (hs : F.ScalarLaw ρ)
    (P : Flag R p b) (y : RestrictAlong ρ (F.H P)) :
    ∃ x, A.map P x = z^(loss b) • y := by
  have step : ∀ {n} (V : Flag R p (n+1)), HasAttachment F V := by
    intro n V
    obtain ⟨j,k,U,w,i,q,h₁,h₂,h₃⟩ := attach_arrow V
    exact ⟨j,k,U,w,i,q,h₁,h₂,h₃ F (F.exactH he) (F.inverts he hd)⟩
  induction b with
  | zero =>
    have h : Flag.Morphism.scalar P (0 : R) = Flag.Morphism.id P :=
      Flag.Morphism.ext (Subsingleton.elim _ _)
    have hz : ∀ v : F.H P, v = 0 := by
      intro v
      have h' := F.induced_scalar hs P 0 v
      rwa [h, F.induced_id, LinearMap.id_apply, map_zero, zero_smul] at h'
    exact ⟨0, (map_zero _).trans (hz _).symm⟩
  | succ n ih =>
    obtain ⟨k,U,W,i,q,t,hex,hf⟩ := rotate_arrow P
    obtain ⟨hi,ht⟩ := hf F he hd (F.exactH he) (F.inverts he hd)
    obtain ⟨v,hv⟩ := A.lift k (pushMap ρ (F.induced q) y)
    have htq : pushMap ρ (F.induced t) (pushMap ρ (F.induced q) y) = 0 := ht y
    have htv : A.map W (tupleMap t.onH v) = 0 := by
      rw [A.natural, hv, map_smul, htq, smul_zero]
    have hk := A.kill step W _ htv
    have hk' : tupleMap t.onH (z^n • v) = 0 := by rw [map_smul, hk]
    choose u hu using fun s => (hex ((z^n • v) s)).mp (congrFun hk' s)
    have hu' : tupleMap q.onH u = z^n • v := funext hu
    have hzero : pushMap ρ (F.induced q) (z^(n+1) • y - A.map P u) = 0 := by
      rw [map_sub, map_smul, ← A.natural, hu', map_smul, hv, pow_succ, mul_smul, sub_self]
    obtain ⟨w,hw⟩ := (hi (z^(n+1) • y - A.map P u)).mp hzero
    change RestrictAlong ρ (F.H U) at w
    have hw' : pushMap ρ (F.induced i) w = z^(n+1) • y - A.map P u := hw
    obtain ⟨l,hl⟩ := ih U w
    refine ⟨tupleMap i.onH l + z^(loss n) • u, ?_⟩
    rw [map_add, A.natural, hl, map_smul, hw', map_smul, smul_sub, sub_add_cancel,
      loss, pow_add _ (loss n), mul_smul]

end ComparisonMap

/-- When z kills the cokernel, the image and the ordinary quotient by
ρ(z) bound the length after restriction along ρ. -/
theorem length_cover {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (ρ : R →+* R) (f : X →ₗ[R] RestrictAlong ρ Y) (z : R)
    (hl : ∀ y, ∃ x, f x = z • y) :
    Module.length R (RestrictAlong ρ Y) ≤ Module.length R X +
      Module.length R (RestrictAlong ρ (Y ⧸ LinearMap.range
      (ρ z • (LinearMap.id : Module.End R Y)))) := by
  let W := LinearMap.range (ρ z • (LinearMap.id : Module.End R Y))
  let g := pushMap ρ W.mkQ
  have hle : LinearMap.ker g ≤ f.range := by
    intro y hy
    change Y at y
    change W.mkQ y = 0 at hy
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ] at hy
    obtain ⟨a,ha⟩ := hy
    obtain ⟨x,hx⟩ := hl a
    exact ⟨x, hx.trans ha⟩
  have hex : Function.Exact (LinearMap.ker g).subtype g := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  exact (length_middle _ _ hex).trans (add_le_add
    ((Module.length_le_of_injective _ (Submodule.inclusion_injective hle)).trans
      (Module.length_le_of_surjective _ f.surjective_rangeRestrict)) le_rfl)

variable [Fact p.Prime] [CharP R p]

/-- A scalar homotopic to zero on a flag acts by zero after taking the
pth power and passing to the homology of its cyclic construction. -/
theorem tate_null (P : Flag R p b) (y : R)
    (h : ∃ H, P.D * H + H * P.D = y • (1 : Matrix (Fin b) (Fin b) R)) :
    ∀ x : (tateFunctor R p).H P, y^p • x = 0 := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨T, hT, ht⟩ := P.exists_homogeneous_nullhomotopy y S hS
  let F := tateFunctor R p
  have hom := F.homotopy tate_exact tate_disk (Flag.Morphism.scalar P y)
    (Flag.Morphism.scalar P 0) T (by rw [hT, Flag.Morphism.scalar_matrix,
      Flag.Morphism.scalar_matrix, zero_smul, sub_zero]) ht
  intro x
  have he := DFunLike.congr_fun hom x
  rwa [F.induced_scalar tate_scalars, F.induced_scalar tate_scalars, map_zero,
    zero_smul, frobenius_def] at he

end FreeFlags
