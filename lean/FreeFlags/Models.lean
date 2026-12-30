-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.CellTensor
public import FreeFlags.Split
public import FreeFlags.ScalarAction
public import FreeFlags.Tate

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {p : ℕ}

namespace FlagFunctor

variable (F : FlagFunctor R p)

def ExactOnCells : Prop :=
  ∀ {a b c} {U : Flag R p a} {P : Flag R p b} {Q : Flag R p c}
    (i : Flag.Morphism U P) (j : Flag.Morphism P Q), Adapted i j →
      ExactModulo (F.obj U) (F.obj P) (F.obj Q) (F.map i) (F.map j)

/-- A choice of one generator in each residue degree, for functors whose
value on the rank-one generator has this form. -/
def UnitRows : Prop :=
  let U := generator R p
  (F.obj U).d = 0 ∧
    ∃ e : (F.obj U).M ≃ₗ[R] (Fin (period p) → R), ∀ x i,
      e (F.parity U x) i = (if i.val = 0 then (1 : R) else -1) * e x i

end FlagFunctor

variable [Fact p.Prime] [CharP R p]

theorem scaled_tate_homology {b : ℕ} (P : Flag R p b) (e : ℕ) (a : Rˣ) :
    Nonempty (Hom (P.input e a).rotationAction.total.d ≃ₗ[R]
      homology ((cyclicRows P e).matrix a)) := by
  let U := P.pull e
  let A := U.rotationAction
  obtain ⟨g⟩ := U.hom_rescale_power a
  let L := (a : R) • A.δ + A.φ
  have he : (cyclicRows P e).matrix a = LinearMap.toMatrix U.rowBasis U.rowBasis L := by
    rw [show L = (a : R) • A.δ + A.φ from rfl, map_add, map_smul]
    rfl
  rw [he]
  exact ⟨g.symm.trans (TateAction.homMatrixEquiv U.rowBasis L)⟩

/-- Restrict both modules of a linear equivalence along the same map. -/
def restrictEquiv (ρ : R →+* R) {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (g : M ≃ₗ[R] N) :
    RestrictAlong ρ M ≃ₗ[R] RestrictAlong ρ N where
  toFun := g
  invFun := g.symm
  left_inv := g.left_inv
  right_inv := g.right_inv
  map_add' := g.map_add
  map_smul' r x := g.map_smul (ρ r) x

end FreeFlags
