-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Powers

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R : Type} [CommRing R] {p : ℕ}

namespace Differential

variable (W : Differential R)

/-- The two copies of the internal complex in the odd characteristic resolution. -/
abbrev double : Differential R where
  M := W.M × W.M
  d := W.d.prodMap W.d
  square x := Prod.ext (W.square x.1) (W.square x.2)

/-- Passing from cycles to homology separately in each row. -/
def doubleHomEquiv : Hom W.double.d ≃ₗ[R] Hom W.d × Hom W.d := by
  let B := (LinearMap.range W.d).comap (LinearMap.ker W.d).subtype
  let D := W.d.prodMap W.d
  let split : LinearMap.ker D →ₗ[R] LinearMap.ker W.d × LinearMap.ker W.d :=
    { toFun := fun x =>
        (⟨x.1.1, congrArg Prod.fst (LinearMap.mem_ker.mp x.2)⟩,
         ⟨x.1.2, congrArg Prod.snd (LinearMap.mem_ker.mp x.2)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q := (B.mkQ.prodMap B.mkQ).comp split
  have hq : Function.Surjective q := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := B.mkQ_surjective a
    obtain ⟨y, rfl⟩ := B.mkQ_surjective b
    exact ⟨⟨(x.1, y.1), LinearMap.mem_ker.mpr
      (Prod.ext (LinearMap.mem_ker.mp x.2) (LinearMap.mem_ker.mp y.2))⟩, rfl⟩
  have hk : (LinearMap.range D).comap (LinearMap.ker D).subtype = LinearMap.ker q := by
    ext x
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.range_prodMap, Submodule.mem_prod]
    change _ ↔ (B.mkQ (split x).1, B.mkQ (split x).2) = (0, 0)
    rw [Prod.mk.injEq, ← LinearMap.mem_ker, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    rfl
  exact (Submodule.quotEquivOfEq _ _ hk).trans (q.quotKerEquivOfSurjective hq)

theorem double_len : W.double.len = 2 * W.len := by
  rw [len, W.doubleHomEquiv.length_eq, Module.length_prod, two_mul]
  rfl

/-- Select the row module and internal differential together, so their instances
do not depend on a choice of cyclic action. -/
abbrev rowComplex : Bool → Differential R
  | true => W
  | false => W.double

abbrev rows (p : ℕ) := W.rowComplex (decide (p = 2))

theorem rows_len (p : ℕ) : (W.rows p).len = (period p : ℕ∞) * W.len := by
  by_cases hp : p = 2
  · simp [rows, rowComplex, period, hp]
  · simp [rows, rowComplex, period, hp, double_len]

/-- A basis on the internal complex gives a basis of all resolution rows. -/
def rowsBasis (p : ℕ) {n : ℕ} (b : Module.Basis (Fin n) R W.M) :
    Module.Basis (Fin (period p * n)) R (W.rows p).M := by
  by_cases hp : p = 2
  · rw [rows, decide_eq_true hp, period, ite_eq_left hp, one_mul]
    exact b
  · rw [rows, decide_eq_false hp, period, ite_eq_right hp, two_mul]
    exact (b.prod b).reindex finSumFinEquiv

end Differential

/-- A cyclic chain action together with the internal parity operator. -/
structure TateAction (W : Differential R) (p : ℕ) [Fact p.Prime] where
  σ : Module.End R W.M
  ε : Module.End R W.M
  order : σ ^ p = 1
  involution : ε * ε = 1
  d_comm : Commute W.d σ
  ε_comm : Commute ε σ
  d_ε : W.d * ε + ε * W.d = 0

namespace TateAction

section Coordinates

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An intertwining linear equivalence transports cycles and boundaries. -/
def homEquiv (f : Module.End R M) (g : Module.End R N) (e : M ≃ₗ[R] N)
    (he : ∀ x, e (f x) = g (e x)) : Hom f ≃ₗ[R] Hom g := by
  have hk : (LinearMap.ker f).map e.toLinearMap = LinearMap.ker g := by
    ext y
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
      ← e.map_eq_zero_iff, he, e.apply_symm_apply]
  refine Submodule.Quotient.equiv _ _ (e.ofSubmodules _ _ hk) ?_
  ext y
  rw [Submodule.mem_map_equiv]
  change e.symm y.1 ∈ LinearMap.range f ↔ y.1 ∈ LinearMap.range g
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, by rw [← he, hx, e.apply_symm_apply]⟩
  · rintro ⟨x, hx⟩
    exact ⟨e.symm x, e.injective (by rw [he, e.apply_symm_apply, hx, e.apply_symm_apply])⟩

/-- Homology in the original module and in coordinates, related by conjugation. -/
def homMatrixEquiv {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R M)
    (f : Module.End R M) : Hom f ≃ₗ[R] Hom (LinearMap.toMatrix b b f).mulVecLin :=
  homEquiv _ _ b.equivFun fun x => (LinearMap.toMatrix_mulVec_repr b b f x).symm

theorem h_toMatrix {n : ℕ} (b : Module.Basis (Fin n) R M) (f : Module.End R M) :
    h (LinearMap.toMatrix b b f) = Module.length R (Hom f) :=
  (homMatrixEquiv b f).length_eq.symm

end Coordinates

variable {W : Differential R} [Fact p.Prime] (A : TateAction W p)

/-- The cyclic norm, including the identity summand. -/
def norm : Module.End R W.M := ∑ j ∈ Finset.range p, A.σ ^ j

theorem norm_mul_sub : A.norm * (1 - A.σ) = 0 := by
  rw [norm, geom_sum_mul_neg, A.order, sub_self]

theorem sub_mul_norm : (1 - A.σ) * A.norm = 0 := by
  rw [norm, mul_neg_geom_sum, A.order, sub_self]

theorem commute_norm {f : Module.End R W.M} (hf : Commute f A.σ) : Commute f A.norm :=
  Commute.sum_right _ _ _ fun j _ => hf.pow_right j

private theorem signed_mul {f : Module.End R W.M} (hf : Commute A.ε f)
    (g : Module.End R W.M) : A.ε * f * (A.ε * g) = f * g := by
  rw [← mul_assoc, mul_assoc A.ε f, ← hf.eq, ← mul_assoc, A.involution, one_mul]

private theorem signed_anticommute {f : Module.End R W.M} (hf : Commute W.d f) :
    W.d * (A.ε * f) + (A.ε * f) * W.d = 0 := by
  rw [mul_assoc A.ε f, ← hf.eq, ← mul_assoc, ← mul_assoc, ← add_mul, A.d_ε, zero_mul]

/-- The difference goes from the first row to the second, the norm returns
from the second to the first. Both carry the internal sign. -/
def φOdd : Module.End R (W.M × W.M) :=
  ((A.ε * A.norm).comp (LinearMap.snd R W.M W.M)).prod
    ((A.ε * (1 - A.σ)).comp (LinearMap.fst R W.M W.M))

theorem φOdd_apply (x y : W.M) :
    A.φOdd (x, y) = (A.ε (A.norm y), A.ε (x - A.σ x)) := rfl

theorem φOdd_square : A.φOdd * A.φOdd = 0 := by
  have h₁ := (A.signed_mul (A.commute_norm A.ε_comm) (1 - A.σ)).trans A.norm_mul_sub
  have h₂ := (A.signed_mul ((Commute.one_right A.ε).sub_right A.ε_comm) A.norm).trans
    A.sub_mul_norm
  exact LinearMap.ext fun x =>
    Prod.ext (LinearMap.congr_fun h₁ x.1) (LinearMap.congr_fun h₂ x.2)

theorem φOdd_anticommute :
    W.d.prodMap W.d * A.φOdd + A.φOdd * W.d.prodMap W.d = 0 := by
  have h₁ := A.signed_anticommute (A.commute_norm A.d_comm)
  have h₂ := A.signed_anticommute ((Commute.one_right W.d).sub_right A.d_comm)
  exact LinearMap.ext fun x =>
    Prod.ext (LinearMap.congr_fun h₁ x.2) (LinearMap.congr_fun h₂ x.1)

section Two

variable (C : TateAction W 2) [CharP R 2]

private theorem twice (f : Module.End R W.M) : f + f = 0 := by
  rw [← one_smul R f, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]

/-- At two, the identity supplies the parity involution. -/
def ofTwo (σ : Module.End R W.M) (hσ : σ ^ 2 = 1) (hd : Commute W.d σ) :
    TateAction W 2 where
  σ := σ
  ε := 1
  order := hσ
  involution := one_mul _
  d_comm := hd
  ε_comm := Commute.one_left _
  d_ε := by rw [mul_one, one_mul, twice]

theorem φTwo_square : (1 + C.σ) * (1 + C.σ) = 0 := by
  rw [add_mul, one_mul, mul_add, mul_one, ← pow_two, C.order, add_comm C.σ, twice]

theorem φTwo_anticommute : W.d * (1 + C.σ) + (1 + C.σ) * W.d = 0 := by
  rw [((Commute.one_right W.d).add_right C.d_comm).eq, twice]

end Two

/-- The horizontal operator on either choice of row module. -/
def rowHorizontal : (oneRow : Bool) → Module.End R (W.rowComplex oneRow).M
  | true => show Module.End R W.M from 1 + A.σ
  | false => A.φOdd

abbrev δ (_A : TateAction W p) : Module.End R (W.rows p).M := (W.rows p).d

abbrev φ : Module.End R (W.rows p).M := A.rowHorizontal (decide (p = 2))

theorem φ_two_apply (C : TateAction W 2) (x : W.M) : C.φ x = x + C.σ x := rfl

theorem δ_square : A.δ * A.δ = 0 := LinearMap.ext (W.rows p).square

theorem δ_length : Module.length R (Hom A.δ) = (period p : ℕ∞) * W.len := W.rows_len p

section Total

variable [CharP R p]

theorem φ_square : A.φ * A.φ = 0 := by
  unfold φ Differential.rows
  generalize hb : decide (p = 2) = b
  cases b with
  | false => exact A.φOdd_square
  | true =>
    obtain rfl := of_decide_eq_true hb
    exact A.φTwo_square

theorem anticommute : A.δ * A.φ + A.φ * A.δ = 0 := by
  unfold δ φ Differential.rows
  generalize hb : decide (p = 2) = b
  cases b with
  | false => exact A.φOdd_anticommute
  | true =>
    obtain rfl := of_decide_eq_true hb
    exact A.φTwo_anticommute

/-- The internal differential plus a scalar multiple of the horizontal one. -/
theorem deform_square (t : R) : (A.δ + t • A.φ) * (A.δ + t • A.φ) = 0 := by
  rw [add_mul, mul_add, mul_add, A.δ_square, zero_add, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, A.φ_square, smul_zero, smul_zero,
    add_zero, ← smul_add, A.anticommute, smul_zero]

def deform (t : R) : Differential R where
  M := (W.rows p).M
  d := A.δ + t • A.φ
  square x := LinearMap.congr_fun (A.deform_square t) x

/-- The Tate differential at parameter one. -/
def total : Differential R where
  M := (W.rows p).M
  d := A.δ + A.φ
  square x := LinearMap.congr_fun (show (A.δ + A.φ) * (A.δ + A.φ) = 0 by
    simpa only [one_smul] using A.deform_square 1) x

@[simp] theorem deform_zero : A.deform 0 = W.rows p := by
  simp [deform, δ]

@[simp] theorem deform_one : A.deform 1 = A.total := by
  simp [deform, total]

end Total

section Matrices

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R (W.rows p).M)

def δMatrix : Matrix ι ι R := LinearMap.toMatrix b b A.δ

def φMatrix : Matrix ι ι R := LinearMap.toMatrix b b A.φ

theorem δMatrix_square : A.δMatrix b * A.δMatrix b = 0 := by
  rw [δMatrix, ← LinearMap.toMatrix_mul, A.δ_square, map_zero]

theorem φMatrix_square [CharP R p] : A.φMatrix b * A.φMatrix b = 0 := by
  rw [φMatrix, ← LinearMap.toMatrix_mul, A.φ_square, map_zero]

theorem matrix_anticommute [CharP R p] :
    A.δMatrix b * A.φMatrix b + A.φMatrix b * A.δMatrix b = 0 := by
  rw [δMatrix, φMatrix, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    ← map_add, A.anticommute, map_zero]

end Matrices

variable {n : ℕ} (b : Module.Basis (Fin n) R (W.rows p).M)

theorem h_δMatrix : h (A.δMatrix b) = (period p : ℕ∞) * W.len :=
  (h_toMatrix b A.δ).trans A.δ_length

theorem h_φMatrix : h (A.φMatrix b) = Module.length R (Hom A.φ) :=
  h_toMatrix b A.φ

variable [CharP R p]

theorem h_deform (t : R) : h (A.δMatrix b + t • A.φMatrix b) = (A.deform t).len := by
  rw [δMatrix, φMatrix, ← map_smul, ← map_add, h_toMatrix]
  rfl

theorem h_total : h (A.δMatrix b + A.φMatrix b) = A.total.len := by
  rw [δMatrix, φMatrix, ← map_add, h_toMatrix]
  rfl

end TateAction

end FreeFlags
