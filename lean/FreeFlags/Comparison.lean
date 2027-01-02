-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Error
public import FreeFlags.Generic
public import FreeFlags.KRestrict

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing

variable {R : Type} [CommRing R] {p b d : ℕ} [Fact p.Prime] [CharP R p]

/-- The p-fold tensor power, before adding the resolution differential. -/
def internal (P : Flag R p b) (e : ℕ) :=
  (P.baseChange (iterateFrobenius R p e)).power (p-1)

/-- A choice of common coordinates for the internal and horizontal
differentials on the resolution rows of the tensor power. -/
structure Rows (P : Flag R p b) (e : ℕ) where
  n : ℕ
  δ : Matrix (Fin n) (Fin n) R
  φ : Matrix (Fin n) (Fin n) R
  sq₁ : δ * δ = 0
  sq₂ : φ * φ = 0
  mixed : δ * φ + φ * δ = 0
  rows : h δ = period p * (internal P e).len

def Rows.matrix {P : Flag R p b} {e : ℕ} (W : Rows P e) (a : Rˣ) := (a : R) • W.δ + W.φ

/-- Algebraic data needed from the bounded Koszul calculation, quantified
over every finite module of dimension at most d-1. -/
def ModuleBound (p : ℕ) (x : Fin d → R) : Prop :=
  ∀ (N : Type) [AddCommGroup N] [Module R N] [Module.Finite R N],
    Module.supportDim R N < d → ∀ c : ℕ, 0 < c → ∃ B : ℕ, ∀ e : ℕ,
      (koszulOn R N (paramList x (c*p^e))).len ≤ ↑(B * (p^e)^(d-1) : ℕ)

theorem scaled_length (P : Flag R p b) (e : ℕ) (a : Rˣ) :
    h (scaled P e a) = h (P.D.map (iterateFrobenius R p e)) := by
  let D := P.D.map (iterateFrobenius R p e)
  have he : ((a : R) • D).mulVecLin = (a : R) • D.mulVecLin :=
    LinearMap.ext fun v => Matrix.smul_mulVec (a : R) D v
  obtain ⟨g⟩ := hom_rescale D.mulVecLin (a : R) a.isUnit
  change h ((a : R) • D) = h D
  unfold h homology
  rw [he]
  exact g.length_eq

end FreeFlags
