-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Comparison
public import FreeFlags.Deform
public import FreeFlags.Small
public import FreeFlags.FrobRank
public import FreeFlags.KStep
public import FreeFlags.Devissage

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Filter IsLocalRing

variable {R k : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {p d b : ℕ}
  [Fact p.Prime] [CharP R p] [Field k] [Algebra k R]

/-- The form of Hilbert–Samuel growth needed here, with denominators cleared. -/
def SamuelLower (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ) : Prop :=
  ∃ H : ℕ, ∀ᶠ n : ℕ in atTop,
      (n : ℕ∞)^d ≤ (H : ℕ∞) * Module.length R (R ⧸ maximalIdeal R ^ n)

/-- The positive homology estimate of Lemma 2.1 at the smaller scale. -/
def PositiveBound (p : ℕ) (x : Fin d → R) : Prop :=
  ∃ B : ℕ, ∀ e : ℕ, (Koszul.kernel (paramList x (p^e))).len ≤
    (↑(B * (p^e)^(d-1) : ℕ) : ℕ∞)

theorem rows_upper (P : Flag R p b) (hf : h P.D < ⊤) (e : ℕ) (W : Rows P e) :
    h W.δ ≤ (↑(period p * b^(p-1) * pullLength P e : ℕ) : ℕ∞) := by
  rw [W.rows]
  let Q := P.baseChange (iterateFrobenius R p e)
  refine (mul_le_mul_right (Q.power_bound (p-1)) (period p : ℕ∞)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, cast_pullLength P hf, mul_assoc]
  exact le_rfl

omit [IsLocalRing R] [IsNoetherianRing R] in
def scalarUnit (R : Type) [CommRing R] [Algebra k R] : kˣ →* Rˣ :=
  Units.map (algebraMap k R).toMonoidHom

end FreeFlags
