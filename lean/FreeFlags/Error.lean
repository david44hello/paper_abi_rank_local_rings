-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.LowerKoszul
public import FreeFlags.KFunctor

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing
variable {R : Type} [CommRing R] {p b d : ℕ} [Fact p.Prime] [CharP R p]

def scaled (P : Flag R p b) (e : ℕ) (a : Rˣ) :=
  (a : R) • P.D.map (iterateFrobenius R p e)

/-- In prime characteristic p, pull a given scalar nullhomotopy back
by Frobenius and divide by the rescaling unit. -/
theorem scaled_null (P : Flag R p b) (e : ℕ) (a : Rˣ) (x : R) (c : ℕ)
    (S : Matrix (Fin b) (Fin b) R) (hS : P.D * S + S * P.D = x^c • (1 : Matrix (Fin b) (Fin b) R)) :
    ∃ U, scaled P e a * U + U * scaled P e a = x^(c*p^e) • (1 : Matrix (Fin b) (Fin b) R) := by
  let f := iterateFrobenius R p e
  refine ⟨(↑a⁻¹ : R) • S.map f, ?_⟩
  change ((a : R) • P.D.map f) * _ + _ * ((a : R) • P.D.map f) = _
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_smul, show (a : R) * (↑a⁻¹ : R) = 1 from a.val_inv,
    show (↑a⁻¹ : R) * (a : R) = 1 from a.inv_val, one_smul, one_smul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_add f (map_add f), hS, Matrix.map_smul' f _ _ (map_mul f),
    Matrix.map_one f (map_zero f) (map_one f), pow_mul]
  rfl

/-- For a flag of finite homology length over a local ring in prime
characteristic p, a tuple in the maximal ideal admits an exponent
independent of the Frobenius iterate and the rescaling unit. -/
theorem uniform_null [IsLocalRing R] (P : Flag R p b) (hf : h P.D < ⊤)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R) :
    ∃ c : ℕ, 0 < c ∧ ∀ (e : ℕ) (a : Rˣ) (y : R), y ∈ paramList x (c*p^e) →
      ∃ U, scaled P e a * U + U * scaled P e a = y • (1 : Matrix (Fin b) (Fin b) R) := by
  obtain ⟨c, hc, hh⟩ := P.exists_uniform_pow_nullhomotopy hf
  refine ⟨c, hc, ?_⟩
  intro e a y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  obtain ⟨S, hS⟩ := hh (x i) (hx i)
  exact scaled_null P e a (x i) c S hS

end FreeFlags
