-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Lower
public import FreeFlags.Scalar
public import FreeFlags.Augment
public import FreeFlags.Exact
public import FreeFlags.SupportChange
public import FreeFlags.Bounded

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open Filter IsLocalRing

variable {R : Type} [CommRing R] {p b d : ℕ}

def paramList (x : Fin d → R) (n : ℕ) := List.ofFn fun i => x i ^ n

theorem ideal_paramList (x : Fin d → R) (n : ℕ) :
    Koszul.ideal (paramList x n) = paramIdeal x n := by
  unfold Koszul.ideal paramList paramIdeal
  congr 1
  ext
  simp [List.mem_ofFn]

variable [CharP R p]

theorem flag_aug (P : Flag R p b) (xs : List R) :
    h (P.D.map (Ideal.Quotient.mk (Koszul.ideal xs))) ≤
      (2 : ℕ∞)^xs.length * h P.D + b * (Koszul.kernel xs).len := by
  rw [← quotient_tensor_length]
  have hq := P.tensor_quotient (Koszul.kernel xs) (Koszul.complex xs) (Koszul.quotient xs)
    (Koszul.incl xs) (Koszul.aug xs) (Koszul.incl_injective xs) (Koszul.aug_surjective xs)
    (Koszul.exact_incl_aug xs) (Koszul.d_incl xs) (Koszul.d_aug xs)
  exact hq.trans (add_le_add (P.tensor_koszul_bound xs) le_rfl)

variable [Fact p.Prime] [IsLocalRing R] [IsNoetherianRing R]

theorem cast_pullLength (P : Flag R p b) (hf : h P.D < ⊤) (e : ℕ) :
    (pullLength P e : ℕ∞) = h (P.D.map (iterateFrobenius R p e)) :=
  ENat.natCast_toNat (P.h_iterateFrobenius_lt_top hf e).ne

/-- Lemma 2.2. Hilbert–Samuel growth and the positive-degree Koszul bound
on the ring are the only asymptotic inputs. -/
theorem lower (P : Flag R p b) (hp : 0 < h P.D) (hf : h P.D < ⊤) (hd : 0 < d)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R) (C H B : ℕ)
    (hc : maximalIdeal R ^ C ≤ Ideal.span (Set.range x))
    (hSamuel : ∀ᶠ n : ℕ in atTop,
      (n : ℕ∞)^d ≤ (H : ℕ∞) * Module.length R (R ⧸ maximalIdeal R ^ n))
    (hk : ∀ e : ℕ, (Koszul.kernel (paramList x (p^e))).len ≤
      (↑(B * (p^e)^(d-1) : ℕ) : ℕ∞)) :
    ∃ A : ℕ, ∀ᶠ e : ℕ in atTop, (p^e)^d ≤ A * pullLength P e := by
  let j := C*d
  have hj : C*d ≤ p^j := (Nat.lt_two_pow_self (n := j)).le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le j)
  apply lower_of_fiber P hp hd x hx C j H hc hj hSamuel (fun e => B*(p^e)^(d-1))
    ⟨B, fun _ => le_rfl⟩
  intro e _
  let Q := P.baseChange (iterateFrobenius R p e)
  have hq := flag_aug Q (paramList x (p^(e-j)))
  rw [ideal_paramList, show (paramList x (p^(e-j))).length = d by simp [paramList]] at hq
  apply hq.trans
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cast_pullLength P hf]
  exact add_le_add le_rfl (by exact_mod_cast (mul_le_mul_right (hk (e-j)) (b : ℕ∞)))

end FreeFlags
