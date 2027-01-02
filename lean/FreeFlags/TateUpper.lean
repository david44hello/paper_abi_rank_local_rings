-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Cokernel
public import FreeFlags.ConeKill
public import FreeFlags.ReduceLast
public import FreeFlags.Perturb

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing
variable {R : Type} [CommRing R] {p d b : ℕ}

abbrev ScalarQuot (R : Type) [CommRing R] (z : R) (Y : Type)
    [AddCommGroup Y] [Module R Y] :=
  Y ⧸ LinearMap.range (z • (LinearMap.id : Module.End R Y))

/-- Bound the quotient of the homology of an arbitrary finite free
differential module by a nonzero scalar. No flag is required here. -/
theorem differential_mod_bound [IsDomain R] (Z : Differential R)
    (e : Z.M ≃ₗ[R] (Fin b → R)) (z : R) (hz : z ≠ 0) (xs : List R)
    (hs : ∀ y ∈ xs, ∀ x : Hom Z.d, y • x = 0) :
    Module.length R (ScalarQuot R z (Hom Z.d)) ≤
      (↑(xs.length+2 : ℕ) : ℕ∞) * (b * (koszulOn R (R ⧸ Ideal.span {z})
        (xs.map (fun y => y ^ (2 ^ (xs.length+1) : ℕ)))).len) := by
  let ys := xs.map (fun y => y ^ (2 ^ (xs.length+1) : ℕ))
  have ht := (Z.coker_le_koszul z xs hs).trans (Z.koszul_vertical (ys ++ [z]))
  rw [koszulOn_len_equiv e, koszulOn_len_fin, List.length_append,
    List.length_singleton, show ys.length = xs.length from List.length_map _] at ht
  exact ht.trans (mul_le_mul_right (mul_le_mul_right (koszul_reduce_last ys z hz) _) _)

variable [Fact p.Prime] [CharP R p] [IsLocalRing R] [IsDomain R]

theorem tate_mod_growth (P : Flag R p b) (hf : h P.D < ⊤) (hd : ringKrullDim R = d)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (bound : ModuleBound p x) (z : R) (hz : z ≠ 0) :
    ∃ C : ℕ, ∀ e a, Module.length R (ScalarQuot R z ((tateFunctor R p).H (P.input e a))) ≤
      (↑(C * (p^e)^(d-1) : ℕ) : ℕ∞) := by
  obtain ⟨c, hc, hnull⟩ := uniform_null P hf x hx
  let m := period p * Fintype.card (Fin ((p-1)+1) → Fin b)
  let N := R ⧸ Ideal.span {z}
  let l := c * p * 2^(d+1)
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨B,hB⟩ := bound N (dimension_mod hd hz) l (by unfold l; positivity)
  refine ⟨(d+2) * (m*B), fun e a => ?_⟩
  let U := P.input e a
  let Z := (tateFunctor R p).obj U
  let xs := (paramList x (c*p^e)).map (fun y => y^p)
  have hlen : xs.length = d := by simp [xs, paramList]
  have hs : ∀ y ∈ xs, ∀ t : Hom Z.d, y • t = 0 := by
    intro y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    exact tate_null U r (hnull e a r hr)
  have hm : xs.map (fun y => y ^ (2 ^ (d+1) : ℕ)) = paramList x (l*p^e) := by
    simp only [xs, paramList, List.map_ofFn, Function.comp_def, ← pow_mul]
    congr 1
    funext i
    congr 1
    unfold l
    ac_rfl
  have he : Z.M ≃ₗ[R] (Fin m → R) := U.rowBasis.equivFun
  have hle := differential_mod_bound Z he z hz xs hs
  rw [hlen, hm] at hle
  refine hle.trans ?_
  conv_rhs =>
    rw [mul_assoc (d+2) (m*B), mul_assoc m B, Nat.cast_mul (d+2), Nat.cast_mul m]
  change (↑(d+2 : ℕ) : ℕ∞) * (m * (koszulOn R N (paramList x (l*p^e))).len) ≤ _
  exact mul_le_mul_right (mul_le_mul_right (hB e) _) _

omit [IsDomain R] in
theorem frobenius_len [PerfectRing (ResidueField R) p]
    (M : Type) [AddCommGroup M] [Module R M] :
    Module.length R (FrobPush R p M) = Module.length R M := by
  have : IsLocalHom (frobenius R p) := ⟨fun _ => (isUnit_pow_iff (expChar_ne_zero R p)).mp⟩
  apply RestrictAlong.length_eq
  intro y
  obtain ⟨z, hz⟩ := (PerfectRing.bijective_frobenius (R := ResidueField R) (p := p)).2 y
  obtain ⟨r, rfl⟩ := residue_surjective z
  exact ⟨residue R r, by rw [ResidueField.map_residue, frobenius_def, map_pow]; exact hz⟩

variable [IsNoetherianRing R] [PerfectRing (ResidueField R) p]
  [Module.Finite R (FrobPush R p R)]

theorem tate_upper (P : Flag R p b) (hf : h P.D < ⊤) (hd : ringKrullDim R = d)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (bound : ModuleBound p x) (hr : Module.finrank R (FrobPush R p R) = p^d) :
    ∃ C : ℕ, ∀ e a, h ((cyclicRows P e).matrix a) ≤
      (↑(period p * p^d * pullLength P e : ℕ) : ℕ∞) + ↑(C * (p^e)^(d-1) : ℕ) := by
  obtain ⟨z,hz,⟨A⟩⟩ := tate_comparison hr
  let y := z ^ ComparisonMap.loss b
  have hy : (frobenius R p) y ≠ 0 := pow_ne_zero p (pow_ne_zero _ hz)
  obtain ⟨C,hC⟩ := tate_mod_growth P hf hd x hx bound _ hy
  refine ⟨C, fun e a => ?_⟩
  have hcomp := length_cover (frobenius R p) (A.map (P.input e a)) y
    (A.cover tate_exact tate_disk tate_scalars (P.input e a))
  have hcard : Fintype.card (CellIndex p (p^d)) = period p * p^d := by
    simp [CellIndex]
  have ht : Module.length R (homology (P.input e a).D) = pullLength P e := by
    change h (P.input e a).D = _
    rw [P.input_D, scaled_length, cast_pullLength P hf]
  rw [tate_length, Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, ht, frobenius_len] at hcomp
  rw [Nat.cast_mul (period p * p^d)]
  exact hcomp.trans (add_le_add le_rfl (hC e a))

/-- Proposition 4.2 for the rescaled Frobenius pullbacks over a Noetherian
local domain of characteristic p with perfect residue field, finite
Frobenius of rank p^d and the stated Koszul bound. The comparison applies
to every free flag with finite homology length, uniformly over units. -/
theorem estimate (P : Flag R p b) (hf : h P.D < ⊤) (hd : ringKrullDim R = d)
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (bound : ModuleBound p x) (hr : Module.finrank R (FrobPush R p R) = p^d) :
    ∃ C : ℕ, ∀ e a, let m := (↑(period p * p^d * pullLength P e : ℕ) : ℕ∞)
                     let E := (↑(C * (p^e)^(d-1) : ℕ) : ℕ∞)
                     m ≤ h ((cyclicRows P e).matrix a) + E ∧
                       h ((cyclicRows P e).matrix a) ≤ m + E := by
  obtain ⟨L,hL⟩ := tate_lower P hf hd x hx bound hr
  obtain ⟨U,hU⟩ := tate_upper P hf hd x hx bound hr
  refine ⟨L+U, fun e a => ⟨(hL e a).trans ?_, (hU e a).trans ?_⟩⟩
  · exact add_le_add le_rfl (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · exact add_le_add le_rfl (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

end FreeFlags
