-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Assemble

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {p d : ℕ}

/-- The normalization needed for each prime factor of the module filtration.
The residue field is perfect, so its Frobenius has degree one. -/
def PrimeSubrings (R : Type) [CommRing R] (p : ℕ) : Prop :=
  ∀ (P : PrimeSpectrum R) (t : ℕ), ringKrullDim (R ⧸ P.asIdeal) = t →
    ∃ (k : Type) (_ : Field k) (_ : PerfectField k) (_ : CharP k p)
      (_ : Algebra (MvPowerSeries (Fin t) k) (R ⧸ P.asIdeal)),
      Module.Finite (MvPowerSeries (Fin t) k) (R ⧸ P.asIdeal) ∧
      Function.Injective (algebraMap (MvPowerSeries (Fin t) k) (R ⧸ P.asIdeal))

omit [IsNoetherianRing R] in
theorem primary_scaled (x : Fin d → R) (C n : ℕ)
    (hC : maximalIdeal R ^ C ≤ Ideal.span (Set.range x)) :
    maximalIdeal R ≤ (Koszul.ideal (paramList x n)).radical := by
  rw [ideal_paramList]
  have hle : Ideal.span (Set.range x) ≤ (paramIdeal x n).radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨n, Ideal.subset_span ⟨i, rfl⟩⟩
  intro y hy
  obtain ⟨m, hm⟩ := hle (hC (Ideal.pow_mem_pow hy C))
  exact ⟨C*m, by rw [pow_mul]; exact hm⟩

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem param_next (x : Fin d → R) (c p e : ℕ) :
    paramList x (c * p^(e+1)) = (paramList x (c * p^e)).map (fun y => y^p) := by
  simp only [paramList, List.map_ofFn, Function.comp_def, pow_succ p e,
    ← mul_assoc, ← pow_mul]

variable [Fact p.Prime] [CharP R p] [PerfectRing (ResidueField R) p]

theorem prime_step (subrings : PrimeSubrings R p) (x : Fin d → R) (c : ℕ) :
    KoszulStep R p (fun e => paramList x (c * p^e)) := by
  intro P t ht
  obtain ⟨k, _, _, _, alg, hfin, hinj⟩ := subrings P t ht
  let U := R ⧸ P.asIdeal
  have : CharP U p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (algebraMap R U), CharP.cast_eq_zero R p, map_zero])
  obtain ⟨h₁,h₂⟩ := finite_and_finrank_frobRange k t p U hinj
  exact koszulOn_prime_step R p P t ht (fun e => paramList x (c * p^e)) (param_next x c p) h₁ h₂

/-- Lemma 2.1, total growth for every finite module of bounded support
dimension. No freeness, Cohen–Macaulay or torsion-free assumption on M. -/
theorem koszul_bound (subrings : PrimeSubrings R p) (x : Fin d → R)
    (hc : ∃ C, maximalIdeal R ^ (C : ℕ) ≤ Ideal.span (Set.range x))
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (t : ℕ) (ht : Module.supportDim R M ≤ (t : WithBot ℕ∞)) (c : ℕ) :
    ∃ B : ℕ, ∀ e : ℕ, (koszulOn R M (paramList x (c*p^e))).len ≤ ↑(B * (p^e)^t : ℕ) := by
  obtain ⟨C,hC⟩ := hc
  let xs := fun e : ℕ => paramList x (c*p^e)
  have hxs (e : ℕ) : maximalIdeal R ≤ (Koszul.ideal (xs e)).radical := primary_scaled x C _ hC
  obtain ⟨B,hB⟩ := koszulOn_growth (Fact.out : p.Prime).two_le xs hxs (prime_step subrings x c)
    M t ht
  refine ⟨B, fun e => ?_⟩
  have he : (↑(koszulOn R M (xs e)).len.toNat : ℕ∞) = (koszulOn R M (xs e)).len :=
    ENat.natCast_toNat (koszul_len_lt_top M (xs e) (hxs e)).ne
  exact he.ge.trans (Nat.cast_le.mpr (hB e))

theorem module_bound (subrings : PrimeSubrings R p) (x : Fin d → R) (hd : 0 < d)
    (hc : ∃ C, maximalIdeal R ^ (C : ℕ) ≤ Ideal.span (Set.range x)) : ModuleBound p x := by
  intro M _ _ _ hM c _
  have ht : Module.supportDim R M ≤ (↑(d-1 : ℕ) : WithBot ℕ∞) := by
    apply ENat.WithBot.lt_add_one_iff.mp
    rwa [← Nat.cast_add_one, Nat.sub_add_cancel hd]
  exact koszul_bound subrings x hc M (d-1) ht c

end FreeFlags
