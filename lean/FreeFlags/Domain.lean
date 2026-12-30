-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.TateUpper
public import FreeFlags.Monomials
public import FreeFlags.ArtinRees
public import FreeFlags.LengthPull
public import FreeFlags.PositiveGrowth
public import FreeFlags.Normalize

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open IsLocalRing MvPowerSeries

section

variable {R k : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {p d b : ℕ}
  [Fact p.Prime] [CharP R p] [Field k] [Algebra k R]

theorem rank_domain [IsDomain R] [Infinite k] [PerfectRing (ResidueField R) p]
    (P : Flag R p b) (hp : 0 < h P.D) (hf : h P.D < ⊤)
    (hd : ringKrullDim R = d) (hd' : 0 < d)
    (hk : Function.Surjective (algebraMap k (ResidueField R)))
    (x : Fin d → R) (hx : ∀ i, x i ∈ maximalIdeal R)
    (hc : ∃ C : ℕ, maximalIdeal R ^ C ≤ Ideal.span (Set.range x))
    (hsam : SamuelLower R d)
    (hpow : PositiveBound p x) (hmod : ModuleBound p x)
    (hfin : Module.Finite (frobenius R p).range R)
    (hr : Module.finrank (frobenius R p).range R = p^d) :
    p^d ≤ b^(p-1) := by
  obtain ⟨C, hC⟩ := hc
  obtain ⟨H, hH⟩ := hsam
  obtain ⟨B, hB⟩ := hpow
  obtain ⟨A, hA⟩ := lower P hp hf hd' x hx C H B hC hH hB
  obtain ⟨hF, hfr⟩ := finite_finrank_frobPush R p
  obtain ⟨E, hE⟩ := estimate P hf hd x hx hmod (hfr.trans hr)
  let W := cyclicRows P
  have hupper (e : ℕ) : ∃ a : Rˣ, h ((W e).matrix a) ≤
      (↑(period p * b^(p-1) * pullLength P e : ℕ) : ℕ∞) := by
    have h₀ := rows_upper P hf e (W e)
    obtain ⟨a, ha⟩ := specialization hk (W e).δ (W e).φ (W e).sq₁ (W e).sq₂ (W e).mixed
      (h₀.trans_lt (ENat.natCast_lt_top _))
    exact ⟨scalarUnit R a, ha.trans h₀⟩
  let upper (e : ℕ) (_ : Rˣ) := period p * b^(p-1) * pullLength P e
  refine rank_of_growth (Fact.out : p.Prime).two_le hd' (pullLength P) upper A E hA ?_
    (fun _ => ⟨1, le_rfl⟩)
  intro e _
  obtain ⟨a, ha⟩ := hupper e
  have hh := (hE e a).1.trans (add_le_add ha le_rfl)
  exact_mod_cast hh

end

variable {R k : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [Field k] [Algebra k R] [PerfectField k] [Infinite k] {p d b : ℕ}
  [Fact p.Prime] [CharP k p] [CharP R p]

/-- In positive dimension d, let R be a complete Noetherian local domain
of prime characteristic p with infinite perfect coefficient field k.
The rank bound holds
for P with nonzero finite-length homology. The proof derives the lower
growth estimate on R and both Koszul bounds. -/
theorem complete_domain [IsAdicComplete (maximalIdeal R) R]
    (P : Flag R p b) (hp : 0 < h P.D) (hf : h P.D < ⊤)
    (hd : ringKrullDim R = d) (hd' : 0 < d)
    (hk : Function.Surjective (algebraMap k (ResidueField R))) :
    p^d ≤ b^(p-1) := by
  let S := MvPowerSeries (Fin d) k
  let y : Fin d → S := X
  have hdom : IsDomain (MvPowerSeries (Fin d) k) := {}
  have hcomp : IsAdicComplete (maximalIdeal S) S := ParameterRing.isAdicComplete k d
  have hschar : CharP S p := charP_of_injective_ringHom
    (f := (MvPowerSeries.C : k →+* S)) MvPowerSeries.C_injective p
  have hresS : Function.Surjective (algebraMap k (ResidueField S)) :=
    ParameterRing.algebraMap_quotient_surjective k d
  have hperfectS : PerfectRing (ResidueField S) p := perfect_residue hresS
  have hperfectR : PerfectRing (ResidueField R) p := perfect_residue hk
  obtain ⟨alg, hloc, hres, hfin, hinj, hs⟩ := normalization hd hk
  have hy : maximalIdeal S = Ideal.span (Set.range y) := ParameterRing.maximalIdeal_eq_span_X k d
  have hmodS : ModuleBound p y := module_bound (subrings hresS) y hd' ⟨1, by rw [pow_one, hy]⟩
  have hpow := positive_bound_of_regular hs hres y hy (Koszul.suffixRegular_X_pow k d) hmodS
  let x := (algebraMap S R) ∘ y
  have hx : ∀ i, x i ∈ maximalIdeal R := ParameterRing.algebraMap_X_mem_maximalIdeal k d R
  have hc : ∃ C : ℕ, maximalIdeal R ^ C ≤ Ideal.span (Set.range x) :=
    ParameterRing.exists_pow_maximalIdeal_le_span k d R
  have hpow' : ∃ C : ℕ, maximalIdeal R ^ C ≤ (maximalIdeal S).map (algebraMap S R) := by
    rw [ParameterRing.map_maximalIdeal_eq_span k d R]
    exact hc
  obtain ⟨B, hB, hcomap⟩ := exists_maximalIdeal_pow_comap_le hinj hpow'
  have hsam : SamuelLower R d := length_pull hres hd' hB hcomap
    (fun n => ParameterRing.pow_le_length_quotient_maximalIdeal_pow k d n hd')
  obtain ⟨hF, hr⟩ := finite_and_finrank_frobRange k d p R hinj
  exact rank_domain P hp hf hd hd' hk x hx hc hsam hpow
    (module_bound (subrings hk) x hd' hc) hF hr

end FreeFlags
