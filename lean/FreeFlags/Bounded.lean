-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Localize
public import FreeFlags.MinPrime
public import FreeFlags.ClosedSupport

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R S : Type*} [CommRing R] [CommRing S] {p b : ℕ}

/-- Folding in the homogeneous basis. The linear operator is unchanged. -/
def Bounded.fold (U : Bounded R b) (p : ℕ) : Flag R p b where
  D := U.D
  degree i := U.degree i
  square := U.square
  lowers i j hij := by
    by_contra! hji
    have hle := U.ordered hji
    have he := U.graded i j hij
    omega
  graded i j hij := by rw [U.graded i j hij, Int.cast_sub, Int.cast_one]

/-- Base change keeps the cells, including any contractible pairs. -/
def Flag.baseChange (P : Flag R p b) (f : R →+* S) : Flag S p b where
  D := P.D.map f
  degree := P.degree
  square := by rw [← Matrix.map_mul, P.square]; ext; simp
  lowers i j hij := P.lowers i j (fun he => hij (by simp [he]))
  graded i j hij := P.graded i j (fun he => hij (by simp [he]))

theorem bounded_of_main (prime : p.Prime) (main : RankStatement p) :
    BoundedStatement p := by
  intro A instA instLocal instNoeth instChar c n U _ hmin
  obtain ⟨⟨P, hP, he⟩, hl⟩ := hmin
  let L := Localization.AtPrime P.asIdeal
  let f := algebraMap A L
  have : CharP L p := by
    apply (CharP.charP_iff_prime_eq_zero prime).mpr
    simpa only [map_natCast, map_zero] using congrArg f (CharP.cast_eq_zero A p)
  change P.asIdeal.height = (c : ℕ∞) at he
  have hdim : ringKrullDim L = c := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal L, he]
    simp
  have hs := minimal_support P hP he (fun Q hQ => hl ⟨Q, hQ, rfl⟩)
  have hlen := finite_length_closed hs
  have hn := Module.mem_support_iff.mp hP
  obtain ⟨e⟩ := localize_homology U.D U.square P.asIdeal
  apply main L c n hdim ((U.fold p).baseChange f)
  · exact Module.length_pos_iff.mpr e.symm.toEquiv.nontrivial
  · exact lt_top_iff_ne_top.mpr (Module.length_ne_top_iff.mpr (e.isFiniteLength hlen))

end FreeFlags
