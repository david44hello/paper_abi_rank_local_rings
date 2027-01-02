-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Direct

@[expose] public section

noncomputable section
namespace FreeFlags

variable (R : Type) [CommRing R] (p : ℕ) [CharP R p] (j : ZMod (period p))

/-- Forgetting the grading, the powers agree since all internal differentials vanish. -/
private theorem point_power (m : ℕ) :
    (point R p j).power m = (generator R p).power m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Flag.power, Flag.power, ih]
    have h : (point R p j).tensorMap ((generator R p).power m) =
        (generator R p).tensorMap ((generator R p).power m) := by
      apply LinearMap.ext
      intro x
      funext i
      simp [Flag.tensorMap_apply, generator_power_d, point]
    unfold Flag.tensor
    congr 1

variable [Fact p.Prime]

/-- The unique word acquires an even number of crossings at every odd prime. -/
private theorem point_sigma : (point R p j).sigma = 1 := by
  let P := point R p j
  apply LinearMap.ext
  intro x
  apply (P.powerCoords (p-1)).injective
  rw [one_apply_eq_self]
  funext v
  cases v using Fin.consCases with
  | cons i w =>
    have hs : (∏ k, P.crossing i (w k)) = 1 := by
      by_cases hp : p = 2
      · subst p
        have hz : j = 0 := @Subsingleton.elim (ZMod 1) inferInstance _ _
        simp [P, Flag.crossing, point, hz]
      · obtain ⟨k, hk⟩ := (Fact.out : p.Prime).even_sub_one hp
        simp only [show ∀ l, w l = i from fun _ => Subsingleton.elim _ _,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hk, ← two_mul, pow_mul, pow_two, P.crossing_cancel, one_pow]
    rw [Flag.powerCoords_sigma_cons, hs, one_mul]
    exact congrArg _ (Subsingleton.elim _ _)

private def homOfZero {M : Type} [AddCommGroup M] [Module R M] (d : Module.End R M)
    (hd : d = 0) : Hom d ≃ₗ[R] M := by
  have hk : LinearMap.ker d = ⊤ := by rw [hd, LinearMap.ker_zero]
  have hb : (LinearMap.range d).comap (LinearMap.ker d).subtype = ⊥ := by
    ext x
    rw [Submodule.mem_comap, show LinearMap.range d = ⊥ by rw [hd, LinearMap.range_zero]]
    simp
  exact (Submodule.quotEquivOfEqBot _ hb).trans
    ((LinearEquiv.ofEq _ _ hk).trans Submodule.topEquiv)

/-- The generator calculation needs only the rotation, so the parity operator can vary. -/
private theorem point_rows {W : Differential R} (hw : W = (generator R p).power (p-1))
    (A : TateAction W p) (hσ : A.σ = 1) :
    Nonempty (Hom A.total.d ≃ₗ[R] (Fin (period p) → R)) := by
  subst W
  have hd := generator_total_d A (hσ.trans (generator_sigma R p).symm)
  exact ⟨(homOfZero R _ hd).trans (generatorTotalEquiv R p)⟩

/-- A single cell in any degree gives one free generator per Tate row. -/
theorem tate_point (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (j : ZMod (period p)) :
    Nonempty ((tateFunctor R p).H (point R p j) ≃ₗ[R] (Fin (period p) → R)) :=
  point_rows R p (point_power R p j (p-1)) (point R p j).rotationAction (point_sigma R p j)

end FreeFlags
