-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R M : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem length_of_truncation (h : ℕ)
    (ht : Module.length R (M ⧸ ((IsLocalRing.maximalIdeal R) ^ (h+1) •
      (⊤ : Submodule R M))) ≤ (h : ℕ∞)) :
    Module.length R M ≤ (h : ℕ∞) := by
  let m := IsLocalRing.maximalIdeal R
  let N : ℕ → Submodule R M := fun k => m ^ k • (⊤ : Submodule R M)
  have hN_succ : ∀ k, N (k + 1) = m • N k := fun k => by
    change m ^ (k + 1) • (⊤ : Submodule R M) = m • (m ^ k • (⊤ : Submodule R M))
    rw [pow_succ', mul_smul]
  have hN_anti : Antitone N :=
    antitone_nat_of_succ_le fun k => by
      rw [hN_succ k]
      exact Submodule.smul_le_right
  by_cases hstrict : ∀ k ≤ h, N (k + 1) < N k
  · have hlen : ∀ k ≤ h + 1, (k : ℕ∞) ≤ Module.length R (M ⧸ N k) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.cast_zero]
        exact zero_le
      | succ k ih =>
        intro hk
        have hk_le : k ≤ h := Nat.le_of_succ_le_succ hk
        have hlt : N (k + 1) < N k := hstrict k hk_le
        have hle : N (k + 1) ≤ N k := hlt.le
        let f : (M ⧸ N (k + 1)) →ₗ[R] (M ⧸ N k) := Submodule.factor hle
        have hf_surj : Function.Surjective f := Submodule.factor_surjective hle
        have hexact : Function.Exact (LinearMap.ker f).subtype f := by
          rw [LinearMap.exact_iff, Submodule.range_subtype]
        have hadd : Module.length R (M ⧸ N (k + 1)) =
            Module.length R (LinearMap.ker f) + Module.length R (M ⧸ N k) :=
          Module.length_eq_add_of_exact (f := (LinearMap.ker f).subtype) (g := f)
            (fun _ _ hxy => Subtype.ext hxy) hf_surj hexact
        have hex : ∃ x ∈ N k, x ∉ N (k + 1) := by
          by_contra hc
          push Not at hc
          exact hlt.ne (le_antisymm hle fun x hx => hc x hx)
        obtain ⟨x, hx_in, hx_notin⟩ := hex
        let y : M ⧸ N (k + 1) := Submodule.Quotient.mk x
        have hy_ker : y ∈ LinearMap.ker f := by
          simp [f, y, Submodule.factor, hx_in]
        have hy_ne : (⟨y, hy_ker⟩ : LinearMap.ker f) ≠ 0 := by
          intro hzero
          have hy0 : (Submodule.Quotient.mk x : M ⧸ N (k + 1)) = 0 :=
            congrArg Subtype.val hzero
          simp only [Submodule.Quotient.mk_eq_zero] at hy0
          exact hx_notin hy0
        have hker_ne : Module.length R (LinearMap.ker f) ≠ 0 := by
          intro h0
          have hsub : Subsingleton (LinearMap.ker f) := Module.length_eq_zero_iff.mp h0
          exact hy_ne (Subsingleton.elim _ _)
        have hker_ge : (1 : ℕ∞) ≤ Module.length R (LinearMap.ker f) := by
          by_cases htop : Module.length R (LinearMap.ker f) = ⊤
          · rw [htop]
            exact le_top
          · have hcoe : (ENat.toNat (Module.length R (LinearMap.ker f)) : ℕ∞) =
                Module.length R (LinearMap.ker f) := ENat.natCast_toNat htop
            have hne : ENat.toNat (Module.length R (LinearMap.ker f)) ≠ 0 := by
              intro h0
              apply hker_ne
              rw [← hcoe, h0, Nat.cast_zero]
            calc (1 : ℕ∞)
                = ((1 : ℕ) : ℕ∞) := Nat.cast_one.symm
              _ ≤ (ENat.toNat (Module.length R (LinearMap.ker f)) : ℕ∞) := by
                  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
              _ = Module.length R (LinearMap.ker f) := hcoe
        rw [hadd]
        calc ((k + 1 : ℕ) : ℕ∞)
            = (1 : ℕ∞) + (k : ℕ∞) := by push_cast; rw [add_comm]
          _ ≤ Module.length R (LinearMap.ker f) + Module.length R (M ⧸ N k) :=
              add_le_add hker_ge (ih (Nat.le_succ_of_le hk_le))
    have hge : ((h + 1 : ℕ) : ℕ∞) ≤ Module.length R (M ⧸ N (h + 1)) := hlen (h + 1) le_rfl
    have hcontra : h + 1 ≤ h := by exact_mod_cast hge.trans ht
    omega
  · push Not at hstrict
    obtain ⟨k, hk_le, hnotlt⟩ := hstrict
    have heq : N (k + 1) = N k := (hN_anti (Nat.le_succ k)).eq_or_lt.resolve_right hnotlt
    have hIN : N k ≤ m • N k := (heq.symm.trans (hN_succ k)).le
    have hfg : (N k).FG := IsNoetherian.noetherian (N k)
    have hjac : m ≤ Ring.jacobson R := (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    have hNk_bot : N k = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson (I := m) (N := N k) hfg hIN hjac
    have hN_bot : N (h + 1) = ⊥ :=
      le_bot_iff.mp ((hN_anti (Nat.le_succ_of_le hk_le)).trans hNk_bot.le)
    have hexact : Function.Exact (⊥ : Submodule R M).subtype (N (h + 1)).mkQ := by
      rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mkQ, hN_bot]
    have hadd : Module.length R M =
        Module.length R (⊥ : Submodule R M) + Module.length R (M ⧸ N (h + 1)) :=
      Module.length_eq_add_of_exact (f := (⊥ : Submodule R M).subtype) (g := (N (h + 1)).mkQ)
        (fun _ _ hxy => Subtype.ext hxy) (Submodule.mkQ_surjective _) hexact
    have hzero : Module.length R (⊥ : Submodule R M) = 0 := by simp
    rw [hadd, hzero, zero_add]
    exact ht

end FreeFlags
