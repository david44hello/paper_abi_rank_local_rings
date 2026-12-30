-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open IsLocalRing
namespace FreeFlags

/-- Under a finite local extension with the indicated power containment, powers of
the maximal ideal contract with a uniform linear bound. -/
theorem exists_maximalIdeal_pow_comap_le {S R : Type}
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Algebra S R] [Module.Finite S R]
    (hinj : Function.Injective (algebraMap S R))
    (hpow : ∃ C : ℕ, maximalIdeal R ^ C ≤ (maximalIdeal S).map (algebraMap S R)) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ,
      (maximalIdeal R ^ (B * n)).comap (algebraMap S R) ≤ maximalIdeal S ^ n := by
  obtain ⟨C, hC⟩ := hpow
  let f := Algebra.linearMap S R
  have hf : Function.Injective f := hinj
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal S) (LinearMap.range f)
  refine ⟨(C + 1) * (k + 1), by positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, Ideal.one_eq_top]
    exact le_top
  -- For positive n the linear exponent absorbs the Artin–Rees shift k.
  have hexp : C * (n + k) ≤ (C + 1) * (k + 1) * n := by
    rw [Nat.mul_assoc, Nat.succ_mul k n, Nat.add_comm (k * n)]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right k hn))
  have hle : maximalIdeal R ^ ((C + 1) * (k + 1) * n) ≤
      (maximalIdeal S ^ (n + k)).map (algebraMap S R) := by
    refine (Ideal.pow_le_pow_right hexp).trans ?_
    rw [pow_mul, Ideal.map_pow]
    exact pow_le_pow_left hC _
  intro x hx
  have hmem : f x ∈ (maximalIdeal S ^ (n + k) • ⊤ ⊓ LinearMap.range f : Submodule S R) := by
    refine ⟨?_, LinearMap.mem_range_self f x⟩
    rw [Ideal.smul_top_eq_map]
    exact hle (Ideal.mem_comap.mp hx)
  rw [hk (n + k) (Nat.le_add_left k n), Nat.add_sub_cancel] at hmem
  suffices x ∈ (maximalIdeal S ^ n • ⊤ : Submodule S S) by
    simpa only [smul_eq_mul, Ideal.mul_top] using this
  rw [← Submodule.comap_map_eq_of_injective hf (maximalIdeal S ^ n • ⊤ : Submodule S S),
    Submodule.map_smul'', Submodule.map_top, Submodule.mem_comap]
  exact (smul_mono_right _ inf_le_right :
    maximalIdeal S ^ n • (maximalIdeal S ^ k • ⊤ ⊓ LinearMap.range f) ≤ _) hmem

end FreeFlags
