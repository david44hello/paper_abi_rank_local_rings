-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Defs

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

private theorem localize_homology_submonoid {R : Type*} [CommRing R] {b : ℕ}
    (D : Matrix (Fin b) (Fin b) R) (S : Submonoid R) :
    Nonempty (LocalizedModule S (homology D) ≃ₗ[Localization S]
      homology (D.map (algebraMap R (Localization S)))) := by
  let d : (Fin b → R) →ₗ[R] (Fin b → R) := D.mulVecLin
  let d' : (Fin b → Localization S) →ₗ[Localization S] (Fin b → Localization S) :=
    (D.map (algebraMap R (Localization S))).mulVecLin
  let ι : (Fin b → R) →ₗ[R] (Fin b → Localization S) :=
    { toFun := fun v i => algebraMap R (Localization S) (v i)
      map_add' := fun x y => by
        ext i
        exact map_add (algebraMap R (Localization S)) (x i) (y i)
      map_smul' := fun r x => by
        ext i
        change algebraMap R (Localization S) (r * x i) = r • algebraMap R (Localization S) (x i)
        rw [map_mul, Algebra.smul_def] }
  have hcomm : ∀ v : Fin b → R, d' (ι v) = ι (d v) := fun v => by
    ext i
    simp [d, d', ι, Matrix.mulVec, dotProduct, map_sum, map_mul]
  let ι_ker : LinearMap.ker d →ₗ[R] LinearMap.ker d' :=
    { toFun := fun x => ⟨ι x.1, by
        rw [LinearMap.mem_ker, hcomm, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (ι.map_add x.1 y.1)
      map_smul' := fun r x => by
        apply Subtype.ext
        simp }
  let B : Submodule R (LinearMap.ker d) := (LinearMap.range d).comap (LinearMap.ker d).subtype
  let B' : Submodule (Localization S) (LinearMap.ker d') :=
    (LinearMap.range d').comap (LinearMap.ker d').subtype
  have hB : B ≤ LinearMap.ker ((B'.mkQ.restrictScalars R).comp ι_ker) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hx
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    obtain ⟨v, hv⟩ := hx
    exact ⟨ι v, by change d' (ι v) = ι x.1; rw [hcomm, hv]⟩
  let g : homology D →ₗ[R] homology (D.map (algebraMap R (Localization S))) :=
    B.liftQ ((B'.mkQ.restrictScalars R).comp ι_ker) hB
  have hdenom : ∀ v : Fin b → Localization S,
      ∃ (s : S) (w : Fin b → R), (s : R) • v = ι w := by
    intro v
    choose p hp using fun i : Fin b => IsLocalization.surj S (v i)
    let r : Fin b → R := fun i => (p i).1
    let t : Fin b → S := fun i => (p i).2
    let s : S := ∏ j : Fin b, t j
    have hs : (s : R) = ∏ j : Fin b, (t j : R) := map_prod S.subtype t Finset.univ
    refine ⟨s, fun i => (∏ j ∈ Finset.univ.erase i, (t j : R)) * r i, ?_⟩
    ext i
    change (s : R) • v i =
      algebraMap R (Localization S) ((∏ j ∈ Finset.univ.erase i, (t j : R)) * r i)
    rw [Algebra.smul_def, hs,
      ← Finset.mul_prod_erase Finset.univ (fun j => (t j : R)) (Finset.mem_univ i),
      map_mul, map_mul]
    have hpi : v i * algebraMap R (Localization S) (t i) = algebraMap R (Localization S) (r i) :=
      hp i
    calc algebraMap R (Localization S) (t i) *
          algebraMap R (Localization S) (∏ j ∈ Finset.univ.erase i, (t j : R)) * v i
        = algebraMap R (Localization S) (∏ j ∈ Finset.univ.erase i, (t j : R)) *
          (v i * algebraMap R (Localization S) (t i)) := by ring
      _ = algebraMap R (Localization S) (∏ j ∈ Finset.univ.erase i, (t j : R)) *
          algebraMap R (Localization S) (r i) := by rw [hpi]
  have hclear : ∀ u : Fin b → R, ι u = 0 → ∃ c : S, (c : R) • u = 0 := by
    intro u hu
    have hi : ∀ i : Fin b, ∃ c : S, (c : R) * u i = 0 := fun i => by
      have h0 : algebraMap R (Localization S) (u i) = algebraMap R (Localization S) 0 := by
        rw [map_zero]
        exact congr_fun hu i
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S (Localization S)).mp h0
      exact ⟨c, by simpa [Submonoid.smul_def, smul_eq_mul] using hc⟩
    choose c hc using hi
    let c_all : S := ∏ j : Fin b, c j
    have hcall : (c_all : R) = ∏ j : Fin b, (c j : R) := map_prod S.subtype c Finset.univ
    refine ⟨c_all, ?_⟩
    ext i
    change (c_all : R) * u i = 0
    rw [hcall, ← Finset.mul_prod_erase Finset.univ (fun j => (c j : R)) (Finset.mem_univ i)]
    calc (c i : R) * (∏ j ∈ Finset.univ.erase i, (c j : R)) * u i
        = (∏ j ∈ Finset.univ.erase i, (c j : R)) * ((c i : R) * u i) := by ring
      _ = (∏ j ∈ Finset.univ.erase i, (c j : R)) * 0 := by rw [hc i]
      _ = 0 := mul_zero _
  have : IsLocalizedModule S g := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [Module.End.isUnit_iff]
      have hu : IsUnit (algebraMap R (Localization S) x) :=
        IsLocalization.map_units (Localization S) x
      let u : (Localization S)ˣ := hu.unit
      have hus : (u : Localization S) = algebraMap R (Localization S) x := hu.unit_spec
      constructor
      · intro a b hab
        change (x : R) • a = (x : R) • b at hab
        have hab' : u • a = u • b := by
          rw [Units.smul_def, Units.smul_def, hus, algebraMap_smul, algebraMap_smul]
          exact hab
        calc a = u⁻¹ • (u • a) := (inv_smul_smul u a).symm
          _ = u⁻¹ • (u • b) := by rw [hab']
          _ = b := inv_smul_smul u b
      · intro a
        refine ⟨u⁻¹ • a, ?_⟩
        change (x : R) • (u⁻¹ • a) = a
        rw [← algebraMap_smul (Localization S) (x : R), ← hus, ← Units.smul_def, smul_inv_smul]
    · intro y
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective B' y
      obtain ⟨s, w, hw⟩ := hdenom z.1
      have hdw : ι (d w) = 0 := by
        calc ι (d w)
            = d' (ι w) := (hcomm w).symm
          _ = d' ((s : R) • z.1) := by rw [← hw]
          _ = d' (algebraMap R (Localization S) (s : R) • z.1) := by
                rw [← algebraMap_smul (Localization S) (s : R)]
          _ = algebraMap R (Localization S) (s : R) • d' z.1 := d'.map_smul _ _
          _ = algebraMap R (Localization S) (s : R) • 0 := by rw [LinearMap.mem_ker.mp z.2]
          _ = 0 := smul_zero _
      obtain ⟨c, hc⟩ := hclear (d w) hdw
      have hcw : (c : R) • w ∈ LinearMap.ker d := by
        rw [LinearMap.mem_ker, d.map_smul, hc]
      let x_cyc : LinearMap.ker d := ⟨(c : R) • w, hcw⟩
      refine ⟨(Submodule.Quotient.mk x_cyc, c * s), ?_⟩
      have hval : ι_ker x_cyc = ((c * s : S) : R) • z := by
        apply Subtype.ext
        rw [Submodule.coe_smul_of_tower]
        change ι ((c : R) • w) = ((c * s : S) : R) • z.1
        rw [ι.map_smul, ← hw, smul_smul, Submonoid.coe_mul]
      change ((c * s : S) : R) • (B'.mkQ.restrictScalars R) z =
        g (Submodule.Quotient.mk x_cyc)
      dsimp only [g]
      rw [Submodule.liftQ_apply, LinearMap.comp_apply, hval, map_smul]
    · intro x₁ x₂ hgx
      have hsub : g (x₁ - x₂) = 0 := by rw [map_sub, hgx, sub_self]
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective B (x₁ - x₂)
      have hgz : (B'.mkQ.restrictScalars R) (ι_ker z) = 0 := by
        have h1 : g (Submodule.Quotient.mk z) = 0 := by rw [hz, hsub]
        dsimp only [g] at h1
        simpa only [Submodule.liftQ_apply, LinearMap.comp_apply] using h1
      have hmem : ι_ker z ∈ B' := by
        rw [LinearMap.restrictScalars_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at hgz
        exact hgz
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hmem
      obtain ⟨v, hv⟩ := hmem
      change d' v = ι z.1 at hv
      obtain ⟨s, w, hw⟩ := hdenom v
      have hdiff : ι (d w - (s : R) • z.1) = 0 := by
        calc ι (d w - (s : R) • z.1)
            = ι (d w) - (s : R) • ι z.1 := by rw [map_sub, map_smul]
          _ = d' (ι w) - (s : R) • d' v := by rw [← hcomm w, ← hv]
          _ = d' ((s : R) • v) - (s : R) • d' v := by rw [← hw]
          _ = d' (algebraMap R (Localization S) (s : R) • v) -
                algebraMap R (Localization S) (s : R) • d' v := by
                rw [← algebraMap_smul (Localization S) (s : R) v,
                  ← algebraMap_smul (Localization S) (s : R) (d' v)]
          _ = algebraMap R (Localization S) (s : R) • d' v -
                algebraMap R (Localization S) (s : R) • d' v := by rw [d'.map_smul]
          _ = 0 := sub_self _
      obtain ⟨c, hc⟩ := hclear (d w - (s : R) • z.1) hdiff
      have hbdry : ((c * s : S) : R) • z ∈ B := by
        rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
        refine ⟨(c : R) • w, ?_⟩
        rw [Submodule.coe_smul, Submonoid.coe_mul, mul_smul, d.map_smul]
        have hc' : (c : R) • d w - (c : R) • ((s : R) • z.1) = 0 := by
          simpa [smul_sub] using hc
        exact sub_eq_zero.mp hc'
      refine ⟨c * s, ?_⟩
      have hzero : ((c * s : S) : R) • (x₁ - x₂) = 0 := by
        rw [← hz]
        change ((c * s : S) : R) • B.mkQ z = 0
        rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hbdry
      change ((c * s : S) : R) • x₁ = ((c * s : S) : R) • x₂
      rw [smul_sub, sub_eq_zero] at hzero
      exact hzero
  let eR : LocalizedModule S (homology D) ≃ₗ[R]
      homology (D.map (algebraMap R (Localization S))) :=
    IsLocalizedModule.iso S g
  let e : LocalizedModule S (homology D) ≃ₗ[Localization S]
      homology (D.map (algebraMap R (Localization S))) :=
    { eR.toAddEquiv with
      map_smul' := fun a x => by
        obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj S a
        have hu : IsUnit (algebraMap R (Localization S) s) :=
          IsLocalization.map_units (Localization S) s
        let u : (Localization S)ˣ := hu.unit
        have hus : (u : Localization S) = algebraMap R (Localization S) s := hu.unit_spec
        have hmul : u • eR (a • x) = u • (a • eR x) := by
          calc u • eR (a • x)
              = (s : R) • eR (a • x) := by rw [Units.smul_def, hus, algebraMap_smul]
            _ = eR ((s : R) • (a • x)) := (eR.map_smul (s : R) (a • x)).symm
            _ = eR (algebraMap R (Localization S) (s : R) • (a • x)) := by
                  rw [← algebraMap_smul (Localization S) (s : R)]
            _ = eR ((algebraMap R (Localization S) (s : R) * a) • x) := by rw [smul_smul]
            _ = eR ((a * algebraMap R (Localization S) (s : R)) • x) := by rw [mul_comm]
            _ = eR (algebraMap R (Localization S) r • x) := by rw [hrs]
            _ = eR (r • x) := by rw [algebraMap_smul]
            _ = r • eR x := eR.map_smul r x
            _ = algebraMap R (Localization S) r • eR x := by
                  rw [← algebraMap_smul (Localization S) r]
            _ = (a * algebraMap R (Localization S) (s : R)) • eR x := by rw [← hrs]
            _ = (algebraMap R (Localization S) (s : R) * a) • eR x := by rw [mul_comm]
            _ = algebraMap R (Localization S) (s : R) • (a • eR x) := by rw [mul_smul]
            _ = u • (a • eR x) := by rw [← hus, ← Units.smul_def]
        calc eR (a • x)
            = u⁻¹ • (u • eR (a • x)) := (inv_smul_smul u _).symm
          _ = u⁻¹ • (u • (a • eR x)) := by rw [hmul]
          _ = a • eR x := inv_smul_smul u _ }
  exact ⟨e⟩

theorem localize_homology {R : Type*} [CommRing R] {b : ℕ} (D : Matrix (Fin b) (Fin b) R)
    (hsq : D * D = 0) (P : Ideal R) [P.IsPrime] :
    Nonempty (LocalizedModule P.primeCompl (homology D) ≃ₗ[Localization.AtPrime P]
      homology (D.map (algebraMap R (Localization.AtPrime P)))) := by
  let _ := hsq
  exact localize_homology_submonoid D P.primeCompl

end FreeFlags
