-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Augment
public import FreeFlags.KFinite
public import FreeFlags.KFunctor

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

/-- Projection to the degree-zero copy of the coefficient module. -/
def koszulScalar : (xs : List R) → (koszulOn R M xs).M →ₗ[R] M
  | [] => LinearMap.id
  | _ :: xs => (koszulScalar xs).comp (LinearMap.fst R (koszulOn R M xs).M (koszulOn R M xs).M)

/-- Inclusion of the degree-zero copy of the coefficient module. -/
def koszulIncl : (xs : List R) → M →ₗ[R] (koszulOn R M xs).M
  | [] => LinearMap.id
  | _ :: xs => (LinearMap.inl R (koszulOn R M xs).M (koszulOn R M xs).M).comp (koszulIncl xs)

@[simp]
theorem koszulScalar_incl (xs : List R) (m : M) :
    koszulScalar R M xs (koszulIncl R M xs m) = m := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp]
theorem koszulIncl_cycle (xs : List R) (m : M) :
    (koszulOn R M xs).d (koszulIncl R M xs m) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((koszulOn R M xs).d (koszulIncl R M xs m) + x • (0 : (koszulOn R M xs).M),
      -(koszulOn R M xs).d 0) = 0
    simp [ih]

theorem koszulScalar_d_mem (xs : List R) (w : (koszulOn R M xs).M) :
    koszulScalar R M xs ((koszulOn R M xs).d w) ∈
      Koszul.ideal xs • (⊤ : Submodule R M) := by
  induction xs with
  | nil => exact (Koszul.ideal ([] : List R) • (⊤ : Submodule R M)).zero_mem
  | cons x xs ih =>
    change (koszulOn R M xs).M × (koszulOn R M xs).M at w
    change koszulScalar R M xs ((koszulOn R M xs).d w.1 + x • w.2) ∈ _
    rw [map_add, map_smul]
    apply Submodule.add_mem
    · have h : Koszul.ideal xs ≤ Koszul.ideal (x :: xs) :=
        Ideal.span_mono fun _ hy => List.mem_cons_of_mem x hy
      exact Submodule.smul_mono_left h (ih w.1)
    · exact Submodule.smul_mem_smul (Ideal.subset_span (List.mem_cons_self ..)) Submodule.mem_top

/-- In degree zero the entire product of the ideal with M consists of boundaries. -/
theorem koszulIncl_boundary (xs : List R) (m : M)
    (hm : m ∈ Koszul.ideal xs • (⊤ : Submodule R M)) :
    ∃ w, (koszulOn R M xs).d w = koszulIncl R M xs m := by
  suffices Koszul.ideal xs • (⊤ : Submodule R M) ≤
      (koszulOn R M xs).d.range.comap (koszulIncl R M xs) from this hm
  rw [Koszul.ideal, Submodule.span_smul_eq, Submodule.set_smul_le_iff]
  intro x n hx _
  let z : (koszulOn R M xs).d.ker := ⟨koszulIncl R M xs n, koszulIncl_cycle R M xs n⟩
  have hx' := (Differential.zero R M).koszul_mem_annihilator xs hx
  have h : x • (Submodule.Quotient.mk z : Hom (koszulOn R M xs).d) = 0 :=
    Module.mem_annihilator.mp hx' _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
  rw [Submodule.mem_comap, map_smul]
  exact h

/-- The degree-zero quotient of Koszul homology with coefficients in M. -/
def koszulHomAug (xs : List R) :
    Hom (koszulOn R M xs).d →ₗ[R] M ⧸ (Koszul.ideal xs • (⊤ : Submodule R M)) :=
  (Koszul.boundaries (koszulOn R M xs)).liftQ
    ((Koszul.ideal xs • (⊤ : Submodule R M)).mkQ.comp
      ((koszulScalar R M xs).comp (koszulOn R M xs).d.ker.subtype)) (by
        rintro z ⟨w, hw⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, ← hw,
          ← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact koszulScalar_d_mem R M xs w)

/-- The positive-degree summand of Koszul homology. -/
def PosHom (xs : List R) : Submodule R (Hom (koszulOn R M xs).d) :=
  LinearMap.ker (koszulHomAug R M xs)

theorem koszulHomAug_surjective (xs : List R) : Function.Surjective (koszulHomAug R M xs) := by
  intro q
  obtain ⟨m, rfl⟩ := (Koszul.ideal xs • (⊤ : Submodule R M)).mkQ_surjective q
  refine ⟨(Koszul.boundaries (koszulOn R M xs)).mkQ
    ⟨koszulIncl R M xs m, koszulIncl_cycle R M xs m⟩, ?_⟩
  exact congrArg (Koszul.ideal xs • (⊤ : Submodule R M)).mkQ (koszulScalar_incl R M xs m)

theorem koszulOn_len_eq (xs : List R) :
    (koszulOn R M xs).len = Module.length R (PosHom R M xs) +
      Module.length R (M ⧸ (Koszul.ideal xs • (⊤ : Submodule R M))) :=
  Module.length_eq_add_of_exact (PosHom R M xs).subtype (koszulHomAug R M xs)
    (PosHom R M xs).subtype_injective (koszulHomAug_surjective R M xs)
    (koszulHomAug R M xs).exact_subtype_ker_map

theorem mem_posHom_iff (xs : List R) (z : (koszulOn R M xs).d.ker) :
    (Submodule.Quotient.mk z : Hom (koszulOn R M xs).d) ∈ PosHom R M xs ↔
      koszulScalar R M xs z.val ∈ Koszul.ideal xs • (⊤ : Submodule R M) :=
  Submodule.Quotient.mk_eq_zero _

/-- A cycle whose scalar lies in the ideal times M can be made literally
zero in degree zero by subtracting a boundary. -/
theorem koszul_zero_scalar_rep (xs : List R) (z : (koszulOn R M xs).d.ker)
    (hz : koszulScalar R M xs z.val ∈ Koszul.ideal xs • (⊤ : Submodule R M)) :
    ∃ y : (koszulOn R M xs).d.ker, koszulScalar R M xs y.val = 0 ∧
      (Submodule.Quotient.mk y : Hom (koszulOn R M xs).d) = Submodule.Quotient.mk z := by
  obtain ⟨w, hw⟩ := koszulIncl_boundary R M xs _ hz
  let b : (koszulOn R M xs).d.ker := ⟨(koszulOn R M xs).d w, (koszulOn R M xs).square w⟩
  have hb : (Submodule.Quotient.mk b : Hom (koszulOn R M xs).d) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨w, rfl⟩
  refine ⟨z - b, ?_, by rw [Submodule.Quotient.mk_sub, hb, sub_zero]⟩
  change koszulScalar R M xs (z.val - (koszulOn R M xs).d w) = 0
  rw [map_sub, hw, koszulScalar_incl, sub_self]

/-- Every positive class admits a cycle representative with scalar zero. -/
theorem posHom_rep (xs : List R) (q : PosHom R M xs) :
    ∃ z : (koszulOn R M xs).d.ker, koszulScalar R M xs z.val = 0 ∧
      Submodule.Quotient.mk z = q.val := by
  obtain ⟨z, hz⟩ := (Koszul.boundaries (koszulOn R M xs)).mkQ_surjective q.val
  rw [Submodule.mkQ_apply] at hz
  rw [← hz]
  exact koszul_zero_scalar_rep R M xs z ((mem_posHom_iff R M xs z).mp (hz.symm ▸ q.property))

variable {R} {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]

theorem koszulScalar_map (f : A →ₗ[R] B) (xs : List R) (z : (koszulOn R A xs).M) :
    koszulScalar R B xs (koszulMap f xs z) = f (koszulScalar R A xs z) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih z.1

theorem koszulMap_incl (f : A →ₗ[R] B) (xs : List R) (a : A) :
    koszulMap f xs (koszulIncl R A xs a) = koszulIncl R B xs (f a) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext ih (map_zero (koszulMap f _))

/-- If the positive cycles over A are boundaries, the coefficient map to C
is injective on the positive homology over B. -/
theorem posHom_injective (i : A →ₗ[R] B) (j : B →ₗ[R] C) (hi : Function.Injective i)
    (hj : Function.Surjective j) (hex : Function.Exact i j) (xs : List R)
    (hA : ∀ z, (koszulOn R A xs).d z = 0 → koszulScalar R A xs z = 0 →
      ∃ w, (koszulOn R A xs).d w = z) :
    Function.Injective ((koszulHomMap xs j).comp (PosHom R B xs).subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  obtain ⟨z, hz, hrep⟩ := posHom_rep R B xs q
  change koszulHomMap xs j q.val = 0 at hq
  apply Subtype.ext
  change q.val = 0
  rw [← hrep] at hq ⊢
  change (Submodule.Quotient.mk (koszulCyclesMap j xs z) : Hom (koszulOn R C xs).d) = 0 at hq
  rw [Submodule.Quotient.mk_eq_zero] at hq ⊢
  -- Lift a boundary witness over C. The difference comes from a cycle a over A.
  obtain ⟨v, hv⟩ := hq
  change (koszulOn R C xs).d v = koszulMap j xs z.val at hv
  obtain ⟨w, rfl⟩ := koszulMap_surjective j hj xs v
  obtain ⟨a, ha⟩ := (koszulMap_exact i j hex xs (z.val - (koszulOn R B xs).d w)).mp (by
    rw [map_sub, ← koszulMap_comm, hv, sub_self])
  have hcycle : (koszulOn R A xs).d a = 0 := by
    apply koszulMap_injective i hi xs
    rw [← koszulMap_comm, ha, map_sub, LinearMap.mem_ker.mp z.property,
      (koszulOn R B xs).square, sub_self, map_zero]
  -- Remove the scalar part of a before applying the hypothesis. Its image
  -- is the negative of the degree-zero part of d w, itself a boundary.
  obtain ⟨u, hu⟩ := hA (a - koszulIncl R A xs (koszulScalar R A xs a))
    (by rw [map_sub, koszulIncl_cycle, hcycle, sub_self])
    (by rw [map_sub, koszulScalar_incl, sub_self])
  obtain ⟨t, ht⟩ := koszulIncl_boundary R B xs _ (koszulScalar_d_mem R B xs w)
  refine ⟨koszulMap i xs u + (w - t), ?_⟩
  change (koszulOn R B xs).d (koszulMap i xs u + (w - t)) = z.val
  rw [map_add, koszulMap_comm, hu, map_sub, koszulMap_incl, ← koszulScalar_map, ha,
    map_sub, hz, zero_sub, map_neg, map_sub, ht]
  abel

/-- The positive part of the middle Koszul homology is bounded by the
total Koszul homology of the cokernel, including for infinite lengths. -/
theorem posHom_length_le (i : A →ₗ[R] B) (j : B →ₗ[R] C) (hi : Function.Injective i)
    (hj : Function.Surjective j) (hex : Function.Exact i j) (xs : List R)
    (hA : ∀ z, (koszulOn R A xs).d z = 0 → koszulScalar R A xs z = 0 →
      ∃ w, (koszulOn R A xs).d w = z) :
    Module.length R (PosHom R B xs) ≤ (koszulOn R C xs).len :=
  Module.length_le_of_injective _ (posHom_injective i j hi hj hex xs hA)

end FreeFlags
