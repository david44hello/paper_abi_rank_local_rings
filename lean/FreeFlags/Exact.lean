-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Powers

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

variable {R U V W : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- A chain map that lifts every cycle is surjective on homology. -/
theorem len_le_of_lifts (d : V →ₗ[R] V) (e : W →ₗ[R] W) (f : V →ₗ[R] W)
    (hf : ∀ x, e (f x) = f (d x))
    (hl : ∀ y, e y = 0 → ∃ x, d x = 0 ∧ f x = y) :
    Module.length R (Hom e) ≤ Module.length R (Hom d) := by
  let g : d.ker →ₗ[R] e.ker := f.restrict (by
    intro x hx
    rw [LinearMap.mem_ker, hf, LinearMap.mem_ker.mp hx, map_zero])
  let B := d.range.comap d.ker.subtype
  let C := e.range.comap e.ker.subtype
  have hb : B ≤ C.comap g := by
    rintro x ⟨v, hv⟩
    exact ⟨f v, (hf v).trans (congrArg f hv)⟩
  apply Module.length_le_of_surjective (B.mapQ C g hb)
  intro y
  obtain ⟨w, rfl⟩ := C.mkQ_surjective y
  obtain ⟨v, hv, hw⟩ := hl _ w.property
  refine ⟨B.mkQ ⟨v,hv⟩, ?_⟩
  change C.mkQ (g ⟨v,hv⟩) = C.mkQ w
  exact congrArg C.mkQ (Subtype.ext hw)

/-- The third term of a short exact sequence. The cone of the first
map projects onto the cycles of the last term. -/
theorem hom_length_quotient (a : U →ₗ[R] U) (b : V →ₗ[R] V) (c : W →ₗ[R] W)
    (ha : ∀ u, a (a u) = 0) (hb : ∀ v, b (b v) = 0)
    (i : U →ₗ[R] V) (j : V →ₗ[R] W) (hi : Function.Injective i)
    (hj : Function.Surjective j) (hex : Function.Exact i j)
    (ia : ∀ u, b (i u) = i (a u)) (jb : ∀ v, c (j v) = j (b v)) :
    Module.length R (Hom c) ≤ Module.length R (Hom b) + Module.length R (Hom a) := by
  let D : (V × U) →ₗ[R] (V × U) :=
    (b.coprod i).prod ((-a).comp (LinearMap.snd R V U))
  have hD (x : V × U) : D x = (b x.1 + i x.2, -(a x.2)) := rfl
  have hsq (x) : D (D x) = 0 := by simp [hD, hb, ia, ha]
  have hji (u) : j (i u) = 0 := (hex _).mpr ⟨u, rfl⟩
  have hle : Module.length R (Hom c) ≤ Module.length R (Hom D) := by
    apply len_le_of_lifts D c (j.comp (LinearMap.fst R V U))
    · intro x
      simp [hD,jb,hji]
    intro w hw
    obtain ⟨v, rfl⟩ := hj w
    obtain ⟨u, hu⟩ := (hex (b v)).mp ((jb v).symm.trans hw)
    have hau : a u = 0 := hi (by rw [← ia, hu, hb, map_zero])
    exact ⟨(v, -u), by simp [hD, hu, hau], rfl⟩
  apply hle.trans
  obtain ⟨e⟩ := hom_rescale a (-1) (by simp)
  have hneg : Module.length R (Hom (-a)) = Module.length R (Hom a) := by
    have he : (-1 : R) • a = -a := neg_one_smul _ _
    exact (congrArg (fun t : U →ₗ[R] U => Module.length R (Hom t)) he).symm.trans e.length_eq
  rw [← hneg]
  apply hom_length_subadditive b D (-a) hb hsq (by simp [ha])
    (LinearMap.inl R V U) (LinearMap.snd R V U)
    LinearMap.inl_injective LinearMap.snd_surjective .inl_snd
  · intro v
    simp [hD]
  · intro x
    rfl

section Tensor

variable {R : Type} [CommRing R] {p b : ℕ} [CharP R p]

/-- Exactness is preserved on the underlying modules of tensor products
with a free flag. -/
theorem Flag.tensor_quotient (P : Flag R p b) (U V W : Differential R)
    (i : U.M →ₗ[R] V.M) (j : V.M →ₗ[R] W.M) (hi : Function.Injective i)
    (hj : Function.Surjective j) (hex : Function.Exact i j)
    (ia : ∀ u, V.d (i u) = i (U.d u)) (jb : ∀ v, W.d (j v) = j (V.d v)) :
    (P.tensor W).len ≤ (P.tensor V).len + (b : ℕ∞) * U.len := by
  let I : (Fin b → U.M) →ₗ[R] (Fin b → V.M) :=
    LinearMap.pi fun k => i.comp (LinearMap.proj k)
  let J : (Fin b → V.M) →ₗ[R] (Fin b → W.M) :=
    LinearMap.pi fun k => j.comp (LinearMap.proj k)
  refine le_trans ?_ (add_le_add le_rfl (P.tensor_bound U))
  apply hom_length_quotient (P.tensorMap U) (P.tensorMap V) (P.tensorMap W)
    (P.tensor_square U) (P.tensor_square V) I J
  · exact fun _ _ he => funext fun k => hi (congrFun he k)
  · exact fun y => ⟨fun k => (hj (y k)).choose, funext fun k => (hj (y k)).choose_spec⟩
  · intro y
    constructor
    · intro hy
      have hx (k : Fin b) := (hex (y k)).mp (congrFun hy k)
      exact ⟨fun k => (hx k).choose, funext fun k => (hx k).choose_spec⟩
    · rintro ⟨x, rfl⟩
      exact funext fun k => (hex _).mpr ⟨x k, rfl⟩
  · intro u
    ext k
    simp [I, tensorMap_apply, map_sum, ia]
  · intro v
    ext k
    simp [J, tensorMap_apply, map_sum, jb]

end Tensor
end FreeFlags
