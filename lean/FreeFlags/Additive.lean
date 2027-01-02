-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Direct

@[expose] public section

noncomputable section
namespace FreeFlags

open _root_.FreeFlags.Flag

variable {R : Type} [CommRing R] {p m n : ℕ}

/-- Lift a bounding chain through the surjection, then remove the remaining
obstruction using acyclicity of the kernel modulo the image. -/
private theorem ExactModulo.exact_homMap {A B C : Differential R}
    {i : A.M →ₗ[R] B.M} {j : B.M →ₗ[R] C.M} (h : ExactModulo A B C i j)
    (hi : ∀ x, B.d (i x) = i (A.d x)) (hj : ∀ x, C.d (j x) = j (B.d x)) :
    Function.Exact (homMap i hi) (homMap j hj) := by
  intro x
  constructor
  · intro hx
    obtain ⟨x, rfl⟩ := B.boundaries.mkQ_surjective x
    rw [homMap_mkQ, ← LinearMap.mem_ker, Submodule.ker_mkQ] at hx
    change j x.val ∈ LinearMap.range C.d at hx
    obtain ⟨c, hc⟩ := hx
    obtain ⟨b, hb⟩ := h.2.1 c
    have hk : j (x.val - B.d b) = 0 := by rw [map_sub, ← hj, hb, hc, sub_self]
    have dx := LinearMap.mem_ker.mp x.property
    have hd : B.d (x.val - B.d b) ∈ i.range := by
      rw [map_sub, dx, B.square, sub_zero]
      exact i.range.zero_mem
    obtain ⟨y, _, a, ha⟩ := h.2.2.2 _ hk hd
    rw [sub_sub, ← map_add] at ha
    have hcycle : A.d a = 0 := by
      apply h.1
      rw [← hi, ha, map_sub, dx, B.square, sub_self, map_zero]
    refine ⟨A.boundaries.mkQ ⟨a, LinearMap.mem_ker.mpr hcycle⟩, ?_⟩
    rw [homMap_mkQ]
    symm
    apply (Submodule.Quotient.eq B.boundaries).mpr
    change x.val - i a ∈ LinearMap.range B.d
    exact ⟨b + y, by rw [ha, sub_sub_cancel]⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := A.boundaries.mkQ_surjective a
    rw [homMap_mkQ, homMap_mkQ, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    change j (i a.val) ∈ LinearMap.range C.d
    have hji : j (i a.val) = 0 := DFunLike.congr_fun h.2.2.1 a.val
    rw [hji]
    exact (LinearMap.range C.d).zero_mem

theorem FlagFunctor.exactH (F : FlagFunctor R p) (he : F.ExactOnCells) : F.ExactH := by
  intro _ _ _ _ _ _ i j h
  exact (he i j h).exact_homMap (F.chain i) (F.chain j)

open Matrix in
/-- Concatenating two flags with block diagonal differential gives an adapted split sequence. -/
private theorem biproduct_split (U : Flag R p m) (V : Flag R p n) :
    ∃ (W : Flag R p (m + n)) (i : Morphism U W) (u : Morphism V W)
      (r : Morphism W U) (q : Morphism W V),
      Adapted i q ∧ r.matrix * i.matrix = 1 ∧ q.matrix * u.matrix = 1 ∧
        r.matrix * u.matrix = 0 ∧ q.matrix * i.matrix = 0 := by
  let W : Flag R p (m + n) := {
    D := reindex finSumFinEquiv finSumFinEquiv (fromBlocks U.D 0 0 V.D)
    degree := Fin.append U.degree V.degree
    square := by simp [fromBlocks_multiply, U.square, V.square]
    lowers := by
      intro s t h
      cases s using Fin.addCases <;> cases t using Fin.addCases <;> simp at h
      · exact Fin.strictMono_castAdd n (U.lowers _ _ h)
      · exact Fin.strictMono_natAdd m (V.lowers _ _ h)
    graded := by
      intro s t h
      cases s using Fin.addCases <;> cases t using Fin.addCases <;> simp at h ⊢
      · exact U.graded _ _ h
      · exact V.graded _ _ h }
  let e : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  let i : Morphism U W := {
    matrix := (fromRows 1 0).submatrix e id
    graded := by
      intro s t h
      cases s using Fin.addCases <;> simp [W, e] at h ⊢
      exact (Morphism.id U).graded _ _ h
    chain := by
      rw [← submatrix_id_id U.D, ← submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [W, e, fromBlocks_mul_fromRows] }
  let u : Morphism V W := {
    matrix := (fromRows 0 1).submatrix e id
    graded := by
      intro s t h
      cases s using Fin.addCases <;> simp [W, e] at h ⊢
      exact (Morphism.id V).graded _ _ h
    chain := by
      rw [← submatrix_id_id V.D, ← submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [W, e, fromBlocks_mul_fromRows] }
  let r : Morphism W U := {
    matrix := (fromCols 1 0).submatrix id e
    graded := by
      intro s t h
      cases t using Fin.addCases <;> simp [W, e] at h ⊢
      exact (Morphism.id U).graded _ _ h
    chain := by
      rw [← submatrix_id_id U.D, ← submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [W, e, fromCols_mul_fromBlocks] }
  let q : Morphism W V := {
    matrix := (fromCols 0 1).submatrix id e
    graded := by
      intro s t h
      cases t using Fin.addCases <;> simp [W, e] at h ⊢
      exact (Morphism.id V).graded _ _ h
    chain := by
      rw [← submatrix_id_id V.D, ← submatrix_mul _ _ _ id _ Function.bijective_id]
      simp [W, e, fromCols_mul_fromBlocks] }
  let χ := Fin.append (fun _ : Fin m => false) (fun _ : Fin n => true)
  have hri : r.matrix * i.matrix = 1 := by simp [r, i, fromCols_mul_fromRows]
  have hqu : q.matrix * u.matrix = 1 := by simp [q, u, fromCols_mul_fromRows]
  refine ⟨W, i, u, r, q, ⟨χ, r.matrix, u.matrix, ?_, hri, hqu, ?_, ?_⟩, hri, hqu, ?_, ?_⟩
  · intro s t
    cases s using Fin.addCases <;> cases t using Fin.addCases <;> simp [W, χ]
  · dsimp only [i, r]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols,
      submatrix_equiv_eq_diagonal_iff]
    ext (s | s) (t | t) <;> simp [χ, e, diagonal_apply, Matrix.one_apply]
  · dsimp only [u, q]
    rw [← submatrix_mul _ _ _ id _ Function.bijective_id, fromRows_mul_fromCols,
      submatrix_equiv_eq_diagonal_iff]
    ext (s | s) (t | t) <;> simp [χ, e, diagonal_apply, Matrix.one_apply]
  · simp [r, u, fromCols_mul_fromRows]
  · simp [q, i, fromCols_mul_fromRows]

namespace FlagFunctor

private theorem induced_scalar_zero (F : FlagFunctor R p) (ρ : R →+* R)
    (hs : F.ScalarLaw ρ) (U : Flag R p m) :
    F.induced (Morphism.scalar U 0) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (F.obj U).boundaries.mkQ_surjective x
  rw [induced, homMap_mkQ, LinearMap.zero_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  change F.map (Morphism.scalar U 0) x.val ∈ LinearMap.range (F.obj U).d
  rw [hs, map_zero, zero_smul]
  exact (LinearMap.range (F.obj U).d).zero_mem

private theorem induced_comp_apply (F : FlagFunctor R p) {l : ℕ}
    {U : Flag R p m} {W : Flag R p l} {V : Flag R p n}
    (g : Morphism W V) (f : Morphism U W) (x : F.H U) :
    F.induced g (F.induced f x) = F.induced (g.comp f) x := by
  rw [F.induced_comp, LinearMap.comp_apply]

/-- Subtracting the second component leaves a class in the image of the
first inclusion. Its first projection recovers the unique preimage. -/
private theorem split_on_homology (F : FlagFunctor R p) (he : F.ExactH)
    (ρ : R →+* R) (hs : F.ScalarLaw ρ) {U : Flag R p m} {W : Flag R p n}
    (i u : Morphism U W) (r q : Morphism W U) (had : Adapted i q)
    (hri : r.comp i = Morphism.id U) (hqu : q.comp u = Morphism.id U)
    (hru : r.comp u = Morphism.scalar U 0) (x : F.H W) :
    x = F.induced i (F.induced r x) + F.induced u (F.induced q x) := by
  have hk : F.induced q (x - F.induced u (F.induced q x)) = 0 := by
    rw [map_sub, F.induced_comp_apply q u, hqu, F.induced_id, LinearMap.id_apply, sub_self]
  obtain ⟨a, ha⟩ := (he i q had _).mp hk
  have hr := congrArg (F.induced r) ha
  rw [F.induced_comp_apply r i, hri, F.induced_id, LinearMap.id_apply, map_sub,
    F.induced_comp_apply r u, hru, F.induced_scalar_zero ρ hs, LinearMap.zero_apply, sub_zero] at hr
  rw [hr] at ha
  exact sub_eq_iff_eq_add.mp ha.symm

/-- Factor the sum through the diagonal and the map with components f and g.
Exactness splits the diagonal on homology before applying that map. -/
theorem adds (F : FlagFunctor R p) (he : F.ExactH) (ρ : R →+* R)
    (hs : F.ScalarLaw ρ) : F.Adds := by
  intro m n U V f g
  obtain ⟨W, i, u, r, q, had, hri, hqu, hru, hqi⟩ := biproduct_split U U
  have hz : r.comp u = Morphism.scalar U 0 := by
    apply Morphism.ext
    change r.matrix * u.matrix = (0 : R) • 1
    rw [hru, zero_smul]
  have split := F.split_on_homology he ρ hs i u r q had
    (Morphism.ext hri) (Morphism.ext hqu) hz
  let Δ := i.plus u
  let c := (f.comp r).plus (g.comp q)
  have hrΔ : r.comp Δ = Morphism.id U := by
    apply Morphism.ext
    change r.matrix * (i.matrix + u.matrix) = 1
    rw [Matrix.mul_add, hri, hru, add_zero]
  have hqΔ : q.comp Δ = Morphism.id U := by
    apply Morphism.ext
    change q.matrix * (i.matrix + u.matrix) = 1
    rw [Matrix.mul_add, hqi, hqu, zero_add]
  have hci : c.comp i = f := by
    apply Morphism.ext
    change (f.matrix * r.matrix + g.matrix * q.matrix) * i.matrix = f.matrix
    rw [Matrix.add_mul, Matrix.mul_assoc, hri, Matrix.mul_one,
      Matrix.mul_assoc, hqi, Matrix.mul_zero, add_zero]
  have hcu : c.comp u = g := by
    apply Morphism.ext
    change (f.matrix * r.matrix + g.matrix * q.matrix) * u.matrix = g.matrix
    rw [Matrix.add_mul, Matrix.mul_assoc, hru, Matrix.mul_zero,
      Matrix.mul_assoc, hqu, Matrix.mul_one, zero_add]
  have hcΔ : c.comp Δ = f.plus g := by
    apply Morphism.ext
    change c.matrix * (i.matrix + u.matrix) = f.matrix + g.matrix
    rw [Matrix.mul_add]
    exact congrArg₂ (· + ·) (congrArg Morphism.matrix hci) (congrArg Morphism.matrix hcu)
  rw [← hcΔ, F.induced_comp]
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, split (F.induced Δ x),
    F.induced_comp_apply r Δ, F.induced_comp_apply q Δ, hrΔ, hqΔ,
    F.induced_id, LinearMap.id_apply, map_add, F.induced_comp_apply c i,
    F.induced_comp_apply c u, hci, hcu, LinearMap.add_apply]

end FlagFunctor

end FreeFlags
