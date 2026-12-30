-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Direct

@[expose] public section

noncomputable section
namespace FreeFlags

variable {R : Type} [CommRing R] {p b : ℕ}

/-- A chain retraction induces a left inverse on homology. -/
private theorem len_le_of_retraction (A B : Differential R)
    (i : A.M →ₗ[R] B.M) (r : B.M →ₗ[R] A.M)
    (hi : ∀ u, B.d (i u) = i (A.d u)) (hr : ∀ v, A.d (r v) = r (B.d v))
    (hri : Function.LeftInverse r i) : A.len ≤ B.len := by
  have h : Function.LeftInverse (homMap r hr) (homMap i hi) := by
    intro u
    obtain ⟨u, rfl⟩ := A.boundaries.mkQ_surjective u
    rw [homMap_mkQ, homMap_mkQ]
    exact congrArg A.boundaries.mkQ (Subtype.ext (hri u.val))
  exact Module.length_le_of_injective _ h.injective

variable [CharP R p]

/-- The two degrees are those of the upper and lower cells of a disk. -/
private theorem Flag.sign_of_degree_succ (P : Flag R p b) (i j : Fin b)
    (h : P.degree i = P.degree j + 1) : (P.sign i : R) + (P.sign j : R) = 0 := by
  nontriviality R
  simpa [sign, disk, h] using (disk R p (P.degree j)).sign_change 0 1 (by simp [disk])

/-- Extend the degree-one part of a scalar homotopy to the first tensor factor. -/
private theorem Flag.tensor_nullhomotopy (P : Flag R p b) (Z : Differential R) (x : R)
    (hx : ∃ U, P.D * U + U * P.D = x • (1 : Matrix (Fin b) (Fin b) R)) :
    ∃ H : Module.End R (Fin b → Z.M),
      ∀ u, P.tensorMap Z (H u) + H (P.tensorMap Z u) = x • u := by
  obtain ⟨U, hU⟩ := hx
  obtain ⟨V, hV, hdeg⟩ := P.exists_homogeneous_nullhomotopy x U hU
  let H : Module.End R (Fin b → Z.M) :=
    LinearMap.pi fun i => ∑ j, V i j • LinearMap.proj j
  have hH (u : Fin b → Z.M) (i : Fin b) : H u i = ∑ j, V i j • u j := by
    simp [H, LinearMap.sum_apply]
  refine ⟨H, fun u => ?_⟩
  funext i
  have hmul (A B : Matrix (Fin b) (Fin b) R) :
      (∑ j, A i j • ∑ k, B j k • u k) = ∑ k, (A * B) i k • u k := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.sum_smul]
  have hcross : (P.sign i : R) • (∑ j, V i j • Z.d (u j)) +
      (∑ j, V i j • (P.sign j : R) • Z.d (u j)) = 0 := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : V i j = 0
    · simp [hij]
    rw [smul_comm (P.sign i : R), ← smul_add, ← add_smul,
      P.sign_of_degree_succ i j (hdeg i j hij), zero_smul, smul_zero]
  simp only [Pi.add_apply, Pi.smul_apply, tensorMap_apply, hH, map_sum, map_smul,
    smul_add, Finset.sum_add_distrib, hmul]
  rw [add_add_add_comm, hcross, add_zero, ← Finset.sum_add_distrib]
  simp_rw [← add_smul, ← Matrix.add_apply, hV]
  simp [Matrix.one_apply, ite_smul]

/-- On the tensor cone, let q be the first projection and j the signed second
projection. The homotopy H corrects q to the chain retraction q + H ∘ j. -/
private theorem Flag.tensor_le_cone (P : Flag R p b) (Z : Differential R) (x : R)
    (hx : ∃ U, P.D * U + U * P.D = x • (1 : Matrix (Fin b) (Fin b) R)) :
    (P.tensor Z).len ≤ (P.tensor (Z.cone x)).len := by
  obtain ⟨H, hH⟩ := P.tensor_nullhomotopy Z x hx
  let ι : Z.M →ₗ[R] (Z.cone x).M := LinearMap.inl R Z.M Z.M
  let ρ : (Z.cone x).M →ₗ[R] Z.M := LinearMap.fst R Z.M Z.M
  let π : (Z.cone x).M →ₗ[R] Z.M := LinearMap.snd R Z.M Z.M
  let i : (Fin b → Z.M) →ₗ[R] (Fin b → (Z.cone x).M) :=
    LinearMap.pi fun k => ι.comp (LinearMap.proj k)
  let q : (Fin b → (Z.cone x).M) →ₗ[R] (Fin b → Z.M) :=
    LinearMap.pi fun k => ρ.comp (LinearMap.proj k)
  let j : (Fin b → (Z.cone x).M) →ₗ[R] (Fin b → Z.M) :=
    LinearMap.pi fun k => (P.sign k : R) • π.comp (LinearMap.proj k)
  have hi (u : Fin b → Z.M) : P.tensorMap (Z.cone x) (i u) = i (P.tensorMap Z u) := by
    have hι (z : Z.M) : (Z.cone x).d (ι z) = ι (Z.d z) := by
      change (Z.d z + x • (0 : Z.M), -Z.d 0) = (Z.d z, 0)
      simp
    have hiu (k : Fin b) : i u k = ι (u k) := rfl
    funext k
    change P.tensorMap (Z.cone x) (i u) k = ι (P.tensorMap Z u k)
    simp only [tensorMap_apply, hiu, hι, map_add, map_sum, map_smul]
  have hjv (v : Fin b → (Z.cone x).M) (k : Fin b) :
      j v k = (P.sign k : R) • π (v k) := rfl
  have hq (v : Fin b → (Z.cone x).M) :
      q (P.tensorMap (Z.cone x) v) = P.tensorMap Z (q v) + x • j v := by
    have hρ (z : (Z.cone x).M) : ρ ((Z.cone x).d z) = Z.d (ρ z) + x • π z := rfl
    have hqv (w : Fin b → (Z.cone x).M) (k : Fin b) : q w k = ρ (w k) := rfl
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, tensorMap_apply, hqv, hjv, map_add,
      map_sum, map_smul, hρ, smul_add]
    rw [smul_comm (P.sign k : R) x, add_assoc]
  have hj (v : Fin b → (Z.cone x).M) :
      j (P.tensorMap (Z.cone x) v) = -P.tensorMap Z (j v) := by
    have hπ (z : (Z.cone x).M) : π ((Z.cone x).d z) = -Z.d (π z) := rfl
    symm
    funext k
    simp only [Pi.neg_apply, tensorMap_apply, hjv, map_add, map_sum, map_smul,
      hπ, smul_add, smul_neg, neg_add]
    congr 1
    rw [← Finset.sum_neg_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hkl : P.D k l = 0
    · simp [hkl]
    rw [smul_comm (P.sign k : R), eq_neg_of_add_eq_zero_left (P.sign_change k l hkl),
      neg_smul, smul_neg, neg_neg]
  refine len_le_of_retraction (P.tensor Z) (P.tensor (Z.cone x)) i (q + H.comp j) hi ?_ ?_
  · intro v
    change Fin b → (Z.cone x).M at v
    change P.tensorMap Z (q v + H (j v)) =
      q (P.tensorMap (Z.cone x) v) + H (j (P.tensorMap (Z.cone x) v))
    rw [map_add, hq, hj, map_neg, ← hH (j v), ← add_assoc, ← sub_eq_add_neg,
      add_sub_cancel_right]
  · intro u
    change Fin b → Z.M at u
    have hji : j (i u) = 0 := funext fun k => smul_zero (P.sign k : R)
    have hqi : q (i u) = u := rfl
    change q (i u) + H (j (i u)) = u
    rw [hji, hqi, map_zero, add_zero]

/-- Each scalar homotopy on the flag splits the inclusion into the corresponding
tensor cone, so adjoining the Koszul factors can only increase homology length. -/
theorem Flag.tensor_le_koszul (P : Flag R p b) (Z : Differential R) (xs : List R)
    (hs : ∀ x ∈ xs, ∃ U, P.D * U + U * P.D = x • (1 : Matrix (Fin b) (Fin b) R)) :
    (P.tensor Z).len ≤ (P.tensor (Z.koszul xs)).len := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [Differential.koszul]
    exact (ih (fun y hy => hs y (List.mem_cons_of_mem x hy))).trans
      (P.tensor_le_cone _ x (hs x (List.mem_cons_self ..)))

end FreeFlags
