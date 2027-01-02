-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.TateModel
public import FreeFlags.Induced
public import FreeFlags.HomotopyParts
public import FreeFlags.DiskAddition

@[expose] public section

noncomputable section
open scoped ENat
namespace FreeFlags

open _root_.FreeFlags.Flag
variable {R : Type} [CommRing R] {p b c m : ℕ} {P : Flag R p b} {Q : Flag R p c}
  {Z : Flag R p m}

def Flag.Morphism.plus (f g : Morphism P Q) : Morphism P Q where
  matrix := f.matrix + g.matrix
  graded i j h := by
    by_cases h₁ : f.matrix i j ≠ 0
    · exact f.graded i j h₁
    · exact g.graded i j (by simpa [not_not.mp h₁] using h)
  chain := by rw [Matrix.add_mul, Matrix.mul_add, f.chain, g.chain]

namespace FlagFunctor

variable (F : FlagFunctor R p)

theorem induced_id (P : Flag R p b) : F.induced (Morphism.id P) = LinearMap.id := by
  have h (i : (F.obj P).M →ₗ[R] (F.obj P).M)
      (hi : ∀ x, (F.obj P).d (i x) = i ((F.obj P).d x)) (he : i = LinearMap.id) :
      homMap (A := F.obj P) (B := F.obj P) i hi = LinearMap.id := by
    subst i
    exact homMap_id _
  exact h _ _ (F.id P)

theorem induced_comp (g : Morphism Q Z) (f : Morphism P Q) :
    F.induced (g.comp f) = (F.induced g).comp (F.induced f) := by
  have h (i : (F.obj P).M →ₗ[R] (F.obj Z).M)
      (hi : ∀ x, (F.obj Z).d (i x) = i ((F.obj P).d x))
      (he : i = (F.map g).comp (F.map f)) :
      homMap (A := F.obj P) (B := F.obj Z) i hi = (F.induced g).comp (F.induced f) := by
    subst i
    exact homMap_comp (A := F.obj P) (B := F.obj Q) (C := F.obj Z) _ _ (F.chain g) (F.chain f)
  exact h _ _ (F.comp g f)

def KillsDisks : Prop :=
  ∀ j : ZMod (period p), Module.length R (Hom (F.obj (Flag.disk R p j)).d) = 0

/-- If the difference factors through a disk, the two maps factor
through two sections of the same projection. Acyclicity of the disk
makes both sections inverse to that projection on homology. -/
theorem disk_step (he : F.ExactOnCells) (hd : F.KillsDisks)
    {f g : Morphism P Q} (h : DiskStep f g) : F.induced f = F.induced g := by
  obtain ⟨j, l, k, hfg⟩ := h
  obtain ⟨i, r, u, q, hex, hri, hqu, hru, hqi, _⟩ := P.addDisk_split j
  let s := i.plus (u.comp l)
  let v := (g.comp r).plus (k.comp q)
  have h₁ : r.comp i = Morphism.id P := Morphism.ext hri
  have h₂ : r.comp s = Morphism.id P := by
    apply Morphism.ext
    change r.matrix * (i.matrix + u.matrix * l.matrix) = 1
    rw [Matrix.mul_add, hri, ← Matrix.mul_assoc, hru, Matrix.zero_mul, add_zero]
  have h₃ : v.comp i = g := by
    apply Morphism.ext
    change (g.matrix * r.matrix + k.matrix * q.matrix) * i.matrix = _
    rw [Matrix.add_mul, Matrix.mul_assoc, hri, Matrix.mul_one, Matrix.mul_assoc, hqi, Matrix.mul_zero, add_zero]
  have h₄ : v.comp s = f := by
    apply Morphism.ext
    change (g.matrix * r.matrix + k.matrix * q.matrix) *
      (i.matrix + u.matrix * l.matrix) = _
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc k.matrix, Matrix.mul_add r.matrix, hri,
      ← Matrix.mul_assoc r.matrix, hru, Matrix.zero_mul, add_zero, Matrix.mul_one,
      Matrix.mul_add q.matrix, hqi, zero_add, ← Matrix.mul_assoc q.matrix, hqu, Matrix.one_mul]
    exact (sub_eq_iff_eq_add'.mp hfg).symm
  have hi : Function.Bijective (F.induced i) :=
    (he i q hex).homMap_bijective (F.chain i) (F.chain q) (hd j)
  have inv : Function.LeftInverse (F.induced r) (F.induced i) := by
    intro x
    change ((F.induced r).comp (F.induced i)) x = x
    rw [← F.induced_comp, h₁, F.induced_id, LinearMap.id_apply]
  have hr : Function.Injective (F.induced r) := inv.rightInverse_of_surjective hi.2 |>.injective
  have hsi : F.induced s = F.induced i := by
    apply LinearMap.ext
    intro x
    apply hr
    change ((F.induced r).comp (F.induced s)) x = ((F.induced r).comp (F.induced i)) x
    rw [← F.induced_comp, ← F.induced_comp, h₁, h₂]
  rw [← h₄, ← h₃, F.induced_comp, F.induced_comp, hsi]

theorem homotopy (he : F.ExactOnCells) (hd : F.KillsDisks)
    (f g : Morphism P Q) (H : Matrix (Fin c) (Fin b) R)
    (h : f.matrix - g.matrix = Q.D * H + H * P.D)
    (hH : ∀ i j, H i j ≠ 0 → Q.degree i = P.degree j + 1) :
    F.induced f = F.induced g := by
  have hs := diskSteps_of_homotopy f g H h hH
  clear h hH H
  induction hs with
  | refl => rfl
  | tail _ step ih => exact ih.trans (F.disk_step he hd step)

end FlagFunctor
end FreeFlags
