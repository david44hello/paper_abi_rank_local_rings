-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FreeFlags.Action
public import FreeFlags.Cyclic

@[expose] public section

noncomputable section

namespace FreeFlags.TateAction

open scoped Fin.CommRing

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
variable {W : Differential R} (A : TateAction W p) (E : Module.End R W.M)

/-- The cyclic trace of an endomorphism. -/
def Q : Module.End R W.M :=
  ∑ i : Fin p, A.σ ^ (p - i.val) * E * A.σ ^ i.val

/-- Apply E to the translates of x. The rotation on the target increases the index. -/
def traceIn : W.M →ₗ[R] (Fin p → W.M) :=
  LinearMap.pi fun i => E.comp (A.σ ^ i.val)

/-- Undo the translation in each coordinate before summing. -/
def traceOut : (Fin p → W.M) →ₗ[R] W.M :=
  ∑ i : Fin p, (A.σ ^ (p - i.val)).comp (LinearMap.proj i)

theorem traceOut_apply (y : Fin p → W.M) :
    A.traceOut y = ∑ i : Fin p, (A.σ ^ (p - i.val)) (y i) := by
  rw [traceOut, LinearMap.sum_apply]
  rfl

theorem traceOut_traceIn (x : W.M) : A.traceOut (A.traceIn E x) = A.Q E x := by
  rw [traceOut_apply, Q, LinearMap.sum_apply]
  rfl

/-- Both translations cross the cut between the last and first coordinates
using the same period relation. -/
theorem trace_step (i : Fin p) :
    A.σ ^ (i + 1).val = A.σ ^ i.val * A.σ ∧
    A.σ * A.σ ^ (p - (i + 1).val) = A.σ ^ (p - i.val) := by
  rw [← pow_succ, ← pow_succ']
  have step : ((i.val + 1 : ℕ) : Fin p) = i + 1 := by simp
  by_cases h : i.val + 1 = p
  · have hz : i + 1 = 0 := by rw [← step, h, Fin.natCast_self]
    rw [hz, Fin.val_zero, Nat.sub_zero, h, show p - i.val = 1 by omega,
      pow_zero, pow_succ, A.order, one_mul, pow_one]
    exact ⟨rfl, rfl⟩
  · have hv : (i + 1).val = i.val + 1 := by
      rw [← step, Fin.val_cast_of_lt (lt_of_le_of_ne i.isLt h)]
    rw [hv, show p - (i.val + 1) + 1 = p - i.val by omega]
    exact ⟨rfl, rfl⟩

theorem traceIn_sigma (x : W.M) :
    A.traceIn E (A.σ x) = Cyclic.rotation R p W.M (A.traceIn E x) := by
  funext i
  exact congrArg E (LinearMap.congr_fun (A.trace_step i).1.symm x)

theorem traceOut_rotation (y : Fin p → W.M) :
    A.traceOut (Cyclic.rotation R p W.M y) = A.σ (A.traceOut y) := by
  rw [traceOut_apply, traceOut_apply, map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (1 : Fin p))
    (fun i : Fin p => A.σ ((A.σ ^ (p - i.val)) (y i))))
  refine Finset.sum_congr rfl fun i _ => ?_
  exact LinearMap.congr_fun (A.trace_step i).2.symm (y (i + 1))

theorem traceIn_map {f : Module.End R W.M} (hf : Commute f A.σ) (hE : Commute E f)
    (x : W.M) : A.traceIn E (f x) = f.compLeft (Fin p) (A.traceIn E x) := by
  funext i
  exact LinearMap.congr_fun (hE.mul_left (hf.symm.pow_left i.val)).eq x

theorem traceOut_map {f : Module.End R W.M} (hf : Commute f A.σ) (y : Fin p → W.M) :
    A.traceOut (f.compLeft (Fin p) y) = f (A.traceOut y) := by
  rw [traceOut_apply, traceOut_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact LinearMap.congr_fun (hf.symm.pow_left (p - i.val)).eq (y i)

section Intertwining

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem map_sum_powers (f : M →ₗ[R] N) {s : Module.End R M} {t : Module.End R N}
    (hf : ∀ x, f (s x) = t (f x)) (n : ℕ) (x : M) :
    f ((∑ i ∈ Finset.range n, s ^ i) x) = (∑ i ∈ Finset.range n, t ^ i) (f x) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  clear hi
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', pow_succ' t, mul_apply_eq_comp, mul_apply_eq_comp, hf, ih]

/-- Compose a contraction with a chain map on either side. -/
theorem contraction_comp (d : Module.End R M) (D h : Module.End R N)
    (f : M →ₗ[R] N) (g : N →ₗ[R] M)
    (hf : ∀ x, f (d x) = D (f x)) (hg : ∀ y, g (D y) = d (g y))
    (hc : D * h + h * D = 1) :
    ∃ H : Module.End R M, d * H + H * d = g.comp f := by
  refine ⟨g.comp (h.comp f), LinearMap.ext fun x => ?_⟩
  change d (g (h (f x))) + g (h (f (d x))) = g (f x)
  rw [← hg, hf, ← map_add]
  exact congrArg g (LinearMap.congr_fun hc (f x))

end Intertwining

theorem traceIn_norm (x : W.M) :
    A.traceIn E (A.norm x) = Cyclic.norm R p W.M (A.traceIn E x) := by
  rw [Cyclic.norm_eq_sum]
  exact map_sum_powers _ (A.traceIn_sigma E) p x

theorem traceOut_norm (y : Fin p → W.M) :
    A.traceOut (Cyclic.norm R p W.M y) = A.norm (A.traceOut y) := by
  rw [Cyclic.norm_eq_sum]
  exact map_sum_powers _ A.traceOut_rotation p y

/-- The trace factors through the signed two-row contraction. -/
theorem Q_double_nullhomotopic (hd : Commute E W.d) (hε : Commute E A.ε) :
    ∃ H : Module.End R (W.M × W.M),
      (W.d.prodMap W.d + A.φOdd) * H + H * (W.d.prodMap W.d + A.φOdd) =
        (A.Q E).prodMap (A.Q E) := by
  have hQ : (A.Q E).prodMap (A.Q E) =
      (A.traceOut.prodMap A.traceOut).comp ((A.traceIn E).prodMap (A.traceIn E)) :=
    LinearMap.ext fun z => Prod.ext (A.traceOut_traceIn E z.1).symm
      (A.traceOut_traceIn E z.2).symm
  rw [hQ]
  refine contraction_comp _ _ _ _ _ ?_ ?_ (Cyclic.total_contraction p W.d A.ε
    A.involution (eq_neg_of_add_eq_zero_left A.d_ε))
  · rintro ⟨x, y⟩
    change (A.traceIn E (W.d x + A.ε (A.norm y)),
      A.traceIn E (W.d y + A.ε (x - A.σ x))) = _
    simp only [map_add, map_sub (A.traceIn E), A.traceIn_map E A.d_comm hd,
      A.traceIn_map E A.ε_comm hε, traceIn_norm, traceIn_sigma]
    rfl
  · rintro ⟨x, y⟩
    change (A.traceOut (W.d.compLeft (Fin p) x + A.ε.compLeft (Fin p) (Cyclic.norm R p W.M y)),
      A.traceOut (W.d.compLeft (Fin p) y +
        A.ε.compLeft (Fin p) (x - Cyclic.rotation R p W.M x))) = _
    simp only [map_add, map_sub A.traceOut, A.traceOut_map A.d_comm, A.traceOut_map A.ε_comm,
      traceOut_norm, traceOut_rotation]
    rfl

/-- At two, the single row does not use the parity operator. -/
theorem Q_single_nullhomotopic [CharP R 2] (C : TateAction W 2) (hd : Commute E W.d) :
    ∃ H : Module.End R W.M,
      (W.d + (1 + C.σ)) * H + H * (W.d + (1 + C.σ)) = C.Q E := by
  have hQ : C.Q E = C.traceOut.comp (C.traceIn E) :=
    LinearMap.ext fun x => (C.traceOut_traceIn E x).symm
  rw [hQ]
  refine contraction_comp _ _ _ _ _ ?_ ?_ (Cyclic.singleTotal_contraction W.d)
  · intro x
    change C.traceIn E (W.d x + (x + C.σ x)) = _
    rw [map_add, map_add, C.traceIn_map E C.d_comm hd, traceIn_sigma]
    rfl
  · intro y
    change C.traceOut (W.d.compLeft (Fin 2) y + (y + Cyclic.rotation R 2 W.M y)) = _
    rw [map_add, map_add, C.traceOut_map C.d_comm, traceOut_rotation]
    rfl

/-- Apply an endomorphism separately on each resolution row. -/
def traceRowMap (W : Differential R) (f : Module.End R W.M) :
    (oneRow : Bool) → Module.End R (W.rowComplex oneRow).M
  | true => f
  | false => f.prodMap f

abbrev traceRowEnd (_A : TateAction W p) (f : Module.End R W.M) :
    Module.End R (W.rows p).M := traceRowMap W f (decide (p = 2))

/-- The cyclic trace acts nullhomotopically on the Tate total complex.
Only E's compatibility with the internal differential and parity is needed. -/
theorem Q_nullhomotopic [CharP R p] (hd : Commute E W.d) (hε : Commute E A.ε) :
    ∃ H : Module.End R A.total.M,
      A.total.d * H + H * A.total.d = A.traceRowEnd (A.Q E) := by
  change ∃ H : Module.End R (W.rows p).M,
    (A.δ + A.φ) * H + H * (A.δ + A.φ) = A.traceRowEnd (A.Q E)
  unfold δ φ traceRowEnd Differential.rows
  generalize hb : decide (p = 2) = b
  cases b with
  | false => exact A.Q_double_nullhomotopic E hd hε
  | true =>
    obtain rfl := of_decide_eq_true hb
    exact A.Q_single_nullhomotopic E hd

end FreeFlags.TateAction
