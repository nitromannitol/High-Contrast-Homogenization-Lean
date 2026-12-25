module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Finite exit problems

The two problems before Proposition E39 and the stopped problem.

A chain on a finite set has rates `rate`, killing rates `kill` and continues on the set `cont`. It
carries a law of a final label: `stop x` if it is stopped at `x`, `killLaw x` if it is killed at
`x`. No hypothesis on the rates is needed: from a state that reaches neither a stop nor a killing
the law is defined to be `dflt`. The law is the unique solution of the linear equations, it depends
measurably on the data, and it does not depend on the names of the states and labels.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal

namespace HDHC.ExtF

/-- The data of a finite exit problem. -/
@[ext]
structure ExitData (V ι : Type*) where
  cont : Set V
  rate : V → V → ℝ≥0
  kill : V → ℝ≥0
  stop : V → ι → ℝ
  killLaw : V → ι → ℝ
  dflt : ι → ℝ

namespace ExitData

variable {V ι : Type*} (E : ExitData V ι)

/-- A step of positive rate from a continuing state. -/
def Step (x y : V) : Prop := x ∈ E.cont ∧ 0 < E.rate x y

/-- From `x` the chain can be stopped or killed. -/
def Reaches (x : V) : Prop :=
  ∃ y, Relation.ReflTransGen E.Step x y ∧ (y ∉ E.cont ∨ 0 < E.kill y)

/-- The states at which the equation is used. -/
def good : Set V := {x | x ∈ E.cont ∧ E.Reaches x}

variable [Fintype V]

/-- The total rate at `x`, with the killing. -/
def total (x : V) : ℝ := (∑ y, (E.rate x y : ℝ)) + E.kill x

/-- The solutions of the exit problem. -/
structure IsSolution (p : V → ι → ℝ) : Prop where
  stopped : ∀ x, x ∉ E.cont → p x = E.stop x
  lost : ∀ x ∈ E.cont, ¬E.Reaches x → p x = E.dflt
  eqn : ∀ x ∈ E.cont, E.Reaches x → ∀ i,
    E.total x * p x i = (∑ y, (E.rate x y : ℝ) * p y i) + E.kill x * E.killLaw x i

/-- The maximum principle. -/
theorem max_principle (f : V → ℝ) (h0 : ∀ x, x ∉ E.good → f x ≤ 0)
    (h : ∀ x ∈ E.good, E.total x * f x ≤ ∑ y, (E.rate x y : ℝ) * f y) (x : V) : f x ≤ 0 := by
  by_contra hx
  rw [not_le] at hx
  obtain ⟨x₀, -, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨x, Finset.mem_univ x⟩
  have hm : 0 < f x₀ := hx.trans_le (hmax x (Finset.mem_univ x))
  have hgood : ∀ b, f b = f x₀ → b ∈ E.good := fun b hb => by
    by_contra hc
    exact absurd (h0 b hc) (by rw [hb]; exact not_le.2 hm)
  have key : ∀ b, f b = f x₀ → E.kill b = 0 ∧ ∀ y, 0 < E.rate b y → f y = f x₀ := by
    intro b hb
    have h1 := h b (hgood b hb)
    rw [hb, total, add_mul, Finset.sum_mul] at h1
    have h2 : ∀ y ∈ Finset.univ, 0 ≤ (E.rate b y : ℝ) * (f x₀ - f y) := fun y _ =>
      mul_nonneg (E.rate b y).2 (sub_nonneg.2 (hmax y (Finset.mem_univ y)))
    have h3 : ∑ y, (E.rate b y : ℝ) * (f x₀ - f y) =
        (∑ y, (E.rate b y : ℝ) * f x₀) - ∑ y, (E.rate b y : ℝ) * f y := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have h4 : 0 ≤ (E.kill b : ℝ) * f x₀ := mul_nonneg (E.kill b).2 hm.le
    have h5 := Finset.sum_nonneg h2
    have h6 : (E.kill b : ℝ) * f x₀ = 0 := by linarith
    have h7 : ∑ y, (E.rate b y : ℝ) * (f x₀ - f y) = 0 := by linarith
    refine ⟨?_, fun y hy => ?_⟩
    · exact_mod_cast (mul_eq_zero.1 h6).resolve_right hm.ne'
    · have h8 := (Finset.sum_eq_zero_iff_of_nonneg h2).1 h7 y (Finset.mem_univ y)
      have h9 : (E.rate b y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
      have h10 := (mul_eq_zero.1 h8).resolve_left h9
      linarith
  obtain ⟨y, hy, hend⟩ := (hgood x₀ rfl).2
  have hfy : f y = f x₀ := by
    clear hend
    induction hy with
    | refl => rfl
    | tail _ hs ih => exact (key _ ih).2 _ hs.2
  rcases hend with hc | hk
  · exact hc (hgood y hfy).1
  · exact hk.ne' (key y hfy).1

variable [DecidableEq V]

open Classical in
/-- The matrix of the linear equations. -/
noncomputable def matrix : Matrix V V ℝ := Matrix.of fun x y =>
  if x ∈ E.good then (if x = y then E.total x else 0) - E.rate x y else if x = y then 1 else 0

open Classical in
/-- The right side of the linear equations. -/
noncomputable def rhs : Matrix V ι ℝ := Matrix.of fun x i =>
  if x ∈ E.good then E.kill x * E.killLaw x i else if x ∈ E.cont then E.dflt i else E.stop x i

/-- The law of the final label. -/
noncomputable def law (x : V) (i : ι) : ℝ := (E.matrix⁻¹ * E.rhs) x i

theorem matrix_mul_apply_good (p : Matrix V ι ℝ) {x : V} (hx : x ∈ E.good) (i : ι) :
    (E.matrix * p) x i = E.total x * p x i - ∑ y, (E.rate x y : ℝ) * p y i := by
  simp [Matrix.mul_apply, matrix, hx, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem matrix_mul_apply_not_good (p : Matrix V ι ℝ) {x : V} (hx : x ∉ E.good) (i : ι) :
    (E.matrix * p) x i = p x i := by
  simp [Matrix.mul_apply, matrix, hx, ite_mul]

theorem det_matrix_ne_zero : E.matrix.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hn : ∀ x, x ∉ E.good → v x = 0 := fun x hx => by
    have := congrFun h0 x
    simpa [Matrix.mulVec, dotProduct, matrix, hx, ite_mul] using this
  have hg : ∀ x ∈ E.good, E.total x * v x = ∑ y, (E.rate x y : ℝ) * v y := fun x hx => by
    have := congrFun h0 x
    simp [Matrix.mulVec, dotProduct, matrix, hx, sub_mul, Finset.sum_sub_distrib, ite_mul] at this
    linarith
  refine hv (funext fun x => le_antisymm ?_ ?_)
  · exact E.max_principle v (fun y hy => (hn y hy).le) (fun y hy => (hg y hy).le) x
  · have := E.max_principle (-v) (fun y hy => by simp [hn y hy])
      (fun y hy => by simp [hg y hy]) x
    simpa using this

theorem isSolution_iff (p : V → ι → ℝ) :
    E.IsSolution p ↔ E.matrix * Matrix.of p = E.rhs := by
  constructor
  · intro h
    ext x i
    by_cases hx : x ∈ E.good
    · rw [E.matrix_mul_apply_good _ hx]
      have := h.eqn x hx.1 hx.2 i
      simp only [Matrix.of_apply, rhs, hx, ite_true]
      linarith
    · rw [E.matrix_mul_apply_not_good _ hx]
      by_cases hc : x ∈ E.cont
      · have hr : ¬E.Reaches x := fun hr => hx ⟨hc, hr⟩
        simp [rhs, hx, hc, h.lost x hc hr]
      · simp [rhs, hx, hc, h.stopped x hc]
  · intro h
    have hn : ∀ x, x ∉ E.good → ∀ i, p x i = E.rhs x i := fun x hx i => by
      rw [← h, E.matrix_mul_apply_not_good _ hx, Matrix.of_apply]
    refine ⟨fun x hc => funext fun i => ?_, fun x hc hr => funext fun i => ?_,
      fun x hc hr i => ?_⟩
    · have hx : x ∉ E.good := fun hx => hc hx.1
      simp [hn x hx, rhs, hx, hc]
    · have hx : x ∉ E.good := fun hx => hr hx.2
      simp [hn x hx, rhs, hx, hc]
    · have hx : x ∈ E.good := ⟨hc, hr⟩
      have h1 := congrFun (congrFun h x) i
      rw [E.matrix_mul_apply_good _ hx] at h1
      simp only [Matrix.of_apply, rhs, hx, ite_true] at h1
      linarith

theorem isSolution_law : E.IsSolution E.law := by
  rw [isSolution_iff]
  exact Matrix.mul_nonsing_inv_cancel_left E.matrix E.rhs
    (isUnit_iff_ne_zero.2 E.det_matrix_ne_zero)

theorem IsSolution.eq_law {E : ExitData V ι} {p : V → ι → ℝ} (h : E.IsSolution p) : p = E.law := by
  have h1 := Matrix.nonsing_inv_mul_cancel_left E.matrix (Matrix.of p)
    (isUnit_iff_ne_zero.2 E.det_matrix_ne_zero)
  rw [(E.isSolution_iff p).1 h] at h1
  funext x i
  exact (congrFun (congrFun h1 x) i).symm

theorem law_nonneg (hs : ∀ x i, 0 ≤ E.stop x i) (hk : ∀ x i, 0 ≤ E.killLaw x i)
    (hd : ∀ i, 0 ≤ E.dflt i) (x : V) (i : ι) : 0 ≤ E.law x i := by
  have h := E.isSolution_law
  have := E.max_principle (fun y => -E.law y i) (fun y hy => by
      by_cases hc : y ∈ E.cont
      · rw [h.lost y hc fun hr => hy ⟨hc, hr⟩]
        exact neg_nonpos.2 (hd i)
      · rw [h.stopped y hc]
        exact neg_nonpos.2 (hs y i))
    (fun y hy => by
      have h1 := h.eqn y hy.1 hy.2 i
      have h2 : 0 ≤ (E.kill y : ℝ) * E.killLaw y i := mul_nonneg (E.kill y).2 (hk y i)
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith) x
  exact neg_nonpos.1 this

theorem law_sum_one [Fintype ι] (hs : ∀ x, ∑ i, E.stop x i = 1)
    (hk : ∀ x, ∑ i, E.killLaw x i = 1) (hd : ∑ i, E.dflt i = 1) (x : V) :
    ∑ i, E.law x i = 1 := by
  have h := E.isSolution_law
  have h0 : ∀ y, y ∉ E.good → (∑ i, E.law y i) - 1 = 0 := fun y hy => by
    by_cases hc : y ∈ E.cont
    · rw [h.lost y hc fun hr => hy ⟨hc, hr⟩, hd, sub_self]
    · rw [h.stopped y hc, hs, sub_self]
  have h1 : ∀ y ∈ E.good, E.total y * ((∑ i, E.law y i) - 1) =
      ∑ z, (E.rate y z : ℝ) * ((∑ i, E.law z i) - 1) := by
    intro y hy
    have h2 : E.total y * ∑ i, E.law y i =
        (∑ z, (E.rate y z : ℝ) * ∑ i, E.law z i) + E.kill y := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h.eqn y hy.1 hy.2 i,
        Finset.sum_add_distrib, ← Finset.mul_sum, hk, mul_one, Finset.sum_comm]
      simp only [Finset.mul_sum]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h2, total]
    ring
  have ha := E.max_principle (fun y => (∑ i, E.law y i) - 1) (fun y hy => (h0 y hy).le)
    (fun y hy => (h1 y hy).le) x
  have hb := E.max_principle (fun y => -((∑ i, E.law y i) - 1))
    (fun y hy => by rw [h0 y hy, neg_zero])
    (fun y hy => by
      simp only [mul_neg, Finset.sum_neg_distrib]
      exact neg_le_neg (h1 y hy).ge) x
  linarith

/-! ## Names of states and labels -/

/-- The same problem with other names for the states and labels. -/
def relabel {V' ι' : Type*} (e : V' ≃ V) (f : ι' ≃ ι) : ExitData V' ι' where
  cont := e ⁻¹' E.cont
  rate x y := E.rate (e x) (e y)
  kill x := E.kill (e x)
  stop x i := E.stop (e x) (f i)
  killLaw x i := E.killLaw (e x) (f i)
  dflt i := E.dflt (f i)

omit [Fintype V] [DecidableEq V] in
theorem reaches_relabel {V' ι' : Type*} (e : V' ≃ V) (f : ι' ≃ ι) (x : V') :
    (E.relabel e f).Reaches x ↔ E.Reaches (e x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨e y, hy.lift e fun a b hab => hab, h⟩
  · rintro ⟨y, hy, h⟩
    have h1 : Relation.ReflTransGen (E.relabel e f).Step (e.symm (e x)) (e.symm y) :=
      hy.lift e.symm fun a b hab => by
        simpa only [Step, relabel, Set.mem_preimage, Equiv.apply_symm_apply] using hab
    rw [e.symm_apply_apply] at h1
    exact ⟨e.symm y, h1, by simpa only [relabel, Set.mem_preimage, Equiv.apply_symm_apply] using h⟩

theorem law_relabel {V' ι' : Type*} [Fintype V'] [DecidableEq V'] (e : V' ≃ V) (f : ι' ≃ ι)
    (x : V') (i : ι') : (E.relabel e f).law x i = E.law (e x) (f i) := by
  have h := E.isSolution_law
  have h' : (E.relabel e f).IsSolution fun y j => E.law (e y) (f j) := by
    refine ⟨fun y hy => ?_, fun y hy hr => ?_, fun y hy hr j => ?_⟩
    · funext j
      exact congrFun (h.stopped (e y) hy) (f j)
    · funext j
      exact congrFun (h.lost (e y) hy (mt (E.reaches_relabel e f y).2 hr)) (f j)
    · have h1 := h.eqn (e y) hy ((E.reaches_relabel e f y).1 hr) (f j)
      have h2 : (E.relabel e f).total y = E.total (e y) := by
        simp only [total, relabel]
        rw [Equiv.sum_comp e fun z => (E.rate (e y) z : ℝ)]
      rw [h2]
      simp only [relabel]
      rw [Equiv.sum_comp e fun z => (E.rate (e y) z : ℝ) * E.law z (f j)]
      exact h1
  exact (congrFun (congrFun h'.eq_law x) i).symm

/-! ## Measurability -/

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_det_of_entries (M : Ω → Matrix V V ℝ)
    (hM : ∀ x y, Measurable fun ω => M ω x y) : Measurable fun ω => (M ω).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM _ _)

theorem measurable_inv_of_entries (M : Ω → Matrix V V ℝ)
    (hM : ∀ x y, Measurable fun ω => M ω x y) (x y : V) : Measurable fun ω => (M ω)⁻¹ x y := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine (measurable_det_of_entries M hM).inv.mul (measurable_det_of_entries _ fun a b => ?_)
  by_cases h : a = y
  · subst h
    simp [Matrix.updateRow_self]
  · simpa [Matrix.updateRow_ne h] using hM a b

variable (F : Ω → ExitData V ι) {C : Set V} (hC : ∀ ω, (F ω).cont = C)
  (hr : ∀ x y, Measurable fun ω => (F ω).rate x y) (hk : ∀ x, Measurable fun ω => (F ω).kill x)

include hC hr hk

omit [DecidableEq V] in
/-- The good set depends only on which rates are positive. -/
theorem measurableSet_good (x : V) : MeasurableSet {ω | x ∈ (F ω).good} := by
  let P : Ω → (V → V → Prop) × (V → Prop) := fun ω =>
    (fun a b => 0 < (F ω).rate a b, fun a => 0 < (F ω).kill a)
  have hP : Measurable P := by
    refine Measurable.prodMk (Measurable.of_eval fun a => Measurable.of_eval fun b => ?_)
      (Measurable.of_eval fun a => ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hr a b))
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hk a))
  have key : ∀ ω ω', P ω = P ω' → x ∈ (F ω).good → x ∈ (F ω').good := by
    intro ω ω' h hx
    have h1 : ∀ a b, (0 < (F ω).rate a b) = (0 < (F ω').rate a b) := fun a b =>
      congrFun (congrFun (congrArg Prod.fst h) a) b
    have h2 : ∀ a, (0 < (F ω).kill a) = (0 < (F ω').kill a) := fun a =>
      congrFun (congrArg Prod.snd h) a
    have hstep : (F ω).Step = (F ω').Step := by
      funext a b
      simp only [Step, hC, h1]
    simpa only [good, Set.mem_ofPred_eq, Reaches, hC, hstep, h2] using hx
  have h : {ω | x ∈ (F ω).good} = P ⁻¹' (P '' {ω | x ∈ (F ω).good}) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', hω', h⟩
    exact key ω' ω h hω'
  rw [h]
  exact hP (Set.toFinite _).measurableSet

variable (hs : ∀ x i, Measurable fun ω => (F ω).stop x i)
  (hkl : ∀ x i, Measurable fun ω => (F ω).killLaw x i)
  (hd : ∀ i, Measurable fun ω => (F ω).dflt i)

include hs hkl hd

theorem measurable_law (x : V) (i : ι) : Measurable fun ω => (F ω).law x i := by
  classical
  have hr' : ∀ a b, Measurable fun ω => ((F ω).rate a b : ℝ) := fun a b =>
    (hr a b).coe_nnreal_real
  have hk' : ∀ a, Measurable fun ω => ((F ω).kill a : ℝ) := fun a => (hk a).coe_nnreal_real
  have ht : ∀ a, Measurable fun ω => (F ω).total a := fun a =>
    (Finset.measurable_sum _ fun b _ => hr' a b).add (hk' a)
  have hg := measurableSet_good F hC hr hk
  have hM : ∀ a b, Measurable fun ω => (F ω).matrix a b := by
    intro a b
    simp only [matrix, Matrix.of_apply]
    refine Measurable.ite (hg a) (Measurable.sub ?_ (hr' a b)) measurable_const
    by_cases h : a = b
    · simpa [h] using ht b
    · simp [h]
  have hR : ∀ a, Measurable fun ω => (F ω).rhs a i := by
    intro a
    simp only [rhs, Matrix.of_apply, hC]
    refine Measurable.ite (hg a) ((hk' a).mul (hkl a i)) ?_
    by_cases h : a ∈ C
    · simpa [h] using hd i
    · simpa [h] using hs a i
  simp only [law, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ =>
    (measurable_inv_of_entries (fun ω => (F ω).matrix) hM x a).mul (hR a)

end Measurable

end ExitData

end HDHC.ExtF
