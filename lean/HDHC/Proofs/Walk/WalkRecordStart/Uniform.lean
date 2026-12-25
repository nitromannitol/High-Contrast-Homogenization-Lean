module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# One uniform variable, used again and again

Helpers for `WalkRecordStart.Stmt`. A number `u` of the uniform law on `[0,1)` chooses an element
`a` of a countable set with the probability `p a` (`sel`), and its position in the interval of `a`,
rescaled (`rsc`), is again uniform and independent of the choice (`unif_sel`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace HDHC.WalkRecordStart

/-- The uniform law on `[0,1)`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

variable {A : Type*} [Countable A]

/-- An enumeration of a countable set. -/
noncomputable def code (a : A) : ℕ := (exists_injective_nat A).choose a

theorem code_injective : Function.Injective (code : A → ℕ) := (exists_injective_nat A).choose_spec

open Classical in
/-- The left end of the interval of `a`. -/
noncomputable def lft (p : A → ℝ≥0∞) (a : A) : ℝ≥0∞ := ∑' b, if code b < code a then p b else 0

theorem lft_le {p : A → ℝ≥0∞} {a b : A} (h : code a < code b) : lft p a + p a ≤ lft p b := by
  classical
  have : p a = ∑' c, if c = a then p c else 0 := by simp
  rw [this, lft, lft, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases h1 : c = a
  · subst h1; simp [h]
  · by_cases h2 : code c < code a
    · simp [h1, h2, h2.trans h]
    · simp [h1, h2]

theorem lft_add_le (p : A → ℝ≥0∞) (a : A) : lft p a + p a ≤ ∑' b, p b := by
  classical
  have : p a = ∑' c, if c = a then p c else 0 := by simp
  rw [this, lft, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases h1 : c = a
  · subst h1; simp
  · by_cases h2 : code c < code a <;> simp [h1, h2]

/-- `u` lies in the interval of `a`. -/
def Hit (p : A → ℝ≥0∞) (u : ℝ) (a : A) : Prop :=
  lft p a ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < lft p a + p a

theorem Hit.unique {p : A → ℝ≥0∞} {u : ℝ} {a b : A} (ha : Hit p u a) (hb : Hit p u b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne (fun h' => h (code_injective h')) with h' | h'
  · exact absurd (ha.2.trans_le (lft_le h')) (not_lt.2 hb.1)
  · exact absurd (hb.2.trans_le (lft_le h')) (not_lt.2 ha.1)

open Classical in
/-- The element chosen by `u`, if there is one. -/
noncomputable def sel (p : A → ℝ≥0∞) (u : ℝ) : Option A :=
  if h : ∃ a, Hit p u a then some h.choose else none

theorem sel_eq_some {p : A → ℝ≥0∞} {u : ℝ} {a : A} : sel p u = some a ↔ Hit p u a := by
  unfold sel
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun h' => h.choose_spec.unique h'⟩
  · exact ⟨fun e => (by cases e), fun h' => absurd ⟨a, h'⟩ h⟩

/-- The position of `u` in the interval of `a`, rescaled to `[0,1)`. -/
noncomputable def rsc (p : A → ℝ≥0∞) (a : A) (u : ℝ) : ℝ :=
  (p a).toReal⁻¹ * (u + -(lft p a).toReal)

/-- The choice and the rest are independent, and the rest is uniform again; `E` is any set. -/
theorem unif_sel {p : A → ℝ≥0∞} (hp : ∑' b, p b ≤ 1) (a : A) (E : Set ℝ) :
    unif {u | sel p u = some a ∧ rsc p a u ∈ E} = p a * unif E := by
  have h1 := (lft_add_le p a).trans hp
  have hl : lft p a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans h1)
  have hr : p a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans h1)
  rcases eq_or_ne (p a) 0 with h0 | h0
  · rw [h0, zero_mul]
    convert measure_empty (μ := unif)
    ext u
    simp only [mem_ofPred_eq, sel_eq_some, Hit, h0, add_zero, mem_empty_iff_false, iff_false]
    exact fun h => absurd h.1.1 (not_le.2 h.1.2)
  have hr0 : 0 < (p a).toReal := ENNReal.toReal_pos h0 hr
  have hl0 : 0 ≤ (lft p a).toReal := ENNReal.toReal_nonneg
  have h2 : (lft p a).toReal + (p a).toReal ≤ 1 := by
    rw [← ENNReal.toReal_add hl hr]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa)
  have key : {u | sel p u = some a ∧ rsc p a u ∈ E} ∩ Ico 0 1 =
      (fun u => u + -(lft p a).toReal) ⁻¹' ((fun u => (p a).toReal⁻¹ * u) ⁻¹' (E ∩ Ico 0 1)) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, sel_eq_some, Hit, mem_preimage, mem_Ico, rsc]
    have e1 : 0 ≤ u → ((lft p a ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < lft p a + p a) ↔
        (lft p a).toReal ≤ u ∧ u < (lft p a).toReal + (p a).toReal) := fun hu => by
      rw [← ENNReal.toReal_add hl hr, ENNReal.le_ofReal_iff_toReal_le hl hu,
        ENNReal.ofReal_lt_iff_lt_toReal hu (ENNReal.add_ne_top.2 ⟨hl, hr⟩)]
    have e2 : 0 ≤ (p a).toReal⁻¹ * (u + -(lft p a).toReal) ↔ (lft p a).toReal ≤ u := by
      rw [mul_nonneg_iff_of_pos_left (inv_pos.2 hr0)]; constructor <;> intro h <;> linarith
    have e3 : (p a).toReal⁻¹ * (u + -(lft p a).toReal) < 1 ↔
        u < (lft p a).toReal + (p a).toReal := by
      rw [inv_mul_lt_iff₀ hr0]; constructor <;> intro h <;> linarith
    rw [e2, e3]
    constructor
    · rintro ⟨⟨h, hE⟩, hu, -⟩
      exact ⟨hE, (e1 hu).1 h⟩
    · rintro ⟨hE, h3, h4⟩
      have hu := hl0.trans h3
      exact ⟨⟨(e1 hu).2 ⟨h3, h4⟩, hE⟩, hu, h4.trans_le h2⟩
  rw [unif, Measure.restrict_apply' measurableSet_Ico, Measure.restrict_apply' measurableSet_Ico,
    key, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hr0.ne'), inv_inv,
    abs_of_pos hr0, ENNReal.ofReal_toReal hr]

/-! ## Measurability in parameters -/

variable {Ω : Type*} [MeasurableSpace Ω] {p : Ω → A → ℝ≥0∞} {f : Ω → ℝ}

theorem measurable_lft (hp : ∀ a, Measurable fun ω => p ω a) (a : A) :
    Measurable fun ω => lft (p ω) a := by
  classical
  refine Measurable.tsum fun b => ?_
  split_ifs
  exacts [hp b, measurable_const]

theorem measurableSet_sel (hp : ∀ a, Measurable fun ω => p ω a) (hf : Measurable f) (a : A) :
    MeasurableSet {ω | sel (p ω) (f ω) = some a} := by
  simp only [sel_eq_some, Hit]
  exact (measurableSet_le (measurable_lft hp a) hf.ennreal_ofReal).inter
    (measurableSet_lt hf.ennreal_ofReal ((measurable_lft hp a).add (hp a)))

theorem measurable_rsc (hp : ∀ a, Measurable fun ω => p ω a) (hf : Measurable f) (a : A) :
    Measurable fun ω => rsc (p ω) a (f ω) :=
  (hp a).ennreal_toReal.inv.mul (hf.add (measurable_lft hp a).ennreal_toReal.neg)

end HDHC.WalkRecordStart
