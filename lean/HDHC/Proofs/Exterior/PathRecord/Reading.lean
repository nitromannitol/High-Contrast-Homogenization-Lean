module

public import HDHC.Proofs.Exterior.PathRecord.Mark
public import HDHC.Proofs.Walk.WalkProjection.Record
public import HDHC.Proofs.Walk.RecordLocality.Sequences
import HDHC.Proofs.Walk.WalkResolvent.FirstStep

/-!
# The mark of one path as a function of the record

The mark `Y` is computed from the record: it is zero unless the cut lifetime stayed in `Dx`, and
then it uses only the masses of faces that the record determines. Hence for a fixed array the mean
of a function of `Y` over the seed is a sum over one lifetime of the reversed primed walk, and the
mean of `Y` is the sum of the means of the marks.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

noncomputable section

attribute [local instance] PathReader.mΞ PathReader.sΞ

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} {C : ThinCut D}

/-! ## Measurability in the array -/

theorem measurable_pathMark {c : ℝ} {k : ℕ} (hc : IsCut c k C) (x : Contact 4 n)
    (l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) :
    Measurable fun X : C.Input => pathMark C X x l := by
  have h : (fun X : C.Input => pathMark C X x l) = fun X : C.Input =>
      WalkPath.jumpSum (T4.dataVolt D.slopes) x l + (2 * C.κ₁ + 1 / D.t)⁻¹ *
        WalkPath.occupation (fun v => T4.dataCurrent D.F.U D.loads v / C.mass X v) x l := rfl
  rw [h]
  refine measurable_const.add (measurable_const.mul ?_)
  unfold WalkPath.occupation
  generalize WalkPath.positions x l = L
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (measurable_const.div (hc.measurable_mass v)).add ih

open Classical in
theorem measurable_stayValue {c : ℝ} {k : ℕ} (hc : IsCut c k C) (Dx : Set (Contact 4 n)) (N : ℕ)
    (x : Contact 4 n) (l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) :
    Measurable fun X : C.Input => stayValue Dx N X x l := by
  unfold stayValue
  split_ifs
  · have h1 : Measurable fun X : C.Input => faceSum x.1 (C.mass X) := measurable_faceSum_mass C hc x.1
    have h2 : Measurable fun X : C.Input => pathMark C X x l := measurable_pathMark hc x l
    exact (((h1.const_mul (N : ℝ)).mul_const D.t⁻¹).mul_const (D.datum x)).mul h2
  · exact measurable_const

/-! ## The mark as a function of the record -/

variable {Z : Finset (Fin 4 → ℤ)} {Dx : Set (Contact 4 n)} {k' : ℕ} (R : PathReader C Z Dx k')

/-- `Y`, computed from the record. -/
def readerY (a₀ : S) (rec : Record R.Ξ (fun _ : D.CutIndex C.lam C.r₀ => S)) : ℝ :=
  (R.start rec).elim 0 fun a =>
    stayValue (C := C) Dx Z.card (W8.recordArray a₀ rec) a.2 (R.path rec).flatten

/-- A function of the start and the path, evaluated on a record, is measurable. -/
theorem measurable_reader_fun {α : Type*} [MeasurableSpace α]
    (F : Option ((Fin 4 → ℤ) × Contact 4 n) →
      List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) → α → ℝ)
    (hF : ∀ a L, Measurable (F a L)) {β : Type*} [MeasurableSpace β]
    {w : β → Record R.Ξ (fun _ : D.CutIndex C.lam C.r₀ => S)} (hw : Measurable w) {g : β → α}
    (hg : Measurable g) :
    Measurable fun b => F (R.start (w b)) (R.path (w b)) (g b) := by
  let : MeasurableSpace (Option ((Fin 4 → ℤ) × Contact 4 n) ×
    List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n)))) := ⊤
  have h1 : Measurable fun p : (Option ((Fin 4 → ℤ) × Contact 4 n) ×
      List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n)))) × α => F p.1.1 p.1.2 p.2 :=
    measurable_from_prod_countable_right fun p => hF p.1 p.2
  have h2 : Measurable fun b => (R.start (w b), R.path (w b)) := by
    refine measurable_to_countable' fun p => ?_
    have : (fun b => (R.start (w b), R.path (w b))) ⁻¹' {p} =
        w ⁻¹' (R.start ⁻¹' {p.1} ∩ R.path ⁻¹' {p.2}) := by
      ext b
      simp [Prod.ext_iff]
    rw [this]
    exact hw ((R.measurable_start _).inter (R.measurable_path _))
  exact h1.comp (h2.prodMk hg)

theorem measurable_readerY {c : ℝ} {k : ℕ} (hc : IsCut c k C) (a₀ : S) :
    Measurable (readerY R a₀) := by
  refine measurable_reader_fun R
    (fun a L (X : C.Input) => a.elim 0 fun a => stayValue (C := C) Dx Z.card X a.2 L.flatten) (fun a L => ?_)
    measurable_id
    (W8.measurable_recordArray (Ξ := R.Ξ) (I := D.CutIndex C.lam C.r₀) a₀)
  cases a with
  | none => exact measurable_const
  | some a => exact measurable_stayValue hc Dx _ _ _

/-- For almost every seed, `Y` is the mark computed with the array itself. -/
theorem ae_readerY {c : ℝ} (hc : IsCut c k' C) (a₀ : S) (X : C.Input)
    (hX : (pathWalk C X).IsAdmissible) :
    ∀ᵐ ξ ∂R.ν, readerY R a₀ (R.P.record ξ X) =
      (R.start (R.P.record ξ X)).elim 0 fun a =>
        stayValue Dx Z.card X a.2 (R.path (R.P.record ξ X)).flatten := by
  filter_upwards [R.reads X hX] with ξ hξ
  obtain ⟨-, x, -, hstart, hq⟩ := hξ
  have hag : ∀ i ∈ (R.P.record ξ X).queried, W8.recordArray a₀ (R.P.record ξ X) i = X i :=
    fun i hi => W8.recordArray_eq a₀ _ X (RecordW1.record_data R.P ξ X) hi
  simp only [readerY, hstart, Option.elim_some]
  refine (stayValue_congr Dx Z.card x _ ?_ fun y hy hyD => ?_)
  · refine Finset.sum_congr rfl fun s _ => ?_
    refine hc.mass_local _ _ _ fun z hz => hag z ?_
    rw [hq]
    exact Or.inl (Finset.mem_coe.2 ((mem_cellsNear C).2 hz))
  · refine hc.mass_local _ _ _ fun z hz => hag z ?_
    rw [hq]
    refine Or.inr (Set.mem_iUnion₂.2 ⟨y, ⟨hy, hyD⟩, Finset.mem_coe.2 ((mem_cellsNear C).2 ?_)⟩)
    rw [mem_latticeBox_iff] at hz ⊢
    intro i
    have := hz i
    push_cast
    omega

/-- The mean over the seed of a function of `Y`, for a fixed array. -/
theorem lintegral_readerY {c : ℝ} (hc : IsCut c k' C) (a₀ : S) (X : C.Input)
    (hX : (pathWalk C X).IsAdmissible) (Φ : ℝ → ℝ≥0∞) (hΦ : Φ 0 = 0) :
    ∫⁻ ξ, Φ (readerY R a₀ (R.P.record ξ X)) ∂R.ν =
      ∑' x, startWeight C Z X x *
        (pathWalk C X).lexpect x fun l => Φ (stayValue Dx Z.card X x l) := by
  have h1 : ∫⁻ ξ, Φ (readerY R a₀ (R.P.record ξ X)) ∂R.ν =
      ∫⁻ ξ, (R.start (R.P.record ξ X)).elim 0
        (fun a => Φ (stayValue Dx Z.card X a.2 (R.path (R.P.record ξ X)).flatten)) ∂R.ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_readerY R hc a₀ X hX] with ξ hξ
    rw [hξ]
    cases R.start (R.P.record ξ X) with
    | none => exact hΦ
    | some a => rfl
  rw [h1, R.transfer X hX fun x L => Φ (stayValue Dx Z.card X x L.flatten)]
  refine tsum_congr fun x => ?_
  congr 1
  refine tsum_congr fun l => ?_
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, stayValue_exitCut]

/-! ## The mean of `Y` -/

/-- With a finite second moment, the mean of `Y` over the seed is the sum of the means of the
marks. -/
theorem integral_readerY {c : ℝ} (hc : IsCut c k' C) (a₀ : S) (X : C.Input)
    (hX : (pathWalk C X).IsAdmissible) (hZ : Z.Nonempty)
    (h2 : ∑' x, startWeight C Z X x * (pathWalk C X).lexpect x
      (fun l => ENNReal.ofReal (stayValue Dx Z.card X x l ^ 2)) < ∞) :
    ∫ ξ, readerY R a₀ (R.P.record ξ X) ∂R.ν =
      ∑ x ∈ Z ×ˢ Finset.univ, (startWeight C Z X x).toReal *
        (pathWalk C X).expect x (stayValue Dx Z.card X x) := by
  have := R.prob
  set f : R.Ξ → ℝ := fun ξ => readerY R a₀ (R.P.record ξ X) with hf
  have hfm : Measurable f :=
    (measurable_readerY R hc a₀).comp
      ((RecordW1.measurable_recordMap R.P).comp (measurable_id.prodMk measurable_const))
  -- `f` is integrable
  have hsq : ∫⁻ ξ, ENNReal.ofReal (f ξ ^ 2) ∂R.ν < ∞ := by
    rw [lintegral_readerY R hc a₀ X hX (fun v => ENNReal.ofReal (v ^ 2)) (by simp)]
    exact h2
  have hint : Integrable f R.ν := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (lintegral_mono (g := fun ξ => 1 + ENNReal.ofReal (f ξ ^ 2))
      fun ξ => ?_) ?_
    · change ENNReal.ofReal ‖f ξ‖ ≤ 1 + ENNReal.ofReal (f ξ ^ 2)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _), Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_abs (f ξ), sq_nonneg (|f ξ| - 1), abs_nonneg (f ξ)]
    · rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hsq⟩
  -- the two parts
  have hpart : ∀ σ : ℝ → ℝ, σ 0 = 0 → (∀ v, |σ v| ≤ |v|) → (∀ v, 0 ≤ σ v) →
      (∫⁻ ξ, ENNReal.ofReal (σ (f ξ)) ∂R.ν).toReal =
        ∑ x ∈ Z ×ˢ Finset.univ, (startWeight C Z X x).toReal *
          (pathWalk C X).expect x (fun l => σ (stayValue Dx Z.card X x l)) ∧
      ∀ x ∈ Z ×ˢ (Finset.univ : Finset (FacePlace 4 n)),
        (pathWalk C X).Integrable x (fun l => σ (stayValue Dx Z.card X x l)) := by
    intro σ h0 hle hpos
    have hfin : ∀ x ∈ Z ×ˢ (Finset.univ : Finset (FacePlace 4 n)),
        (pathWalk C X).Integrable x (stayValue Dx Z.card X x) := by
      intro x hx
      refine integrable_of_sq hX x ?_
      have hw : startWeight C Z X x ≠ 0 := by
        have hx1 : x.1 ∈ Z := (Finset.mem_product.1 hx).1
        have hm : ∀ y : Contact 4 n, 0 < C.mass X y := fun y => hX.mass_pos y
        rw [startWeight, ite_eq_left hx1]
        refine mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) ?_
        exact (ENNReal.ofReal_pos.2 (div_pos (hm x) (faceSum_pos C hm x.1))).ne'
      exact ENNReal.lt_top_of_mul_ne_top_right ((ENNReal.le_tsum x).trans_lt h2).ne hw
    have hσ : ∀ x ∈ Z ×ˢ (Finset.univ : Finset (FacePlace 4 n)),
        (pathWalk C X).Integrable x (fun l => σ (stayValue Dx Z.card X x l)) := by
      intro x hx
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => ?_) (hfin x hx)
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hle _)) _
    refine ⟨?_, hσ⟩
    rw [lintegral_readerY R hc a₀ X hX (fun v => ENNReal.ofReal (σ v)) (by simp [h0]),
      tsum_startWeight Z X]
    have hne : ∀ x ∈ Z ×ˢ (Finset.univ : Finset (FacePlace 4 n)),
        startWeight C Z X x * (pathWalk C X).lexpect x
          (fun l => ENNReal.ofReal (σ (stayValue Dx Z.card X x l))) ≠ ∞ := by
      intro x hx
      refine ENNReal.mul_ne_top ?_ ?_
      · rw [startWeight]
        split_ifs
        · refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ?_) ENNReal.ofReal_ne_top
          exact_mod_cast (Finset.card_pos.2 hZ).ne'
        · exact ENNReal.zero_ne_top
      · have h3 := hσ x hx
        unfold KilledWalk.Integrable at h3
        simp only [abs_of_nonneg (hpos _)] at h3
        exact h3.ne
    rw [ENNReal.toReal_sum hne]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, WalkW2.expect_eq_toReal hX x fun l => hpos _]
  have hp := hpart (fun v => max v 0) (by simp)
    (fun v => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _))
    fun v => le_max_right _ _
  have hm := hpart (fun v => max (-v) 0) (by simp)
    (fun v => by rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _))
    fun v => le_max_right _ _
  have hmax : ∀ v : ℝ, ENNReal.ofReal (max v 0) = ENNReal.ofReal v := fun v => by
    rcases le_total v 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  change ∫ ξ, f ξ ∂R.ν = _
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  simp only [hmax] at hp hm
  rw [hp.1, hm.1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← mul_sub, ← WalkW2.expect_sub hX x (hp.2 x hx) (hm.2 x hx)]
  congr 1
  refine tsum_congr fun l => ?_
  congr 1
  exact max_zero_sub_max_neg_zero_eq_self _

end

end HDHC.ExtG
