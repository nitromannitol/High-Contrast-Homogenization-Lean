module

public import HDHC.Proofs.Walk.WalkProjection.Second
public import HDHC.Proofs.Walk.WalkProjection.Range
public import HDHC.Proofs.Walk.WalkProjection.Records
public import HDHC.Statements.Walk.WalkProjection
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Proofs.Walk.Redraw
public import HDHC.Proofs.Walk.LossMoments

/-!
# Projection on a walk record: proof

Target `HDHC.WalkProjection.Stmt`. The landed `HDHC.RecordProjection` is applied to the record of
the walk, with the second array of `Redraw` and the change estimate (6.7). The mean of the second
factor is `e_t`, by (6.16). The first factor is estimated path by path: paths with range below
`t^{1+δ}` use the averaged hitting bound of (5.5), the others a high moment of the range.

The inputs are the landed proofs, most of them collected in `Proofs/Walk/Closing.lean`. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open W8 in
theorem WalkProjection.proof : WalkProjection.Stmt := by
  have hGN : GlobalNetwork.Stmt := GlobalNetwork.proof
  have hET : EnvironmentTranspose.Stmt := EnvironmentTranspose.proof
  have hRL : RecordLocality.Stmt := RecordLocality.proof
  have hRD : Redraw.Stmt := Redraw.proof
  have hCE : ChangeEstimate.Stmt := ChangeEstimate.proof
  have hAff : AffineEnvironment.Stmt := AffineEnvironment.proof
  have hLM : LossMoments.Stmt := LossMoments.proof
  have hWR : WalkRange.Stmt := WalkRange.proof
  classical
  intro d s b prof q r hd hkr hr1 δ hδ
  have _ := hr1
  -- constants that depend on the structure constants only
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  obtain ⟨cE, kE, hcE1, hCE'⟩ := hCE d s.k c1 hd hc11
  set KN : ℕ := kE + (s.k + 1) + r with hKN
  set δ' : ℝ := min (δ / 8) 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min (by linarith) one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'8 : δ' ≤ δ / 8 := min_le_left _ _
  obtain ⟨c2, hsecond⟩ := exists_lintegral_second hLM hAff d s hd kE hcE1 hδ'0
  obtain ⟨cr, hrange⟩ := exists_lintegral_range hLM hWR d s b prof q hd kE KN hcE1 hδ'0 hδ'1
  set NC : ℕ := (2 * KN + 1) ^ d with hNC
  set cm : ℝ := (NC : ℝ) + cr with hcm
  set c : ℝ := (⌈2 * cE ^ 2⌉₊ : ℝ) + max c2 0 + max cm 0 with hc
  refine ⟨c, ?_⟩
  intro n S _ _ E K U hK hU hE p t B o lo hi hV E' hE' Ξ _ ν _ P path hrec lo' hi' hside
  have ht : 1 ≤ t := hU.trans hV.level_le
  have ht0 : 0 < t := by linarith
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have hQ := hE.isProbabilityMeasure
  set Q : Measure (Sample d S) := E.law with hQdef
  have hE'env : E'.IsEnvironment s K U := by
    rcases hE' with h | h
    · rw [h]; exact hE
    · rw [Set.mem_singleton_iff.1 h]; exact (hET d n s S E K U hE).1
  have hE'law : E'.law = Q := by
    rcases hE' with h | h
    · rw [h]
    · rw [Set.mem_singleton_iff.1 h]; rfl
  have hE'mass : E'.mass = E.mass := by
    rcases hE' with h | h
    · rw [h]
    · rw [Set.mem_singleton_iff.1 h]; rfl
  have hE'w : ∀ x, E'.weights x = E.weights x := by
    rcases hE' with h | h
    · rw [h]; exact fun _ => rfl
    · rw [Set.mem_singleton_iff.1 h]; exact fun _ => rfl
  have hM := isMeasurableEnv hE
  have hM' := isMeasurableEnv hE'env
  -- the data and the observation
  set Bx : Finset (Fin d → ℤ) := Finset.Icc lo hi with hBx
  have hsupp : o.SupportedIn (↑Bx : Set (Fin d → ℤ)) := by
    rw [hBx, Finset.coe_Icc]
    exact hV.supported
  set F : Sample d S → ℝ := E.observe U p t o with hF
  have hFm : Measurable F := hM.observe U p t hsupp
  have hFL : MemLp F 2 Q := memLp_observe hAff hd hE hK hU p ht hsupp
  set et : ℝ≥0∞ := E.slopeEnergy p t with het
  -- the good samples
  set P0 : Sample d S → Prop := fun x =>
    (IsNetworkField U c1 E.rateBound (E.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x)) ∧
    (IsNetworkField U c1 E'.rateBound (E'.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E'.field x) (E.weights x) (E.mass x)) with hP0
  have hP0ae : ∀ᵐ x ∂Q, P0 x := by
    have h1 := hE'env.isNetworkField
    have h2 := hE'env.isSpeedMass
    rw [hE'law] at h1 h2
    filter_upwards [hE.isNetworkField, hE.isSpeedMass, h1, h2] with x a1 a2 a3 a4
    rw [hE'w] at a3 a4
    rw [hE'mass] at a4
    exact ⟨⟨isNetworkField_mono a1 (le_max_left _ _) (by positivity),
        isSpeedMass_mono a2 (le_max_left _ _) (by positivity) a1.one_le_H⟩,
      isNetworkField_mono a3 (le_max_left _ _) (by positivity),
        isSpeedMass_mono a4 (le_max_left _ _) (by positivity) a3.one_le_H⟩
  set good : Set (Sample d S) := (toMeasurable Q {x | ¬ P0 x})ᶜ with hgood
  have hgoodm : MeasurableSet good := (measurableSet_toMeasurable _ _).compl
  have hgoodP : ∀ x ∈ good, P0 x := fun x hx => by
    by_contra h
    exact hx (subset_toMeasurable Q _ h)
  have hgoodae : ∀ᵐ x ∂Q, x ∈ good := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 hP0ae
  have hadm : ∀ x ∈ good, (E'.walk t x).IsAdmissible := fun x hx => by
    obtain ⟨-, a3, a4⟩ := hgoodP x hx
    have h := (hGN d n hd (E'.field x) fun z => (a3.regular z).isNetwork).2.2.2.2.2.2 U c1
      E'.rateBound t (E.weights x) (E.mass x) a3 ht0 a4.area_le
    have hw : E'.walk t x = fieldWalk E'.rateBound (E'.field x) (E.mass x) t := by
      rw [WalkEnv.walk, hE'mass]
    rw [hw]
    exact h.1
  -- the record and the query set
  have hRLP := fun y => hRL (Fin d → ℤ) Ξ (fun _ => S) (P y)
  have hw : ∀ y, Measurable (P y).recordMap := fun y => (hRLP y).1
  have hGdae : ∀ y, ∀ᵐ p ∂ν.prod Q, IsReadRecord r y (P y) (path y) p := fun y =>
    ae_isReadRecord (hrec y) (hw y) (hRLP y).2.1 (hgoodae.mono hadm)
  have hstop : ∀ y, (P y).StopsAE ν Q := fun y => (hGdae y).mono fun _ h => h.1
  -- the second array
  have hred := fun y => hRD (Fin d → ℤ) Ξ (fun _ => S) (latticeNear d 2) ν Q hE.rangeDependent
    (P y) (hstop y)
  choose κ hκM hκagree hκsnd hκindep hκlaw using hred
  have hκM' : ∀ y, IsMarkovKernel (κ y) := hκM
  -- the functions of the record
  have hne : Nonempty (Sample d S) := nonempty_of_isProbabilityMeasure Q
  set a0 : S := (Classical.choice hne) 0 with ha0
  set Y : Finset (Contact d n) := Finset.Icc lo' hi' ×ˢ Finset.univ with hY
  set mb : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ≥0∞ := fun y w =>
    if y ∈ Y then ENNReal.ofReal (E.mass (recordArray a0 w) y) else 0 with hmb
  have hmbm : ∀ y, Measurable (mb y) := fun y => by
    by_cases hy : y ∈ Y
    · simp only [hmb, hy, ite_true]
      exact ((hM.mass y).comp (measurable_recordArray a0)).ennreal_ofReal
    · simp only [hmb, hy, ite_false, measurable_const]
  set Dr : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → Finset (Fin d → ℤ) := fun _ w =>
    (queriedFinset w).biUnion (latticeBox (kE + (s.k + 1))) with hDr
  have hDm : ∀ y j, MeasurableSet {w | j ∈ Dr y w} := fun y j => by
    have h2 : {w : Record Ξ (fun _ : Fin d → ℤ => S) | j ∈ Dr y w} =
        ⋃ i, {w | i ∈ queriedFinset w} ∩ {_w | j ∈ latticeBox (kE + (s.k + 1)) i} := by
      ext w
      simp [hDr]
    rw [h2]
    exact MeasurableSet.iUnion fun i =>
      (measurableSet_mem_queriedFinset i).inter (MeasurableSet.const _)
  set G1 : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun j x =>
    weighted E kE (2 * cE) (o.cost E.rateBound U t (E.field x) (E.mass x)) x j with hG1
  set G2 : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun j x =>
    weighted E kE (2 * cE) (localEnergy E.rateBound t (E.field x) (E.mass x) p) x j with hG2
  have hwm : ∀ (k : ℕ) (a : ℝ) (j : Fin d → ℤ),
      Measurable fun x => ENNReal.ofReal (wsum E k x j) ^ a := fun k a j =>
    ((measurable_wsum hM k j).ennreal_ofReal).pow_const a
  have hG1m : ∀ j, Measurable (G1 j) := fun j => (hwm _ _ _).mul
    (Finset.measurable_sum _ fun z _ => hM.cost U t o z).ennreal_ofReal
  have hG2m : ∀ j, Measurable (G2 j) := fun j => (hwm _ _ _).mul
    (Finset.measurable_sum _ fun z _ => hM.localEnergy p t z).ennreal_ofReal
  have hU0 : 0 ≤ U := by linarith
  -- the mean of the second factor
  set g2 : ℝ≥0∞ := lossFactor K t c2 δ' * et with hg2def
  have hg2 : ∀ j, ∫⁻ x, G2 j x ∂Q ≤ g2 := hsecond n S E K U hK hU hE p t hV.level_le
  set Bn : ℝ≥0∞ := ENNReal.ofReal B with hBn
  -- the change estimate
  set lam : ℝ≥0∞ := ENNReal.ofReal (cE ^ 2 * U) with hlam
  have hagree : ∀ y, ∀ᵐ rr ∂((ν.prod Q) ⊗ₘ κ y), ∀ i,
      (∀ j ∈ ((P y).recordMap rr.1).queried, ¬ latticeNear d 2 i j) → rr.2 i = rr.1.2 i :=
    fun y => ae_agree_compProd (hw y) fun p => hκagree y p
  have hchange : ∀ y, ∀ᵐ rr ∂((ν.prod Q) ⊗ₘ κ y), rr.1.2 ∈ good → rr.2 ∈ good →
      (P y).recordMap rr.1 ∈ (Set.univ : Set (Record Ξ (fun _ : Fin d → ℤ => S))) →
      ENNReal.ofReal ((F rr.1.2 - F rr.2) ^ 2) ≤
        lam * (∑ j ∈ Dr y ((P y).recordMap rr.1), G1 j rr.1.2) *
          ∑ j ∈ Dr y ((P y).recordMap rr.1), G2 j rr.2 := by
    intro y
    filter_upwards [hagree y] with rr hrr h1 h2 _
    refine sq_sub_observe_le hcE1 hd hCE' hE hU0 p ht Bx.finite_toSet hsupp rr.1.2 rr.2
      (hgoodP _ h1).1 (hgoodP _ h2).1 ((P y).recordMap rr.1).finite_queried hrr _ ?_
    rintro z ⟨z1, ⟨j, hj, h3⟩, h4⟩
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, mem_queriedFinset.2 hj,
      mem_latticeBox.2 fun i => ?_⟩)
    have h5 := h3 i
    have h6 := h4 i
    have h7 := abs_sub_le (z i) (z1 i) (j i)
    push_cast at h5 h6 ⊢
    omega
  -- the projection
  have hRP := (RecordProjection (Fin d → ℤ) (Fin d → ℤ) Ξ (Contact d n) (fun _ => S) ν Q P κ hw
    hκM' hκlaw mb (fun _ => Set.univ) Dr hmbm (fun _ => .univ) hDm F hFm hFL good G1 G2 lam g2
    hgoodm hG1m hG2m hg2 hchange).1
  set Main : ℝ≥0∞ := ∫⁻ p, good.indicator 1 p.2 *
      ∑' y, (Set.univ : Set (Record Ξ (fun _ : Fin d → ℤ => S))).indicator 1 ((P y).recordMap p) *
        mb y ((P y).recordMap p) * (Dr y ((P y).recordMap p)).card *
          ∑ j ∈ Dr y ((P y).recordMap p), G1 j p.2 ∂ν.prod Q with hMain
  set bad : ℝ≥0∞ := ∑' y, ∫⁻ rr,
      {rr | ¬ (rr.1.2 ∈ good ∧ rr.2 ∈ good ∧
        (P y).recordMap rr.1 ∈ (Set.univ : Set (Record Ξ (fun _ : Fin d → ℤ => S))))}.indicator
        (fun rr => mb y ((P y).recordMap rr.1) * ENNReal.ofReal ((F rr.1.2 - F rr.2) ^ 2)) rr
          ∂((ν.prod Q) ⊗ₘ κ y) with hbad
  have hbad0 : bad = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun y => ?_
    have h1 : ∀ᵐ rr ∂((ν.prod Q) ⊗ₘ κ y), rr.1.2 ∈ good := by
      have h2 : ∀ᵐ p ∂ν.prod Q, p.2 ∈ good :=
        Measure.quasiMeasurePreserving_snd.ae hgoodae
      have h3 : ((ν.prod Q) ⊗ₘ κ y).map Prod.fst = ν.prod Q := Measure.fst_compProd _ _
      refine ae_of_ae_map (p := fun p : Ξ × Sample d S => p.2 ∈ good) measurable_fst.aemeasurable ?_
      rw [h3]
      exact h2
    have h4 : ∀ᵐ rr ∂((ν.prod Q) ⊗ₘ κ y), rr.2 ∈ good := by
      refine ae_of_ae_map (p := fun x => x ∈ good) measurable_snd.aemeasurable ?_
      rw [hκsnd y]
      exact hgoodae
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h1, h4] with rr a1 a2
    exact Set.indicator_of_notMem (by simp [a1, a2]) _
  -- the projection
  have hRP := (RecordProjection (Fin d → ℤ) (Fin d → ℤ) Ξ (Contact d n) (fun _ => S) ν Q P κ hw
    hκM' hκlaw mb (fun _ => Set.univ) Dr hmbm (fun _ => .univ) hDm F hFm hFL good G1 G2 lam g2
    hgoodm hG1m hG2m hg2 hchange).1
  set Main : ℝ≥0∞ := ∫⁻ p, good.indicator 1 p.2 *
      ∑' y, (Set.univ : Set (Record Ξ (fun _ : Fin d → ℤ => S))).indicator 1 ((P y).recordMap p) *
        mb y ((P y).recordMap p) * (Dr y ((P y).recordMap p)).card *
          ∑ j ∈ Dr y ((P y).recordMap p), G1 j p.2 ∂ν.prod Q with hMain
  set bad : ℝ≥0∞ := ∑' y, ∫⁻ rr,
      {rr | ¬ (rr.1.2 ∈ good ∧ rr.2 ∈ good ∧
        (P y).recordMap rr.1 ∈ (Set.univ : Set (Record Ξ (fun _ : Fin d → ℤ => S))))}.indicator
        (fun rr => mb y ((P y).recordMap rr.1) * ENNReal.ofReal ((F rr.1.2 - F rr.2) ^ 2)) rr
          ∂((ν.prod Q) ⊗ₘ κ y) with hbad
  have hbad0 : bad = 0 := by
    refine ENNReal.tsum_eq_zero.2 fun y => ?_
    have h1 : ∀ᵐ rr ∂((ν.prod Q) ⊗ₘ κ y), rr.1.2 ∈ good := by
      have h2 : ∀ᵐ p ∂ν.prod Q, p.2 ∈ good :=
        Measure.quasiMeasurePreserving_snd.ae hgoodae
      have h3 : ((ν.prod Q) ⊗ₘ κ y).map Prod.fst = ν.prod Q := Measure.fst_compProd _ _
      refine ae_of_ae_map (p := fun p : Ξ × Sample d S => p.2 ∈ good) measurable_fst.aemeasurable ?_
      rw [h3]
      exact h2
    have h4 : ∀ᵐ rr ∂((ν.prod Q) ⊗ₘ κ y), rr.2 ∈ good := by
      refine ae_of_ae_map (p := fun x => x ∈ good) measurable_snd.aemeasurable ?_
      rw [hκsnd y]
      exact hgoodae
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h1, h4] with rr a1 a2
    exact Set.indicator_of_notMem (by simp [a1, a2]) _
  -- the main term
  set Phi : Contact d n → Sample d S → List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ≥0∞ :=
    fun y x l => ((visitedFinset y l).card : ℝ≥0∞) * ∑ z ∈ rangeNbhd KN y l, G1 z x with hPhi
  have hPhim : ∀ y l, Measurable fun x => Phi y x l := fun y l =>
    Measurable.const_mul (Finset.measurable_sum _ fun z _ => hG1m z) _
  set g : Contact d n → Sample d S → ℝ≥0∞ := fun y x => ENNReal.ofReal (E.mass x y) with hg
  have hgm : ∀ y, Measurable (g y) := fun y => (hM.mass y).ennreal_ofReal
  have hpath := fun y => lintegral_mul_path (hrec y) (hw y) (hgoodae.mono hadm) (hgm y)
    (fun _ => ENNReal.ofReal_ne_top) (hPhim y)
  set I : Sample d S → ℝ≥0∞ := fun x => ∑ y ∈ Y, ENNReal.ofReal ((E'.walk t x).mass y) *
    (E'.walk t x).lexpectLifetimes q y (Phi y x) with hI
  have hmx : ∀ x y, (E'.walk t x).mass y = E.mass x y := fun x y => by
    change E'.mass x y = _
    rw [hE'mass]
  have hmain1 : Main ≤ (NC : ℝ≥0∞) * ∫⁻ x, I x ∂Q := by
    have h1 : ∀ᵐ pp ∂ν.prod Q, ∀ y, IsReadRecord r y (P y) (path y) pp := ae_all_iff.2 hGdae
    have h3 : Main ≤ ∫⁻ pp, ∑ y ∈ Y, (NC : ℝ≥0∞) *
        (g y pp.2 * Phi y pp.2 (path y ((P y).recordMap pp)).flatten) ∂ν.prod Q := by
      refine lintegral_mono_ae ?_
      filter_upwards [h1] with pp a1
      refine (mul_le_of_le_one_left zero_le ?_).trans ?_
      · exact Set.indicator_le_self' (fun _ _ => zero_le) _
      have h4 : ∀ y ∉ Y, (Set.univ : Set (Record Ξ (fun _ : Fin d → ℤ => S))).indicator 1
          ((P y).recordMap pp) * mb y ((P y).recordMap pp) *
          (Dr y ((P y).recordMap pp)).card *
            ∑ j ∈ Dr y ((P y).recordMap pp), G1 j pp.2 = 0 := fun y hy => by
        simp [hmb, hy]
      rw [tsum_eq_sum h4]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, one_mul]
      have hmbeq : mb y ((P y).recordMap pp) = g y pp.2 := by
        simp only [hmb, hy, ite_true]
        exact congrArg _ (mass_recordArray hE hkr a0 pp (a1 y) ((hRLP y).2.2.2.1 pp.1 pp.2))
      have hsub : Dr y ((P y).recordMap pp) ⊆
          rangeNbhd KN y (path y ((P y).recordMap pp)).flatten := by
        change (queriedFinset ((P y).recordMap pp)).biUnion (latticeBox (kE + (s.k + 1))) ⊆ _
        rw [(a1 y).2]
        exact biUnion_readCells_subset _ r KN le_rfl y _
      have hcardD : (Dr y ((P y).recordMap pp)).card ≤
          NC * (visitedFinset y (path y ((P y).recordMap pp)).flatten).card := by
        refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
        rw [Finset.sum_congr rfl fun z _ => card_latticeBox KN z, Finset.sum_const, ← hNC,
          smul_eq_mul, mul_comm]
      rw [hmbeq]
      have h6 : ((Dr y ((P y).recordMap pp)).card : ℝ≥0∞) ≤ (NC : ℝ≥0∞) *
          (visitedFinset y (path y ((P y).recordMap pp)).flatten).card := by
        exact_mod_cast hcardD
      refine (mul_le_mul' (mul_le_mul_right h6 _)
        (Finset.sum_le_sum_of_subset (f := fun j => G1 j pp.2) hsub)).trans (le_of_eq ?_)
      simp only [hPhi]
      ring
    refine h3.trans ?_
    rw [lintegral_finsetSum' _ fun y _ => (hpath y).1.const_mul _]
    have h4 : ∀ y ∈ Y, ∫⁻ pp, (NC : ℝ≥0∞) *
        (g y pp.2 * Phi y pp.2 (path y ((P y).recordMap pp)).flatten) ∂ν.prod Q =
        (NC : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((E'.walk t x).mass y) *
          (E'.walk t x).lexpectLifetimes q y (Phi y x) ∂Q := fun y _ => by
      rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), (hpath y).2]
      simp only [hmx, hg]
    have hIm : ∀ y, AEMeasurable (fun x => ENNReal.ofReal ((E'.walk t x).mass y) *
        (E'.walk t x).lexpectLifetimes q y (Phi y x)) Q := fun y => by
      have h5 : Measurable fun x => ENNReal.ofReal ((E'.walk t x).mass y) :=
        (hM'.mass y).ennreal_ofReal
      have h6 : Measurable fun x => (E'.walk t x).lexpectLifetimes q y (Phi y x) := by
        have h7 := (WalkMeasurable.proof (Fin d → ℤ) (Contact d n) (Sample d S)
          (fun x => E'.walk t x) (hM'.rate t) hM'.mass measurable_const measurable_const).2.1
        exact Measurable.tsum fun Ls => (h7 q y Ls).mul (hPhim y _)
      exact (h5.mul h6).aemeasurable
    rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, ← lintegral_finsetSum' _ fun y _ => hIm y]
  -- conclusion
  have hMainle : Main ≤ lossFactor K t cm (2 + 3 * δ') * Bn := by
    refine hmain1.trans ?_
    have h1 : ∫⁻ x, I x ∂Q ≤ lossFactor K t cr (2 + 3 * δ') * Bn :=
      hrange n S E E' K U hK hU hE hE'env hE'law hE'mass hE'w t B o lo hi hV lo' hi' hside
    refine (mul_le_mul' (natCast_le_lossFactor (T := t) hK NC) h1).trans (le_of_eq ?_)
    rw [← mul_assoc, lossFactor_mul hK ht, hcm, zero_add]
  have hfinal : 2 * lam * g2 * Main + 2 * bad ≤
      lossFactor K t c δ * ENNReal.ofReal (U * B * t ^ 2) * et := by
    rw [hbad0, mul_zero, add_zero]
    have h1 : 2 * lam = ENNReal.ofReal (2 * cE ^ 2) * ENNReal.ofReal U := by
      rw [hlam, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    have h2 : ENNReal.ofReal (U * B * t ^ 2) =
        ENNReal.ofReal U * Bn * lossFactor K t 0 2 := by
      rw [ENNReal.ofReal_mul (mul_nonneg hU0 hV.pos.le), ENNReal.ofReal_mul hU0,
        ← Real.rpow_two, ofReal_rpow_eq_lossFactor (K := K) _ ht]
    have h3 : ENNReal.ofReal (2 * cE ^ 2) * lossFactor K t c2 δ' *
        lossFactor K t cm (2 + 3 * δ') ≤ lossFactor K t c δ * lossFactor K t 0 2 := by
      refine (mul_le_mul_left (mul_le_mul_left (ofReal_le_lossFactor (T := t) hK _) _) _).trans ?_
      rw [lossFactor_mul hK ht, lossFactor_mul hK ht, lossFactor_mul hK ht]
      refine lossFactor_mono hK ht ?_ (by linarith)
      rw [hc, add_zero]
      linarith [le_max_left c2 0, le_max_left cm 0]
    calc 2 * lam * g2 * Main
        ≤ (ENNReal.ofReal (2 * cE ^ 2) * ENNReal.ofReal U) * (lossFactor K t c2 δ' * et) *
            (lossFactor K t cm (2 + 3 * δ') * Bn) := by
          rw [h1, hg2def]
          exact mul_le_mul_right hMainle _
      _ = (ENNReal.ofReal (2 * cE ^ 2) * lossFactor K t c2 δ' *
            lossFactor K t cm (2 + 3 * δ')) * (ENNReal.ofReal U * Bn * et) := by ring
      _ ≤ (lossFactor K t c δ * lossFactor K t 0 2) * (ENNReal.ofReal U * Bn * et) :=
          mul_le_mul_left h3 _
      _ = lossFactor K t c δ * ENNReal.ofReal (U * B * t ^ 2) * et := by rw [h2]; ring
  -- the left side
  refine le_trans ?_ (hRP.trans hfinal)
  have hsumY : ∑' y : Contact d n, ∫⁻ x, mb y ((P y).recordMap x) * ENNReal.ofReal
        ((ν.prod Q)[fun x => F x.2 - ∫ x', F x' ∂Q |
          MeasurableSpace.comap (P y).recordMap inferInstance] x ^ 2) ∂ν.prod Q =
      ∑ y ∈ Y, ∫⁻ x, mb y ((P y).recordMap x) * ENNReal.ofReal
        ((ν.prod Q)[fun x => F x.2 - ∫ x', F x' ∂Q |
          MeasurableSpace.comap (P y).recordMap inferInstance] x ^ 2) ∂ν.prod Q :=
    tsum_eq_sum fun y hy => by simp [hmb, hy]
  rw [hsumY, hY, Finset.sum_product]
  refine le_of_eq (Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun f _ => ?_)
  refine lintegral_congr_ae ?_
  have h2 : ∀ᵐ pp ∂ν.prod Q, pp.2 ∈ good := Measure.quasiMeasurePreserving_snd.ae hgoodae
  filter_upwards [hGdae (z, f), h2] with pp a1 a2
  have hy : ((z, f) : Contact d n) ∈ Y := by
    rw [hY]
    exact Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩
  have hmbeq : mb (z, f) ((P (z, f)).recordMap pp) = ENNReal.ofReal (E.mass pp.2 (z, f)) := by
    simp only [hmb, hy, ite_true]
    exact congrArg _ (mass_recordArray hE hkr a0 pp a1 ((hRLP (z, f)).2.2.2.1 pp.1 pp.2))
  rw [hmbeq, ← ENNReal.ofReal_mul ((contactArea_pos d n).le.trans
    ((hgoodP _ a2).1.2.area_le _))]

end HDHC
