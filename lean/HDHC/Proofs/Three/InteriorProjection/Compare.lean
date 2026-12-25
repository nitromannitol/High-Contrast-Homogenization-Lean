module

public import HDHC.Proofs.Three.InteriorProjection.Walks
public import HDHC.Proofs.Walk.FluxVariance.Mass

/-!
# The records of the walks against the record of the procedure of a cell

Helpers for `InteriorProjection.Stmt`: `Σ_{x ∈ P_z} m_x G_x²` on the paths that stay in `D` is at
most `m(P_z) Ĝ_z²`, where `G_x` is the projection on the record of the walk from `x` and `Ĝ_z` the
one on the record of the procedure of the cell `z`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.H7

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- A property that holds for almost every seed, for almost every array, holds almost
everywhere. -/
theorem ae_prod_of_ae_ae {Ξ X : Type*} [MeasurableSpace Ξ] [MeasurableSpace X] {ν : Measure Ξ}
    {Q : Measure X} [SFinite ν] [SFinite Q] {Φ : Ξ × X → Prop} (hm : MeasurableSet {p | Φ p})
    (h : ∀ᵐ x ∂Q, ∀ᵐ ξ ∂ν, Φ (ξ, x)) : ∀ᵐ p ∂ν.prod Q, Φ p := by
  have h1 : ν.prod Q {p | Φ p}ᶜ = 0 := by
    rw [Measure.prod_apply_symm hm.compl,
      lintegral_eq_zero_iff (measurable_measure_prodMk_right hm.compl)]
    filter_upwards [h] with x hx
    exact ae_iff.1 hx
  exact ae_iff.2 h1

theorem stopsAE_of_ae {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {Q : Measure (Sample d S)} [IsProbabilityMeasure Q]
    (P : Procedure Ξ fun _ : Fin d → ℤ => S) (h : ∀ᵐ x ∂Q, ∀ᵐ ξ ∂ν, P.Stops ξ x) :
    P.StopsAE ν Q :=
  ae_prod_of_ae_ae (RecordLocality.proof (Fin d → ℤ) Ξ (fun _ => S) P).2.1 h

/-- The projection of `G` at the queried set of the record is measurable. -/
theorem measurable_coordProj_record {Ξ : Type} [MeasurableSpace Ξ] (Q : Measure (Sample d S))
    (G : Sample d S → ℝ) (P : Procedure Ξ fun _ : Fin d → ℤ => S) :
    Measurable fun p : Ξ × Sample d S => coordProj Q G (P.record p.1 p.2).queried p.2 := by
  classical
  have hPm := (RecordLocality.proof (Fin d → ℤ) Ξ (fun _ => S) P).1
  have h1 := W8.measurable_of_countable_cases
    (α := Ξ × Sample d S) (fun p => W8.queriedFinset (P.recordMap p))
    (fun F => hPm (W8.measurableSet_queriedFinset_eq F))
    (fun F p => coordProj Q G (F : Set (Fin d → ℤ)) p.2)
    fun F => (measurable_coordProj Q G _).comp measurable_snd
  have e : (fun p : Ξ × Sample d S => coordProj Q G (P.record p.1 p.2).queried p.2) =
      fun p => coordProj Q G (W8.queriedFinset (P.recordMap p) : Set (Fin d → ℤ)) p.2 := by
    funext p
    have h2 : (W8.queriedFinset (P.recordMap p) : Set (Fin d → ℤ)) =
        (P.record p.1 p.2).queried := by
      ext i
      exact W8.mem_queriedFinset
    rw [h2]
  rw [e]
  exact h1

/-- The value of the projection on the record, as a function of the array and the path. -/
noncomputable def pathProj (E : WalkEnv d n S) (r : ℕ) (D : Finset (Fin d → ℤ))
    (G : Sample d S → ℝ) (y : Contact d n) (X : Sample d S) (l : WPath d n) : ℝ≥0∞ :=
  (stays D y).indicator 1 l * ENNReal.ofReal (coordProj E.law G (qset r y l) X ^ 2)

theorem sum_start_le (hE : E.IsEnvironment s K U) (t : ℝ) (z : Fin d → ℤ)
    (D : Finset (Fin d → ℤ)) {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {P : Procedure Ξ fun _ : Fin d → ℤ => S}
    {start : Record Ξ (fun _ : Fin d → ℤ => S) → Option (Unit × Contact d n)}
    {path : Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)}
    (hS : StartRecords E t (max s.k 1) z D ν P start path)
    {Ξ₁ : Type} [MeasurableSpace Ξ₁] {ν₁ : Measure Ξ₁} [IsProbabilityMeasure ν₁]
    {P₁ : Contact d n → Procedure Ξ₁ fun _ : Fin d → ℤ => S}
    {path₁ : Contact d n → Record Ξ₁ (fun _ : Fin d → ℤ => S) → List (WPath d n)}
    (hR : RecordsEnvWalk E t (max s.k 1) 1 ν₁ P₁ path₁)
    (hadm : ∀ᵐ X ∂E.law, (E.walk t X).IsAdmissible)
    {G : Sample d S → ℝ} (hGi : Integrable G E.law) :
    ∑ a : FacePlace d n, ∫⁻ p, ENNReal.ofReal (E.mass p.2 (z, a)) *
        ((stays D (z, a)).indicator 1 (path₁ (z, a) ((P₁ (z, a)).recordMap p)).flatten *
          ENNReal.ofReal ((ν₁.prod E.law)[fun p => G p.2 |
            MeasurableSpace.comap (P₁ (z, a)).recordMap inferInstance] p ^ 2))
          ∂ν₁.prod E.law ≤
      ∫⁻ p, ENNReal.ofReal (faceSum z (E.mass p.2)) *
        ENNReal.ofReal ((ν.prod E.law)[fun p => G p.2 |
          MeasurableSpace.comap P.recordMap inferInstance] p ^ 2) ∂ν.prod E.law := by
  classical
  have := hE.isProbabilityMeasure
  set r : ℕ := max s.k 1 with hr
  have hm : ∀ x, Measurable fun X => E.mass X x := hE.measurable_mass
  -- the walks from the points of the cell
  have hstop1 : ∀ y, (P₁ y).StopsAE ν₁ E.law := fun y =>
    stopsAE_of_ae _ (hadm.mono fun X hX => ((hR y).queried X hX).mono fun _ h => h.1)
  have hPm1 : ∀ y, Measurable (P₁ y).recordMap := fun y =>
    (RecordLocality.proof (Fin d → ℤ) Ξ₁ (fun _ => S) (P₁ y)).1
  set fl : Contact d n → Ξ₁ × Sample d S → WPath d n := fun y p =>
    (path₁ y ((P₁ y).recordMap p)).flatten with hfl
  have hflm : ∀ y l, MeasurableSet (fl y ⁻¹' {l}) := fun y l => by
    have h1 : fl y ⁻¹' {l} = ⋃ (L : List (WPath d n)) (_ : L.flatten = l),
        (P₁ y).recordMap ⁻¹' (path₁ y ⁻¹' {L}) := by
      ext p
      simp [hfl]
    rw [h1]
    exact MeasurableSet.iUnion fun L => MeasurableSet.iUnion fun _ =>
      hPm1 y ((hR y).measurable_path L)
  set H : Contact d n → Ξ₁ × Sample d S → ℝ≥0∞ := fun y p =>
    ENNReal.ofReal (E.mass p.2 y) * pathProj E r D G y p.2 (fl y p) with hH
  have hHm : ∀ y, Measurable (H y) := fun y => by
    refine ((hm y).comp measurable_snd).ennreal_ofReal.mul ?_
    exact W8.measurable_of_countable_cases (fl y) (hflm y)
      (fun l p => pathProj E r D G y p.2 l) fun l => measurable_const.mul
        (((measurable_coordProj E.law G _).comp measurable_snd).pow_const 2).ennreal_ofReal
  have hL : ∀ y, ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) *
        ((stays D y).indicator 1 (fl y p) *
          ENNReal.ofReal ((ν₁.prod E.law)[fun p => G p.2 |
            MeasurableSpace.comap (P₁ y).recordMap inferInstance] p ^ 2)) ∂ν₁.prod E.law =
      ∫⁻ X, ENNReal.ofReal (E.mass X y) *
        (E.walk t X).lexpect y (pathProj E r D G y X) ∂E.law := by
    intro y
    have hq : ∀ᵐ p ∂ν₁.prod E.law, (P₁ y).Stops p.1 p.2 →
        (P₁ y).record p.1 p.2 = (P₁ y).record p.1 p.2 := Filter.Eventually.of_forall
      fun _ _ => rfl
    have hqr : ∀ᵐ p ∂ν₁.prod E.law,
        ((P₁ y).record p.1 p.2).queried = qset r y (fl y p) := by
      have h1 : MeasurableSet {p : Ξ₁ × Sample d S |
          ((P₁ y).record p.1 p.2).queried = qset r y (fl y p)} := by
        have h2 : {p : Ξ₁ × Sample d S |
              ((P₁ y).record p.1 p.2).queried = qset r y (fl y p)} =
            ⋃ l, fl y ⁻¹' {l} ∩ (P₁ y).recordMap ⁻¹' {w | w.queried = qset r y l} := by
          ext p
          simp [Procedure.recordMap]
        rw [h2]
        exact MeasurableSet.iUnion fun l => (hflm y l).inter
          (hPm1 y (RecordW1.measurableSet_queried_eq _))
      refine ae_prod_of_ae_ae h1 (hadm.mono fun X hX => ?_)
      filter_upwards [(hR y).queried X hX] with ξ hξ
      exact hξ.2
    have h1 : ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) *
          ((stays D y).indicator 1 (fl y p) *
            ENNReal.ofReal ((ν₁.prod E.law)[fun p => G p.2 |
              MeasurableSpace.comap (P₁ y).recordMap inferInstance] p ^ 2)) ∂ν₁.prod E.law =
        ∫⁻ p, H y p ∂ν₁.prod E.law := by
      refine lintegral_congr_ae ?_
      filter_upwards [condExp_record (P₁ y) (hstop1 y) hGi, hqr] with p hp hq
      simp only [hH, pathProj, hp, hq]
    rw [h1, lintegral_prod_symm _ (hHm y).aemeasurable]
    refine lintegral_congr_ae (hadm.mono fun X hX => ?_)
    have h2 : ∀ L, MeasurableSet {ξ | path₁ y ((P₁ y).record ξ X) = L} := fun L =>
      (hPm1 y).comp measurable_prodMk_right ((hR y).measurable_path L)
    change ∫⁻ ξ, ENNReal.ofReal (E.mass X y) *
        pathProj E r D G y X (path₁ y ((P₁ y).record ξ X)).flatten ∂ν₁ = _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      W8.lintegral_path_record (hR y) X hX h2, WalkW7.lexpectLifetimes_one]
  -- the procedure of the cell
  have hstop : P.StopsAE ν E.law :=
    stopsAE_of_ae _ (hadm.mono fun X hX => (hS.queried X hX).mono fun _ h => h.1)
  have hPm : Measurable P.recordMap :=
    (RecordLocality.proof (Fin d → ℤ) Ξ (fun _ => S) P).1
  set g : Ξ × Sample d S → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (coordProj E.law G (P.record p.1 p.2).queried p.2 ^ 2) with hg
  have hgm : Measurable g :=
    ((measurable_coordProj_record E.law G P).pow_const 2).ennreal_ofReal
  have hfm : Measurable fun X => ENNReal.ofReal (faceSum z (E.mass X)) :=
    W8.measurable_ofReal_faceSum_mass hE z
  have hR1 : ∫⁻ p, ENNReal.ofReal (faceSum z (E.mass p.2)) *
        ENNReal.ofReal ((ν.prod E.law)[fun p => G p.2 |
          MeasurableSpace.comap P.recordMap inferInstance] p ^ 2) ∂ν.prod E.law =
      ∫⁻ X, ENNReal.ofReal (faceSum z (E.mass X)) * ∫⁻ ξ, g (ξ, X) ∂ν ∂E.law := by
    have h1 : ∫⁻ p, ENNReal.ofReal (faceSum z (E.mass p.2)) *
          ENNReal.ofReal ((ν.prod E.law)[fun p => G p.2 |
            MeasurableSpace.comap P.recordMap inferInstance] p ^ 2) ∂ν.prod E.law =
        ∫⁻ p, ENNReal.ofReal (faceSum z (E.mass p.2)) * g p ∂ν.prod E.law := by
      refine lintegral_congr_ae ?_
      filter_upwards [condExp_record P hstop hGi] with p hp
      simp only [hg, hp]
    rw [h1, lintegral_prod_symm (fun p => ENNReal.ofReal (faceSum z (E.mass p.2)) * g p)
      ((hfm.comp measurable_snd).mul hgm).aemeasurable]
    refine lintegral_congr fun X => ?_
    exact lintegral_const_mul' (ENNReal.ofReal (faceSum z (E.mass X)))
      (fun ξ => g (ξ, X)) ENNReal.ofReal_ne_top
  -- one sample
  have hmain : ∀ᵐ X ∂E.law, ∑ a : FacePlace d n, ENNReal.ofReal (E.mass X (z, a)) *
        (E.walk t X).lexpect (z, a) (pathProj E r D G (z, a) X) ≤
      ENNReal.ofReal (faceSum z (E.mass X)) * ∫⁻ ξ, g (ξ, X) ∂ν := by
    filter_upwards [hadm, W8.ae_goodSample hE] with X hX hgood
    set M : ℝ≥0∞ := ∑ a : FacePlace d n, ENNReal.ofReal (E.mass X (z, a)) with hM
    have hMf : ENNReal.ofReal (faceSum z (E.mass X)) = M := by
      rw [hM, faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => hgood.mass_nonneg _]
    rcases isEmpty_or_nonempty (FacePlace d n) with hemp | ⟨⟨a0⟩⟩
    · simp
    have hM0 : M ≠ 0 := fun h0 => by
      have := (Finset.sum_eq_zero_iff.1 h0) a0 (Finset.mem_univ a0)
      exact absurd (hX.mass_pos (z, a0)) (not_lt.2 (ENNReal.ofReal_eq_zero.1 this))
    have hMt : M ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
    set σ : FacePlace d n → ℝ≥0∞ := fun a => ENNReal.ofReal (E.mass X (z, a)) / M with hσ
    set A : FacePlace d n × WPath d n → Set Ξ := fun al =>
      {ξ | start (P.record ξ X) = some ((), (z, al.1)) ∧ path (P.record ξ X) = [al.2]} with hA
    have hPx : Measurable fun ξ => P.recordMap (ξ, X) := hPm.comp measurable_prodMk_right
    have hAm : ∀ al : FacePlace d n × WPath d n, MeasurableSet (A al) := fun al =>
      (hPx (hS.measurable_start _)).inter (hPx (hS.measurable_path _))
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro al al' hne
      refine Set.disjoint_left.2 fun ξ h h' => hne ?_
      change start (P.record ξ X) = some ((), (z, al.1)) ∧ path (P.record ξ X) = [al.2] at h
      change start (P.record ξ X) = some ((), (z, al'.1)) ∧
        path (P.record ξ X) = [al'.2] at h'
      have h1 := Option.some.inj (h.1.symm.trans h'.1)
      have h2 := h.2.symm.trans h'.2
      simp only [Prod.mk.injEq, true_and] at h1
      exact Prod.ext h1 (List.cons.inj h2).1
    have hterm : ∀ al : FacePlace d n × WPath d n,
        σ al.1 * ((E.walk t X).pathWeight (z, al.1) al.2 *
          pathProj E r D G (z, al.1) X al.2) ≤ ∫⁻ ξ in A al, g (ξ, X) ∂ν := by
      rintro ⟨a, l⟩
      by_cases hl : l ∈ stays D (z, a)
      swap
      · rw [pathProj, Set.indicator_of_notMem hl]
        simp
      have h1 : σ a * (E.walk t X).pathWeight (z, a) l ≤ ν (A (a, l)) := by
        have h2 : WalkPath.exitCutTrips {v : Contact d n | v.1 ∈ D} (z, a) [l] = [l] := by
          rw [WalkPath.exitCutTrips, ite_eq_left (show ∀ y ∈ WalkPath.positions (z, a) l,
            y ∈ {v : Contact d n | v.1 ∈ D} from hl), WalkPath.exitCutTrips]
        rw [hA]
        change _ ≤ ν {ξ | start (P.record ξ X) = some ((), (z, a)) ∧
          path (P.record ξ X) = [l]}
        rw [hS.law X hX (z, a) [l]]
        simp only [ite_true]
        refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_)
          (ENNReal.le_tsum (⟨[l], h2⟩ : {l' : List (WPath d n) //
            WalkPath.exitCutTrips {v : Contact d n | v.1 ∈ D} (z, a) l' = [l]})))
        simp [KilledWalk.lifetimesWeight]
      have h3 : ∫⁻ ξ in A (a, l), g (ξ, X) ∂ν =
          ENNReal.ofReal (coordProj E.law G (qset r (z, a) l) X ^ 2) * ν (A (a, l)) := by
        rw [← setLIntegral_const]
        refine setLIntegral_congr_fun_ae (hAm _) ?_
        filter_upwards [hS.queried X hX] with ξ hξ hξA
        obtain ⟨-, x, -, hstart, hq⟩ := hξ
        have hx : x = (z, a) := by
          have := Option.some.inj (hstart.symm.trans hξA.1)
          simpa using this
        have hpath : (path (P.record ξ X)).flatten = l := by
          rw [hξA.2]
          simp
        have h4 : (P.record ξ X).queried = qset r (z, a) l := by
          rw [hq, hx, hpath]
          refine Set.Subset.antisymm (Set.union_subset (fun i hi => ?_) ?_) ?_
          · exact Set.mem_iUnion₂.2 ⟨(z, a), self_mem_positions _ _, hi⟩
          · exact Set.iUnion₂_subset fun y hy =>
              Set.subset_iUnion₂ (s := fun v _ => (latticeBox r v.1 : Set (Fin d → ℤ))) y hy.1
          · refine Set.iUnion₂_subset fun y hy i hi => Or.inr ?_
            exact Set.mem_iUnion₂.2 ⟨y, ⟨hy, hl y hy⟩, hi⟩
        simp only [hg, h4]
      rw [h3, pathProj, Set.indicator_of_mem hl, Pi.one_apply, one_mul, ← mul_assoc,
        mul_comm _ (ENNReal.ofReal _)]
      exact mul_le_mul' le_rfl h1
    have hsum : ∑' al : FacePlace d n × WPath d n, σ al.1 *
        ((E.walk t X).pathWeight (z, al.1) al.2 *
        pathProj E r D G (z, al.1) X al.2) ≤ ∫⁻ ξ, g (ξ, X) ∂ν := by
      refine (ENNReal.tsum_le_tsum hterm).trans ?_
      rw [← lintegral_iUnion hAm hdisj]
      exact setLIntegral_le_lintegral _ _
    rw [hMf]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl hsum)
    rw [ENNReal.tsum_prod', tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ENNReal.ofReal (E.mass X (z, a)) = M * σ a :=
      (ENNReal.mul_div_cancel hM0 hMt).symm
    change _ = M * ∑' b : WPath d n, σ a *
      ((E.walk t X).pathWeight (z, a) b * pathProj E r D G (z, a) X b)
    rw [ENNReal.tsum_mul_left, h1, mul_assoc]
    rfl
  have hLm : ∀ a : FacePlace d n, AEMeasurable (fun X => ENNReal.ofReal (E.mass X (z, a)) *
      (E.walk t X).lexpect (z, a) (pathProj E r D G (z, a) X)) E.law := fun a => by
    refine ⟨fun X => ∫⁻ ξ, H (z, a) (ξ, X) ∂ν₁, (hHm _).lintegral_prod_left',
      hadm.mono fun X hX => ?_⟩
    have h2 : ∀ L, MeasurableSet {ξ | path₁ (z, a) ((P₁ (z, a)).record ξ X) = L} := fun L =>
      (hPm1 _).comp measurable_prodMk_right ((hR _).measurable_path L)
    change _ = ∫⁻ ξ, ENNReal.ofReal (E.mass X (z, a)) *
      pathProj E r D G (z, a) X (path₁ (z, a) ((P₁ (z, a)).record ξ X)).flatten ∂ν₁
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      W8.lintegral_path_record (hR _) X hX h2, WalkW7.lexpectLifetimes_one]
  rw [hR1, Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => hL (z, a),
    ← lintegral_finsetSum' _ fun a _ => hLm a]
  exact lintegral_mono_ae hmain

end HDHC.H7
