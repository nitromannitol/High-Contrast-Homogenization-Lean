module

public import HDHC.Proofs.Three.InteriorProjection.Projection
public import HDHC.Proofs.Three.InteriorProjection.Split
public import HDHC.Proofs.Three.InteriorProjection.Terms

/-!
# The sums over the starts with the records of the walks

Helpers for `InteriorProjection.Stmt`: the exceptional starts (exits from an ellipsoid and far
starts), and the near starts, grouped by cells and compared with the procedures of the cells.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC.H7

open W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The path recorded by the procedure of the start `y`. -/
noncomputable def recPath {Ξ : Type} [MeasurableSpace Ξ]
    (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n))
    (y : Contact d n) (p : Ξ × Sample d S) : WPath d n :=
  (path y ((P y).recordMap p)).flatten

/-- The projection of `G` on the record of the procedure of the start `y`. -/
noncomputable def recProj {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (Q : Measure (Sample d S)) (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (G : Sample d S → ℝ) (y : Contact d n) : Ξ × Sample d S → ℝ :=
  (ν.prod Q)[fun q => G q.2 | MeasurableSpace.comap (P y).recordMap inferInstance]

/-- The records of one lifetime of the walk from every start. -/
structure Records (E : WalkEnv d n S) (s : WalkConst) (t : ℝ) {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)) : Prop where
  walk : RecordsEnvWalk E t (max s.k 1) 1 ν P path
  recordMap : ∀ y, Measurable (P y).recordMap
  measurable_path : ∀ y l, MeasurableSet ((fun w => (path y w).flatten) ⁻¹' {l})

variable {E : WalkEnv d n S} {s : WalkConst} {K U t : ℝ} {Ξ : Type} [MeasurableSpace Ξ]
  {ν : Measure Ξ} {P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S}
  {path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)}

/-- A function of the array and of the recorded path is measurable. -/
theorem measurable_recPath {y : Contact d n}
    (hrec : Measurable (P y).recordMap)
    (hpath : ∀ l, MeasurableSet ((fun w => (path y w).flatten) ⁻¹' {l}))
    (Φ : WPath d n → ℝ≥0∞) : Measurable fun p => Φ (recPath P path y p) := by
  exact measurable_of_countable_cases (fun p => recPath P path y p)
    (fun l => hrec (hpath l)) (fun l _ => Φ l) fun _ => measurable_const

theorem measurable_recProj_sq {Q : Measure (Sample d S)} (G : Sample d S → ℝ) {y : Contact d n}
    (hrec : Measurable (P y).recordMap) (k : ℕ) :
    Measurable fun p => ENNReal.ofReal (recProj ν Q P G y p ^ k) :=
  ((stronglyMeasurable_condExp.mono hrec.comap_le).measurable.pow_const k).ennreal_ofReal

/-- The integral over the seeds of a function of the recorded path, by the law of the walk. -/
theorem lintegral_seed_recPath {y : Contact d n} (hrec : Measurable (P y).recordMap)
    (hpath : ∀ l, MeasurableSet ((fun w => (path y w).flatten) ⁻¹' {l})) {x : Sample d S}
    (hx : ∀ l, ν {ξ | (path y ((P y).record ξ x)).flatten = l} =
      (E.walk t x).pathWeight y l) (Φ : WPath d n → ℝ≥0∞) :
    ∫⁻ ξ, Φ (recPath P path y (ξ, x)) ∂ν = (E.walk t x).lexpect y Φ := by
  have hfib : ∀ l, MeasurableSet {ξ | recPath P path y (ξ, x) = l} := fun l =>
    measurable_prodMk_right (hrec (hpath l))
  have h1 : ∀ ξ, Φ (recPath P path y (ξ, x)) =
      ∑' l, {ξ | recPath P path y (ξ, x) = l}.indicator (fun _ => Φ l) ξ := by
    intro ξ
    rw [tsum_eq_single (recPath P path y (ξ, x))]
    · rw [Set.indicator_of_mem]
      rfl
    · intro l hl
      exact Set.indicator_of_notMem (fun h => hl h.symm) _
  rw [lintegral_congr h1,
    lintegral_tsum fun l => (measurable_const.indicator (hfib l)).aemeasurable]
  refine tsum_congr fun l => ?_
  rw [lintegral_indicator_const (hfib l), mul_comm]
  exact congrArg (· * Φ l) (hx l)

/-- The integral of a function of the array and of the recorded path, by the law of the walk. -/
theorem lintegral_recPath [IsProbabilityMeasure ν] {Q : Measure (Sample d S)} [SFinite Q]
    {y : Contact d n} (hrec : Measurable (P y).recordMap)
    (hpath : ∀ l, MeasurableSet ((fun w => (path y w).flatten) ⁻¹' {l}))
    (hlaw : ∀ᵐ x ∂Q, ∀ l, ν {ξ | (path y ((P y).record ξ x)).flatten = l} =
      (E.walk t x).pathWeight y l)
    {f : Sample d S → ℝ≥0∞} (hf : Measurable f) (Φ : WPath d n → ℝ≥0∞) :
    ∫⁻ p, f p.2 * Φ (recPath P path y p) ∂ν.prod Q =
      ∫⁻ x, f x * (E.walk t x).lexpect y Φ ∂Q := by
  have hm : Measurable fun p => f p.2 * Φ (recPath P path y p) :=
    (hf.comp measurable_snd).mul (measurable_recPath hrec hpath Φ)
  rw [lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr_ae (hlaw.mono fun x hx => ?_)
  have h2 : Measurable fun ξ => Φ (recPath P path y (ξ, x)) :=
    (measurable_recPath hrec hpath Φ).comp measurable_prodMk_right
  dsimp only
  rw [lintegral_const_mul _ h2, lintegral_seed_recPath hrec hpath hx]

/-- The even moments of the projection on the record under `m_y Φ(path)`. -/
theorem lintegral_mass_recProj_le (hR : Records E s t ν P path) [IsProbabilityMeasure ν]
    (hE : E.IsEnvironment s K U) (hadm : ∀ᵐ x ∂E.law, (E.walk t x).IsAdmissible)
    {G : Sample d S → ℝ} (hG : Integrable G E.law) {k : ℕ}
    (hGk : Integrable (fun x => G x ^ (2 * k)) E.law) (y : Contact d n)
    (Φ : WPath d n → ℝ≥0∞) :
    ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) * (Φ (recPath P path y p) *
        ENNReal.ofReal (recProj ν E.law P G y p ^ (2 * k))) ∂ν.prod E.law ≤
      ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) * (Φ (recPath P path y p) *
        ENNReal.ofReal (G p.2 ^ (2 * k))) ∂ν.prod E.law := by
  have := hE.isProbabilityMeasure
  obtain ⟨f, hf, hfeq⟩ := exists_record_weight hE t (hR.walk y) hadm Φ
  have e : ∀ᵐ p ∂ν.prod E.law,
      ENNReal.ofReal (E.mass p.2 y) * Φ (recPath P path y p) = f p := by
    filter_upwards [hfeq] with p hp
    exact hp
  have h1 : ∀ g : Ξ × Sample d S → ℝ≥0∞,
      ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) * (Φ (recPath P path y p) * g p) ∂ν.prod E.law =
        ∫⁻ p, f p * g p ∂ν.prod E.law := fun g =>
    lintegral_congr_ae (e.mono fun p hp => by
      dsimp only
      rw [← mul_assoc, hp])
  rw [h1, h1]
  exact lintegral_mul_condExp_pow (hR.recordMap y).comap_le (hG.comp_snd ν) (hGk.comp_snd ν) hf

/-- The starts of a finite set with paths in exceptional sets. -/
theorem sq_sum_exit_le (hR : Records E s t ν P path) [IsProbabilityMeasure ν]
    (hE : E.IsEnvironment s K U) (hadm : ∀ᵐ x ∂E.law, (E.walk t x).IsAdmissible)
    (hlaw : ∀ y, ∀ᵐ x ∂E.law, ∀ l, ν {ξ | (path y ((P y).record ξ x)).flatten = l} =
      (E.walk t x).pathWeight y l)
    {G : Sample d S → ℝ} (hGm : Measurable G) (hG : Integrable G E.law)
    (hG4 : Integrable (fun x => G x ^ 4) E.law) (A : Finset (Contact d n))
    (V : Contact d n → Set (WPath d n)) :
    (∑ y ∈ A, ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) * ((V y).indicator 1 (recPath P path y p) *
        ENNReal.ofReal (recProj ν E.law P G y p ^ 2)) ∂ν.prod E.law) ^ 2 ≤
      (∑ y ∈ A, ∫⁻ x, ENNReal.ofReal (E.mass x y) * (E.walk t x).prob y (V y) ∂E.law) *
        ∑ y ∈ A, ∫⁻ x, ENNReal.ofReal (E.mass x y) * ENNReal.ofReal (G x ^ 4) ∂E.law := by
  classical
  have := hE.isProbabilityMeasure
  have hm : ∀ y, Measurable fun p : Ξ × Sample d S => ENNReal.ofReal (E.mass p.2 y) := fun y =>
    ((hE.measurable_mass y).comp measurable_snd).ennreal_ofReal
  have h1 := sq_tsum_lintegral_le (μ := ν.prod E.law) (ι := A)
    (fun y p => ENNReal.ofReal (E.mass p.2 y.1))
    (fun y p => (V y.1).indicator 1 (recPath P path y.1 p))
    (fun y p => ENNReal.ofReal (recProj ν E.law P G y.1 p ^ 2))
    (fun y => (hm y.1).aemeasurable)
    (fun y => (measurable_recPath (hR.recordMap _) (hR.measurable_path _) _).aemeasurable)
    (fun y => (measurable_recProj_sq G (hR.recordMap _) 2).aemeasurable)
  rw [tsum_fintype, tsum_fintype, tsum_fintype] at h1
  rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort A, ← Finset.sum_coe_sort A]
  refine h1.trans (mul_le_mul' (Finset.sum_le_sum fun y _ => ?_)
    (Finset.sum_le_sum fun y _ => ?_))
  · have h2 : ∀ l, ((V y.1).indicator 1 l : ℝ≥0∞) ^ 2 = (V y.1).indicator 1 l := fun l => by
      by_cases h : l ∈ V y.1 <;> simp [h]
    simp only [h2]
    refine le_of_eq ((lintegral_recPath (E := E) (t := t) (hR.recordMap _)
      (hR.measurable_path _) (hlaw y.1) (hE.measurable_mass y.1).ennreal_ofReal
      ((V y.1).indicator 1)).trans (lintegral_congr fun x => ?_))
    refine congrArg _ (tsum_congr fun l => ?_)
    by_cases h : l ∈ V y.1 <;> simp [h]
  · have h2 : ∀ p, ENNReal.ofReal (recProj ν E.law P G y.1 p ^ 2) ^ 2 =
        ENNReal.ofReal (recProj ν E.law P G y.1 p ^ (2 * 2)) := fun p => by
      rw [← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
    simp only [h2]
    have h3 := lintegral_mass_recProj_le hR hE hadm hG (k := 2) hG4 y.1 (fun _ => 1)
    simp only [one_mul] at h3
    refine h3.trans (le_of_eq ?_)
    have h4 : Measurable fun x => ENNReal.ofReal (E.mass x y.1) * ENNReal.ofReal (G x ^ 4) :=
      (hE.measurable_mass y.1).ennreal_ofReal.mul (hGm.pow_const 4).ennreal_ofReal
    have h5 := (measurePreserving_snd (μ := ν) (ν := E.law)).lintegral_comp h4
    exact h5

/-- The far starts, with their ranges. -/
theorem tsum_far_le (hR : Records E s t ν P path) [IsProbabilityMeasure ν]
    (hE : E.IsEnvironment s K U) (hadm : ∀ᵐ x ∂E.law, (E.walk t x).IsAdmissible)
    (hlaw : ∀ y, ∀ᵐ x ∂E.law, ∀ l, ν {ξ | (path y ((P y).record ξ x)).flatten = l} =
      (E.walk t x).pathWeight y l)
    (hm0 : ∀ᵐ x ∂E.law, ∀ y, 0 ≤ E.mass x y)
    {G : Sample d S → ℝ} (hGm : Measurable G) (hG : Integrable G E.law)
    (hG2 : Integrable (fun x => G x ^ 2) E.law) {j : ℕ} {c : ℝ≥0∞}
    (hrange : ∀ᵐ x ∂E.law, ∀ y, (E.walk t x).lexpect y
      (fun l => ENNReal.ofReal (rangeSize y l ^ j)) ≤ c) (z₀ : Fin d → ℤ) {M : ℝ≥0∞}
    (hM : ∀ w, lqNorm (2 : ℕ) (fun x => ENNReal.ofReal (faceSum w (E.mass x))) E.law ≤ M) :
    ∑' y : Contact d n, farCellWeight z₀ y.1 *
        ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) *
          (ENNReal.ofReal (rangeSize y (recPath P path y p) ^ j) *
            ENNReal.ofReal (recProj ν E.law P G y p ^ 2)) ∂ν.prod E.law ≤
      c * (latticeSum d * (M * (∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂E.law) ^ (1 / 2 : ℝ))) := by
  classical
  have := hE.isProbabilityMeasure
  have hGm2 : Measurable fun x => ENNReal.ofReal (G x ^ 2) := (hGm.pow_const 2).ennreal_ofReal
  have hmm : ∀ y, Measurable fun x => ENNReal.ofReal (E.mass x y) := fun y =>
    (hE.measurable_mass y).ennreal_ofReal
  have h1 : ∀ y : Contact d n, ∫⁻ p, ENNReal.ofReal (E.mass p.2 y) *
        (ENNReal.ofReal (rangeSize y (recPath P path y p) ^ j) *
          ENNReal.ofReal (recProj ν E.law P G y p ^ 2)) ∂ν.prod E.law ≤
      c * ∫⁻ x, ENNReal.ofReal (E.mass x y) * ENNReal.ofReal (G x ^ 2) ∂E.law := by
    intro y
    have h2 := lintegral_mass_recProj_le hR hE hadm hG (k := 1) hG2 y
      (fun l => ENNReal.ofReal (rangeSize y l ^ j))
    rw [mul_one] at h2
    refine h2.trans ?_
    have h3 := lintegral_recPath (E := E) (t := t) (hR.recordMap y) (hR.measurable_path y)
      (hlaw y) ((hmm y).mul hGm2) (fun l => ENNReal.ofReal (rangeSize y l ^ j))
    rw [← lintegral_const_mul c ((hmm y).fun_mul hGm2)]
    refine le_of_eq_of_le (Eq.trans (lintegral_congr fun p => ?_) h3) (lintegral_mono_ae ?_)
    · simp only [Pi.mul_apply]
      ring
    · filter_upwards [hrange] with x hx
      rw [mul_comm c]
      exact mul_le_mul' le_rfl (hx y)
  have h4 : ∀ w, ∑ q : FacePlace d n,
        ∫⁻ x, ENNReal.ofReal (E.mass x (w, q)) * ENNReal.ofReal (G x ^ 2) ∂E.law ≤
      M * (∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂E.law) ^ (1 / 2 : ℝ) := by
    intro w
    rw [← lintegral_finsetSum Finset.univ
      (f := fun q x => ENNReal.ofReal (E.mass x (w, q)) * ENNReal.ofReal (G x ^ 2))
      fun q _ => (hmm (w, q)).fun_mul hGm2]
    have h5 : ∫⁻ x, ∑ q : FacePlace d n,
          ENNReal.ofReal (E.mass x (w, q)) * ENNReal.ofReal (G x ^ 2) ∂E.law =
        ∫⁻ x, ENNReal.ofReal (faceSum w (E.mass x)) * ENNReal.ofReal (G x ^ 2) ∂E.law := by
      refine lintegral_congr_ae (hm0.mono fun x hx => ?_)
      dsimp only
      rw [← Finset.sum_mul, faceSum, ENNReal.ofReal_sum_of_nonneg fun q _ => hx (w, q)]
    rw [h5]
    have hF := measurable_ofReal_faceSum_mass hE w
    have h6 := lintegral_mul_sq_le (μ := E.law) hF.aemeasurable hGm2.aemeasurable
    have h7 := ENNReal.rpow_le_rpow h6 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h7
    refine h7.trans (mul_le_mul' ?_ (le_of_eq ?_))
    · refine le_trans (le_of_eq ?_) (hM w)
      simp only [lqNorm, Nat.cast_ofNat, ENNReal.rpow_two]
    · refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun x => ?_)
      rw [← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  refine (ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (h1 y)).trans ?_
  rw [ENNReal.tsum_prod']
  have h8 : ∀ w, ∑' q : FacePlace d n, farCellWeight z₀ w *
        (c * ∫⁻ x, ENNReal.ofReal (E.mass x (w, q)) * ENNReal.ofReal (G x ^ 2) ∂E.law) ≤
      farCellWeight z₀ w * (c * (M * (∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂E.law) ^ (1 / 2 : ℝ))) := by
    intro w
    rw [tsum_fintype, ← Finset.mul_sum, ← Finset.mul_sum]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (h4 w))
  refine (ENNReal.tsum_le_tsum h8).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul' (tsum_farCellWeight_le z₀) le_rfl).trans_eq ?_
  ring

/-- The near starts of one cell, after the comparison with the procedure of the cell: the sum of
the masses is bounded except for a small probability. -/
theorem lintegral_faceSum_condExp_le {Ξ' : Type} [MeasurableSpace Ξ'] {ν' : Measure Ξ'}
    [IsProbabilityMeasure ν'] (hE : E.IsEnvironment s K U) (z : Fin d → ℤ)
    (P' : Procedure Ξ' fun _ : Fin d → ℤ => S) (hrec : Measurable P'.recordMap)
    {G : Sample d S → ℝ} (hG : Integrable G E.law)
    (hG4 : Integrable (fun x => G x ^ 4) E.law) {R : ℝ≥0} (hR : 0 < R) (k : ℕ) {M : ℝ≥0∞}
    (hM : lqNorm (2 * k + 2 : ℕ) (fun x => ENNReal.ofReal (faceSum z (E.mass x))) E.law ≤ M) :
    let g := (ν'.prod E.law)[fun q => G q.2 | MeasurableSpace.comap P'.recordMap inferInstance]
    ∫⁻ p, ENNReal.ofReal (faceSum z (E.mass p.2)) * ENNReal.ofReal (g p ^ 2) ∂ν'.prod E.law ≤
      R * ∫⁻ p, ENNReal.ofReal (g p ^ 2) ∂ν'.prod E.law +
        ((R : ℝ≥0∞)⁻¹) ^ k *
          ((∫⁻ x, ENNReal.ofReal (G x ^ 4) ∂E.law) ^ (1 / 2 : ℝ) * M ^ (k + 1)) := by
  intro g
  have := hE.isProbabilityMeasure
  have hgm : Measurable g := (stronglyMeasurable_condExp.mono hrec.comap_le).measurable
  have hgm2 : Measurable fun p => ENNReal.ofReal (g p ^ 2) := (hgm.pow_const 2).ennreal_ofReal
  set c : Ξ' × Sample d S → ℝ≥0∞ := fun p => ENNReal.ofReal (faceSum z (E.mass p.2)) with hc
  have hcm : Measurable c := (measurable_ofReal_faceSum_mass hE z).comp measurable_snd
  have hcM : lqNorm (2 * k + 2 : ℕ) c (ν'.prod E.law) ≤ M := by
    refine le_trans (le_of_eq ?_) hM
    unfold lqNorm
    refine congrArg (· ^ (1 / ((2 * k + 2 : ℕ) : ℝ))) ?_
    exact (measurePreserving_snd (μ := ν') (ν := E.law)).lintegral_comp
      ((measurable_ofReal_faceSum_mass hE z).pow_const _)
  have h1 := lintegral_sq_mul_load_le (Q := ν'.prod E.law) (G := g) hgm (p := c) hcm
    (Filter.Eventually.of_forall fun _ => le_rfl) hR k hcM
  have h2 : ∀ p, c p * ENNReal.ofReal (g p ^ 2) ≤ R * ENNReal.ofReal (g p ^ 2) +
      ENNReal.ofReal (g p ^ 2) * {y | (R : ℝ≥0∞) < c y}.indicator c p := by
    intro p
    by_cases h : (R : ℝ≥0∞) < c p
    · rw [Set.indicator_of_mem (show p ∈ {y | (R : ℝ≥0∞) < c y} from h), mul_comm]
      exact le_add_left le_rfl
    · exact le_add_right (mul_le_mul' (not_lt.1 h) le_rfl)
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_add_left (hgm2.const_mul _), lintegral_const_mul _ hgm2]
  refine add_le_add le_rfl (h1.trans ?_)
  refine mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow ?_ (by norm_num)) le_rfl)
  have h3 := lintegral_mul_condExp_pow (μ := ν'.prod E.law) hrec.comap_le (hG.comp_snd ν')
    (k := 2) (hG4.comp_snd ν') (f := fun _ => 1) measurable_const
  simp only [one_mul] at h3
  refine h3.trans (le_of_eq ?_)
  have h4 : AEMeasurable (fun x => ENNReal.ofReal (G x ^ 4)) E.law :=
    hG4.aemeasurable.ennreal_ofReal
  have h5 := (measurePreserving_snd (μ := ν') (ν := E.law))
  have h6 := lintegral_map' (μ := ν'.prod E.law) (g := Prod.snd)
    (f := fun x => ENNReal.ofReal (G x ^ 4)) (by rw [h5.map_eq]; exact h4)
    h5.measurable.aemeasurable
  rw [h5.map_eq] at h6
  exact h6.symm

end HDHC.H7
