module

public import HDHC.Statements.Exterior.DatumObservation
public import HDHC.Statements.Exterior.FarCosts
import HDHC.Proofs.Exterior.DatumObservation.Bounds
import HDHC.Proofs.Exterior.DatumObservation.Numbers
import HDHC.Proofs.Exterior.FarCosts
import HDHC.Proofs.Exterior.PlainCosts
import HDHC.Proofs.Exterior.ThinScales
import HDHC.Proofs.Exterior.SampleRegularity
import HDHC.Proofs.Exterior.NearRadius
import HDHC.Proofs.Exterior.MaxWeightMoments.BallFinset
import HDHC.Proofs.ThreeStart.AdjointFar
import HDHC.Proofs.Walk.FluxVariance.Mass
import HDHC.Proofs.Walk.FluxVariance.Records
import HDHC.Proofs.Compact.SampleVarianceSplit
import HDHC.Proofs.Three.LongRecord.Inputs
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The observation and the bounded datum

The difference of the observations of the affine datum and of the bounded datum, and the part of
the observation of the bounded datum above the cut-off `U^{3α}`, have second moments of order
`U^{-1}`. The proof takes the estimate of the costs far from the data as a hypothesis.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

open HDHC.ExtG

/-- The observation and the bounded datum, from the estimate of the costs far from the data. -/
theorem DatumObservation.proof_of (hFar : FarCosts.Stmt) : DatumObservation.Stmt := by
  intro q hq
  obtain ⟨CS, hCS0, hS⟩ := ThinScales.proof q hq
  obtain ⟨C2, hC20, h2⟩ := ExtE.abs_coord_le_of_mem_region q hq
  obtain ⟨CF, hCF0, hF⟩ := hFar q hq 0 0 2 200 le_rfl (by norm_num) (by norm_num)
  obtain ⟨prof, hP⟩ := PlainCosts.proof q hq 0
  obtain ⟨cA, hcA1, hA⟩ := AdjointFar.proof 4 20 q.s.k (max q.s.c 1) (by norm_num) (by norm_num)
    (le_max_right _ _)
  obtain ⟨cm, hcm0, hm⟩ := W8.lintegral_weighted_mass_sq 4 q.s
  obtain ⟨cl, hcl, hlat⟩ := exists_sum_rhoAt_le
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, (Q : ℝ) = 10 ^ 8 := ⟨10 ^ 8, by norm_num⟩
  have hQ0 : Q ≠ 0 := fun h => by
    rw [h, Nat.cast_zero] at hQ
    norm_num at hQ
  set c2 : ℝ := max (prof 2 1) 0 with hc2
  set cS : ℝ := max (prof ((2 * Q : ℕ) : ℝ) Exterior.tau) 0 with hcS
  set N0 : ℕ := ⌈64 * (1024 + 4 * cA * 4 ^ 30) * cl.toReal⌉₊ with hN0
  set Nc : ℕ := ⌈2 * cA⌉₊ with hNc
  have hc20 : 0 ≤ c2 := le_max_right _ _
  have hcS0 : 0 ≤ cS := le_max_right _ _
  have hQcS : 0 ≤ (Q : ℝ) * (2 * cS + CS) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hN00 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have hNc0 : (0 : ℝ) ≤ Nc := Nat.cast_nonneg _
  set C : ℝ := CF + Nc + 3 * CS + 2 * C2 + N0 + c2 + cm + Q * (2 * cS + CS) + 3 with hC
  refine ⟨C, by rw [hC]; linarith, fun n S _ _ D h hCU => ?_⟩
  have hK := h.one_lt
  set b : ℝ := 2 * D.K with hb
  have hb2 : 2 ≤ b := by rw [hb]; linarith
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hbU : ∀ a : ℝ, a ≤ C → b ^ a ≤ D.F.U := fun a ha =>
    (Real.rpow_le_rpow_of_exponent_le hb1 ha).trans hCU
  have hmono : ∀ {a a' : ℝ}, a ≤ a' → b ^ a ≤ b ^ a' := fun ha =>
    Real.rpow_le_rpow_of_exponent_le hb1 ha
  have hbnat : ∀ N : ℕ, (N : ℝ) ≤ b ^ (N : ℝ) := fun N => by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le.trans' le_rfl |> fun h =>
      (show (N : ℝ) ≤ 2 ^ N by exact_mod_cast h).trans (pow_le_pow_left₀ zero_le_two hb2 N)
  have h8 : (8 : ℝ) ≤ b ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hb2 3)
  have hU8 : 8 ≤ D.F.U := h8.trans (hbU 3 (by rw [hC]; linarith))
  have hU : 2 ≤ D.F.U := by linarith
  have hU1 : 1 ≤ D.F.U := by linarith
  have hU0 : 0 < D.F.U := by linarith
  have hsc := hS n S D h
  dsimp only at hsc
  obtain ⟨hV0, -, hvol, htvol, hdata, heig0, heig, -, hp, -, -⟩ := hsc
  rw [← hb] at hvol htvol hdata heig hp
  set κ : ℝ := b ^ CS with hκ
  have hκ1 : 1 ≤ κ := Real.one_le_rpow hb1 hCS0
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  -- the time
  have htlow : D.F.U ^ (2 + Exterior.alp) ≤ D.t := h.le_time
  have ht : 1 ≤ D.t := (Real.one_le_rpow hU1 (by norm_num [Exterior.alp])).trans htlow
  have ht0 : 0 < D.t := zero_lt_one.trans_le ht
  have htU : D.t ≤ 2 * D.F.U ^ 3 := by
    refine h.time_le.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [Exterior.alp])
  -- the geometry
  have hFlevel := h.level.massLevel.level
  have hM : D.F.M.PosDef := ThreeRatio.posDef_M hFlevel
  have hκκ' : κ * b ^ C2 ≤ √D.F.U := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hκ, ← Real.rpow_add hb0, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    exact hbU _ (by rw [hC]; push_cast; linarith)
  have h2κ : 2 * κ ≤ D.F.U := by
    refine (mul_le_mul_of_nonneg_right hb2 hκ0.le).trans ?_
    rw [hκ]
    nth_rw 1 [← Real.rpow_one b]
    rw [← Real.rpow_add hb0]
    exact hbU _ (by rw [hC]; linarith)
  have h8κ : 8 * κ ^ 2 ≤ D.F.U := by
    refine (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)).trans ?_
    rw [hκ, ← Real.rpow_natCast (b ^ CS), ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
    exact hbU _ (by rw [hC]; push_cast; linarith)
  have hnorm : ∀ z, sampleWeight D.χ (D.l • D.W.A) D.x₀ z ≠ 0 →
      ‖intVec z - D.x₀‖ ≤ D.F.U ^ 3 := fun z hz =>
    norm_data_le D hM h.orthonormal h.eigenvector hU hκ0.le hκκ' h2κ
      (fun i hi => (heig i hi).2) (fun z' hz' => h2 n S D h κ hκ0.le z' hz') (hdata z hz)
  have hlow : ∀ i, κ⁻¹ * √D.F.U ≤ D.timeLength * √(D.eig i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (inv_le_one_of_one_le₀ hκ1)).trans
        (le_trans ?_ heig0)
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num [Exterior.alp, Exterior.the])
    · exact (heig i hi).1
  have hZ : ∀ y : Contact 4 n, intVec y.1 ∈ D.region (D.F.U ^ Exterior.tau / 2) →
      y.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau)) := fun y hy =>
    point_mem_region D hM h.orthonormal h.eigenvector hU1 hκ0 hlow h8κ y hy
  have hfin : (Function.support (D.datum : Contact 4 n → ℝ)).Finite :=
    datum_support_finite D hM h.orthonormal h.eigenvector hU0.le
  classical
  obtain ⟨A, hAmem, -⟩ := X10.exists_ballFinset D.x₀ (R := D.F.U ^ 3) (pow_nonneg hU0.le 3)
  set B := A.filter fun z => ‖intVec z - D.x₀‖ ≤ D.F.U ^ 3 with hBdef
  have hB : ∀ z ∈ B, ‖intVec z - D.x₀‖ ≤ D.F.U ^ 3 := fun z hz => (Finset.mem_filter.1 hz).2
  have hweight : ∀ z ∉ B, sampleWeight D.χ (D.l • D.W.A) D.x₀ z = 0 := by
    intro z hz
    by_contra h0
    exact hz (Finset.mem_filter.2 ⟨hAmem z (hnorm z h0), hnorm z h0⟩)
  have ha : ∀ z ∉ B, D.slopes z = 0 := fun z hz => by
    rw [ThinData.slopes, hweight z hz, zero_smul]
  have ha' : ∀ z ∉ B, D.loads z = 0 := fun z hz => by
    rw [ThinData.loads, hweight z hz, zero_smul]
  have hcA0 : 0 ≤ cA := zero_le_one.trans hcA1
  have hcAU : cA ≤ D.F.U ^ 10 / 2 := by
    have h1 : 2 * cA ≤ D.F.U :=
      (Nat.le_ceil _).trans ((hbnat Nc).trans (hbU _ (by rw [hC]; linarith)))
    have h3 : D.F.U ≤ D.F.U ^ 10 := le_self_pow₀ hU1 (by norm_num)
    linarith
  -- the environment
  have hE : D.env.IsEnvironment q.s D.K D.F.U :=
    CompactK12.isEnvironment_side h.level.massLevel D.side
  have hlaw : D.env.law = D.V.law := by
    unfold ThinData.env
    cases D.side <;> rfl
  have hrate : D.env.rateBound = D.κ₀ := by
    unfold ThinData.env
    cases D.side <;> rfl
  have hmass : D.env.mass = D.m := by
    unfold ThinData.env
    cases D.side <;> rfl
  have hreg := SampleRegularity.proof q hq n S D h
  have hsample : ∀ᵐ x ∂D.V.law,
      ENNReal.ofReal ((D.observed x - D.value x) ^ 2) ≤
          ENNReal.ofReal (64 * vecNormSq D.p * D.t⁻¹) *
            (ENNReal.ofReal (1024 * D.F.U ^ 100) * outerCostSum D x +
              ENNReal.ofReal (4 * cA * 4 ^ 30 * (D.F.U ^ 37)⁻¹) * costSum D x) * massSum D x ∧
        ENNReal.ofReal (D.value x ^ 2) ≤ costSum D x * energySum D x := by
    rw [← hlaw]
    filter_upwards [W8.ae_goodSample hE] with x hx
    have hf := hx.field
    have hs := hx.mass
    rw [hrate] at hf
    rw [hmass] at hs
    exact sample_bounds D ht htU hU hf hs hcA0 hcAU
      (fun a c' B' hB' ho r hr => hA n D.F.U D.κ₀ D.t (D.env.field x) (D.env.weights x) (D.m x)
        hf hs ht a c' B' hB' ho r hr) B ha ha' hB hfin hZ
  -- the moments
  have hcost : Measurable (costSum D) :=
    Measurable.tsum fun z => (hreg.2.2.1 z).ennreal_ofReal
  have henergy : Measurable (energySum D) :=
    Measurable.tsum fun z => (hreg.2.2.2 0 z).ennreal_ofReal
  have houter : Measurable (outerCostSum D) := by
    refine Measurable.tsum fun z => ?_
    simp only [nearCost_zero]
    exact (hreg.2.2.1 _).ennreal_ofReal
  have hmassm : Measurable (massSum D) := by
    refine Measurable.tsum fun z => Measurable.const_mul ?_ _
    have h1 := W8.measurable_ofReal_faceSum_mass (E := D.env) hE z
    rwa [hmass] at h1
  have hV : D.testVol⁻¹ ≤ κ ^ 2 := testVol_number hU1 hκ0 htlow htvol hvol
  have hlq : ∀ a δ : ℝ, 1 ≤ a → 0 < δ → ∀ c' : ℝ, prof a δ ≤ c' →
      lqNorm a (costSum D) D.V.law ≤
          ENNReal.ofReal (b ^ c' * D.F.U ^ δ / D.testVol) ∧
        lqNorm a (energySum D) D.V.law ≤
          ENNReal.ofReal (b ^ c' * D.F.U ^ δ * (D.F.U ^ (12 * Exterior.tau) * D.vol)) := by
    intro a δ ha1 hδ c' hc'
    have hfac : lossFactor D.K D.F.U (prof a δ) δ ≤ ENNReal.ofReal (b ^ c' * D.F.U ^ δ) := by
      rw [lossFactor, ← hb]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hmono hc') (Real.rpow_nonneg hU0.le _))
    have h0 : 0 ≤ b ^ c' * D.F.U ^ δ :=
      mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hU0.le _)
    obtain ⟨h1, h3⟩ := hP n S D h
    constructor
    · refine (h1 a δ ha1 hδ).trans ((mul_le_mul_left hfac _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul h0, div_eq_mul_inv]
    · refine (h3 a δ ha1 hδ).trans ((mul_le_mul_left hfac _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul h0]
  refine ⟨?_, hreg.1.aestronglyMeasurable, ?_, ?_⟩
  · obtain ⟨lo, hlo⟩ := B.bddBelow
    obtain ⟨hi, hhi⟩ := B.bddAbove
    have h1 := LongRecord.measurable_observe hE D.F.U D.p D.t (.flux D.slopes D.loads) lo hi
      (fun z hz => by
        have h3 : z ∉ B := fun h4 => hz ⟨hlo h4, hhi h4⟩
        exact ⟨ha z h3, ha' z h3⟩)
    rw [← hlaw]
    exact h1.aestronglyMeasurable
  · -- the difference
    have hYsq : ∫⁻ x, massSum D x ^ 2 ∂D.V.law ≤ (cl * ENNReal.ofReal (b ^ cm)) ^ 2 := by
      have h1 := hm n S D.env D.K D.F.U hK.le hE
        (fun z => ENNReal.ofReal ((rhoAt D.x₀ z ^ 8)⁻¹))
      rw [hmass, hlaw, ← hb] at h1
      refine h1.trans ?_
      rw [mul_pow]
      refine mul_le_mul' (pow_le_pow_left' (hlat D.x₀) 2) ?_
      exact le_self_pow₀ (ENNReal.one_le_ofReal.2 (Real.one_le_rpow hb1 hcm0)) two_ne_zero
    set aN : ℝ := b ^ CF * D.F.U ^ (-200 : ℝ) / D.testVol with haN
    set aS : ℝ := b ^ c2 * D.F.U ^ (1 : ℝ) / D.testVol with haS
    have hNsq : ∫⁻ x, outerCostSum D x ^ 2 ∂D.V.law ≤ ENNReal.ofReal aN ^ 2 := by
      refine lintegral_pow_le_of_lqNorm two_ne_zero ?_
      exact (hF n S D h (hbU _ (by rw [hC]; linarith))).1
    have hSsq : ∫⁻ x, costSum D x ^ 2 ∂D.V.law ≤ ENNReal.ofReal aS ^ 2 :=
      lintegral_pow_le_of_lqNorm two_ne_zero
        (hlq 2 1 (by norm_num) one_pos c2 (le_max_left _ _)).1
    set K0 : ℝ := 64 * (κ * D.F.U) with hK0
    set a1 : ℝ := 1024 * D.F.U ^ 100 with ha1
    set a2 : ℝ := 4 * cA * 4 ^ 30 * (D.F.U ^ 37)⁻¹ with ha2
    have hK00 : 0 ≤ K0 := by positivity
    have ha10 : 0 ≤ a1 := by positivity
    have ha20 : 0 ≤ a2 := by positivity
    have haN0 : 0 ≤ aN := div_nonneg
      (mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hU0.le _)) hV0.le
    have haS0 : 0 ≤ aS := div_nonneg
      (mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hU0.le _)) hV0.le
    have hp0 : 0 ≤ vecNormSq D.p := by
      rw [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (D.p i)
    have hpt : 64 * vecNormSq D.p * D.t⁻¹ ≤ K0 := by
      rw [hK0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (mul_le_of_le_one_right hp0 (inv_le_one_of_one_le₀ ht)).trans hp
    have hae : ∀ᵐ x ∂D.V.law, ENNReal.ofReal ((D.observed x - D.value x) ^ 2) ≤
        ENNReal.ofReal K0 * (ENNReal.ofReal a1 * (outerCostSum D x * massSum D x) +
          ENNReal.ofReal a2 * (costSum D x * massSum D x)) := by
      filter_upwards [hsample] with x hx
      refine hx.1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal hpt) (le_of_eq ?_)
      ring
    refine (lintegral_mono_ae hae).trans ?_
    have hm1 : Measurable fun x => outerCostSum D x * massSum D x := houter.mul hmassm
    have hm2 : Measurable fun x => costSum D x * massSum D x := hcost.mul hmassm
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left (hm1.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 := lintegral_mul_le_of_sq houter.aemeasurable hmassm.aemeasurable hNsq hYsq
    have h3 := lintegral_mul_le_of_sq hcost.aemeasurable hmassm.aemeasurable hSsq hYsq
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h3 _))
      _).trans ?_
    have hcl' : cl = ENNReal.ofReal cl.toReal := (ENNReal.ofReal_toReal hcl).symm
    set l : ℝ := cl.toReal with hl
    have hl0 : 0 ≤ l := ENNReal.toReal_nonneg
    have hcm' : 0 ≤ b ^ cm := Real.rpow_nonneg hb0.le _
    rw [hcl', ← ENNReal.ofReal_mul hl0, ← ENNReal.ofReal_mul haN0, ← ENNReal.ofReal_mul haS0,
      ← ENNReal.ofReal_mul ha10, ← ENNReal.ofReal_mul ha20,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK00]
    refine ENNReal.ofReal_le_ofReal ?_
    exact diff_number hb0 hb1 hU1 hcA0 hl0 hV0 hκ hCF0 hc20 hV
      ((Nat.le_ceil _).trans (hbnat N0)) (by rw [hC]; linarith)
  · -- the cut-off
    set M : ℝ := D.F.U ^ (3 * Exterior.alp) with hMdef
    have hM0 : 0 < M := Real.rpow_pos_of_pos hU0 _
    have h2Q : 2 * Q ≠ 0 := by omega
    have h2Q1 : (1 : ℝ) ≤ ((2 * Q : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h2Q
    have htau : 0 < Exterior.tau := by norm_num [Exterior.tau, Exterior.alp]
    obtain ⟨hS1, hE1⟩ := hlq _ _ h2Q1 htau cS (le_max_left _ _)
    set bS : ℝ := b ^ cS * D.F.U ^ Exterior.tau / D.testVol with hbS
    set bE : ℝ := b ^ cS * D.F.U ^ Exterior.tau * (D.F.U ^ (12 * Exterior.tau) * D.vol) with hbE
    have hvol0 : 0 ≤ D.vol := by
      have h1 := htlow.trans htvol
      have h3 : 0 < D.F.U ^ (2 + Exterior.alp) := Real.rpow_pos_of_pos hU0 _
      refine le_of_lt (pos_of_mul_pos_right (h3.trans_le h1) ?_)
      exact mul_nonneg hκ0.le (Real.rpow_nonneg hU0.le _)
    have hbS0 : 0 ≤ bS := div_nonneg
      (mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hU0.le _)) hV0.le
    have hbE0 : 0 ≤ bE := mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hb0.le _) (Real.rpow_nonneg hU0.le _))
      (mul_nonneg (Real.rpow_nonneg hU0.le _) hvol0)
    have hpowsq : ∀ (Z : Sample 4 S → ℝ≥0∞) (b' : ℝ≥0∞),
        lqNorm ((2 * Q : ℕ) : ℝ) Z D.V.law ≤ b' →
        ∫⁻ x, (Z x ^ Q) ^ 2 ∂D.V.law ≤ (b' ^ Q) ^ 2 := by
      intro Z b' hZb
      simp only [← pow_mul, mul_comm Q 2]
      exact lintegral_pow_le_of_lqNorm h2Q hZb
    set K1 : ℝ := M ^ 2 / M ^ (2 * Q) with hK1
    have hK10 : 0 ≤ K1 := by positivity
    have hae : ∀ᵐ x ∂D.V.law,
        ENNReal.ofReal ((D.value x - Exterior.clip M (D.value x)) ^ 2) ≤
          ENNReal.ofReal K1 * (costSum D x ^ Q * energySum D x ^ Q) := by
      filter_upwards [hsample] with x hx
      refine (ENNReal.ofReal_le_ofReal (sq_sub_clip_le hM0 hQ0)).trans ?_
      rw [← hK1, ENNReal.ofReal_mul hK10, ENNReal.ofReal_pow (sq_nonneg _), ← mul_pow]
      exact mul_le_mul_right (pow_le_pow_left' hx.2 Q) _
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 := lintegral_mul_le_of_sq (hcost.pow_const Q).aemeasurable
      (henergy.pow_const Q).aemeasurable (hpowsq _ _ hS1) (hpowsq _ _ hE1)
    refine (mul_le_mul_right h1 _).trans ?_
    rw [← ENNReal.ofReal_pow hbS0, ← ENNReal.ofReal_pow hbE0,
      ← ENNReal.ofReal_mul (pow_nonneg hbS0 _), ← ENNReal.ofReal_mul hK10, ← mul_pow]
    refine ENNReal.ofReal_le_ofReal ?_
    exact clip_number hb0 hb1 hU1 hκ hQ hV0 hvol0 hvol (by rw [hC]; linarith)

/-- The datum observation. -/
theorem DatumObservation.proof : DatumObservation.Stmt :=
  DatumObservation.proof_of FarCosts.proof

end HDHC
