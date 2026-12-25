module

public import HDHC.Proofs.Compact.LocalMeasurement
public import HDHC.Proofs.Exterior.FarCosts.Cell
public import HDHC.Proofs.Exterior.FarSum
public import HDHC.Proofs.Exterior.GoodPhase
public import HDHC.Proofs.Exterior.MaxWeightMoments.BallFinset
public import HDHC.Proofs.Exterior.SampleRegularity
public import HDHC.Proofs.Exterior.ThinScales
public import HDHC.Statements.Exterior.FarCosts

/-!
# The costs and energies far from the data

Lemma E42, part 2, and the decay lemma. The sums over the cells beyond the distance `(2K)^C₀ U^5`
are bounded by the decay of the walk. The costs of the remaining cells outside `x₀ + ½ U^τ 𝓑` are at
most `(2K)^C U^20` many, and each of them is bounded by the local measurement in nested boxes which
miss the data.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- `FarCosts.Stmt` from the bound of the costs of one cell far from the data and at a distance at
most `(2K)^C₀ U^5` from the centre. -/
theorem FarCosts.proof_of
    (hcell : ∀ q : ThinConst, q.IsValid → ∀ (ρ : ℕ) (w a j C₀ : ℝ), 0 ≤ w → 1 ≤ a → 0 ≤ j →
      0 ≤ C₀ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
          IsThinSetting q D → (2 * D.K) ^ C ≤ D.F.U →
          ∀ z : Fin 4 → ℤ, ‖intVec z - D.x₀‖ ≤ (2 * D.K) ^ C₀ * D.F.U ^ (5 : ℝ) →
            intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2) →
            lqNorm a (fun x => D.nearCost ρ w x z) D.V.law ≤
              ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-j) / D.testVol)) :
    FarCosts.Stmt := by
  classical
  intro q hq ρ w a j hw ha hj
  obtain ⟨C₀, CF, hC₀0, hCF0, hfar⟩ := ExtE.exists_farSum_le ThinScales.proof q hq ρ
    (w := w) (a := 0) (s := a) (j := j) hw le_rfl ha hj
  obtain ⟨C₁, hC₁0, hnear⟩ := hcell q hq ρ w a (j + 20) C₀ hw ha (by linarith) hC₀0
  obtain ⟨CT, -, hsc⟩ := ThinScales.proof q hq
  set C : ℝ := C₁ + CF + 5 * C₀ + 8 with hC
  refine ⟨C, by rw [hC]; linarith, fun n S _ _ D h hU => ?_⟩
  have hU1 : 1 ≤ D.F.U := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := zero_lt_one.trans_le hU1
  have hK := h.one_lt
  have hκ2 : (2 : ℝ) ≤ 2 * D.K := by linarith
  have hκ1 : (1 : ℝ) ≤ 2 * D.K := by linarith
  have hκ0 : (0 : ℝ) < 2 * D.K := by linarith
  have hV : 0 < D.testVol := (hsc n S D h).1
  have hmono : ∀ {x : ℝ}, x ≤ C → (2 * D.K) ^ x ≤ (2 * D.K) ^ C := fun hx =>
    Real.rpow_le_rpow_of_exponent_le hκ1 hx
  set r₁ : ℝ := (2 * D.K) ^ C₀ * D.F.U ^ (5 : ℝ) with hr₁
  -- measurability
  have hcm : ∀ z, Measurable fun x => D.cost x z := (SampleRegularity.proof q hq n S D h).2.2.1
  have hem : ∀ k z, Measurable fun x => D.energy k x z :=
    (SampleRegularity.proof q hq n S D h).2.2.2
  have hwm := h.level.massLevel.cellEnv.measurable_weight
  have hfm : ∀ z, Measurable fun x => D.nearCost ρ w x z := fun z =>
    ((ThinData.measurable_boxWeight (D := D) hwm ρ z).pow_const w).mul
      (Finset.measurable_sum _ fun z' _ => (hcm z').ennreal_ofReal)
  constructor
  · -- the costs
    obtain ⟨A, hA, hcard⟩ := X10.exists_ballFinset D.x₀ (R := r₁)
      (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg hU0.le _))
    set B := A.filter fun z => intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2) ∧
      ‖intVec z - D.x₀‖ ≤ r₁ with hB
    have hsplit : ∀ x,
        (∑' z : {z // intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2)}, D.nearCost ρ w x z) ≤
          ∑ z ∈ B, D.nearCost ρ w x z + ∑' z : ↥((D.ball r₁)ᶜ), D.nearCost ρ w x z := by
      intro x
      rw [sum_eq_tsum_indicator (fun z => D.nearCost ρ w x z) B,
        tsum_subtype ((D.ball r₁)ᶜ) (fun z => D.nearCost ρ w x z), ← ENNReal.tsum_add]
      refine le_trans (le_of_eq (tsum_subtype
        {z | intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2)} (fun z => D.nearCost ρ w x z)))
        (ENNReal.tsum_le_tsum fun z => ?_)
      by_cases hP : intVec z ∈ D.region (D.F.U ^ Exterior.tau / 2)
      · rw [Set.indicator_of_notMem (show z ∉ {z | intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2)}
          from fun hn => hn hP)]
        exact zero_le
      have hP' : z ∈ {z | intVec z ∉ D.region (D.F.U ^ Exterior.tau / 2)} := hP
      rw [Set.indicator_of_mem hP']
      by_cases hr : ‖intVec z - D.x₀‖ ≤ r₁
      · have hzB : z ∈ (B : Set (Fin 4 → ℤ)) :=
          Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hA z hr, hP, hr⟩)
        rw [Set.indicator_of_mem hzB]
        exact le_self_add
      · have hzc : z ∈ (D.ball r₁)ᶜ := hr
        rw [Set.indicator_of_mem hzc]
        exact le_add_self
    have hnearB : ∀ z ∈ B, lqNorm a (fun x => D.nearCost ρ w x z) D.V.law ≤
        ENNReal.ofReal ((2 * D.K) ^ C₁ * D.F.U ^ (-(j + 20)) / D.testVol) := by
      intro z hz
      obtain ⟨-, hz1, hz2⟩ := Finset.mem_filter.1 hz
      exact hnear n S D h ((hmono (by rw [hC]; linarith)).trans hU) z hz2 hz1
    have hFar := (hfar n S D h r₁ le_rfl).1
    simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hFar
    have hm1 : Measurable fun x => ∑ z ∈ B, D.nearCost ρ w x z :=
      Finset.measurable_sum _ fun z _ => hfm z
    have hm2 : Measurable fun x => ∑' z : ↥((D.ball r₁)ᶜ), D.nearCost ρ w x z :=
      Measurable.tsum fun z => hfm z
    refine (LocalMin.lqNorm_mono_ae (zero_le_one.trans ha)
      (Filter.Eventually.of_forall hsplit)).trans ?_
    refine (ENNReal.lintegral_Lp_add_le hm1.aemeasurable hm2.aemeasurable ha).trans ?_
    change lqNorm a (fun x => ∑ z ∈ B, D.nearCost ρ w x z) D.V.law +
      lqNorm a (fun x => ∑' z : ↥((D.ball r₁)ᶜ), D.nearCost ρ w x z) D.V.law ≤ _
    refine (add_le_add ((LocalMin.lqNorm_sum_le ha B fun z _ => hfm z).trans
      ((Finset.sum_le_card_nsmul _ _ _ hnearB).trans_eq (nsmul_eq_mul _ _))) hFar).trans ?_
    set V := D.testVol with hVdef
    set P := (2 * D.K) ^ C₁ * D.F.U ^ (-(j + 20)) / V with hPdef
    have hP0 : 0 ≤ P := div_nonneg (mul_nonneg (Real.rpow_nonneg hκ0.le _)
      (Real.rpow_nonneg hU0.le _)) hV.le
    have hQ0 : 0 ≤ (2 * D.K) ^ CF * D.F.U ^ (-j) * min 1 V⁻¹ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ0.le _) (Real.rpow_nonneg hU0.le _))
        (le_min zero_le_one (inv_nonneg.2 hV.le))
    rw [← ENNReal.ofReal_natCast B.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hP0) hQ0]
    refine ENNReal.ofReal_le_ofReal ?_
    -- the number of the cells
    have hr₁1 : 1 ≤ r₁ := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hκ1 hC₀0)
      (Real.one_le_rpow hU1 (by norm_num))
    have hBc : (B.card : ℝ) ≤ 81 * ((2 * D.K) ^ (C₀ * 4) * D.F.U ^ (20 : ℝ)) := by
      have h1 : (B.card : ℝ) ≤ (2 * r₁ + 1) ^ 4 :=
        (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hcard
      have h2 : (2 * r₁ + 1) ^ 4 ≤ (3 * r₁) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      have h3 : r₁ ^ 4 = (2 * D.K) ^ (C₀ * 4) * D.F.U ^ (20 : ℝ) := by
        rw [hr₁, mul_pow, ← Real.rpow_mul_natCast hκ0.le, ← Real.rpow_mul_natCast hU0.le]
        norm_num
      refine h1.trans (h2.trans_eq ?_)
      rw [mul_pow, h3]
      norm_num
    set R : ℝ := D.F.U ^ (-j) / V with hR
    have hR0 : 0 ≤ R := div_nonneg (Real.rpow_nonneg hU0.le _) hV.le
    set E : ℝ := C₁ + CF + 4 * C₀ with hE
    have hmonoE : ∀ {x : ℝ}, x ≤ E → (2 * D.K) ^ x ≤ (2 * D.K) ^ E := fun hx =>
      Real.rpow_le_rpow_of_exponent_le hκ1 hx
    have h1 : (B.card : ℝ) * P ≤ 81 * ((2 * D.K) ^ E * R) := by
      refine (mul_le_mul_of_nonneg_right hBc hP0).trans ?_
      have e : 81 * ((2 * D.K) ^ (C₀ * 4) * D.F.U ^ (20 : ℝ)) * P =
          81 * ((2 * D.K) ^ (C₀ * 4 + C₁) * R) := by
        have e1 : D.F.U ^ (20 : ℝ) * D.F.U ^ (-(j + 20)) = D.F.U ^ (-j) := by
          rw [← Real.rpow_add hU0]
          congr 1
          ring
        rw [hPdef, hR, Real.rpow_add hκ0, ← e1]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hmonoE (by rw [hE]; linarith)) hR0) (by norm_num)
    have h2 : (2 * D.K) ^ CF * D.F.U ^ (-j) * min 1 V⁻¹ ≤ (2 * D.K) ^ E * R := by
      rw [hR, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul (hmonoE (by rw [hE]; linarith))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hU0.le _))
        (mul_nonneg (Real.rpow_nonneg hU0.le _) (le_min zero_le_one (inv_nonneg.2 hV.le)))
        (Real.rpow_nonneg hκ0.le _)
    have h82 : (82 : ℝ) ≤ (2 * D.K) ^ (7 : ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow zero_le_two hκ2 (by norm_num))
      norm_num
    have h3 : 82 * (2 * D.K) ^ E ≤ (2 * D.K) ^ C := by
      refine (mul_le_mul_of_nonneg_right h82 (Real.rpow_nonneg hκ0.le _)).trans ?_
      rw [← Real.rpow_add hκ0]
      exact hmono (by rw [hC, hE]; linarith)
    have h4 := mul_le_mul_of_nonneg_right h3 hR0
    rw [mul_div_assoc, ← hR]
    linarith
  · -- the energies
    have hr₁le : r₁ ≤ D.F.U ^ 10 := by
      have h1 : (2 * D.K) ^ C₀ ≤ D.F.U ^ (5 : ℝ) :=
        ((hmono (by rw [hC]; linarith)).trans hU).trans
          (Real.self_le_rpow_of_one_le hU1 (by norm_num))
      refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hU0.le _)).trans_eq ?_
      rw [← Real.rpow_add hU0, ← Real.rpow_natCast D.F.U 10]
      norm_num
    have hFar := (hfar n S D h (D.F.U ^ 10) hr₁le).2
    simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hFar
    refine le_trans hFar (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (hmono (by rw [hC]; linarith)) (Real.rpow_nonneg hU0.le _)

/-- The costs and energies far from the data. -/
theorem FarCosts.proof : FarCosts.Stmt :=
  FarCosts.proof_of fun q hq ρ _ _ _ _ hw ha hj hC₀ =>
    ExtE.exists_farCell_le ThinScales.proof LocalMeasurement.proof q hq ρ hw ha hj hC₀

end HDHC
