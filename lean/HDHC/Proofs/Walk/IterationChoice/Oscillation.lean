module

public import HDHC.Statements.Walk.IsotropicOscillation
public import HDHC.Proofs.Walk.IterationChoice.Data
public import HDHC.Proofs.Walk.IterationChoice.Facts

/-!
# The oscillation of the increments on a box

Helpers for `IterationChoice.Stmt`: for `v_j` and every cell `z` of the box of radius `l`, `E
Σ_{P_z} m |v_j - b|² ≤ (2K)^c T_j^δ l² U M 2^{-σ j} N_J²`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W9

/-- (6.18)-osc for a datum at the time `t`, on the cells of a box of radius `l ≤ 2t`. -/
theorem datum_osc (hosc : IsotropicOscillation.Stmt) (d : ℕ) (s : WalkConst) (ca cq δ : ℝ)
    (hd1 : 1 ≤ d) (hδ0 : 0 < δ) : ∃ co : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U → ∀ (p : Vec d)
      (t m2 : ℝ) (N2 : ℝ≥0∞) (v F : Sample d S → Contact d n → ℝ),
      OscDatum E p K cq t m2 N2 v F → (∀ y, Measurable fun x => v x y) → U ≤ t → t⁻¹ ≤ m2 →
      ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ ca * U) * N2 →
      ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ 2 * t → ∀ z ∈ latticeBox l 0,
        ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
            E.mass x y * (v x y - areaMean (cellVolt (v x) 0)) ^ 2) ∂E.law ≤
          lossFactor K t co δ * ENNReal.ofReal (48 * (l : ℝ) ^ 2 * U * m2) * N2 := by
  set b₂ : ℝ := max (cq + ca + 8) 3 with hb₂
  have hb₂1 : 1 ≤ b₂ := le_trans (by norm_num) (le_max_right _ _)
  obtain ⟨co, hosc⟩ := hosc d s b₂ δ 1 hd1 hb₂1 hδ0 one_pos
  refine ⟨co, ?_⟩
  intro n S _ _ E K U hK hU hE hadm p t m2 N2 v F hF hvm hUt hm21 hp2 l hl1 hlT
  obtain ⟨hFm, hvs, hFs, heq, hD, hF2, hlq⟩ := hF
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have ht1 : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := by linarith
  have hMs : 0 ≤ m2 := (inv_nonneg.2 ht0.le).trans hm21
  have hp0 : 0 ≤ vecNormSq p := by
    rw [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  set b : Sample d S → ℝ := fun x => areaMean (cellVolt (v x) 0) with hb
  have hbig : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
      lqNorm 2 (fun x => ENNReal.ofReal (faceSum 0 fun y => E.mass x y * F x y ^ 2)) E.law ≤
        ENNReal.ofReal ((2 * K * t) ^ b₂) * N2 := by
    refine hlq.trans ?_
    have h1 : (2 * K) ^ cq * t ^ 2 * vecNormSq p = ((2 * K) ^ cq * t ^ 2) * vecNormSq p :=
      rfl
    rw [h1, ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right (mul_le_mul_right hp2 _) _).trans ?_
    rw [← ENNReal.ofReal_ofNat 4, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h4 : (4 : ℝ) ≤ (2 * K) ^ (8 : ℝ) :=
      le_trans (by norm_num) (Real.rpow_le_rpow (by norm_num) h2K (by norm_num : (0 : ℝ) ≤ 8))
    have h5 : t ^ 2 * U ≤ t ^ (3 : ℕ) := by
      rw [pow_succ t 2]
      exact mul_le_mul_of_nonneg_left hUt (sq_nonneg _)
    have h6 : (2 * K) ^ (cq + ca + 8) ≤ (2 * K) ^ b₂ :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
    have h7 : t ^ (3 : ℕ) ≤ t ^ b₂ := by
      rw [← Real.rpow_natCast t 3]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by exact_mod_cast le_max_right _ (3 : ℝ))
    calc 4 * ((2 * K) ^ cq * t ^ 2) * ((2 * K) ^ ca * U)
        = (4 * (2 * K) ^ cq * (2 * K) ^ ca) * (t ^ 2 * U) := by ring
      _ ≤ ((2 * K) ^ (8 : ℝ) * (2 * K) ^ cq * (2 * K) ^ ca) * t ^ (3 : ℕ) := by
          refine mul_le_mul ?_ h5 (mul_nonneg (sq_nonneg _) hU0.le) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
      _ = (2 * K) ^ (cq + ca + 8) * t ^ (3 : ℕ) := by
          rw [Real.rpow_add h2K0, Real.rpow_add h2K0]
          ring
      _ ≤ (2 * K) ^ b₂ * t ^ b₂ :=
          mul_le_mul h6 h7 (by positivity) (by positivity)
      _ = (2 * K * t) ^ b₂ := (Real.mul_rpow h2K0.le ht0.le).symm
  intro z hz
  have hzl := latticeSize_le_of_mem hz
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hzr : (latticeSize z : ℝ) ≤ l := by exact_mod_cast hzl
  have hzT : (latticeSize z : ℝ) ≤ (2 * K * t) ^ b₂ := by
    have h1 : (latticeSize z : ℝ) ≤ 2 * K * t :=
      hzr.trans (hlT.trans (by nlinarith))
    refine h1.trans ?_
    conv_lhs => rw [← Real.rpow_one (2 * K * t)]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) hb₂1
  have h := hosc n S E K U hK hU hE hadm t N2 v F hUt hvm hFm hvs hFs heq hbig z hzT
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  set w : ℝ := 1 + latticeSize z with hw
  have hw1 : 1 ≤ w := by
    have : (0 : ℝ) ≤ latticeSize z := Nat.cast_nonneg _
    rw [hw]; linarith
  have hwl : w ≤ 2 * l := by rw [hw]; linarith
  have hN : 0 ≤ w ^ 2 := sq_nonneg _
  have htq : t ^ (-(1 : ℝ)) = t⁻¹ := Real.rpow_neg_one t
  have h10 : 0 ≤ 10 * m2 := by linarith
  refine (add_le_add (add_le_add (mul_le_mul_right hD _) hF2) le_rfl).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hN hU0.le), ← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hN hU0.le) hMs) h10, htq,
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (mul_nonneg hN hU0.le) hMs) h10)
      (mul_nonneg hN (inv_nonneg.2 ht0.le))]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h1 : w ^ 2 ≤ 4 * (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ w) hwl 2
    nlinarith
  have h2 : 1 ≤ w ^ 2 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hw1) hU
  have h3 : w ^ 2 * t⁻¹ ≤ w ^ 2 * U * m2 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hm21.trans ?_) hN
    exact le_mul_of_one_le_left hMs hU
  have h4 : m2 ≤ w ^ 2 * U * m2 := le_mul_of_one_le_left hMs h2
  have h5 : w ^ 2 * U * m2 ≤ 4 * (l : ℝ) ^ 2 * U * m2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hU0.le) hMs
  linear_combination h3 + 10 * h4 + 12 * h5

/-- The bound `O` of (OSC), before the division by `T_j`. -/
theorem increment_osc (hosc : IsotropicOscillation.Stmt) (d : ℕ) (s : WalkConst) (ca cq δ : ℝ)
    (hd1 : 1 ≤ d) (hδ0 : 0 < δ) : ∃ cO : ℝ, 0 ≤ cO ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U → ∀ (p : Vec d),
      MassiveFacts E p K U ca cq → ∀ T₀ : ℝ, 1 ≤ T₀ → U ≤ T₀ → ∀ (j J : ℕ), j ≤ J →
      ∀ M σ : ℝ, 1 ≤ M → 0 ≤ σ → σ ≤ 1 →
      (∀ j' ≤ J, E.corrLevel p T₀ j' ≤
        ENNReal.ofReal (M * 2 ^ (-(σ * j'))) * E.energyMax p T₀ J) →
      (∀ j', 1 ≤ j' → E.meanEnergy (E.increment p T₀ j') ≤ E.corrLevel p T₀ j' / 8) →
      ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ 2 * dyadicTime T₀ j →
        ∃ b : Sample d S → ℝ, Measurable b ∧ MemLp b 2 E.law ∧
          ∀ z ∈ latticeBox l 0, ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
              E.mass x y * (E.increment p T₀ j x y - b x) ^ 2) ∂E.law ≤
            ENNReal.ofReal ((2 * K) ^ cO * dyadicTime T₀ j ^ δ *
              ((l : ℝ) ^ 2 * U * (M * 2 ^ (-(σ * j))))) * E.energyMax p T₀ J := by
  obtain ⟨cm, hcm0, hcm⟩ := lintegral_faceMass_le d s
  obtain ⟨co, hosc⟩ := datum_osc hosc d s ca cq δ hd1 hδ0
  set c₃ : ℝ := max (max co (cm + ca)) 0 with hc₃
  set cO : ℝ := c₃ + (96 + 8 * d) with hcO
  have hcO0 : 0 ≤ cO := by
    have := le_max_right (max co (cm + ca)) 0
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    rw [hcO, hc₃]; linarith
  refine ⟨cO, hcO0, ?_⟩
  intro n S _ _ E K U hK hU hE hadm p hf T₀ hT1 hUT j J hj M σ hM hσ0 hσ1 hx hDinc l hl1 hlT
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have htj : ∀ j, T₀ ≤ dyadicTime T₀ j := fun j =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have htj0 : ∀ j, 0 < dyadicTime T₀ j := fun j => by linarith [htj j]
  set t := dyadicTime T₀ j with htdef
  have ht1 : 1 ≤ t := hT1.trans (htj j)
  have hUt : U ≤ t := hUT.trans (htj j)
  have ht0 : 0 < t := by linarith
  set N2 := E.energyMax p T₀ J with hN2def
  have hsl : ∀ j' ≤ J, E.slopeEnergy p (dyadicTime T₀ j') ≤ N2 := fun j' hj' =>
    Finset.le_sup (f := fun j => E.slopeEnergy p (dyadicTime T₀ j))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj'))
  have hsl0 : E.slopeEnergy p T₀ ≤ N2 := by
    have h := hsl 0 (Nat.zero_le _)
    rwa [show dyadicTime T₀ 0 = T₀ by simp [dyadicTime]] at h
  have hp2 : ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ ca * U) * N2 :=
    (hf.slope T₀ hT1).trans (mul_le_mul_right hsl0 _)
  have hp0 : 0 ≤ vecNormSq p := by
    rw [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  have hmassm := mass_nonneg_ae hE
  set m2 : ℝ := M * 2 ^ (-(σ * j)) with hm2
  have hMs : 0 ≤ m2 := mul_nonneg (by linarith) (by positivity)
  set v : Sample d S → Contact d n → ℝ :=
    if j = 0 then E.volt p T₀ else E.increment p T₀ j with hv
  set b : Sample d S → ℝ := fun x => areaMean (cellVolt (v x) 0) with hb
  have hvm : ∀ y, Measurable fun x => v x y := by
    intro y
    by_cases h : j = 0
    · simp only [hv, ite_eq_left h]
      exact hf.measurable_volt hT1 y
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      simp only [hv, ite_eq_right h]
      exact (hf.meas _ (hT1.trans (htj _)) y).sub (hf.meas _ (hT1.trans (htj _)) y)
  have hincm : ∀ y, Measurable fun x => E.increment p T₀ j x y := by
    intro y
    cases j with
    | zero => exact hf.meas T₀ hT1 y
    | succ j => exact (hf.meas _ (hT1.trans (htj _)) y).sub (hf.meas _ (hT1.trans (htj _)) y)
  have hbm : Measurable b := by
    simp only [hb, areaMean, cellVolt]
    exact (Finset.measurable_sum _ fun c _ => (hvm _).const_smul (contactArea d n)).const_smul
      (2 * (d : ℝ))⁻¹
  have hvb : ∃ bound, ∀ᵐ x ∂E.law, ∀ a : Terminal d n, ‖cellVolt (v x) 0 a‖ ≤ bound := by
    by_cases h : j = 0
    · obtain ⟨c0, hc0⟩ := hf.bdd T₀ hT1
      refine ⟨c0 + ∑ a : Terminal d n, |vecDot p (glue 0 a).point|, ?_⟩
      filter_upwards [hc0] with x hx a
      have h1 : cellVolt (v x) 0 a =
          E.corr p T₀ x (glue 0 a) + vecDot p (glue 0 a).point := by
        simp only [hv, ite_eq_left h, cellVolt, WalkEnv.corr, sub_add_cancel]
      rw [h1, Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (add_le_add (hx _)
        (Finset.single_le_sum (f := fun a : Terminal d n => |vecDot p (glue 0 a).point|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      obtain ⟨c1, hc1⟩ := hf.bdd _ (hT1.trans (htj (j' + 1)))
      obtain ⟨c2, hc2⟩ := hf.bdd _ (hT1.trans (htj j'))
      refine ⟨c1 + c2, ?_⟩
      filter_upwards [hc1, hc2] with x h1 h2 a
      simp only [hv, ite_eq_right h, cellVolt, WalkEnv.increment, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (h1 _) (h2 _))
  have hbmem : MemLp b 2 E.law := by
    have := hE.isProbabilityMeasure
    obtain ⟨bound, hbound⟩ := hvb
    refine MemLp.of_bound hbm.aestronglyMeasurable bound ?_
    filter_upwards [hbound] with x hx
    exact norm_areaMean_le_of_le hd1 hx
  refine ⟨b, hbm, hbmem, ?_⟩
  have hdata : ∃ F, OscDatum E p K cq t m2 N2 v F := by
    by_cases h : j = 0
    · have htT : t = T₀ := by simp [htdef, h, dyadicTime]
      have hm21 : 1 ≤ m2 := by
        rw [hm2, h]
        simpa using hM
      simp only [hv, ite_eq_left h, htT]
      exact oscDatum_first hE hf hT1 hm21 hsl0
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      have hm2' : M * 2 ^ (-(σ * j')) ≤ 2 * m2 := by
        have h1 : (2 : ℝ) ^ (-(σ * j')) ≤ 2 * 2 ^ (-(σ * (j' + 1 : ℕ))) := by
          conv_rhs => arg 1; rw [← Real.rpow_one 2]
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast
          linarith
        rw [hm2]
        exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (by ring)
      simp only [hv, ite_eq_right h]
      exact oscDatum_increment hK hE hf hT1 j' hMs
        (mul_nonneg (by linarith) (by positivity)) hm2' (hx _ hj) (hx _ (by omega))
        (hDinc _ (by omega))
  obtain ⟨F, hF⟩ := hdata
  have hm21 : t⁻¹ ≤ m2 := by
    have h1 : t⁻¹ ≤ (2 ^ j : ℝ)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      rw [htdef, dyadicTime]
      exact le_mul_of_one_le_right (by positivity) hT1
    have h2 : (2 ^ j : ℝ)⁻¹ ≤ 2 ^ (-(σ * j)) := by
      rw [← Real.rpow_natCast 2 j, ← Real.rpow_neg zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _) hσ1))
    exact h1.trans (h2.trans (le_mul_of_one_le_left (by positivity) hM))
  have hcell := hosc n S E K U hK hU hE hadm p t m2 N2 v F hF hvm hUt hm21 hp2 l hl1 hlT
  intro z hz
  set Y : ℝ := (l : ℝ) ^ 2 * U * m2 with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg (sq_nonneg _) hU0.le) hMs
  have hco : co ≤ c₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hcma : cm + ca ≤ c₃ := (le_max_right _ _).trans (le_max_left _ _)
  have htδ : 1 ≤ t ^ δ := Real.one_le_rpow ht1 hδ0.le
  have hQ : (2 * K) ^ co ≤ (2 * K) ^ c₃ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hco
  have hQ' : (2 * K) ^ (cm + ca) ≤ (2 * K) ^ c₃ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hcma
  have hfin : 96 * ((2 * K) ^ co * t ^ δ) + 8 * d * (2 * K) ^ (cm + ca) ≤
      (2 * K) ^ cO * t ^ δ := by
    have h1 : (96 + 8 * d : ℝ) ≤ (2 * K) ^ (96 + 8 * d : ℝ) :=
      le_rpow_self_of_two_le h2K (by positivity)
    have h2 : 96 * ((2 * K) ^ co * t ^ δ) + 8 * d * (2 * K) ^ (cm + ca) ≤
        (96 + 8 * d) * ((2 * K) ^ c₃ * t ^ δ) := by
      have h3 : (2 * K) ^ (cm + ca) ≤ (2 * K) ^ c₃ * t ^ δ :=
        hQ'.trans (le_mul_of_one_le_right (by positivity) htδ)
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * d)
      have h5 := mul_le_mul_of_nonneg_right hQ (by positivity : (0 : ℝ) ≤ t ^ δ)
      linear_combination h4 + 96 * h5
    refine h2.trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_)
    rw [hcO, add_comm c₃, Real.rpow_add h2K0 (96 + 8 * (d : ℝ)) c₃, mul_assoc]
  have h48 : lossFactor K t co δ * ENNReal.ofReal (48 * (l : ℝ) ^ 2 * U * m2) =
      ENNReal.ofReal (48 * ((2 * K) ^ co * t ^ δ) * Y) := by
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), hY]
    ring_nf
  have hc := hcell z hz
  rw [h48] at hc
  by_cases h : j = 0
  · have hvv : v = E.volt p T₀ := by simp only [hv, ite_eq_left h]
    have hinc : E.increment p T₀ j = E.corr p T₀ := by rw [h]; rfl
    have hzl := latticeSize_le_of_mem hz
    have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hm21' : 1 ≤ m2 := by
      rw [hm2, h]
      simpa using hM
    set A : ℝ := 2 * d * vecNormSq p * ((l : ℝ) + 1) ^ 2 with hA
    have hA0 : 0 ≤ A := by
      rw [hA]
      exact mul_nonneg (mul_nonneg (by positivity) hp0) (sq_nonneg _)
    have hinc' : ∀ x y, v x y = E.volt p T₀ x y := fun x y => by rw [hvv]
    rw [hinc]
    refine (lintegral_corr_le hE (hf.measurable_volt hT1) hbm hzl).trans ?_
    rw [← hA]
    simp only [← hinc']
    refine (add_le_add (mul_le_mul_right hc _) (mul_le_mul_right
      (hcm n S E K U hK hE z) _)).trans ?_
    have hp3 : ENNReal.ofReal A * ENNReal.ofReal ((2 * K) ^ cm) ≤
        ENNReal.ofReal (8 * d * (2 * K) ^ (cm + ca) * Y) * N2 := by
      have h1 : A * (2 * K) ^ cm =
          (2 * d * ((l : ℝ) + 1) ^ 2 * (2 * K) ^ cm) * vecNormSq p := by
        rw [hA]
        ring
      rw [← ENNReal.ofReal_mul hA0, h1, ENNReal.ofReal_mul (by positivity)]
      refine (mul_le_mul_right hp2 _).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h2 : ((l : ℝ) + 1) ^ 2 ≤ 4 * (l : ℝ) ^ 2 := by nlinarith
      have h3 : (l : ℝ) ^ 2 * U ≤ Y := by
        rw [hY]
        exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) hU0.le) hm21'
      have h4 : 0 ≤ (2 * K) ^ (cm + ca) := by positivity
      have h5 : ((l : ℝ) + 1) ^ 2 * U ≤ 4 * Y := by
        have := mul_le_mul_of_nonneg_right h2 hU0.le
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * d) h4)
      rw [Real.rpow_add h2K0] at h6 ⊢
      linear_combination h6
    refine (add_le_add le_rfl hp3).trans ?_
    rw [← mul_assoc, ← add_mul, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two (mul_nonneg (by positivity) hY0))
        (mul_nonneg (by positivity) hY0)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have := mul_le_mul_of_nonneg_right hfin hY0
    linear_combination this
  · have hinc : E.increment p T₀ j = v := by simp only [hv, ite_eq_right h]
    rw [hinc]
    refine hc.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hfin) hY0
    have h1 : 0 ≤ (2 * K) ^ co * t ^ δ := by positivity
    have h2 : (0 : ℝ) ≤ 8 * d * (2 * K) ^ (cm + ca) := by positivity
    linarith

end HDHC.W9
