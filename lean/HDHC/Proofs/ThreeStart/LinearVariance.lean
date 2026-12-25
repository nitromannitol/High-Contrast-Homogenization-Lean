module

public import HDHC.Statements.ThreeStart.LinearVariance
public import HDHC.Statements.Walk.FluxVariance
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.ThreeStart.LinearVariance.Moments
public import HDHC.Proofs.ThreeStart.LinearVariance.Decay

/-!
# Variance of a deterministic linear observation

Target `LinearVariance.Stmt`. It is (6.6) with `L_p = (1 + r / √t) |p|`. The hypothesis (6.5) of
(6.6) holds because the adjoint solution decays away from the data by (7.9).

The statement `FluxVariance` (6.6) is a hypothesis.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace LinearVarianceT1

variable {d n : ℕ}

theorem fluxValue_zero_volt (U : ℝ) (A : (Fin d → ℤ) → CellMap d n)
    (a c : (Fin d → ℤ) → Vec d) : Observation.fluxValue U A a c 0 = 0 := by
  refine (tsum_congr fun z => ?_).trans tsum_zero
  have : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
  simp [this]

theorem fluxValue_zero_data (U : ℝ) (A : (Fin d → ℤ) → CellMap d n)
    {a c : (Fin d → ℤ) → Vec d} (h : ∀ z, a z = 0 ∧ c z = 0) (u : Contact d n → ℝ) :
    Observation.fluxValue U A a c u = 0 := by
  refine (tsum_congr fun z => ?_).trans tsum_zero
  have h1 : (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 := by
    funext y; simp [cellFlatVolt, vecDot, (h z).1]
  have h2 : (flatCurrent (c z) : Terminal d n → ℝ) = 0 := by
    funext y; simp [flatCurrent, vecDot, (h z).2]
  simp [h1, h2]

theorem volt_zero {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S) (t : ℝ) (x : Sample d S) :
    E.volt 0 t x = 0 := by
  funext y
  simp [WalkEnv.volt, KilledWalk.resolvent, KilledWalk.expect, vecDot]

/-- Measurability of a flux observation of a measurable voltage. -/
theorem measurable_fluxValue {S : Type*} [MeasurableSpace S] (E : WalkEnv d n S)
    (hmap : ∀ a b, Measurable fun y => E.map y a b) (U : ℝ) (F : Finset (Fin d → ℤ))
    (a c : (Fin d → ℤ) → Vec d) (hsupp : ∀ z ∉ F, a z = 0 ∧ c z = 0)
    (u : Sample d S → Contact d n → ℝ) (hu : ∀ y, Measurable fun x => u x y) :
    Measurable fun x => Observation.fluxValue U (E.field x) a c (u x) := by
  have h : ∀ x, Observation.fluxValue U (E.field x) a c (u x) =
      ∑ z ∈ F, ((E.field x z *ᵥ cellVolt (u x) z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt (u x) z)) := by
    intro x
    refine tsum_eq_sum fun z hz => ?_
    have h1 : (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 := by
      funext y; simp [cellFlatVolt, vecDot, (hsupp z hz).1]
    have h2 : (flatCurrent (c z) : Terminal d n → ℝ) = 0 := by
      funext y; simp [flatCurrent, vecDot, (hsupp z hz).2]
    simp [h1, h2]
  simp only [h]
  refine Finset.measurable_sum F fun z _ => ?_
  simp only [dotProduct, mulVec]
  refine Measurable.add (Finset.measurable_sum _ fun y _ => Measurable.mul_const ?_ _)
    (Measurable.const_mul (Finset.measurable_sum _ fun y _ => (hu _).const_mul _) _)
  exact Finset.measurable_sum _ fun y' _ =>
    ((hmap y y').comp (measurable_pi_apply z)).mul (hu _)

/-! ## Distances of the starts from the data -/

theorem exists_latticeSize (hd : 1 ≤ d) (z : Fin d → ℤ) :
    ∃ i, latticeSize z = (z i).natAbs := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => (z i).natAbs
  exact ⟨i, hi⟩

/-- The position of a start and the lattice distance of its cell from the corner of the data. -/
theorem abs_point_sub (y : Contact d n) (z₀ : Fin d → ℤ) (r : ℝ) (i : Fin d) :
    |(y.point - fun i => (z₀ i : ℝ) + (r - 1) / 2) i -
      (((y.1 i - z₀ i : ℤ) : ℝ) - (r - 1) / 2)| ≤ 1 / 2 := by
  have h := (⟨y.2.1, true, y.2.2⟩ : Terminal d n).point_mem i
  refine le_of_eq_of_le (congrArg abs ?_) h
  simp only [Contact.point, intVec, Pi.sub_apply, Pi.add_apply]
  push_cast
  ring

theorem norm_point_sub_le (y : Contact d n) (z₀ : Fin d → ℤ) {r : ℝ} (hr : 1 ≤ r) :
    ‖y.point - fun i => (z₀ i : ℝ) + (r - 1) / 2‖ ≤ latticeSize (y.1 - z₀) + r / 2 := by
  have h0 : (0 : ℝ) ≤ latticeSize (y.1 - z₀) := Nat.cast_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  have h1 := abs_le.1 (abs_point_sub y z₀ r i)
  have h2 : (y.1 i - z₀ i).natAbs ≤ latticeSize (y.1 - z₀) :=
    Finset.le_sup (f := fun i => ((y.1 - z₀) i).natAbs) (Finset.mem_univ i)
  have h3 : |((y.1 i - z₀ i : ℤ) : ℝ)| ≤ latticeSize (y.1 - z₀) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast h2
  have h4 := abs_le.1 h3
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2]

theorem latticeSize_le (hd : 1 ≤ d) (y : Contact d n) (z₀ : Fin d → ℤ) {r : ℝ} (hr : 1 ≤ r) :
    (latticeSize (y.1 - z₀) : ℝ) ≤ ‖y.point - fun i => (z₀ i : ℝ) + (r - 1) / 2‖ + r / 2 := by
  obtain ⟨i, hi⟩ := exists_latticeSize hd (y.1 - z₀)
  have h1 := abs_le.1 (abs_point_sub y z₀ r i)
  have h2 := norm_le_pi_norm (y.point - fun i => (z₀ i : ℝ) + (r - 1) / 2) i
  rw [Real.norm_eq_abs] at h2
  have h3 := abs_le.1 h2
  have h4 : (latticeSize (y.1 - z₀) : ℝ) = |((y.1 i - z₀ i : ℤ) : ℝ)| := by
    rw [hi, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  rw [h4, abs_le]
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]

/-- A box around a cell far from the data does not meet them. -/
theorem notMem_cubeCells (hd : 1 ≤ d) {z z₀ w : Fin d → ℤ} {r k : ℕ}
    (h : r + k < latticeSize (z - z₀)) (hw : w ∈ latticeBox k z) : w ∉ cubeCells z₀ r := by
  intro hc
  obtain ⟨i, hi⟩ := exists_latticeSize hd (z - z₀)
  have h1 := (W3.mem_latticeBox.1 hw) i
  have h2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hc i)
  rw [hi, Pi.sub_apply] at h
  omega

theorem abs_vecDot_le (p v : Vec d) : |vecDot p v| ≤ d * √(vecNormSq p) * ‖v‖ := by
  have h : ∀ i, |p i * v i| ≤ √(vecNormSq p) * ‖v‖ := by
    intro i
    rw [abs_mul]
    refine mul_le_mul (Real.abs_le_sqrt ?_) (by simpa using norm_le_pi_norm v i)
      (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [sq]
    exact Finset.single_le_sum (f := fun i => p i * p i) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end LinearVarianceT1

open LinearVarianceT1 in
/-- **T3.2** from (6.6) and (5.11). -/
theorem LinearVariance.proof_of (hFV : FluxVariance.Stmt) :
    LinearVariance.Stmt := by
  intro d s C₀ hd hC₀ δ hδ
  have hd1 : 1 ≤ d := by omega
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  -- the constants
  obtain ⟨Cc, hCc, contr⟩ := globalNet_contraction_transpose d s.c hd1
  obtain ⟨Ce, hCe, henergy⟩ := energy_cost_le CorrectionPrice.proof hd1 s.c
  obtain ⟨Cs, Ds, hCs, hDs, hcost⟩ := tsum_cost_le CorrectionPrice.proof hd1 s.c
  have hL : ∀ qq dd : ℝ, ∃ cL : ℝ, 1 ≤ qq → 0 < dd →
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S)
        (K U : ℝ), 1 ≤ K → 1 ≤ U → E.IsEnvironment s K U →
      ∀ (T : ℝ) (A : Finset (Fin d → ℤ)), 1 ≤ T → (A.card : ℝ) ≤ (2 * K * T) ^ (3 * d : ℝ) →
        E.law {x | ENNReal.ofReal (T ^ dd) < A.sup fun z => ENNReal.ofReal (E.weights x z) ^ Cc} ≤
          ENNReal.ofReal ((2 * K) ^ cL * T ^ (-qq)) := by
    intro qq dd
    by_cases h : 1 ≤ qq ∧ 0 < dd
    · obtain ⟨cL, q', hcL⟩ := LossMoments.proof d s Cc (3 * d) 2 qq dd hd1 hCc (by linarith)
        one_lt_two h.1 h.2
      exact ⟨cL, fun _ _ n S _ _ E K U hK hU hE T A hT hA =>
        (hcL n S E K U hK hU hE T A hT hA).2.1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose cL hcL using hL
  obtain ⟨ca, cq, haff⟩ := AffineEnvironment.proof d s hd1
  set N : ℕ := ⌈4 * C₀⌉₊ with hN
  set mo : ℝ → ℝ → ℝ → ℝ := fun C D q => (⌈C⌉₊ : ℝ) + s.cH (D * q) / q with hmo
  set iN : ℝ → ℝ → ℕ := fun N' δ' => ⌈4 * (N' + 3 * d) / δ'⌉₊ with hiN
  set E1 : ℝ → ℝ → ℝ := fun N' δ' =>
    max (max (Cc * iN N' δ' + mo Ce Ce 1) (cL (2 * (N' + 3 * d)) (δ' / 4) / 2 + mo Ce Ce 2) + 1)
      ((⌈((4 * (iN N' δ' : ℝ) + 1) ^ (2 / δ')) ^ (N' + 3 * d)⌉₊ : ℝ) + mo Ce Ce 1) with hE1
  set E2 : ℝ → ℝ → ℝ := fun N' δ' => ((N : ℝ) + 4) * d + E1 N' δ' with hE2
  set prof : ℝ → ℝ → ℝ := fun q δ' => max (mo Cs Ds q) (max (⌈2 * (d : ℝ)⌉₊ : ℝ) (E2 q δ'))
    with hprof
  obtain ⟨cc, hflux⟩ := hFV d s N prof hd1 δ hδ
  refine ⟨cc + ca / 2, ?_⟩
  intro n S _ _ E K U hK hU hE p t r z₀ a c' hUt hr hrt hsupp
  have := hE.isProbabilityMeasure
  have ht : 1 ≤ t := hU.trans hUt
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  set F := cubeCells z₀ r with hF
  have hsupp' : ∀ z ∉ F, a z = 0 ∧ c' z = 0 := hsupp
  set B : ℝ := ∑ z ∈ F, (vecNormSq (a z) + vecNormSq (c' z)) with hB
  have hβ0 : ∀ z, 0 ≤ vecNormSq (a z) + vecNormSq (c' z) := fun z =>
    add_nonneg (vecNormSq_nonneg' _) (vecNormSq_nonneg' _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun z _ => hβ0 z
  -- the trivial cases
  by_cases htriv : B = 0 ∨ p = 0
  · have h0 : E.observe U p t (Observation.flux a c') = fun _ => 0 := by
      funext x
      change Observation.fluxValue U (E.field x) a c' (E.volt p t x) = 0
      rcases htriv with h | h
      · refine fluxValue_zero_data U _ (fun z => ?_) _
        by_cases hz : z ∈ F
        · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hβ0 z).1 h z hz
          have h2 := (add_eq_zero_iff_of_nonneg (vecNormSq_nonneg' _)
            (vecNormSq_nonneg' _)).1 h1
          have h3 : ∀ v : Vec d, vecNormSq v = 0 → v = 0 := by
            intro v hv
            funext i
            simp only [vecNormSq, vecDot] at hv
            have := (Finset.sum_eq_zero_iff_of_nonneg
              fun j _ => mul_self_nonneg (v j)).1 hv i (Finset.mem_univ i)
            exact mul_self_eq_zero.1 this
          exact ⟨h3 _ h2.1, h3 _ h2.2⟩
        · exact hsupp' z hz
      · rw [h, volt_zero]
        exact fluxValue_zero_volt _ _ _ _
    rw [h0]
    refine ⟨MemLp.zero' , ?_⟩
    rw [show (fun _ : Sample d S => (0 : ℝ)) = 0 from rfl, ProbabilityTheory.evariance_zero]
    exact zero_le
  obtain ⟨hB', hp⟩ := not_or.1 htriv
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB')
  have hpsq : 0 < vecNormSq p := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  obtain ⟨hmeas, -, -, -, -, -, hfin, hpe, -⟩ := haff n S E K U hK hU hE p t ht
  have hst : 0 < √t := Real.sqrt_pos.2 ht0
  set lo : Fin d → ℤ := z₀ with hlo
  set hi : Fin d → ℤ := fun i => z₀ i + r - 1 with hhi
  set x₀ : Vec d := fun i => (z₀ i : ℝ) + ((r : ℝ) - 1) / 2 with hx₀
  set Lp : ℝ := (1 + r / √t) * √(vecNormSq p) with hLp
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h4C : 4 * C₀ ≤ (2 * K) ^ (N : ℝ) := le_two_mul_rpow_ceil _ hK
  have hC2K : C₀ ≤ (2 * K) ^ (N : ℝ) := le_trans (by linarith) h4C
  have hrp : (r : ℝ) ≤ (2 * K) ^ (N : ℝ) * t := hrt.trans (by gcongr)
  have hside : ∀ i, ((hi i : ℝ) - lo i + 1) = r := by
    intro i
    simp only [hhi, hlo]
    push_cast
    ring
  -- the moments of the costs
  have hset : IsVarianceSetting E K U N t B prof (Observation.flux a c') lo hi := by
    refine ⟨hUt, hBpos, fun i => (hside i).trans_le hrp, fun z hz => ?_, ?_⟩
    · refine hsupp' z fun hzF => hz ?_
      have h1 : ∀ i, z₀ i ≤ z i ∧ z i < z₀ i + r := fun i =>
        Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hzF i)
      exact ⟨fun i => (h1 i).1, fun i => by simp only [hhi]; have := (h1 i).2; omega⟩
    · intro q δ' hq hδ'
      have h1 : lqNorm q (E.totalCost U t (Observation.flux a c')) E.law ≤
          lqNorm q (fun x => ENNReal.ofReal (weightSum F (E.weights x) Cs Ds a c')) E.law := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
        filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x hx hm
        exact ENNReal.rpow_le_rpow
          (hcost n s.k U E.rateBound s.c t (E.field x) (E.weights x) (E.mass x) ht hx hm F a c'
            hsupp') (by positivity)
      refine h1.trans ((lqNorm_weightSum_le hK hE F a c' (zero_le_one.trans hCs) hDs hq).trans ?_)
      rw [← hB, lossFactor, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hB0)
      refine le_trans (Real.rpow_le_rpow_of_exponent_le h2K ?_)
        (le_mul_of_one_le_right (Real.rpow_nonneg h2K0.le _)
          (Real.one_le_rpow ht hδ'.le))
      exact le_max_left (mo Cs Ds q) _
  -- the decay of the adjoint solution, (6.5)
  have h65 : ∀ δ' : ℝ, 0 < δ' → δ' < 1 / 4 → ∃ D : Set (Contact d n),
      (∀ y ∈ D, ‖y.point - x₀‖ ≤ (2 * K) ^ (N : ℝ) * t ^ 2 ∧
        |vecDot p (y.point - x₀)| ≤ (2 * K) ^ prof 1 δ' * t ^ (1 / 2 + δ') * Lp) ∧
      ∀ N' : ℝ, 1 ≤ N' →
        ∑' y : {y : Contact d n // y ∉ D ∧ ‖y.point - x₀‖ ≤ (2 * K) ^ (N : ℝ) * t ^ 3},
          ∫⁻ x, ENNReal.ofReal
            (t⁻¹ * E.mass x y * E.adjoint U t (Observation.flux a c') x y ^ 2) ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ prof N' δ' * t ^ (-N') * B) := by
    intro δ' hδ' hδ'4
    set τ : ℝ := t ^ (1 / 2 + δ') with hτ
    have hτ1 : 1 ≤ τ := Real.one_le_rpow ht (by linarith)
    have hτt : τ ≤ t := by
      refine (Real.rpow_le_rpow_of_exponent_le ht (show 1 / 2 + δ' ≤ 1 by linarith)).trans_eq ?_
      exact Real.rpow_one t
    have hrτ : (r : ℝ) + τ ≤ τ * (1 + r / √t) := by
      have h1 : τ = √t * t ^ δ' := by rw [hτ, Real.rpow_add ht0, Real.sqrt_eq_rpow]
      have h2 : τ * (r / √t) = r * t ^ δ' := by
        rw [h1]; field_simp
      have h3 : (r : ℝ) ≤ r * t ^ δ' :=
        le_mul_of_one_le_right (Nat.cast_nonneg r) (Real.one_le_rpow ht hδ'.le)
      rw [mul_add, mul_one, h2]
      linarith
    refine ⟨{y | (latticeSize (y.1 - z₀) : ℝ) ≤ r + τ}, fun y hy => ?_, fun N' hN' => ?_⟩
    · have h1 : ‖y.point - x₀‖ ≤ 2 * ((r : ℝ) + τ) := by
        refine (norm_point_sub_le y z₀ hr1).trans ?_
        have : (latticeSize (y.1 - z₀) : ℝ) ≤ r + τ := hy
        linarith [Nat.cast_nonneg (α := ℝ) r]
      constructor
      · refine h1.trans ?_
        have h2 : 2 * ((r : ℝ) + τ) ≤ 4 * C₀ * t := by
          have := mul_le_mul_of_nonneg_right hC₀ ht0.le
          linarith
        have h3 : t ≤ t ^ 2 := le_self_pow₀ ht two_ne_zero
        exact h2.trans (mul_le_mul h4C h3 ht0.le (Real.rpow_nonneg h2K0.le _))
      · have h2 : 2 * (d : ℝ) ≤ (2 * K) ^ prof 1 δ' := by
          refine (le_two_mul_rpow_ceil _ hK).trans (Real.rpow_le_rpow_of_exponent_le h2K ?_)
          exact (le_max_left _ _).trans (le_max_right _ _)
        have h3 : ‖y.point - x₀‖ ≤ 2 * (τ * (1 + r / √t)) :=
          h1.trans (mul_le_mul_of_nonneg_left hrτ zero_le_two)
        refine (abs_vecDot_le p _).trans ?_
        refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
        have h4 : (d : ℝ) * √(vecNormSq p) * (2 * (τ * (1 + r / √t))) = 2 * d * τ * Lp := by
          rw [hLp]; ring
        rw [h4]
        have h5 : 0 ≤ Lp := by rw [hLp]; positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2 (zero_le_one.trans hτ1)) h5
    -- the starts off `D`
    set n3 : ℕ := ⌈(2 * K) ^ (N : ℝ) * t ^ 3⌉₊ + r with hn3
    set Z : Finset (Fin d → ℤ) := (latticeBox n3 z₀).filter
      fun z => (r : ℝ) + τ < latticeSize (z - z₀) with hZ
    set q : ℝ := N' + 3 * d with hq
    have hq1 : 1 ≤ q := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    set G : ℝ := (2 * K) ^ E1 N' δ' * t ^ (-q) * B with hG
    have hcell : ∀ z ∈ Z, ∑ σ : FacePlace d n, ∫⁻ x, ENNReal.ofReal
        (t⁻¹ * E.mass x (z, σ) * E.adjoint U t (Observation.flux a c') x (z, σ) ^ 2) ∂E.law ≤
        ENNReal.ofReal G := by
      intro z hz
      have hzfar : (r : ℝ) + τ < latticeSize (z - z₀) := (Finset.mem_filter.1 hz).2
      set Φ : Sample d S → ℝ≥0∞ :=
        fun x => ENNReal.ofReal (weightSum F (E.weights x) Ce Ce a c') with hΦ
      have hΦm : Measurable Φ := measurable_weightSum hE.measurable_weight F a c' Ce Ce
      have hΦq : ∀ qq : ℝ, 1 ≤ qq → lqNorm qq Φ E.law ≤
          ENNReal.ofReal ((2 * K) ^ mo Ce Ce qq * B) := fun qq hqq =>
        lqNorm_weightSum_le hK hE F a c' (zero_le_one.trans hCe) hCe hqq
      have hΦ1 : ∫⁻ x, Φ x ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ mo Ce Ce 1 * B) := by
        rw [lintegral_le_lqNorm_one]
        exact hΦq 1 le_rfl
      refine (sum_lintegral_le _ _).trans ?_
      -- one sample
      set w : Sample d S → Contact d n → ℝ :=
        fun x => E.adjoint U t (Observation.flux a c') x with hw
      have hsample : ∀ᵐ x ∂E.law,
          (∑ σ : FacePlace d n, ENNReal.ofReal (t⁻¹ * E.mass x (z, σ) * w x (z, σ) ^ 2)) =
            ENNReal.ofReal (faceSum z fun y => t⁻¹ * (E.mass x y * w x y ^ 2)) := by
        filter_upwards [hE.isSpeedMass] with x hm
        have hm0 : ∀ y, 0 ≤ E.mass x y := fun y =>
          (contactArea_pos d n).le.trans (hm.area_le y)
        rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun σ _ =>
          mul_nonneg (inv_nonneg.2 ht0.le) (mul_nonneg (hm0 _) (sq_nonneg _))]
        exact Finset.sum_congr rfl fun σ _ => by rw [mul_assoc]
      rw [lintegral_congr_ae hsample]
      have hdata : ∀ᵐ x ∂E.law,
          (∑' z, ENNReal.ofReal (energy (E.field x z)
              (cellVolt (w x) z - cellFlatVolt (a z))) +
            ENNReal.ofReal t⁻¹ * massNormSq (E.mass x) (w x) ≤
              ENNReal.ofReal (weightSum F (E.weights x) Ce Ce a c')) ∧
          0 ≤ weightSum F (E.weights x) Ce Ce a c' := by
        filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x hx hm
        refine ⟨henergy n s.k U E.rateBound s.c t (E.field x) (E.weights x) (E.mass x) ht hx hm
          F a c' hsupp', Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg
          (zero_le_one.trans hCe) (Real.rpow_nonneg (zero_le_one.trans (hx.one_le_H z)) _))
          (hβ0 z)⟩
      have htot : ∀ᵐ x ∂E.law,
          ENNReal.ofReal (faceSum z fun y => t⁻¹ * (E.mass x y * w x y ^ 2)) ≤ Φ x := by
        filter_upwards [hE.isSpeedMass, hdata] with x hm hx
        exact ENNReal.ofReal_le_ofReal (faceSum_le_total
          (fun y => (contactArea_pos d n).le.trans (hm.area_le y)) ht0.le hx.2 hx.1 z)
      set i : ℕ := iN N' δ' with hi'
      have hq4 : q ≤ i * (δ' / 4) := by
        have h1 : 4 * (N' + 3 * d) / δ' ≤ i := Nat.le_ceil _
        rw [div_le_iff₀ hδ'] at h1
        rw [hq]
        linarith
      have htq : (0 : ℝ) ≤ t ^ (-q) := Real.rpow_nonneg ht0.le _
      by_cases hlarge : 4 * (i : ℝ) + 1 ≤ t ^ (δ' / 2)
      swap
      · -- bounded times
        refine (lintegral_mono_ae htot).trans (hΦ1.trans (ENNReal.ofReal_le_ofReal ?_))
        set T1 : ℝ := (4 * (i : ℝ) + 1) ^ (2 / δ') with hT1
        have htT : t ≤ T1 := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) (not_le.1 hlarge).le
            (show 0 ≤ 2 / δ' by positivity)
          rwa [← Real.rpow_mul ht0.le, show δ' / 2 * (2 / δ') = 1 by field_simp,
            Real.rpow_one] at h1
        have h2 : 1 ≤ T1 ^ q * t ^ (-q) := by
          rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos ht0 _)]
          exact Real.rpow_le_rpow ht0.le htT (zero_le_one.trans hq1)
        have h3 : T1 ^ q ≤ (2 * K) ^ (⌈T1 ^ q⌉₊ : ℝ) := le_two_mul_rpow_ceil _ hK
        rw [hG]
        have h4 : (2 * K) ^ mo Ce Ce 1 * (T1 ^ q) ≤ (2 * K) ^ E1 N' δ' := by
          refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h2K0.le _)).trans ?_
          rw [← Real.rpow_add h2K0, add_comm]
          exact Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)
        calc (2 * K) ^ mo Ce Ce 1 * B
            ≤ (2 * K) ^ mo Ce Ce 1 * B * (T1 ^ q * t ^ (-q)) :=
              le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg h2K0.le _) hB0) h2
          _ = (2 * K) ^ mo Ce Ce 1 * T1 ^ q * t ^ (-q) * B := by ring
          _ ≤ (2 * K) ^ E1 N' δ' * t ^ (-q) * B := by gcongr
      -- large times
      set sN : ℕ := ⌈t ^ (δ' / 2) * √t⌉₊ + 2 with hsN
      set h : ℝ := (t ^ (δ' / 4)) ^ Cc⁻¹ with hh
      have hCc0 : (0 : ℝ) < Cc := zero_lt_one.trans_le hCc
      have hhC : h ^ Cc = t ^ (δ' / 4) :=
        Real.rpow_inv_rpow (Real.rpow_nonneg ht0.le _) hCc0.ne'
      have hprod : 1 ≤ t ^ (δ' / 2) * √t :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ht (by linarith))
          (Real.one_le_sqrt.2 ht)
      have hsle : (sN : ℝ) ≤ 4 * (t ^ (δ' / 2) * √t) := by
        have := Nat.ceil_lt_add_one (zero_le_one.trans hprod)
        rw [hsN]
        push_cast
        linarith
      have hsge : t ^ (δ' / 2) * √t + 2 ≤ sN := by
        have := Nat.le_ceil (t ^ (δ' / 2) * √t)
        rw [hsN]
        push_cast
        linarith
      have hisτ : ((i * sN : ℕ) : ℝ) + 1 ≤ τ := by
        have h1 : τ = t ^ (δ' / 2) * (t ^ (δ' / 2) * √t) := by
          rw [hτ, Real.sqrt_eq_rpow, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
          congr 1
          ring
        have h2 : (i : ℝ) * sN ≤ i * (4 * (t ^ (δ' / 2) * √t)) :=
          mul_le_mul_of_nonneg_left hsle (Nat.cast_nonneg i)
        have h3 := mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans hprod)
        rw [h1]
        push_cast
        linarith
      have hisd : r + (i * sN + 1) < latticeSize (z - z₀) := by
        have : ((r + (i * sN + 1) : ℕ) : ℝ) < latticeSize (z - z₀) := by
          push_cast at hisτ ⊢
          linarith
        exact_mod_cast this
      have hvan : ∀ w' ∈ latticeBox (i * sN + 1) z, a w' = 0 ∧ c' w' = 0 := fun w' hw' =>
        hsupp' w' (notMem_cubeCells hd1 hisd hw')
      have hmono : ∀ w' ∈ latticeBox (i * sN) z, w' ∈ latticeBox (i * sN + 1) z := by
        intro w' hw'
        rw [W3.mem_latticeBox] at hw' ⊢
        intro j
        have := hw' j
        push_cast at this ⊢
        omega
      set A := latticeBox (i * sN) z with hA
      set bad : Set (Sample d S) := {x | ENNReal.ofReal (t ^ (δ' / 4)) <
        A.sup fun z => ENNReal.ofReal (E.weights x z) ^ Cc} with hbad
      have hbadm : MeasurableSet bad := by
        have h1 : bad = ⋃ w' ∈ A, {x | ENNReal.ofReal (t ^ (δ' / 4)) <
            ENNReal.ofReal (E.weights x w') ^ Cc} := by
          ext x
          simp only [hbad, Set.mem_ofPred_eq, Finset.lt_sup_iff, Set.mem_iUnion, exists_prop]
        rw [h1]
        exact A.measurableSet_biUnion fun w' _ => measurableSet_lt measurable_const
          (((hE.measurable_weight.comp (measurable_pi_apply w')).ennreal_ofReal).pow_const Cc)
      have hcard : (A.card : ℝ) ≤ (2 * K * t) ^ (3 * d : ℝ) := by
        rw [hA, card_latticeBox,
          show (3 * d : ℝ) = ((3 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul]
        push_cast
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have h1 : (i : ℝ) * sN + 1 ≤ t := by
          push_cast at hisτ
          linarith
        have h2 : (2 : ℝ) ^ 3 ≤ (2 * K * t) ^ 3 := by
          refine pow_le_pow_left₀ zero_le_two ?_ 3
          exact le_trans (by linarith) (mul_le_mul_of_nonneg_left ht h2K0.le)
        have h3 : t ≤ K * t := le_mul_of_one_le_left ht0.le hK
        have h4 : 2 * K * t ≤ (2 * K * t) ^ 3 := by
          refine le_self_pow₀ ?_ three_ne_zero
          exact one_le_mul_of_one_le_of_one_le h2K ht
        linarith
      have hprob : E.law bad ≤ ENNReal.ofReal
          ((2 * K) ^ cL (2 * q) (δ' / 4) * t ^ (-(2 * q))) :=
        hcL (2 * q) (δ' / 4) (by linarith) (by linarith) n S E K U hK hU hE t A ht hcard
      set θ : ℝ := (Cc * t ^ (-(δ' / 4))) ^ i with hθ
      have hdecay : ∀ᵐ x ∂E.law,
          ENNReal.ofReal (faceSum z fun y => t⁻¹ * (E.mass x y * w x y ^ 2)) ≤
            ENNReal.ofReal θ * Φ x + bad.indicator Φ x := by
        filter_upwards [hE.isNetworkField, hE.isSpeedMass, hdata, htot] with x hx hm hxd hxt
        by_cases hxb : x ∈ bad
        · rw [Set.indicator_of_mem hxb]
          exact hxt.trans le_add_self
        rw [Set.indicator_of_notMem hxb, add_zero, hΦ, ← ENNReal.ofReal_mul
          (pow_nonneg (mul_nonneg hCc0.le (Real.rpow_nonneg ht0.le _)) _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hH : ∀ z' ∈ A, E.weights x z' ≤ h := by
          intro z' hz'
          have h1 : ENNReal.ofReal (E.weights x z') ^ Cc ≤ ENNReal.ofReal (t ^ (δ' / 4)) :=
            (Finset.le_sup (f := fun z => ENNReal.ofReal (E.weights x z) ^ Cc) hz').trans
              (not_lt.1 hxb)
          have h0 : 0 ≤ E.weights x z' := zero_le_one.trans (hx.one_le_H z')
          rw [ENNReal.ofReal_rpow_of_nonneg h0 hCc0.le,
            ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg ht0.le _)] at h1
          exact (Real.le_rpow_inv_iff_of_pos h0 (Real.rpow_nonneg ht0.le _) hCc0).2 h1
        have hmarea : ∀ y, contactArea d n ≤ E.mass x y := hm.area_le
        have hsolve : ∀ y, (globalNet fun z => (E.field x z)ᵀ).op (w x) y +
            t⁻¹ * E.mass x y * w x y =
              (Observation.flux a c').source U (E.field x) (E.mass x) y := by
          have hadm : (fieldWalk E.rateBound (fun z => (E.field x z)ᵀ) (E.mass x) t).IsAdmissible :=
            ((GlobalNetwork.proof d n hd1 (fun z => (E.field x z)ᵀ) fun z =>
              (hx.regular z).isNetwork.transpose).2.2.2.2.2.2 U s.c E.rateBound t (E.weights x)
              (E.mass x) hx.transpose ht0 hmarea).1
          intro y
          have hsrc := source_support U (E.field x) (E.mass x) F a c' hsupp'
          have := (AdjointSolution.proof _ _ _ hadm _ hsrc).1 y
          rwa [one_div] at this
        refine faceSum_le_decay (C := Cc) (c₁ := s.c) (U := U) (κ₀ := E.rateBound) (t := t)
          (h := h) (δ := δ') (s := sN) (i := i) hCc0.le (fun n => contr n) hx hmarea hUt hδ'.le
          hxd.2 hsge hhC hH a (fun z' hz' => (hvan z' (hmono z' hz')).1) (fun y hy => ?_) hxd.1
        rw [hsolve y]
        exact source_eq_zero U (E.field x) (E.mass x) a c' z (i * sN) hvan y hy
      refine (lintegral_mono_ae hdecay).trans ?_
      rw [lintegral_add_left (hΦm.const_mul _), lintegral_const_mul _ hΦm,
        lintegral_indicator hbadm]
      have hfirst : ENNReal.ofReal θ * ∫⁻ x, Φ x ∂E.law ≤
          ENNReal.ofReal ((2 * K) ^ (Cc * i + mo Ce Ce 1) * t ^ (-q) * B) := by
        have hθ0 : 0 ≤ θ := pow_nonneg (mul_nonneg hCc0.le (Real.rpow_nonneg ht0.le _)) _
        refine (mul_le_mul_right hΦ1 _).trans ?_
        rw [← ENNReal.ofReal_mul hθ0]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : Cc ≤ (2 * K) ^ Cc := by
          have h2 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hCc
          rw [mul_one, one_add_one_eq_two] at h2
          exact le_trans (by linarith) (h2.trans
            (Real.rpow_le_rpow zero_le_two (by linarith) hCc0.le))
        have h3 : θ ≤ (2 * K) ^ (Cc * i) * t ^ (-q) := by
          rw [hθ, mul_pow, Real.rpow_mul h2K0.le, Real.rpow_natCast]
          refine mul_le_mul (pow_le_pow_left₀ hCc0.le h1 i) ?_
            (pow_nonneg (Real.rpow_nonneg ht0.le _) _)
            (pow_nonneg (Real.rpow_nonneg h2K0.le _) _)
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
          refine Real.rpow_le_rpow_of_exponent_le ht ?_
          linarith
        rw [Real.rpow_add h2K0 (Cc * i)]
        refine (mul_le_mul_of_nonneg_right h3
          (mul_nonneg (Real.rpow_nonneg h2K0.le _) hB0)).trans_eq ?_
        ring
      have hsecond : ∫⁻ x in bad, Φ x ∂E.law ≤
          ENNReal.ofReal ((2 * K) ^ (cL (2 * q) (δ' / 4) / 2 + mo Ce Ce 2) * t ^ (-q) * B) := by
        set x := cL (2 * q) (δ' / 4) with hx
        have hp0 : 0 ≤ (2 * K) ^ x * t ^ (-(2 * q)) :=
          mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
        have e1 : ((2 * K) ^ x * t ^ (-(2 * q))) ^ (1 / 2 : ℝ) =
            (2 * K) ^ (x / 2) * t ^ (-q) := by
          rw [Real.mul_rpow (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _),
            ← Real.rpow_mul h2K0.le, ← Real.rpow_mul ht0.le, mul_one_div,
            show -(2 * q) * (1 / 2) = -q by ring]
        refine (setLIntegral_le_sqrt hbadm hΦm).trans ?_
        refine (mul_le_mul' (ENNReal.rpow_le_rpow hprob (by norm_num))
          (hΦq 2 one_le_two)).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg hp0 (by norm_num), e1, ← ENNReal.ofReal_mul
          (mul_nonneg (Real.rpow_nonneg h2K0.le _) htq), Real.rpow_add h2K0 (x / 2)]
        congr 1
        ring
      refine (add_le_add hfirst hsecond).trans ?_
      have h0 : ∀ e : ℝ, 0 ≤ (2 * K) ^ e * t ^ (-q) * B := fun e =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) htq) hB0
      rw [← ENNReal.ofReal_add (h0 _) (h0 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      set e₁ := Cc * i + mo Ce Ce 1 with he₁
      set e₂ := cL (2 * q) (δ' / 4) / 2 + mo Ce Ce 2 with he₂
      have h1 : (2 * K) ^ e₁ + (2 * K) ^ e₂ ≤ (2 * K) ^ E1 N' δ' := by
        have h2 := Real.rpow_le_rpow_of_exponent_le h2K (le_max_left e₁ e₂)
        have h3 := Real.rpow_le_rpow_of_exponent_le h2K (le_max_right e₁ e₂)
        have h4 : (2 * K) ^ (max e₁ e₂ + 1) ≤ (2 * K) ^ E1 N' δ' :=
          Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)
        rw [Real.rpow_add h2K0, Real.rpow_one] at h4
        have h5 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ 2 * K by linarith)
          (Real.rpow_nonneg h2K0.le (max e₁ e₂))
        linarith
      rw [hG, ← add_mul, ← add_mul]
      gcongr
    have hcard : (Z.card : ℝ) ≤ (2 * K) ^ (((N : ℝ) + 4) * d) * t ^ (3 * d : ℝ) := by
      have h1 : (Z.card : ℝ) ≤ ((2 * n3 + 1) ^ d : ℕ) := by
        rw [← card_latticeBox n3 z₀]
        exact_mod_cast Finset.card_filter_le _ _
      have h2 : ((2 * n3 + 1 : ℕ) : ℝ) ≤ (2 * K) ^ ((N : ℝ) + 4) * t ^ 3 := by
        set X := (2 * K) ^ (N : ℝ) * t ^ 3 with hX
        have hX1 : 1 ≤ X :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K (Nat.cast_nonneg _))
            (one_le_pow₀ ht)
        have hrX : (r : ℝ) ≤ X := hrp.trans (mul_le_mul_of_nonneg_left
          (le_self_pow₀ ht three_ne_zero) (Real.rpow_nonneg h2K0.le _))
        have h3 := Nat.ceil_lt_add_one (zero_le_one.trans hX1)
        have h4 : (16 : ℝ) ≤ (2 * K) ^ 4 := by
          refine le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two
            (show (2 : ℝ) ≤ 2 * K by linarith) 4)
        have h5 : (2 * K) ^ ((N : ℝ) + 4) * t ^ 3 = (2 * K) ^ 4 * X := by
          have e4 : (2 * K) ^ (4 : ℝ) = (2 * K) ^ (4 : ℕ) := by
            rw [← Real.rpow_natCast]; norm_num
          rw [Real.rpow_add h2K0, e4, hX]
          ring
        rw [h5, hn3]
        push_cast
        have := mul_le_mul_of_nonneg_right h4 (zero_le_one.trans hX1)
        linarith
      refine h1.trans ?_
      rw [Nat.cast_pow]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 d).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((2 * K) ^ ((N : ℝ) + 4)), ← Real.rpow_mul h2K0.le,
        ← pow_mul, show (3 * d : ℝ) = ((3 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    refine (tsum_subtype_le_sum
      (fun y => ∫⁻ x, ENNReal.ofReal
        (t⁻¹ * E.mass x y * E.adjoint U t (Observation.flux a c') x y ^ 2) ∂E.law)
      _ Z fun y hy => ?_).trans ?_
    · have hfar : (r : ℝ) + τ < latticeSize (y.1 - z₀) := not_le.1 hy.1
      refine Finset.mem_filter.2 ⟨?_, hfar⟩
      have h1 := (latticeSize_le hd1 y z₀ hr1).trans (add_le_add hy.2 le_rfl)
      have h2 : latticeSize (y.1 - z₀) ≤ n3 := by
        have h3 := Nat.le_ceil ((2 * K) ^ (N : ℝ) * t ^ 3)
        have : (latticeSize (y.1 - z₀) : ℝ) ≤ (n3 : ℝ) := by
          rw [hn3]
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) r]
        exact_mod_cast this
      rw [W3.mem_latticeBox]
      intro j
      have h4 : (y.1 j - z₀ j).natAbs ≤ latticeSize (y.1 - z₀) :=
        Finset.le_sup (f := fun i => ((y.1 - z₀) i).natAbs) (Finset.mem_univ j)
      omega
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hG0 : 0 ≤ G := mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (Real.rpow_nonneg ht0.le _)) hB0
    refine (mul_le_mul_of_nonneg_right hcard hG0).trans ?_
    have h1 : (2 * K) ^ (((N : ℝ) + 4) * d) * t ^ (3 * d : ℝ) * G =
        (2 * K) ^ E2 N' δ' * t ^ (-N') * B := by
      have h2 : t ^ (3 * d : ℝ) * t ^ (-q) = t ^ (-N') := by
        rw [← Real.rpow_add ht0, hq]
        congr 1
        ring
      rw [hG, hE2, Real.rpow_add h2K0, ← h2]
      ring
    rw [h1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K ?_) (Real.rpow_nonneg ht0.le _)) hB0
    exact (le_max_right _ _).trans (le_max_right _ _)
  -- the variance
  have hLp0 : 0 < Lp := mul_pos (add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (Nat.cast_nonneg r) hst.le)) (Real.sqrt_pos.2 hpsq)
  have hvar := hflux n S E K U hK hU hE p x₀ t B Lp a c' lo hi hset (fun i => by
      simp only [hx₀, hlo, hhi]
      push_cast
      constructor <;> linarith) hLp0 (by
      have h1 : (2 * K) ^ (-(N : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h2K (neg_nonpos.2 (Nat.cast_nonneg _))
      have h2 : (2 * K) ^ (-(N : ℝ)) * √(vecNormSq p) / √U ≤ √(vecNormSq p) :=
        (div_le_self (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.sqrt_nonneg _))
          (Real.one_le_sqrt.2 hU)).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) h1)
      exact h2.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
        (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg r) hst.le))))
    (fun i => by
      rw [hside i]
      have h1 : C₀ * t ≤ C₀ * t ^ 3 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ ht three_ne_zero) (zero_le_one.trans hC₀)
      have h2 : 2 * C₀ ≤ (2 * K) ^ (N : ℝ) := le_trans (by linarith) h4C
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg ht0.le 3)
      linarith) h65
  have hbound : ProbabilityTheory.evariance (E.observe U p t (Observation.flux a c')) E.law ≤
      lossFactor K t (cc + ca / 2) δ * ENNReal.ofReal (U * (t * (1 + r / √t)) * B) *
        E.slopeEnergy p t := by
    refine hvar.trans ?_
    set e : ℝ := (E.slopeEnergy p t).toReal with he
    have he0 : 0 ≤ e := ENNReal.toReal_nonneg
    have hee : E.slopeEnergy p t = ENNReal.ofReal e := (ENNReal.ofReal_toReal hfin.ne).symm
    have hU0 : (0 : ℝ) ≤ U := zero_le_one.trans hU
    have hUe : 0 ≤ U * e := mul_nonneg hU0 he0
    rw [hee] at hpe ⊢
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0)
        he0)] at hpe
    have hsp : √(vecNormSq p) ≤ (2 * K) ^ (ca / 2) * √(U * e) := by
      refine (Real.sqrt_le_sqrt (hpe.trans_eq (mul_assoc _ _ _))).trans_eq ?_
      rw [Real.sqrt_mul (Real.rpow_nonneg h2K0.le _), Real.sqrt_eq_rpow ((2 * K) ^ ca),
        ← Real.rpow_mul h2K0.le, mul_one_div]
    have hw0 : (0 : ℝ) ≤ 1 + r / √t :=
      add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg r) hst.le)
    have hf0 : (0 : ℝ) ≤ (2 * K) ^ cc * t ^ δ :=
      mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)
    have htB : 0 ≤ t * B * Lp := mul_nonneg (mul_nonneg ht0.le hB0) hLp0.le
    rw [lossFactor, lossFactor, ← ENNReal.ofReal_mul hU0,
      ENNReal.ofReal_rpow_of_nonneg hUe (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul hf0,
      ← ENNReal.ofReal_mul (mul_nonneg hf0 htB),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _)),
      ← ENNReal.ofReal_mul (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht0.le _))
        (mul_nonneg (mul_nonneg hU0 (mul_nonneg ht0.le hw0)) hB0))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsUe : √(U * e) * √(U * e) = U * e := Real.mul_self_sqrt hUe
    have h1 : t * B * Lp * √(U * e) ≤
        (2 * K) ^ (ca / 2) * (U * (t * (1 + r / √t)) * B) * e := by
      have h2 : t * B * Lp * √(U * e) =
          (t * B * (1 + r / √t) * √(U * e)) * √(vecNormSq p) := by rw [hLp]; ring
      rw [h2]
      refine (mul_le_mul_of_nonneg_left hsp (mul_nonneg
        (mul_nonneg (mul_nonneg ht0.le hB0) hw0) (Real.sqrt_nonneg _))).trans_eq ?_
      linear_combination (t * B * (1 + r / √t) * (2 * K) ^ (ca / 2)) * hsUe
    rw [Real.rpow_add h2K0]
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h1 hf0).trans_eq (by ring))
  refine ⟨?_, hbound⟩
  have hm : Measurable (E.observe U p t (Observation.flux a c')) := by
    refine measurable_fluxValue E hE.measurable_map U F a c' hsupp' (E.volt p t) fun y => ?_
    have : (fun x => E.volt p t x y) = fun x => E.corr p t x y + vecDot p y.point := by
      funext x
      simp [WalkEnv.corr]
    rw [this]
    exact (hmeas y).add_const _
  refine (ProbabilityTheory.evariance_lt_top_iff_memLp hm.aestronglyMeasurable).1
    (hbound.trans_lt ?_)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hfin

end HDHC
