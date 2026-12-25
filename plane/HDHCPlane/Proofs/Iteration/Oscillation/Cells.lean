import HDHCPlane.Proofs.Kernel.Growth
import HDHCPlane.Proofs.Kernel.PeriodicKernel
import HDHCPlane.Proofs.Kernel.ApproxIdentity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# `f - f * g_2` on an ellipse, cell by cell

Helpers for Lemma `l:osc` (i): on every cell `n + Q_1` the difference `φ_e - φ_e * g_2` is bounded
in `L²` by `C Λ^m 𝒳(n)²`, and the cells meeting `E_ϱ(y)` have total area at most four times that of
`E_ϱ(y)`.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace HDHC.Plane.P8

variable {q : Mat 2} {Λ r ρ : ℝ}

/-- `|𝐪⁻¹ x|`. -/
private theorem gauge_triangle (q : Mat 2) (a b : Vec 2) :
    √(gaugeSq q (a + b)) ≤ √(gaugeSq q a) + √(gaugeSq q b) := by
  have h : ∀ v : Vec 2, √(gaugeSq q v) = ‖WithLp.toLp 2 (q⁻¹.mulVec v)‖ := by
    intro v
    rw [P3.gaugeSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h, h, h, Matrix.mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

private theorem mem_ellipse_iff_sqrt (hr : 0 ≤ r) (y x : Vec 2) :
    x ∈ ellipse q y r ↔ √(gaugeSq q (x - y)) < r := by
  rw [P3.mem_ellipse_iff q y x hr, P3.gaugeSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem gaugeSq_le_of_abs_le (hq : IsShape q Λ) {v : Vec 2} {s : ℝ} (hv : ∀ i, |v i| ≤ s) :
    gaugeSq q v ≤ 2 * s ^ 2 := by
  refine (P7.gaugeSq_le hq v).trans ?_
  have h : ∀ i, v i ^ 2 ≤ s ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  rw [P7.vecNormSq_two]
  linarith [h 0, h 1]

/-- The area of `E_r(y)`. -/
theorem volume_real_ellipse (q : Mat 2) (y : Vec 2) (hr : 0 < r) :
    volume.real (ellipse q y r) = r ^ 2 * volume.real (ellipse q 0 1) := by
  have h : ellipse q y r = (fun x => x + (-y)) ⁻¹' (r • ellipse q 0 1) := by
    ext x
    rw [mem_preimage, mem_smul_set_iff_inv_smul_mem₀ hr.ne', ← sub_eq_add_neg]
    change gaugeSq q (x - y) < r ^ 2 ↔ gaugeSq q (r⁻¹ • (x - y) - 0) < 1 ^ 2
    have e : ∀ (t : ℝ) (v : Vec 2), gaugeSq q (t • v) = t ^ 2 * gaugeSq q v := by
      intro t v
      have e1 : matVecMul q⁻¹ (t • v) = t • matVecMul q⁻¹ v := by
        funext k
        simp only [matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
      rw [gaugeSq, gaugeSq, e1]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [sub_zero, e, inv_pow, inv_mul_eq_div, one_pow, div_lt_one (pow_pos hr 2)]
  rw [h, measureReal_def, measureReal_def, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg volume hr.le]
  simp [ENNReal.toReal_mul, hr.le]

/-- The cells `n + [-1/2, 1/2)²` which meet `E_ρ(y)`. -/
noncomputable def cellsMeeting (q : Mat 2) (y : Vec 2) (ρ : ℝ) : Finset (Fin 2 → ℤ) := by
  classical
  exact if h : {n | (P7.unitBox n ∩ ellipse q y ρ).Nonempty}.Finite then h.toFinset else ∅

private theorem finite_cellsMeeting (hq : IsShape q Λ) (y : Vec 2) (ρ : ℝ) :
    {n | (P7.unitBox n ∩ ellipse q y ρ).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := (P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) y
    ρ).subset_closedBall (0 : Vec 2)
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin 2 => Set.Icc (⌊-R - 1⌋) (⌈R + 1⌉))
    fun _ => Set.finite_Icc _ _) fun n ⟨x, hx, hxE⟩ i _ => ?_
  have h1 := hR hxE
  rw [mem_closedBall_zero_iff] at h1
  have h2 := (norm_le_pi_norm x i).trans h1
  rw [Real.norm_eq_abs] at h2
  have h3 := abs_le.1 h2
  have h4 := (hx i (mem_univ i))
  have h5 : (-R - 1 : ℝ) ≤ n i := by linarith [h4.1, h4.2, h3.1]
  have h6 : (n i : ℝ) ≤ R + 1 := by linarith [h4.1, h3.2]
  constructor
  · exact_mod_cast (Int.floor_le (-R - 1)).trans h5
  · exact_mod_cast h6.trans (Int.le_ceil (R + 1))

theorem mem_cellsMeeting (hq : IsShape q Λ) {y : Vec 2} {ρ : ℝ} {n : Fin 2 → ℤ} :
    n ∈ cellsMeeting q y ρ ↔ (P7.unitBox n ∩ ellipse q y ρ).Nonempty := by
  unfold cellsMeeting
  rw [dite_eq_left (finite_cellsMeeting hq y ρ), Finite.mem_toFinset]
  rfl

private theorem ellipse_subset_cells (hq : IsShape q Λ) (y : Vec 2) (ρ : ℝ) :
    ellipse q y ρ ⊆ ⋃ n ∈ cellsMeeting q y ρ, P7.unitBox n := by
  intro x hx
  have h : x ∈ P7.unitBox fun i => ⌊x i + 1 / 2⌋ := (P7.mem_unitBox_iff _ x).2 rfl
  exact mem_iUnion₂.2 ⟨_, (mem_cellsMeeting hq).2 ⟨x, h, hx⟩, h⟩

theorem cellsMeeting_nonempty (hq : IsShape q Λ) (y : Vec 2) {ρ : ℝ} (hρ : 0 < ρ) :
    (cellsMeeting q y ρ).Nonempty := by
  refine ⟨fun i => ⌊y i + 1 / 2⌋, (mem_cellsMeeting hq).2 ⟨y, (P7.mem_unitBox_iff _ y).2 rfl, ?_⟩⟩
  change gaugeSq q (y - y) < ρ ^ 2
  rw [sub_self]
  simpa [gaugeSq, vecNormSq, vecDot, matVecMul] using pow_pos hρ 2

private theorem pairwise_disjoint_unitBox :
    Pairwise (Function.onFun Disjoint P7.unitBox) := fun m n hmn =>
  disjoint_left.2 fun z hm hn => hmn
    (((P7.mem_unitBox_iff m z).1 hm).symm.trans ((P7.mem_unitBox_iff n z).1 hn))

private theorem abs_sub_lt_of_mem_unitBox {n : Fin 2 → ℤ} {x x' : Vec 2} (hx : x ∈ P7.unitBox n)
    (hx' : x' ∈ P7.unitBox n) (i : Fin 2) : |x i - x' i| ≤ 1 := by
  have h1 := hx i (mem_univ i)
  have h2 := hx' i (mem_univ i)
  rw [abs_le]
  exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

theorem card_cellsMeeting_le (hq : IsShape q Λ) (y : Vec 2) {ρ : ℝ} (hρ : 2 ≤ ρ) :
    ((cellsMeeting q y ρ).card : ℝ) ≤ 4 * volume.real (ellipse q y ρ) := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le two_pos hρ
  have hsub : (⋃ n ∈ cellsMeeting q y ρ, P7.unitBox n) ⊆ ellipse q y (ρ + 2) := by
    refine iUnion₂_subset fun n hn x' hx' => ?_
    obtain ⟨x, hx, hxE⟩ := (mem_cellsMeeting hq).1 hn
    rw [mem_ellipse_iff_sqrt (by linarith)]
    rw [mem_ellipse_iff_sqrt hρ0.le] at hxE
    have e : x' - y = (x' - x) + (x - y) := by abel
    rw [e]
    refine (gauge_triangle q _ _).trans_lt ?_
    have h1 : √(gaugeSq q (x' - x)) ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      have := gaugeSq_le_of_abs_le hq (v := x' - x) (s := 1)
        fun i => abs_sub_lt_of_mem_unitBox hx' hx i
      linarith
    linarith
  have hfin : volume (ellipse q y (ρ + 2)) ≠ ⊤ := volume_ellipse_ne_top hq y _
  have h1 : volume.real (⋃ n ∈ cellsMeeting q y ρ, P7.unitBox n) =
      (cellsMeeting q y ρ).card := by
    have h2 : volume (⋃ n ∈ cellsMeeting q y ρ, P7.unitBox n) =
        ((cellsMeeting q y ρ).card : ℝ≥0∞) := by
      rw [measure_biUnion_finset (pairwise_disjoint_unitBox.set_pairwise _)
        fun n _ => P7.measurableSet_unitBox n]
      simp [P7.volume_unitBox]
    rw [measureReal_def, h2, ENNReal.toReal_natCast]
  rw [← h1]
  refine (measureReal_mono hsub hfin).trans ?_
  rw [volume_real_ellipse q y (by linarith : 0 < ρ + 2), volume_real_ellipse q y hρ0,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  nlinarith

/-- Cauchy-Schwarz: `∫_E |u| ≤ |E|^{1/2} (∫_E u²)^{1/2}`. -/
private theorem setIntegral_abs_le {E : Set (Vec 2)} (hE : volume E ≠ ⊤) {u : Vec 2 → ℝ}
    (hu : MemLp u 2 (volume.restrict E)) {V B : ℝ} (hV : 0 < V) (hVE : volume.real E ≤ V ^ 2)
    (hB : 0 ≤ B) (h : ∫ x in E, u x ^ 2 ≤ B ^ 2) : ∫ x in E, |u x| ≤ V * B := by
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE.lt_top⟩
  have hi : Integrable (fun x => |u x|) (volume.restrict E) := (hu.integrable one_le_two).abs
  have hsq : Integrable (fun x => u x ^ 2) (volume.restrict E) := hu.integrable_sq
  set a : ℝ := B / V with ha
  have ha0 : 0 ≤ a := div_nonneg hB hV.le
  rcases ha0.eq_or_lt with h0 | h0
  · have hB0 : B = 0 := by
      rcases div_eq_zero_iff.1 h0.symm with h1 | h1
      · exact h1
      · exact absurd h1 hV.ne'
    rw [hB0, mul_zero]
    rw [hB0, zero_pow two_ne_zero] at h
    have h2 : ∫ x in E, u x ^ 2 = 0 := le_antisymm h (integral_nonneg fun _ => sq_nonneg _)
    have h3 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsq).1 h2
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [h3] with x hx
    simpa using pow_eq_zero_iff two_ne_zero |>.1 hx
  · have h1 : ∫ x in E, 2 * a * |u x| ≤ ∫ x in E, (u x ^ 2 + a ^ 2) := by
      refine integral_mono (hi.const_mul _) (hsq.add (integrable_const _)) fun x => ?_
      change 2 * a * |u x| ≤ u x ^ 2 + a ^ 2
      nlinarith [sq_nonneg (|u x| - a), sq_abs (u x)]
    rw [integral_const_mul, integral_add hsq (integrable_const _), setIntegral_const,
      smul_eq_mul] at h1
    have h2 : volume.real E * a ^ 2 ≤ B ^ 2 := by
      refine (mul_le_mul_of_nonneg_right hVE (sq_nonneg _)).trans (le_of_eq ?_)
      rw [ha]
      field_simp
    have h3 : 2 * a * ∫ x in E, |u x| ≤ 2 * a * (V * B) := by
      have e : 2 * a * (V * B) = 2 * B ^ 2 := by
        rw [ha]
        field_simp
      linarith
    exact le_of_mul_le_mul_left h3 (by positivity)

/-- The series of the annuli. -/
private noncomputable def annulusSum : ℝ :=
  ∑' i : ℕ, ((i : ℝ) + 1) ^ 3 * Real.exp (-(1 / 8 * i))

private theorem annulusSum_nonneg : 0 ≤ annulusSum :=
  tsum_nonneg fun _ => by positivity

/-- `|f * g_2(x) - c| ≤ C Λ^m 𝒳²` on the cell. -/
private theorem abs_heat_two_sub_le (hq : IsShape q Λ) {u : Vec 2 → ℝ} (hu : P7.Moderate u)
    (hul : ∀ K : Set (Vec 2), IsCompact K → MemLp u 2 (volume.restrict K)) {n : Fin 2 → ℤ}
    {x : Vec 2} (hx : x ∈ P7.unitBox n) {d D X : ℝ} (hD : 0 ≤ D) (hX : 1 ≤ X)
    (hgrow : ∀ R : ℝ, X ≤ R → ∫ z in ellipse q (intVec n) R, (u z - d) ^ 2 ≤ D ^ 2 * R ^ 4) :
    |heat q 2 u x - d| ≤ Real.exp (1 / 4) * annulusSum * (2 * Λ * D * X ^ 2) := by
  have hΛ : 0 < Λ := one_pos.trans_le (P7.one_le_lambda hq)
  have h2 : (0 : ℝ) < 2 := two_pos
  have hg := P7.integrable_gauss hq h2
  have hgx : Integrable fun z => gauss q 2 (x - z) := hg.comp_sub_left x
  have hgu : Integrable fun z => gauss q 2 (x - z) * u z := P7.integrable_gauss_mul hq hu h2 x
  have hdiff : Integrable fun z => gauss q 2 (x - z) * (u z - d) := by
    simp only [mul_sub]
    exact hgu.sub (hgx.mul_const d)
  have e : heat q 2 u x - d = ∫ z, gauss q 2 (x - z) * (u z - d) := by
    simp only [mul_sub]
    rw [integral_sub hgu (hgx.mul_const d), integral_mul_const,
      integral_sub_left_eq_self (gauss q 2) volume x, P7.integral_gauss hq h2, one_mul]
    rfl
  set w : ℕ → ℝ := fun i => Real.exp (1 / 4) * Real.exp (-(1 / 8 * i)) with hw
  set A : ℕ → Set (Vec 2) := fun i => ellipse q (intVec n) ((i : ℝ) + 1) with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i => P1.measurableSet_ellipse _ _ _
  have hxn : √(gaugeSq q (x - intVec n)) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]
    refine (gaugeSq_le_of_abs_le hq (s := 1 / 2) fun i => ?_).trans (by norm_num)
    have h1 := hx i (mem_univ i)
    change |x i - (n i : ℝ)| ≤ 1 / 2
    rw [abs_le]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hpt : ∀ z, ENNReal.ofReal |gauss q 2 (x - z) * (u z - d)| ≤
      ∑' i : ℕ, ENNReal.ofReal (w i) * (A i).indicator (fun z => ENNReal.ofReal |u z - d|) z := by
    intro z
    set i := ⌊√(gaugeSq q (z - intVec n))⌋₊ with hi
    have hzA : z ∈ A i := by
      rw [hA]
      change z ∈ ellipse q (intVec n) ((i : ℝ) + 1)
      rw [mem_ellipse_iff_sqrt (by positivity)]
      exact Nat.lt_floor_add_one _
    have hiN : (i : ℝ) ≤ √(gaugeSq q (z - intVec n)) := Nat.floor_le (Real.sqrt_nonneg _)
    refine le_trans ?_ (ENNReal.le_tsum i)
    rw [indicator_of_mem hzA, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_nonneg (P7.gauss_nonneg hq h2 _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hfar : (i : ℝ) - 2 ≤ gaugeSq q (x - z) := by
      have h0 : 0 ≤ gaugeSq q (x - z) := P7.gaugeSq_nonneg _ _
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h, Nat.cast_zero]
        linarith
      have h1 : (1 : ℝ) ≤ i := by exact_mod_cast h
      have h3 := gauge_triangle q (z - x) (x - intVec n)
      rw [sub_add_sub_cancel] at h3
      have h4 : gaugeSq q (z - x) = gaugeSq q (x - z) := by
        rw [← neg_sub, P7.gaugeSq_neg]
      rw [h4] at h3
      have h5 : (i : ℝ) - 1 ≤ √(gaugeSq q (x - z)) := by linarith
      have h6 : ((i : ℝ) - 1) ^ 2 ≤ gaugeSq q (x - z) := by
        refine (pow_le_pow_left₀ (by linarith) h5 2).trans (le_of_eq (Real.sq_sqrt h0))
      nlinarith
    have hpre : (4 * Real.pi * 2 * q.det)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have h1 := P7.one_le_det hq
      have h3 := Real.two_le_pi
      nlinarith
    have hexp : Real.exp (-(gaugeSq q (x - z)) / (4 * 2)) ≤ w i := by
      rw [hw]
      simp only
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    rw [gauss]
    exact (mul_le_mul hpre hexp (Real.exp_pos _).le zero_le_one).trans (le_of_eq (one_mul _))
  set T : ℝ := 2 * Λ * D * X ^ 2 with hT
  have hT0 : 0 ≤ T := by
    have : 0 ≤ X := zero_le_one.trans hX
    positivity
  have hann : ∀ i : ℕ, ∫ z in A i, |u z - d| ≤ T * ((i : ℝ) + 1) ^ 3 := by
    intro i
    have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hfin : volume (A i) ≠ ⊤ := volume_ellipse_ne_top hq _ _
    have : IsFiniteMeasure (volume.restrict (A i)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    have hbd : Bornology.IsBounded (A i) :=
      P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) _ _
    have hm : MemLp (fun z => u z - d) 2 (volume.restrict (A i)) :=
      (memLp_restrict_of_isBounded hbd hul).sub (memLp_const _)
    set R : ℝ := max X ((i : ℝ) + 1) with hR
    have hsub : A i ⊆ ellipse q (intVec n) R := fun z hz =>
      lt_of_lt_of_le hz (pow_le_pow_left₀ (show (0 : ℝ) ≤ (i : ℝ) + 1 by positivity)
        (le_max_right X ((i : ℝ) + 1)) 2)
    have hbdR : Bornology.IsBounded (ellipse q (intVec n) R) :=
      P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) _ _
    have : IsFiniteMeasure (volume.restrict (ellipse q (intVec n) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hbdR.measure_lt_top⟩
    have hmR : Integrable (fun z => (u z - d) ^ 2) (volume.restrict (ellipse q (intVec n) R)) :=
      ((memLp_restrict_of_isBounded hbdR hul).sub (memLp_const _)).integrable_sq
    have h1 : ∫ z in A i, (u z - d) ^ 2 ≤ (D * R ^ 2) ^ 2 := by
      refine (setIntegral_mono_set hmR (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE).trans
        ((hgrow R (le_max_left _ _)).trans (le_of_eq (by ring)))
    have h3 := setIntegral_abs_le hfin hm (V := 2 * Λ * ((i : ℝ) + 1)) (B := D * R ^ 2)
      (by positivity) (volume_ellipse_le hq hΛ.le (by positivity) _) (by positivity) h1
    refine h3.trans ?_
    have h4 : R ≤ X * ((i : ℝ) + 1) := max_le (le_mul_of_one_le_right (zero_le_one.trans hX) hi1)
      (le_mul_of_one_le_left (by positivity) hX)
    have h5 : R ^ 2 ≤ (X * ((i : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (le_trans (zero_le_one.trans hX) (le_max_left _ _)) h4 2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hD)
      (by positivity)).trans (le_of_eq ?_)
    rw [hT]
    ring
  have hsum : Summable fun i : ℕ => ((i : ℝ) + 1) ^ 3 * Real.exp (-(1 / 8 * i)) :=
    P7.summable_add_one_pow_mul_exp 3 (by norm_num)
  have hum : AEMeasurable (fun z => ENNReal.ofReal |u z - d|) volume :=
    ((hu.1.aemeasurable.sub_const d).norm).ennreal_ofReal
  have hlin : ∫⁻ z, ENNReal.ofReal |gauss q 2 (x - z) * (u z - d)| ≤
      ENNReal.ofReal (Real.exp (1 / 4) * annulusSum * T) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_tsum fun i => (hum.indicator (hAm i)).const_mul _]
    have hterm : ∀ i : ℕ, ∫⁻ z, ENNReal.ofReal (w i) *
          (A i).indicator (fun z => ENNReal.ofReal |u z - d|) z ≤
        ENNReal.ofReal (Real.exp (1 / 4) * T *
          (((i : ℝ) + 1) ^ 3 * Real.exp (-(1 / 8 * i)))) := by
      intro i
      rw [lintegral_const_mul'' _ (hum.indicator (hAm i)), lintegral_indicator (hAm i)]
      have hbd : Bornology.IsBounded (A i) :=
        P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) _ _
      have : IsFiniteMeasure (volume.restrict (A i)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hbd.measure_lt_top⟩
      have hi : Integrable (fun z => |u z - d|) (volume.restrict (A i)) :=
        (((memLp_restrict_of_isBounded hbd hul).sub (memLp_const d)).integrable one_le_two).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_left (hann i) (by positivity)).trans (le_of_eq ?_)
      rw [hw]
      ring
    refine (ENNReal.tsum_le_tsum hterm).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hsum.mul_left _),
      tsum_mul_left, annulusSum]
    congr 1
    ring
  rw [e]
  have h1 : |∫ z, gauss q 2 (x - z) * (u z - d)| ≤ ∫ z, |gauss q 2 (x - z) * (u z - d)| :=
    abs_integral_le_integral_abs
  refine h1.trans ?_
  have hb0 : 0 ≤ Real.exp (1 / 4) * annulusSum * T :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le annulusSum_nonneg) hT0
  rw [← ENNReal.ofReal_le_ofReal_iff hb0,
    ofReal_integral_eq_lintegral_ofReal hdiff.abs (ae_of_all _ fun _ => abs_nonneg _)]
  exact hlin

/-- `‖φ_e - φ_e * g_2‖_{E_ρ(y)}` is bounded by the mean square of `𝒳(n)²` over the cells which meet
`E_ρ(y)`. -/
theorem exists_l2Norm_sub_heat_two_le (c : Consts) (hc : c.IsValid) :
    ∃ (m : ℕ) (K : ℝ), 0 ≤ K ∧
      ∀ (Λ : ℝ) (sbar : Mat 2) (a : CoeffSpace 2) (φ σ : Potential) (X H : (Fin 2 → ℤ) → ℝ),
        IsHomSample c Λ sbar a φ σ X H → ∀ (y : Vec 2) (ρ : ℝ), 2 ≤ ρ → ∀ e : Vec 2,
          l2Norm (ellipse (shape sbar) y ρ)
              (fun x => φ.valAt e x - heat (shape sbar) 2 (φ.valAt e) x) ≤
            K * Λ ^ m * vecLen e *
              √(((cellsMeeting (shape sbar) y ρ).card : ℝ)⁻¹ *
                ∑ n ∈ cellsMeeting (shape sbar) y ρ, X n ^ 4) := by
  obtain ⟨mG, CG, hCG1, hG⟩ := Growth.proof c hc
  have hCG0 : 0 ≤ CG := zero_le_one.trans hCG1
  set S : ℝ := Real.exp (1 / 4) * annulusSum * (2 * √CG) with hS
  have hS0 : 0 ≤ S := by
    have := annulusSum_nonneg
    positivity
  set K₀ : ℝ := 2 * CG + 2 * S ^ 2 with hK0
  have hK00 : 0 ≤ K₀ := by positivity
  refine ⟨mG + 1, 2 * √K₀, by positivity, ?_⟩
  intro Λ sbar a φ σ X H h y ρ hρ e
  obtain ⟨q, hq⟩ : ∃ q, q = shape sbar := ⟨_, rfl⟩
  rw [← hq]
  have hsh : IsShape q Λ := hq ▸ h.isHomMatrix.isShape
  have hΛ1 : 1 ≤ Λ := h.isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hρ0 : 0 < ρ := lt_of_lt_of_le two_pos hρ
  have hgr : HasGrowth q φ := hq ▸ (hasGrowth_of_isHomSample hc h).1
  have hmod : P7.Moderate (φ.valAt e) := P7.moderate_valAt hsh hgr e
  have hloc := P7.memLp_valAt hgr e
  set u : Vec 2 → ℝ := φ.valAt e with hu
  set w : Vec 2 → ℝ := fun x => u x - heat q 2 u x with hw
  have hcont : Continuous (heat q 2 u) := P7.continuous_heat hsh hmod two_pos
  have hwm : ∀ U : Set (Vec 2), Bornology.IsBounded U → MemLp w 2 (volume.restrict U) :=
    fun U hU => (memLp_restrict_of_isBounded hU hloc).sub
      (P7.memLp_heat_restrict hsh hmod two_pos hU)
  set D : ℝ := √CG * Λ ^ mG * vecLen e with hD
  have hlen : 0 ≤ vecLen e := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := by positivity
  have hD2 : CG * Λ ^ mG * vecNormSq e ≤ D ^ 2 := by
    have h1 : vecLen e ^ 2 = vecNormSq e := Real.sq_sqrt (vecNormSq_nonneg e)
    rw [hD, mul_pow, mul_pow, Real.sq_sqrt hCG0, h1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCG0) (vecNormSq_nonneg e)
    exact le_self_pow₀ (one_le_pow₀ hΛ1) two_ne_zero
  -- the bound on one cell
  have hcell : ∀ n : Fin 2 → ℤ, ∫ x in P7.unitBox n, w x ^ 2 ≤
      K₀ * (Λ ^ (mG + 1) * vecLen e) ^ 2 * X n ^ 4 := by
    intro n
    have hnear : nearest 1 (intVec n) = n := by
      funext i
      change ⌊(n i : ℝ) / 1 + 1 / 2⌋ = n i
      rw [div_one, Int.floor_intCast_add]
      norm_num
    have hX1 : 1 ≤ X n := h.one_le_X n
    obtain ⟨d, d', hg⟩ := hG Λ sbar a φ σ X H h (intVec n) e
    rw [hnear, ← hq] at hg
    have hgrow : ∀ R : ℝ, X n ≤ R →
        ∫ z in ellipse q (intVec n) R, (u z - d) ^ 2 ≤ D ^ 2 * R ^ 4 := by
      intro R hR
      have hbd : Bornology.IsBounded (ellipse q (intVec n) R) :=
        P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) _ _
      have : IsFiniteMeasure (volume.restrict (ellipse q (intVec n) R)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hbd.measure_lt_top⟩
      have i1 : Integrable (fun z => (u z - d) ^ 2) (volume.restrict (ellipse q (intVec n) R)) :=
        ((memLp_restrict_of_isBounded hbd hloc).sub (memLp_const _)).integrable_sq
      have i2 : Integrable (fun z => (σ.valAt e z - d') ^ 2)
          (volume.restrict (ellipse q (intVec n) R)) :=
        ((memLp_restrict_of_isBounded hbd fun K hK =>
          (isH1Loc_valAt h.stream_isH1Loc e).memL2 K hK (subset_univ _)).sub
            (memLp_const _)).integrable_sq
      have h1 := hg R hR
      rw [← hu, integral_add i1 i2] at h1
      have h2 : 0 ≤ ∫ z in ellipse q (intVec n) R, (σ.valAt e z - d') ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hD2 (show (0 : ℝ) ≤ R ^ 4 by positivity)
      linarith
    have hbox : Bornology.IsBounded (P7.unitBox n) :=
      (Bornology.IsBounded.pi fun i => Metric.isBounded_Ico _ _)
    have hboxfin : volume (P7.unitBox n) ≠ ⊤ := by
      rw [P7.volume_unitBox]
      exact ENNReal.one_ne_top
    have : IsFiniteMeasure (volume.restrict (P7.unitBox n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hboxfin.lt_top⟩
    have hsub : P7.unitBox n ⊆ ellipse q (intVec n) (X n) := by
      intro x hx
      rw [mem_ellipse_iff_sqrt (zero_le_one.trans hX1)]
      refine lt_of_lt_of_le (b := (1 : ℝ)) ?_ hX1
      rw [Real.sqrt_lt' one_pos]
      refine (gaugeSq_le_of_abs_le hsh (s := 1 / 2) fun i => ?_).trans_lt (by norm_num)
      have h1 := hx i (mem_univ i)
      change |x i - (n i : ℝ)| ≤ 1 / 2
      rw [abs_le]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hbdX : Bornology.IsBounded (ellipse q (intVec n) (X n)) :=
      P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) _ _
    have : IsFiniteMeasure (volume.restrict (ellipse q (intVec n) (X n))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hbdX.measure_lt_top⟩
    have iX : Integrable (fun z => (u z - d) ^ 2)
        (volume.restrict (ellipse q (intVec n) (X n))) :=
      ((memLp_restrict_of_isBounded hbdX hloc).sub (memLp_const _)).integrable_sq
    have h1 : ∫ x in P7.unitBox n, (u x - d) ^ 2 ≤ D ^ 2 * X n ^ 4 :=
      (setIntegral_mono_set iX (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallyLE).trans
        (hgrow _ le_rfl)
    set T : ℝ := S * (Λ ^ (mG + 1) * vecLen e) * X n ^ 2 with hT
    have h2 : ∀ x ∈ P7.unitBox n, (heat q 2 u x - d) ^ 2 ≤ T ^ 2 := by
      intro x hx
      have h3 := abs_heat_two_sub_le hsh hmod hloc hx hD0 hX1 hgrow
      have e3 : Real.exp (1 / 4) * annulusSum * (2 * Λ * D * X n ^ 2) = T := by
        rw [hT, hS, hD, pow_succ]
        ring
      rw [e3] at h3
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have iu : Integrable (fun x => (u x - d) ^ 2) (volume.restrict (P7.unitBox n)) :=
      ((memLp_restrict_of_isBounded hbox hloc).sub (memLp_const _)).integrable_sq
    have iw : Integrable (fun x => w x ^ 2) (volume.restrict (P7.unitBox n)) :=
      (hwm _ hbox).integrable_sq
    have h4 : ∫ x in P7.unitBox n, w x ^ 2 ≤
        ∫ x in P7.unitBox n, (2 * (u x - d) ^ 2 + 2 * T ^ 2) := by
      refine setIntegral_mono_on iw ((iu.const_mul 2).add (integrable_const _))
        (P7.measurableSet_unitBox n) fun x hx => ?_
      have h5 := h2 x hx
      have e5 : w x = (u x - d) - (heat q 2 u x - d) := by
        rw [hw]
        ring
      rw [e5]
      nlinarith [sq_nonneg (u x - d + (heat q 2 u x - d))]
    rw [integral_add (iu.const_mul 2) (integrable_const _), integral_const_mul,
      setIntegral_const, measureReal_def, P7.volume_unitBox, ENNReal.toReal_one, one_smul] at h4
    refine h4.trans ?_
    have hE : D ^ 2 ≤ CG * (Λ ^ (mG + 1) * vecLen e) ^ 2 := by
      rw [hD, mul_pow, mul_pow, Real.sq_sqrt hCG0, mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) hCG0
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ1 (Nat.le_succ _)) hlen
    have h6 := mul_le_mul_of_nonneg_right hE (show (0 : ℝ) ≤ X n ^ 4 by
      exact pow_nonneg (zero_le_one.trans hX1) 4)
    have e7 : T ^ 2 = S ^ 2 * (Λ ^ (mG + 1) * vecLen e) ^ 2 * X n ^ 4 := by
      rw [hT]
      ring
    rw [e7, hK0]
    linarith
  -- the cells which meet the ellipse
  set N := cellsMeeting q y ρ with hN
  have hNne : N.Nonempty := cellsMeeting_nonempty hsh y hρ0
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast hNne.card_pos
  have hE : Bornology.IsBounded (ellipse q y ρ) :=
    P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) _ _
  have hbox : ∀ n : Fin 2 → ℤ, Bornology.IsBounded (P7.unitBox n) := fun n =>
    Bornology.IsBounded.pi fun i => Metric.isBounded_Ico _ _
  have hUi : IntegrableOn (fun x => w x ^ 2) (⋃ n ∈ N, P7.unitBox n) :=
    (hwm _ ((Bornology.isBounded_biUnion_finset N).2 fun n _ => hbox n)).integrable_sq
  have h1 : ∫ x in ellipse q y ρ, w x ^ 2 ≤
      ∑ n ∈ N, K₀ * (Λ ^ (mG + 1) * vecLen e) ^ 2 * X n ^ 4 := by
    refine (setIntegral_mono_set hUi (ae_of_all _ fun _ => sq_nonneg _)
      (ellipse_subset_cells hsh y ρ).eventuallyLE).trans ?_
    rw [integral_biUnion_finset N (fun n _ => P7.measurableSet_unitBox n)
      (pairwise_disjoint_unitBox.set_pairwise _)
      fun n _ => (hwm _ (hbox n)).integrable_sq]
    exact Finset.sum_le_sum fun n _ => hcell n
  have hvol : 0 < volume.real (ellipse q y ρ) := by
    have h2 := card_cellsMeeting_le hsh y hρ
    rw [← hN] at h2
    linarith
  have h3 : volumeAverage (ellipse q y ρ) (fun x => w x ^ 2) ≤
      (2 * √K₀ * (Λ ^ (mG + 1) * vecLen e)) ^ 2 * ((N.card : ℝ)⁻¹ * ∑ n ∈ N, X n ^ 4) := by
    have h4 : (volume.real (ellipse q y ρ))⁻¹ ≤ 4 * (N.card : ℝ)⁻¹ := by
      have h2 := card_cellsMeeting_le hsh y hρ
      rw [← hN] at h2
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hvol hcard]
      linarith
    change (volume.real (ellipse q y ρ))⁻¹ * ∫ x in ellipse q y ρ, w x ^ 2 ≤ _
    have h5 : 0 ≤ ∫ x in ellipse q y ρ, w x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    refine (mul_le_mul h4 h1 h5 (by positivity)).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    have e8 : (2 * √K₀) ^ 2 = 4 * K₀ := by
      rw [mul_pow, Real.sq_sqrt hK00]
      norm_num
    rw [mul_pow (2 * √K₀), e8]
    ring
  refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

end HDHC.Plane.P8
