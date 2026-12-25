import HDHCPlane.Defs.Kernel
import HDHCPlane.Proofs.Cube.EllipseFacts
import HDHCPlane.Proofs.Kernel.ApproxIdentity
import HDHCPlane.Proofs.Kernel.HeatPotential.Semigroup
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian averages of functions of polynomial growth

A function whose squares have integrals at most `K r⁴` over `E_r(n)`, `r ≥ X`, has Gaussian averages
about `n` of size `K^{1/2} X²`; and a Gaussian about a point of `E_1(n)` is bounded by one about `n`
at twice the time.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HDHC.Plane.P12

variable {q : Mat 2} {Λ s : ℝ}

theorem gaugeSq_add_le (q : Mat 2) (u v : Vec 2) :
    gaugeSq q (u + v) ≤ 2 * gaugeSq q u + 2 * gaugeSq q v := by
  have h : matVecMul q⁻¹ (u + v) = matVecMul q⁻¹ u + matVecMul q⁻¹ v := by
    funext i
    simp only [matVecMul, Pi.add_apply, ← Finset.sum_add_distrib, mul_add]
  simp only [gaugeSq, h, vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (matVecMul q⁻¹ u i - matVecMul q⁻¹ v i)]

theorem gauss_le_two_mul_gauss (h : IsShape q Λ) (hs : 0 < s) (y : Vec 2) :
    gauss q s y ≤ 2 * gauss q (2 * s) y := by
  have hd := P7.det_pos' h
  have e : (4 * Real.pi * s * q.det)⁻¹ = 2 * (4 * Real.pi * (2 * s) * q.det)⁻¹ := by
    have := hd.ne'
    have := Real.pi_ne_zero
    have := hs.ne'
    field_simp
  rw [gauss, gauss, e, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (by positivity)) zero_le_two
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (P7.gaugeSq_nonneg _ _) (by positivity) (by linarith)

/-- `g_s(x - z) ≤ 2 e^{1/(4s)} g_{2s}(n - z)` for `x ∈ Ē_1(n)`. -/
theorem gauss_shift_le (h : IsShape q Λ) (hs : 0 < s) {x n : Vec 2} (hx : gaugeSq q (x - n) ≤ 1)
    (z : Vec 2) :
    gauss q s (x - z) ≤ 2 * Real.exp (1 / (4 * s)) * gauss q (2 * s) (n - z) := by
  have hd := P7.det_pos' h
  have key : gaugeSq q (n - z) ≤ 2 * gaugeSq q (x - z) + 2 := by
    have h1 := gaugeSq_add_le q (x - z) (-(x - n))
    have e : x - z + -(x - n) = n - z := by abel
    rw [e, P7.gaugeSq_neg] at h1
    linarith
  have e : (4 * Real.pi * s * q.det)⁻¹ = 2 * (4 * Real.pi * (2 * s) * q.det)⁻¹ := by
    have := hd.ne'
    have := Real.pi_ne_zero
    have := hs.ne'
    field_simp
  have hexp : Real.exp (-(gaugeSq q (x - z)) / (4 * s)) ≤
      Real.exp (1 / (4 * s)) * Real.exp (-(gaugeSq q (n - z)) / (4 * (2 * s))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have e2 : 1 / (4 * s) + -(gaugeSq q (n - z)) / (4 * (2 * s)) =
        -((gaugeSq q (n - z) - 2) / (8 * s)) := by
      field_simp
      ring
    have e3 : -(gaugeSq q (x - z)) / (4 * s) = -(2 * gaugeSq q (x - z) / (8 * s)) := by
      field_simp
      ring
    rw [e2, e3, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [gauss, gauss, e]
  calc 2 * (4 * Real.pi * (2 * s) * q.det)⁻¹ * Real.exp (-(gaugeSq q (x - z)) / (4 * s))
      ≤ 2 * (4 * Real.pi * (2 * s) * q.det)⁻¹ *
          (Real.exp (1 / (4 * s)) * Real.exp (-(gaugeSq q (n - z)) / (4 * (2 * s)))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- The sum over the shells `k X ≤ |𝐪⁻¹ (z - n)| < (k + 1) X`. -/
theorem integral_gauss_mul_sq_le (h : IsShape q Λ) (hs : 1 ≤ s)
    (hsum : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 4 * Real.exp (-(1 / (4 * s) * k)))
    {n : Vec 2} {X K : ℝ} (hX : 1 ≤ X) (hK : 0 ≤ K) {w : Vec 2 → ℝ}
    (hw : AEStronglyMeasurable w volume)
    (hint : ∀ r : ℝ, IntegrableOn (fun x => w x ^ 2) (ellipse q n r))
    (hgr : ∀ r : ℝ, X ≤ r → ∫ x in ellipse q n r, w x ^ 2 ≤ K * r ^ 4) :
    Integrable (fun z => gauss q s (n - z) * w z ^ 2) ∧
      ∫ z, gauss q s (n - z) * w z ^ 2 ≤
        K * X ^ 4 * ∑' k : ℕ, ((k : ℝ) + 1) ^ 4 * Real.exp (-(1 / (4 * s) * k)) := by
  have hs0 : 0 < s := one_pos.trans_le hs
  have hd := P7.one_le_det h
  set T := ∑' k : ℕ, ((k : ℝ) + 1) ^ 4 * Real.exp (-(1 / (4 * s) * k)) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun k => by positivity
  have hnn : ∀ z, 0 ≤ gauss q s (n - z) * w z ^ 2 := fun z =>
    mul_nonneg (P7.gauss_nonneg h hs0 _) (sq_nonneg _)
  have hm : AEStronglyMeasurable (fun z => gauss q s (n - z) * w z ^ 2) volume :=
    ((P7.continuous_gauss q s).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (hw.pow 2)
  set A : ℕ → Set (Vec 2) := fun k =>
    {z | ((k : ℝ) * X) ^ 2 ≤ gaugeSq q (z - n) ∧ z ∈ ellipse q n (((k : ℝ) + 1) * X)} with hA
  have hcover : (⋃ k, A k) = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    set a := √(gaugeSq q (z - n)) with ha
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have ha2 : a ^ 2 = gaugeSq q (z - n) := Real.sq_sqrt (P7.gaugeSq_nonneg _ _)
    have hX0 : 0 < X := one_pos.trans_le hX
    have h1 := Nat.floor_le (div_nonneg ha0 hX0.le)
    have h2 := Nat.lt_floor_add_one (a / X)
    rw [le_div_iff₀ hX0] at h1
    rw [div_lt_iff₀ hX0] at h2
    refine ⟨⌊a / X⌋₊, ?_, ?_⟩
    · rw [← ha2]
      exact pow_le_pow_left₀ (by positivity) h1 2
    · change gaugeSq q (z - n) < _
      rw [← ha2]
      exact pow_lt_pow_left₀ h2 ha0 two_ne_zero
  have shell : ∀ k : ℕ, ∫⁻ z in A k, ENNReal.ofReal (gauss q s (n - z) * w z ^ 2) ≤
      ENNReal.ofReal (K * X ^ 4 * (((k : ℝ) + 1) ^ 4 * Real.exp (-(1 / (4 * s) * k)))) := by
    intro k
    set e := Real.exp (-(1 / (4 * s) * k)) with he
    set E := ellipse q n (((k : ℝ) + 1) * X) with hE
    have hXk : X ≤ ((k : ℝ) + 1) * X :=
      le_mul_of_one_le_left (zero_le_one.trans hX) (by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith)
    have hAm : MeasurableSet (A k) := by
      have hc : Continuous fun z : Vec 2 => gaugeSq q (z - n) :=
        (P7.continuous_gaugeSq q).comp (continuous_id.sub continuous_const)
      have h1 : MeasurableSet {z : Vec 2 | ((k : ℝ) * X) ^ 2 ≤ gaugeSq q (z - n)} :=
        (isClosed_le continuous_const hc).measurableSet
      exact h1.inter (P1.measurableSet_ellipse _ _ _)
    have hpt : ∀ z ∈ A k, ENNReal.ofReal (gauss q s (n - z) * w z ^ 2) ≤
        ENNReal.ofReal e * ENNReal.ofReal (w z ^ 2) := by
      intro z hz
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have h1 : (4 * Real.pi * s * q.det)⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ?_ hd)
        nlinarith [Real.pi_gt_three]
      have h2 : Real.exp (-(gaugeSq q (n - z)) / (4 * s)) ≤ e := by
        rw [he, Real.exp_le_exp, neg_div, neg_le_neg_iff, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have e1 : n - z = -(z - n) := (neg_sub _ _).symm
        rw [e1, P7.gaugeSq_neg]
        refine le_trans ?_ hz.1
        have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow two_ne_zero k
        refine hk.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) ?_ 2)
        exact le_mul_of_one_le_right (Nat.cast_nonneg k) hX
      exact (mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans (le_of_eq (one_mul _))
    have h3 : ∫⁻ z in E, ENNReal.ofReal (w z ^ 2) =
        ENNReal.ofReal (∫ z in E, w z ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hint _) (ae_of_all _ fun _ => sq_nonneg _)).symm
    calc ∫⁻ z in A k, ENNReal.ofReal (gauss q s (n - z) * w z ^ 2)
        ≤ ∫⁻ z in A k, ENNReal.ofReal e * ENNReal.ofReal (w z ^ 2) :=
          setLIntegral_mono' hAm hpt
      _ = ENNReal.ofReal e * ∫⁻ z in A k, ENNReal.ofReal (w z ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal e * ∫⁻ z in E, ENNReal.ofReal (w z ^ 2) :=
          mul_le_mul_right (lintegral_mono_set fun z hz => hz.2) _
      _ ≤ ENNReal.ofReal e * ENNReal.ofReal (K * (((k : ℝ) + 1) * X) ^ 4) := by
          rw [h3]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hgr _ hXk)) _
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          ring
  have hsum' : Summable fun k : ℕ =>
      K * X ^ 4 * (((k : ℝ) + 1) ^ 4 * Real.exp (-(1 / (4 * s) * k))) := hsum.mul_left _
  have total : ∫⁻ z, ENNReal.ofReal (gauss q s (n - z) * w z ^ 2) ≤
      ENNReal.ofReal (K * X ^ 4 * T) := by
    rw [← setLIntegral_univ, ← hcover]
    refine (lintegral_iUnion_le _ _).trans ((ENNReal.tsum_le_tsum shell).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum', tsum_mul_left]
  have hi : Integrable (fun z => gauss q s (n - z) * w z ^ 2) :=
    (lintegral_ofReal_ne_top_iff_integrable hm (ae_of_all _ hnn)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top total)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hK (by positivity)) hT0)] at total
  exact total

/-- `∫ g_s(n - z) |w| ≤ (∫ g_s(n - z) w²)^{1/2}`. -/
theorem integral_gauss_mul_abs_le (h : IsShape q Λ) (hs : 0 < s) {n : Vec 2} {w : Vec 2 → ℝ}
    (hw : AEStronglyMeasurable w volume)
    (hi : Integrable fun z => gauss q s (n - z) * w z ^ 2) {B : ℝ}
    (hB : ∫ z, gauss q s (n - z) * w z ^ 2 ≤ B) :
    Integrable (fun z => gauss q s (n - z) * |w z|) ∧
      ∫ z, gauss q s (n - z) * |w z| ≤ √B := by
  have hg : Integrable fun z => gauss q s (n - z) := (P7.integrable_gauss h hs).comp_sub_left n
  have hnn : ∀ z, 0 ≤ gauss q s (n - z) := fun z => P7.gauss_nonneg h hs _
  have hi1 : Integrable fun z => gauss q s (n - z) * |w z| := by
    refine ((hg.add hi).div_const 2).mono'
      (((P7.continuous_gauss q s).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hw.norm)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hnn z), Real.norm_eq_abs, abs_abs, Pi.add_apply]
    have : |w z| ≤ (1 + w z ^ 2) / 2 := by
      nlinarith [sq_nonneg (|w z| - 1), sq_abs (w z)]
    have := mul_le_mul_of_nonneg_left this (hnn z)
    linarith
  refine ⟨hi1, ?_⟩
  have e1 : ∫ z, gauss q s (n - z) * |w z| = ∫ u, gauss q s u * |w (n - u)| := by
    rw [← integral_sub_left_eq_self (fun u => gauss q s u * |w (n - u)|) volume n]
    simp only [sub_sub_cancel]
  have e2 : ∫ z, gauss q s (n - z) * w z ^ 2 = ∫ u, gauss q s u * |w (n - u)| ^ 2 := by
    rw [← integral_sub_left_eq_self (fun u => gauss q s u * |w (n - u)| ^ 2) volume n]
    simp only [sub_sub_cancel, sq_abs]
  have hw' : AEStronglyMeasurable (fun u => |w (n - u)|) volume := by
    have := hw.norm.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume n).quasiMeasurePreserving
    exact this
  have hi' : Integrable fun u => gauss q s u * |w (n - u)| ^ 2 := by
    refine (hi.comp_sub_left n).congr (ae_of_all _ fun u => ?_)
    simp only [sub_sub_cancel, sq_abs]
  have := P7.sq_integral_gauss_mul_le h hs hw' hi'
  rw [← e1, ← e2] at this
  exact Real.le_sqrt_of_sq_le (this.trans hB)

/-- `u * g_4 - c` and its first derivatives on `Ē_1(n)`. -/
theorem exists_heat_tail :
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ (n : Vec 2) (X K c : ℝ)
      (u : Vec 2 → ℝ), 1 ≤ X → 0 ≤ K → P7.Moderate u →
      (∀ r : ℝ, IntegrableOn (fun x => (u x - c) ^ 2) (ellipse q n r)) →
      (∀ r : ℝ, X ≤ r → ∫ x in ellipse q n r, (u x - c) ^ 2 ≤ K * r ^ 4) →
      ∀ x : Vec 2, gaugeSq q (x - n) ≤ 1 →
        |heat q 4 u x - c| ≤ S₀ * √K * X ^ 2 ∧
          ∀ k, |grad (heat q 4 u) x k| ≤ S₀ * √K * X ^ 2 := by
  obtain ⟨Cg, hCg, hgrad⟩ := P7.exists_abs_grad_gauss_le
  have hsum : Summable fun k : ℕ => ((k : ℝ) + 1) ^ 4 * Real.exp (-(1 / (4 * 16) * k)) :=
    P7.summable_add_one_pow_mul_exp 4 (by norm_num)
  set T := ∑' k : ℕ, ((k : ℝ) + 1) ^ 4 * Real.exp (-(1 / (4 * 16) * k)) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun k => by positivity
  refine ⟨(8 + 4 * Cg) * √T, by positivity, ?_⟩
  intro Λ q h n X K c u hX hK hu hint hgr x hx
  have hconst : P7.Moderate fun _ : Vec 2 => c :=
    P7.moderate_of_bounded aestronglyMeasurable_const (M := |c|) fun _ => le_rfl
  have hw : P7.Moderate fun z => u z - c := by
    refine ⟨hu.1.sub aestronglyMeasurable_const, fun a ha => ?_⟩
    refine ((hu.2 a ha).sub (hconst.2 a ha)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, sub_mul]
  obtain ⟨i2, b2⟩ := integral_gauss_mul_sq_le h (s := 16) (by norm_num) hsum hX hK hw.1 hint hgr
  obtain ⟨i1, b1⟩ := integral_gauss_mul_abs_le h (by norm_num) hw.1 i2 b2
  rw [← hT] at b1
  have hroot : √(K * X ^ 4 * T) = √K * X ^ 2 * √T := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK,
      show X ^ 4 = (X ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg X)]
  rw [hroot] at b1
  -- a kernel bounded by `M g_8(x - z)` has a small integral against `u - c`
  have he : Real.exp (1 / (4 * 8)) ≤ 2 := by
    have h1 := Real.abs_exp_sub_one_le (x := 1 / (4 * 8)) (by norm_num)
    have h2 := (abs_le.1 h1).2
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / (4 * 8))] at h2
    linarith
  have h8 : ∀ z, gauss q 8 (x - z) ≤ 4 * gauss q 16 (n - z) := by
    intro z
    have h1 := gauss_shift_le h (s := 8) (by norm_num) hx z
    rw [show (2 : ℝ) * 8 = 16 by norm_num] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact P7.gauss_nonneg h (by norm_num) _
  have main : ∀ (k : Vec 2 → ℝ) (M : ℝ), 0 ≤ M → (∀ z, |k z| ≤ M * gauss q 8 (x - z)) →
      |∫ z, k z * (u z - c)| ≤ 4 * M * (√K * X ^ 2 * √T) := by
    intro k M hM hk
    have hb : ∀ᵐ z ∂volume, ‖k z * (u z - c)‖ ≤ 4 * M * (gauss q 16 (n - z) * |u z - c|) := by
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul_of_nonneg_right ((hk z).trans
        (mul_le_mul_of_nonneg_left (h8 z) hM)) (abs_nonneg _)).trans (le_of_eq ?_)
      ring
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i1.const_mul _) hb).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left b1 (by positivity)
  have hfin : ∀ M : ℝ, M ≤ 2 + Cg →
      4 * M * (√K * X ^ 2 * √T) ≤ (8 + 4 * Cg) * √T * √K * X ^ 2 := by
    intro M hM
    have h0 : 0 ≤ √K * X ^ 2 * √T := by positivity
    calc 4 * M * (√K * X ^ 2 * √T) ≤ (8 + 4 * Cg) * (√K * X ^ 2 * √T) :=
          mul_le_mul_of_nonneg_right (by linarith) h0
      _ = _ := by ring
  have hsub : heat q 4 (fun z => u z - c) = fun y => heat q 4 u y - c := by
    funext y
    have i1' := P7.integrable_gauss_mul h hu (by norm_num : (0 : ℝ) < 4) y
    have i2' := P7.integrable_gauss_mul h hconst (by norm_num : (0 : ℝ) < 4) y
    have i3 : ∫ z, gauss q 4 (y - z) * c = c := by
      rw [integral_mul_const, integral_sub_left_eq_self (gauss q 4) volume y,
        P7.integral_gauss h (by norm_num), one_mul]
    simp only [heat, mul_sub]
    rw [integral_sub i1' i2', i3]
  constructor
  · have e : heat q 4 u x - c = ∫ z, gauss q 4 (x - z) * (u z - c) := (congrFun hsub x).symm
    rw [e]
    refine (main _ 2 zero_le_two fun z => ?_).trans (hfin 2 (by linarith))
    rw [abs_of_nonneg (P7.gauss_nonneg h (by norm_num) _)]
    have := gauss_le_two_mul_gauss h (s := 4) (by norm_num) (x - z)
    rwa [show (2 : ℝ) * 4 = 8 by norm_num] at this
  · intro k
    have e : grad (heat q 4 u) x k = ∫ z, grad (gauss q 4) (x - z) k * (u z - c) := by
      rw [← P7.grad_heat h hw (by norm_num : (0 : ℝ) < 4), hsub]
      simp only [grad, fderiv_sub_const]
    rw [e]
    refine (main _ Cg hCg fun z => ?_).trans (hfin Cg (by linarith))
    have h1 := hgrad Λ q h 4 (by norm_num) (x - z) k
    rw [show (2 : ℝ) * 4 = 8 by norm_num] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (P7.gauss_nonneg h (by norm_num) _))
    refine mul_le_of_le_one_right hCg ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)

end HDHC.Plane.P12
