module

public import HDHC.Statements.Walk.SplitAverage
public import HDHC.Proofs.Walk.AffineEnvironment
public import HDHC.Proofs.Walk.EnergyIdentity.Forms

/-!
# Splitting an average: proof

Target `HDHC.SplitAverage.Stmt`. With the random measure `Σ_z π_z m|_{P_z}`, of total mass at least
`d`, one has pointwise `∫ v² ≤ ∫ |v - b|² + d⁻¹ (∫ v)²`; its mean is `[v²]_m` by stationarity, and
`∫ v_j` is a difference of the mass averages `F_π`, which have mean zero.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

namespace WalkW7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The area of the contacts of the positive faces of one cell is `d`. -/
theorem sum_contactArea_facePlace (d n : ℕ) :
    ∑ _p : FacePlace d n, contactArea d n = (d : ℝ) := by
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun i _ => sum_contactArea_face (n := n) i]
  simp

/-- A sum over `P_z` of a stationary quantity has the same integral as the sum over `P_0`. -/
theorem integral_faceSum_eq (hE : E.IsEnvironment s K U) (z : Fin d → ℤ)
    {f : Sample d S → Contact d n → ℝ}
    (hf : ∀ᵐ x ∂E.law, ∀ y, f (shiftSample z x) y = f x (shiftContact z y))
    (hm : AEStronglyMeasurable (fun x => faceSum 0 (f x)) E.law) :
    ∫ x, faceSum z (f x) ∂E.law = ∫ x, faceSum 0 (f x) ∂E.law := by
  rw [← integral_comp_shift hE z hm]
  refine integral_congr_ae (hf.mono fun x hx => ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hx]
  exact congrArg _ (Prod.ext (zero_add z).symm rfl)

theorem integrable_faceSum_of_shift (hE : E.IsEnvironment s K U) (z : Fin d → ℤ)
    {f : Sample d S → Contact d n → ℝ}
    (hf : ∀ᵐ x ∂E.law, ∀ y, f (shiftSample z x) y = f x (shiftContact z y))
    (hi : Integrable (fun x => faceSum 0 (f x)) E.law) :
    Integrable (fun x => faceSum z (f x)) E.law := by
  refine ((measurePreserving_shift hE z).integrable_comp_of_integrable hi).congr
    (hf.mono fun x hx => ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hx]
  exact congrArg _ (Prod.ext (zero_add z) rfl)

/-- The pointwise inequality for a measure of mass at least `d`. -/
theorem sum_mul_sq_le {ι : Type*} (A : Finset ι) (w v : ι → ℝ) (b : ℝ) {D : ℝ} (hD : 0 < D)
    (hM : D ≤ ∑ i ∈ A, w i) :
    ∑ i ∈ A, w i * v i ^ 2 ≤
      ∑ i ∈ A, w i * (v i - b) ^ 2 + D⁻¹ * (∑ i ∈ A, w i * v i) ^ 2 := by
  have h : ∑ i ∈ A, w i * (v i - b) ^ 2 =
      ∑ i ∈ A, w i * v i ^ 2 - 2 * b * ∑ i ∈ A, w i * v i + b ^ 2 * ∑ i ∈ A, w i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  set G := ∑ i ∈ A, w i * v i with hG
  have h1 : b ^ 2 * D ≤ b ^ 2 * ∑ i ∈ A, w i := mul_le_mul_of_nonneg_left hM (sq_nonneg _)
  have h2 : b ^ 2 * D - 2 * b * G + D⁻¹ * G ^ 2 = D⁻¹ * (b * D - G) ^ 2 := by
    field_simp
    ring
  have h3 : 0 ≤ D⁻¹ * (b * D - G) ^ 2 := mul_nonneg (inv_nonneg.2 hD.le) (sq_nonneg _)
  linarith

end WalkW7

open WalkW7 in
theorem SplitAverage.proof_of (hrange : WalkRange.Stmt) (hres : WalkResolvent.Stmt)
    (hce : CellEnergyBound.Stmt) (hgn : GlobalNetwork.Stmt) (hpv : PlateVoltage.Stmt)
    (hmeas : WalkMeasurable.Stmt) : SplitAverage.Stmt := by
  intro d s hd n S _ _ E K U hK hU hE p T₀ hT π hπ b hb _
  have := hE.isProbabilityMeasure
  obtain ⟨c, cq, haff⟩ :=
    (AffineEnvironment.proof_of hrange hres hce hgn hpv hmeas) d s hd
  set T : ℕ → ℝ := dyadicTime T₀ with hTdef
  have hT1 : ∀ j, 1 ≤ T j := fun j => one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hT
  have hT0 : ∀ j, 0 < T j := fun j => lt_of_lt_of_le one_pos (hT1 j)
  have hT00 : T 0 = T₀ := by simp [hTdef, dyadicTime]
  have H := fun j => haff n S E K U hK hU hE p (T j) (hT1 j)
  set φ : ℕ → Sample d S → Contact d n → ℝ := fun j => E.corr p (T j) with hφ
  set v : ℕ → Sample d S → Contact d n → ℝ := E.increment p T₀ with hv
  have hv0 : v 0 = φ 0 := by simp only [hv, WalkEnv.increment, hφ, hT00]
  have hvs : ∀ j, v (j + 1) = fun x y => φ (j + 1) x y - φ j x y := fun j => rfl
  have hφb : ∀ j, IsBdd E (φ j) := fun j =>
    ⟨(H j).1, fun y => by
      obtain ⟨b, hb⟩ := (H j).2.2.2.1
      exact ⟨b, hb.mono fun x hx => hx y⟩⟩
  have hvb : ∀ j, IsBdd E (v j) := by
    rintro (_ | j)
    · rw [hv0]; exact hφb 0
    · rw [hvs]; exact (hφb _).sub (hφb _)
  have hφs : ∀ j, IsStationaryFun E.law (φ j) := fun j => (H j).2.1
  have hvst : ∀ j, IsStationaryFun E.law (v j) := by
    rintro (_ | j)
    · rw [hv0]; exact hφs 0
    · intro a
      filter_upwards [hφs j a, hφs (j + 1) a] with x h1 h2 y
      exact congrArg₂ (fun a b : ℝ => a - b) (h2 y) (h1 y)
  set A := hπ.finite.toFinset with hA
  have hπA : ∀ z ∉ A, π z = 0 := fun z hz => by
    simpa [hA] using hz
  have hsum : ∑ z ∈ A, π z = 1 := by
    rw [← hπ.sum]; exact (tsum_eq_sum hπA).symm
  set F : ℕ → Sample d S → ℝ := fun j => E.massAverage p (T j) π with hF
  have hFsum : ∀ j x, F j x = ∑ z ∈ A, π z * faceSum z fun y => E.mass x y * φ j x y := by
    intro j x
    exact tsum_eq_sum fun z hz => by rw [hπA z hz, zero_mul]
  have hfm : ∀ (j : ℕ) (z : Fin d → ℤ),
      Measurable fun x => faceSum z fun y => E.mass x y * φ j x y := by
    intro j z
    simp only [faceSum]
    exact Finset.measurable_sum _ fun y _ => (hE.measurable_mass _).mul ((hφb j).meas _)
  have hFm : ∀ j, Measurable (F j) := by
    intro j
    rw [show F j = _ from funext (hFsum j)]
    exact Finset.measurable_sum _ fun z _ => (hfm j z).const_mul _
  -- the mass averages have mean zero
  have hmass : ∀ (j : ℕ) (z : Fin d → ℤ), ∀ᵐ x ∂E.law, ∀ y,
      E.mass (shiftSample z x) y * φ j (shiftSample z x) y =
        E.mass x (shiftContact z y) * φ j x (shiftContact z y) := by
    intro j z
    filter_upwards [hφs j z] with x hx y
    rw [hx, hE.mass_shift]
  have hF0 : ∀ j, ∫ x, F j x ∂E.law = 0 := by
    intro j
    have h1 : ∀ z, Integrable (fun x => faceSum z fun y => E.mass x y * φ j x y) E.law :=
      fun z => integrable_faceSum_of_shift hE z (hmass j z) (H j).2.2.2.2.1
    simp only [hFsum]
    rw [integral_finsetSum _ fun z _ => (h1 z).const_mul _]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [integral_const_mul, integral_faceSum_eq hE z
      (f := fun x y => E.mass x y * φ j x y) (hmass j z) (hfm j 0).aestronglyMeasurable]
    exact mul_eq_zero_of_right _ (H j).2.2.2.2.2.1
  have hvar : ∀ j, E.averageVar p π (T j) = ∫⁻ x, ENNReal.ofReal (F j x ^ 2) ∂E.law := by
    intro j
    change evariance (F j) E.law = _
    rw [evariance, hF0]
    refine lintegral_congr fun x => ?_
    rw [sub_zero, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  -- the main inequality
  have hmain : ∀ j, E.meanSq (v j) ≤
      (∫⁻ x, ∑' z, ENNReal.ofReal (π z *
          faceSum z fun y => E.mass x y * (v j x y - b x) ^ 2) ∂E.law) +
        ∫⁻ x, ENNReal.ofReal ((d : ℝ)⁻¹ *
          (∑ z ∈ A, π z * faceSum z fun y => E.mass x y * v j x y) ^ 2) ∂E.law := by
    intro j
    set f : Sample d S → Contact d n → ℝ := fun x y => E.mass x y * v j x y * v j x y with hf
    have hfs : ∀ z, ∀ᵐ x ∂E.law, ∀ y, f (shiftSample z x) y = f x (shiftContact z y) := by
      intro z
      filter_upwards [hvst j z] with x hx y
      simp only [hf, hx, hE.mass_shift]
    have hfi : ∀ z, Integrable (fun x => faceSum z (f x)) E.law := fun z =>
      integrable_faceSum_of_shift hE z (hfs z) (integrable_bil hE hK (hvb j) (hvb j))
    set G : Sample d S → ℝ := fun x => ∑ z ∈ A, π z * faceSum z (f x) with hG
    have hGi : Integrable G E.law := integrable_finsetSum _ fun z _ => (hfi z).const_mul _
    have hGint : ∫ x, G x ∂E.law = bil E (v j) (v j) := by
      simp only [hG]
      rw [integral_finsetSum _ fun z _ => (hfi z).const_mul _]
      have h1 : ∀ z ∈ A, ∫ x, π z * faceSum z (f x) ∂E.law = π z * bil E (v j) (v j) := by
        intro z _
        rw [integral_const_mul, integral_faceSum_eq hE z (hfs z)
          (integrable_bil hE hK (hvb j) (hvb j)).aestronglyMeasurable]
        rfl
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hsum, one_mul]
    have hm0 : ∀ᵐ x ∂E.law, ∀ y, contactArea d n ≤ E.mass x y := by
      filter_upwards [ae_good hE] with x hx y
      exact hx.2.area_le y
    have hG0 : ∀ᵐ x ∂E.law, 0 ≤ G x := by
      filter_upwards [hm0] with x hx
      refine Finset.sum_nonneg fun z _ => mul_nonneg (hπ.nonneg z)
        (Finset.sum_nonneg fun y _ => ?_)
      simp only [hf, mul_assoc]
      exact mul_nonneg ((contactArea_pos d n).le.trans (hx _)) (mul_self_nonneg _)
    have hsq : E.meanSq (v j) = ∫⁻ x, ENNReal.ofReal (G x) ∂E.law := by
      rw [meanSq_eq hE hK (hvb j), ← hGint, ofReal_integral_eq_lintegral_ofReal hGi hG0]
    have hpt : ∀ᵐ x ∂E.law, ENNReal.ofReal (G x) ≤
        (∑' z, ENNReal.ofReal (π z *
          faceSum z fun y => E.mass x y * (v j x y - b x) ^ 2)) +
        ENNReal.ofReal ((d : ℝ)⁻¹ *
          (∑ z ∈ A, π z * faceSum z fun y => E.mass x y * v j x y) ^ 2) := by
      filter_upwards [hm0] with x hx
      have hmx : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos d n).le.trans (hx y)
      have h0 : ∀ z, 0 ≤ π z * faceSum z fun y => E.mass x y * (v j x y - b x) ^ 2 :=
        fun z => mul_nonneg (hπ.nonneg z)
          (Finset.sum_nonneg fun y _ => mul_nonneg (hmx _) (sq_nonneg _))
      rw [tsum_eq_sum (s := A) fun z hz => by rw [hπA z hz, zero_mul, ENNReal.ofReal_zero],
        ← ENNReal.ofReal_sum_of_nonneg fun z _ => h0 z]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
      set W : (Fin d → ℤ) × FacePlace d n → ℝ := fun y => π y.1 * E.mass x y with hW
      have hprod : ∀ g : Contact d n → ℝ,
          ∑ z ∈ A, π z * faceSum z (fun y => E.mass x y * g y) =
            ∑ y ∈ A ×ˢ Finset.univ, W y * g y := by
        intro g
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [faceSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
      have hGW : G x = ∑ y ∈ A ×ˢ Finset.univ, W y * v j x y ^ 2 := by
        rw [← hprod]
        refine Finset.sum_congr rfl fun z _ => congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
        simp only [hf]
        ring
      have hM : (d : ℝ) ≤ ∑ y ∈ A ×ˢ Finset.univ, W y := by
        have h1 := hprod fun _ => 1
        simp only [mul_one] at h1
        rw [← h1]
        calc (d : ℝ) = ∑ z ∈ A, π z * (d : ℝ) := by rw [← Finset.sum_mul, hsum, one_mul]
          _ ≤ _ := by
            refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hπ.nonneg z)
            rw [← sum_contactArea_facePlace d n]
            exact Finset.sum_le_sum fun q _ => hx _
      rw [hGW, hprod, hprod]
      exact sum_mul_sq_le _ W (v j x) (b x) (by exact_mod_cast hd) hM
    have hbm : Measurable fun x => ∑' z, ENNReal.ofReal (π z *
        faceSum z fun y => E.mass x y * (v j x y - b x) ^ 2) := by
      refine Measurable.tsum fun z => (Measurable.const_mul ?_ _).ennreal_ofReal
      simp only [faceSum]
      exact Finset.measurable_sum _ fun y _ =>
        (hE.measurable_mass _).mul ((((hvb j).meas _).sub hb).pow_const 2)
    rw [hsq, ← lintegral_add_left hbm]
    exact lintegral_mono_ae hpt
  -- conclusion
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hconv : ∀ j, ENNReal.ofReal (2 / (d * T j)) =
      ENNReal.ofReal (T j)⁻¹ * ENNReal.ofReal (2 / d) := by
    intro j
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (hT0 j).le)]
    congr 1
    field_simp
  have hstep : ∀ (j : ℕ) (V : ℝ≥0∞),
      (∫⁻ x, ENNReal.ofReal ((d : ℝ)⁻¹ *
          (∑ z ∈ A, π z * faceSum z fun y => E.mass x y * v j x y) ^ 2) ∂E.law) ≤
        ENNReal.ofReal (2 / d) * V →
      E.incrLevel p T₀ j ≤ E.spread p T₀ π j b + ENNReal.ofReal (2 / (d * T j)) * V := by
    intro j V h
    rw [WalkEnv.incrLevel, WalkEnv.spread, hconv, mul_assoc, ← mul_add]
    exact mul_le_mul_right ((hmain j).trans (add_le_add_right h _)) _
  constructor
  · have h := hstep 0 (E.averageVar p π (T 0))
    rw [hT00] at h
    refine h ?_
    rw [← hT00, hvar, ← lintegral_const_mul _ ((hFm 0).pow_const 2).ennreal_ofReal]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity), hv0, ← hFsum]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [inv_eq_one_div]
    gcongr
    norm_num
  · intro j
    refine hstep (j + 1) _ ?_
    have hm2 : ∀ i, Measurable fun x => ENNReal.ofReal (F i x ^ 2) := fun i =>
      ((hFm i).pow_const 2).ennreal_ofReal
    change _ ≤ ENNReal.ofReal (2 / d) *
      (E.averageVar p π (T (j + 1)) + E.averageVar p π (T j))
    rw [hvar, hvar, ← lintegral_add_left (hm2 _),
      ← lintegral_const_mul _ (f := fun x => ENNReal.ofReal (F (j + 1) x ^ 2) +
        ENNReal.ofReal (F j x ^ 2)) ((hm2 _).add (hm2 _))]
    refine lintegral_mono fun x => ?_
    have h1 : (∑ z ∈ A, π z * faceSum z fun y => E.mass x y * v (j + 1) x y) =
        F (j + 1) x - F j x := by
      rw [hFsum, hFsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← mul_sub, faceSum, faceSum, faceSum, ← Finset.sum_sub_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
      simp only [hvs]
      ring
    rw [h1, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (F (j + 1) x - F j x) ^ 2 ≤ 2 * (F (j + 1) x ^ 2 + F j x ^ 2) := by
      nlinarith [sq_nonneg (F (j + 1) x + F j x)]
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hdpos.le)).trans_eq ?_
    rw [inv_eq_one_div]
    ring

end HDHC
