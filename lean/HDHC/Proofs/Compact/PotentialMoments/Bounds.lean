module

public import HDHC.Proofs.Compact.PotentialMoments.Derivatives

/-!
# The deterministic bounds of `PotentialMoments`

Last assertion. For two fields that are bounded by `b` near a point `y`, the means, the potential
`(I - P') P Φ` and the skew potential have derivatives at `y` that are bounded by a polynomial in
the norms of the matrices times `b`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace PotentialMoments

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `z` lies in the cube of radius `R` around `y`. -/
def Near (R : ℝ) (y z : Vec d) : Prop := ∀ i, |z i - y i| ≤ R

theorem Near.refl {R : ℝ} (hR : 0 ≤ R) (y : Vec d) : Near R y y := fun i => by
  simpa using hR

theorem Near.sub_le {R P : ℝ} {y z v : Vec d} (h : Near R y z) (hv : ‖v‖ ≤ P) :
    Near (R + P) y (z - v) := fun i => by
  have h1 : |v i| ≤ P := by simpa using (norm_le_pi_norm v i).trans hv
  have e : (z - v) i - y i = (z i - y i) - v i := by simp [sub_right_comm]
  rw [e]
  exact (abs_sub _ _).trans (add_le_add (h i) h1)

theorem norm_mulVec_le_of_ball {L : Mat d} {P : ℝ} (hL : opNorm L ≤ P) {w : Vec d}
    (hw : vecNormSq w < 1) : ‖L *ᵥ w‖ ≤ P := by
  refine (norm_mulVec_le L w).trans ?_
  have h : √(vecNormSq w) ≤ 1 := Real.sqrt_le_one.2 hw.le
  exact (mul_le_of_le_one_right (opNorm_nonneg L) h).trans hL

/-- The sum of the integrals of the derived kernels of order `k`. -/
noncomputable def kernelSum (χ : Vec d → ℝ) (k : ℕ) : ℝ :=
  ∑ l : Fin k → Fin d, ∫ w, ‖coordDeriv 1 l χ w‖

theorem kernelSum_nonneg (χ : Vec d → ℝ) (k : ℕ) : 0 ≤ kernelSum χ k :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _

/-! ## Means -/

theorem norm_kernelMean_le {ψ : Vec d → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hψ : ∀ w, ψ w ≠ 0 → vecNormSq w < 1) {L : Mat d} (hL : 0 < L.det) {P : ℝ}
    (hLP : opNorm L ≤ P) {g : Vec d → E} {z : Vec d} {b : ℝ}
    (hg : ∀ᵐ x, Near P z x → ‖g x‖ ≤ b) :
    ‖kernelMean ψ L g z‖ ≤ (∫ w, ‖ψ w‖) * b := by
  rw [kernelMean_eq_integral_comp ψ hL, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((hψc.integrable_of_hasCompactSupport hψs).norm.mul_const b) ?_
  filter_upwards [(quasiMeasurePreserving_sub_mulVec hL.ne' z).ae hg] with w hw
  by_cases h0 : ψ w = 0
  · simp [h0]
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left (hw fun i => ?_) (norm_nonneg _)
  have h1 := (norm_le_pi_norm (L *ᵥ w) i).trans (norm_mulVec_le_of_ball hLP (hψ w h0))
  rw [Real.norm_eq_abs] at h1
  simpa [abs_neg] using h1

/-- The derivatives in the coordinates of `Λ` of a mean, from the identity of D9. -/
theorem norm_coordDeriv_mean_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L Λ : Mat d} (hL : L.PosDef)
    {P : ℝ} (hP : 0 ≤ P) (hLP : opNorm L ≤ P) (hLi : opNorm L⁻¹ ≤ P) (hΛ : opNorm Λ ≤ P)
    {k : ℕ} (j : Fin k → Fin d) {g : Vec d → E} (hs : ContDiff ℝ ∞ (kernelMean χ L g))
    (hid : ∀ (l : Fin k → Fin d) x,
      coordDeriv L l (kernelMean χ L g) x = kernelMean (coordDeriv 1 l χ) L g x)
    {z : Vec d} {b : ℝ} (hg : ∀ᵐ x, Near P z x → ‖g x‖ ≤ b) :
    ‖coordDeriv Λ j (kernelMean χ L g) z‖ ≤ (P * P) ^ k * (kernelSum χ k * b) := by
  have e : L * (L⁻¹ * Λ) = Λ := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL.det_pos.ne'),
      Matrix.one_mul]
  have hN : opNorm (L⁻¹ * Λ) ≤ P * P :=
    (opNorm_mul_le _ _).trans (mul_le_mul hLi hΛ (opNorm_nonneg _) hP)
  have h := norm_coordDeriv_mul_le L (L⁻¹ * Λ) j hs z hN
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [kernelSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [hid]
  exact norm_kernelMean_le (continuous_derived hχ l) (hasCompactSupport_derived hχ l)
    (derived_ball hχ l) hL.det_pos hLP hg

/-! ## The difference `Φ - P' Φ` -/

/-- `|Φ - P_L Φ| ≤ d P sup |∇Φ|`, with the supremum over the cube of radius `2P`. -/
theorem abs_sub_kernelMean_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {P b : ℝ} (hP : 0 ≤ P) (hb : 0 ≤ b) (hLP : opNorm L ≤ P) {Φ : Vec d → ℝ}
    (hΦ : LocallyLipschitz Φ) {y z : Vec d} (hz : Near P y z)
    (hF : ∀ᵐ x, Near (2 * P) y x → ‖vecGrad Φ x‖ ≤ b) :
    |Φ z - kernelMean χ L Φ z| ≤ d * P * b := by
  have hdPb : 0 ≤ d * P * b := by positivity
  have hmeas : Measurable fun p : ℝ × Vec d => z - p.1 • p.2 :=
    measurable_const.sub (measurable_fst.smul measurable_snd)
  have hgm : Measurable (vecGrad Φ) := MeanPotential.measurable_vecGrad Φ
  have hset : MeasurableSet {p : ℝ × Vec d |
      Near (2 * P) y (z - p.1 • p.2) → ‖vecGrad Φ (z - p.1 • p.2)‖ ≤ b} := by
    have h1 : MeasurableSet {x : Vec d | Near (2 * P) y x} := by
      simp only [Near, Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le ((measurable_pi_apply i).sub_const _).norm measurable_const
    have h2 : MeasurableSet {x : Vec d | ‖vecGrad Φ x‖ ≤ b} :=
      measurableSet_le hgm.norm measurable_const
    convert hmeas (h1.compl.union h2) using 1
    ext p
    exact imp_iff_not_or
  have hsx : ∀ᵐ s : ℝ, ∀ᵐ x : Vec d,
      Near (2 * P) y (z - s • x) → ‖vecGrad Φ (z - s • x)‖ ≤ b := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with s hs
    have hdet : (s • (1 : Mat d)).det ≠ 0 := by simp [hs]
    have h := (quasiMeasurePreserving_sub_mulVec hdet z).ae hF
    simpa only [smul_mulVec, one_mulVec] using h
  have hxs : ∀ᵐ x : Vec d, ∀ᵐ s : ℝ ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      Near (2 * P) y (z - s • x) → ‖vecGrad Φ (z - s • x)‖ ≤ b := by
    have h1 := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (ν := (volume : Measure (Vec d))) hset).2 (ae_restrict_of_ae hsx)
    have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (Vec d)))
      (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).quasiMeasurePreserving.ae h1
    exact Measure.ae_ae_of_ae_prod h2
  have h := MeanPotential.enorm_sub_kernelMean_le hχ hL hΦ z
  have hbound : (∫⁻ x, ENNReal.ofReal (MeanPotential.meanKernel χ L x) *
      ∫⁻ s in Set.Icc (0 : ℝ) 1, ‖vecDot x (vecGrad Φ (z - s • x))‖ₑ) ≤
      ∫⁻ x, ENNReal.ofReal (MeanPotential.meanKernel χ L x) * ENNReal.ofReal (d * P * b) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hxs] with x hx
    by_cases h0 : MeanPotential.meanKernel χ L x = 0
    · simp [h0]
    refine mul_le_mul' le_rfl ?_
    have hxP : ‖x‖ ≤ P := by
      have hχ0 : χ (L⁻¹ *ᵥ x) ≠ 0 := right_ne_zero_of_mul h0
      obtain ⟨w, hw, e⟩ := hχ.support (subset_tsupport χ hχ0)
      rw [zero_add, one_mulVec] at e
      have ex : L *ᵥ w = x := by
        rw [← e, mulVec_mulVec, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL.det_pos.ne'),
          one_mulVec]
      rw [← ex]
      exact norm_mulVec_le_of_ball hLP hw
    refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (d * P * b)) ?_).trans_eq ?_
    · filter_upwards [hx, ae_restrict_mem measurableSet_Icc] with s hs hs01
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn : Near (2 * P) y (z - s • x) := by
        have hsx' : ‖s • x‖ ≤ P := by
          rw [norm_smul, Real.norm_of_nonneg hs01.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs01.2).trans hxP
        have := hz.sub_le hsx'
        rwa [two_mul]
      have hv := hs hn
      rw [vecDot]
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ i ∈ Finset.univ, ‖x i * vecGrad Φ (z - s • x) i‖ ≤ P * b := fun i _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm x i).trans hxP)
          ((norm_le_pi_norm _ i).trans hv) (norm_nonneg _) hP
      refine (Finset.sum_le_sum h1).trans_eq ?_
      simp [mul_assoc]
    · simp
  have hone : ∫⁻ x, ENNReal.ofReal (MeanPotential.meanKernel χ L x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal, MeanPotential.integral_meanKernel hχ hL,
      ENNReal.ofReal_one]
    · exact (MeanPotential.contDiff_meanKernel hχ.contDiff L).continuous
        |>.integrable_of_hasCompactSupport
          (MeanPotential.hasCompactSupport_meanKernel (MeanPotential.hasCompactSupport_bump hχ) hL)
    · exact Filter.Eventually.of_forall fun x => MeanPotential.meanKernel_nonneg hχ hL x
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hone, one_mul] at hbound
  have h2 := h.trans hbound
  rw [← ofReal_norm, Real.norm_eq_abs] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hdPb).1 h2

/-- The derivatives of `(I - P') P Φ`. For `P = I` only the function itself is bounded. -/
theorem abs_coordDeriv_meanDiff_le (hKD : KernelDerivative.Stmt) (hd : 1 ≤ d) {χ : Vec d → ℝ}
    (hχ : IsBump χ) (o : Option (Mat d)) {L' Λ : Mat d} (hL' : L'.PosDef) {P b : ℝ}
    (hP : 1 ≤ P) (hb : 0 ≤ b) (hΛ : opNorm Λ ≤ P) (hL'P : opNorm L' ≤ P)
    (ho : ∀ L, o = some L → L.PosDef ∧ opNorm L ≤ P ∧ opNorm L⁻¹ ≤ P) {k : ℕ}
    (hk : o ≠ none ∨ k = 0) (j : Fin k → Fin d) {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ)
    {y : Vec d} (hF : ∀ᵐ x, Near (2 * P) y x → ‖vecGrad Φ x‖ ≤ b) :
    |coordDeriv Λ j (meanDiff χ o L' Φ) y| ≤
      (P * P) ^ k * ((kernelSum χ k + 1) * (d * P * b)) := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hdPb : 0 ≤ d * P * b := by positivity
  have hks := kernelSum_nonneg χ k
  set h : Vec d → ℝ := fun z => Φ z - kernelMean χ L' Φ z with hh
  have hΦi : LocallyIntegrable Φ := hΦ.continuous.locallyIntegrable
  have hPΦ : ContDiff ℝ ∞ (kernelMean χ L' Φ) := MeanPotential.contDiff_kernelMean hχ hL' hΦi
  have hhc : Continuous h := hΦ.continuous.sub hPΦ.continuous
  have hbound : ∀ z, Near P y z → ‖h z‖ ≤ d * P * b := fun z hz => by
    rw [Real.norm_eq_abs]
    exact abs_sub_kernelMean_le hχ hL' hP0 hb hL'P hΦ hz hF
  cases o with
  | none =>
    obtain rfl : k = 0 := hk.resolve_left (by simp)
    rw [coordDeriv_zero]
    have h1 := hbound y (Near.refl hP0 y)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [pow_zero, one_mul]
    exact le_mul_of_one_le_left hdPb (le_add_of_nonneg_left hks)
  | some L =>
    obtain ⟨hL, hLP, hLi⟩ := ho L rfl
    have e : meanDiff χ (some L) L' Φ = kernelMean χ L h := by
      funext x
      change kernelMean χ L Φ x - kernelMean χ L' (kernelMean χ L Φ) x = _
      rw [MeanPotential.kernelMean_comm hχ hL hL' hΦi, ← MeanPotential.kernelMean_sub hχ hL hΦi
        hPΦ.continuous.locallyIntegrable]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_coordDeriv_mean_le hχ hL hP0 hLP hLi hΛ j
      (MeanPotential.contDiff_kernelMean hχ hL hhc.locallyIntegrable)
      (fun l x => coordDeriv_kernelMean_scalar hKD hd hχ hL hhc.locallyIntegrable l x)
      (b := d * P * b) (Filter.Eventually.of_forall fun x hx => hbound x
        fun i => ?_)).trans ?_
    · have h1 := hx i
      simpa using h1
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hdPb) (by positivity)

/-! ## The skew potential -/

theorem abs_segInt_le {w : Vec d → ℝ} (hw : Continuous w) (hws : HasCompactSupport w)
    {g : Vec d → ℝ} {x : Vec d} {B : ℝ}
    (h : ∀ y, w y ≠ 0 → ∀ s ∈ Set.Icc (0 : ℝ) 1, |g (x - s • y)| ≤ B) :
    |MeanPotential.segInt w g x| ≤ (∫ y, ‖w y‖) * B := by
  rw [MeanPotential.segInt, MeanPotential.segMeasure, ← Real.norm_eq_abs]
  have hi : Integrable (fun p : ℝ × Vec d => ‖w p.2‖ * B)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) :=
    ((hw.integrable_of_hasCompactSupport hws).norm.mul_const B).comp_snd _
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · have h01 : ∀ᵐ p ∂(volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume : Measure (Vec d)),
        p.1 ∈ Set.Icc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [h01] with p hp
    by_cases h0 : w p.2 = 0
    · simp [h0]
    rw [norm_smul, Real.norm_eq_abs (g _)]
    exact mul_le_mul_of_nonneg_left (h _ h0 _ hp) (norm_nonneg _)
  · rw [integral_fun_snd (fun y => ‖w y‖ * B), integral_mul_const]
    simp

theorem integral_norm_momentKernel_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef)
    {P : ℝ} (hLP : opNorm L ≤ P) (i : Fin d) :
    ∫ y, ‖MeanPotential.momentKernel χ L i y‖ ≤ P := by
  have hi : Integrable (MeanPotential.meanKernel χ L) :=
    (MeanPotential.contDiff_meanKernel hχ.contDiff L).continuous.integrable_of_hasCompactSupport
      (MeanPotential.hasCompactSupport_meanKernel (MeanPotential.hasCompactSupport_bump hχ) hL)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (hi.mul_const P) (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
  · change ‖MeanPotential.meanKernel χ L y * y i‖ ≤ MeanPotential.meanKernel χ L y * P
    rw [norm_mul, Real.norm_of_nonneg (MeanPotential.meanKernel_nonneg hχ hL y)]
    by_cases h0 : MeanPotential.meanKernel χ L y = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ((norm_le_pi_norm y i).trans ?_)
      (MeanPotential.meanKernel_nonneg hχ hL y)
    have hχ0 : χ (L⁻¹ *ᵥ y) ≠ 0 := right_ne_zero_of_mul h0
    obtain ⟨w, hw, e⟩ := hχ.support (subset_tsupport χ hχ0)
    rw [zero_add, one_mulVec] at e
    have ey : L *ᵥ w = y := by
      rw [← e, mulVec_mulVec, Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.2 hL.det_pos.ne'),
        one_mulVec]
    rw [← ey]
    exact norm_mulVec_le_of_ball hLP hw
  · rw [integral_mul_const, MeanPotential.integral_meanKernel hχ hL, one_mul]

theorem vecNormSq_coordDeriv_skew_le {χ : Vec d → ℝ} (hχ : IsBump χ) {L' Λ : Mat d}
    (hL' : L'.PosDef) {P S : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S) (hL'P : opNorm L' ≤ P) {k : ℕ}
    (j : Fin k → Fin d) {D : Vec d → Vec d} (hD : ContDiff ℝ ∞ D) {y ν : Vec d}
    (hν : vecNormSq ν = 1) (hDb : ∀ z, Near P y z → ‖coordDeriv Λ j D z‖ ≤ S) :
    vecNormSq (coordDeriv Λ j (fun y' => skewPotential χ L' D y' *ᵥ ν) y) ≤
      d * (d * (2 * (P * S))) ^ 2 := by
  have hDa : ∀ a, ContDiff ℝ ∞ fun z => D z a := fun a => contDiff_pi.1 hD a
  set w := MeanPotential.momentKernel χ L' with hwdef
  have hwc : ∀ i, Continuous (w i) := MeanPotential.continuous_momentKernel hχ L'
  have hws : ∀ i, HasCompactSupport (w i) :=
    MeanPotential.hasCompactSupport_momentKernel hχ hL'
  set G : Fin d → Fin d → Vec d → ℝ := fun a c y' =>
    MeanPotential.segInt (w c) (fun z => D z a) y' -
      MeanPotential.segInt (w a) (fun z => D z c) y' with hG
  have hGs : ∀ a c, ContDiff ℝ ∞ (G a c) := fun a c =>
    (MeanPotential.contDiff_segInt (hwc c) (hws c) (hDa a)).sub
      (MeanPotential.contDiff_segInt (hwc a) (hws a) (hDa c))
  have hσ : ∀ y' a c, skewPotential χ L' D y' a c = G a c y' := fun y' a c =>
    MeanPotential.skewPotential_apply hχ hL' hD.continuous y' a c
  have hfs : ContDiff ℝ ∞ fun y' => skewPotential χ L' D y' *ᵥ ν := by
    refine contDiff_pi.2 fun a => ?_
    simp only [mulVec, dotProduct, hσ]
    exact ContDiff.sum fun c _ => (hGs a c).mul contDiff_const
  have hseg : ∀ a c : Fin d,
      |coordDeriv Λ j (MeanPotential.segInt (w c) (fun z => D z a)) y| ≤ P * S := by
    intro a c
    rw [coordDeriv_segInt Λ (hwc c) (hws c) j (hDa a)]
    refine (abs_segInt_le (hwc c) (hws c) (B := S) fun u hu s hs => ?_).trans
      (mul_le_mul_of_nonneg_right (integral_norm_momentKernel_le hχ hL' hL'P c) hS)
    have huP : ‖u‖ ≤ P := by
      have hχ0 : χ (L'⁻¹ *ᵥ u) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
      obtain ⟨v, hv, e⟩ := hχ.support (subset_tsupport χ hχ0)
      rw [zero_add, one_mulVec] at e
      have eu : L' *ᵥ v = u := by
        rw [← e, mulVec_mulVec, Matrix.mul_nonsing_inv L' (isUnit_iff_ne_zero.2 hL'.det_pos.ne'),
          one_mulVec]
      rw [← eu]
      exact norm_mulVec_le_of_ball hL'P hv
    have hsu : ‖s • u‖ ≤ P := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans huP
    have hn : Near P y (y - s • u) := by
      have := (Near.refl (le_refl (0 : ℝ)) y).sub_le hsu
      rwa [zero_add] at this
    have h1 := coordDeriv_clm Λ j hD
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a) (y - s • u)
    simp only [ContinuousLinearMap.proj_apply] at h1
    rw [h1, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ a).trans (hDb _ hn)
  have hcomp : ∀ a, ‖coordDeriv Λ j (fun y' => skewPotential χ L' D y' *ᵥ ν) y a‖ ≤
      d * (2 * (P * S)) := by
    intro a
    have h1 := coordDeriv_clm Λ j hfs
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a) y
    simp only [ContinuousLinearMap.proj_apply] at h1
    rw [← h1]
    set T : Vec d →L[ℝ] ℝ := ∑ c, ν c • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d => ℝ) c with hT
    have hTv : ∀ v : Vec d, T v = ∑ c, v c * ν c := fun v => by
      simp [hT, mul_comm]
    have e : (fun y' => (skewPotential χ L' D y' *ᵥ ν) a) = fun y' => T fun c => G a c y' := by
      funext y'
      simp only [hTv, mulVec, dotProduct, hσ]
    have hGv : ContDiff ℝ ∞ fun y' => fun c => G a c y' := contDiff_pi.2 fun c => hGs a c
    rw [e, coordDeriv_clm Λ j hGv T y, hTv, Real.norm_eq_abs]
    have hterm : ∀ c ∈ Finset.univ,
        |coordDeriv Λ j (fun y' => fun c => G a c y') y c * ν c| ≤ 2 * (P * S) := by
      intro c _
      have h2 := coordDeriv_clm Λ j hGv
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) c) y
      simp only [ContinuousLinearMap.proj_apply] at h2
      rw [← h2, abs_mul]
      have hν1 : |ν c| ≤ 1 := by
        have h3 := (norm_le_pi_norm ν c).trans (norm_le_sqrt_vecNormSq ν)
        rwa [hν, Real.sqrt_one, Real.norm_eq_abs] at h3
      refine (mul_le_of_le_one_right (abs_nonneg _) hν1).trans ?_
      have h4 : coordDeriv Λ j (G a c) y =
          coordDeriv Λ j (MeanPotential.segInt (w c) (fun z => D z a)) y -
            coordDeriv Λ j (MeanPotential.segInt (w a) (fun z => D z c)) y :=
        coordDeriv_sub Λ j (MeanPotential.contDiff_segInt (hwc c) (hws c) (hDa a))
          (MeanPotential.contDiff_segInt (hwc a) (hws a) (hDa c)) y
      rw [h4, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hseg a c) (hseg c a))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
    simp
  refine (vecNormSq_le_card_mul _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 hcomp

end PotentialMoments

end HDHC
