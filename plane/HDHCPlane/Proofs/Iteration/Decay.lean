import HDHC.Defs.SanityLinear
import HDHCPlane.Statements.Iteration.Averaging
import HDHCPlane.Statements.Iteration.Base
import HDHCPlane.Statements.Iteration.Decay
import HDHCPlane.Statements.Iteration.Orthogonality
import HDHCPlane.Statements.Iteration.Step

/-!
# Propositions `p:step` and `p:decay` from the named statements
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

variable {c : Consts} {M : ℝ≥0∞ → ℝ} {Λ : ℝ} {P : Measure (CoeffSpace 2)} {D : HomData}

theorem IsHomLaw.one_le (h : IsHomLaw c M Λ P D) : 1 ≤ Λ := by
  have := h.isProbabilityMeasure
  obtain ⟨a, ha⟩ := h.ae_mem.exists
  exact (h.isHomSample a ha).isHomMatrix.one_le

theorem HasRate.mono {p : ℝ≥0∞} {α α' M₁ M₂ : ℝ} (h : HasRate D P p α M₁) (hα : α' ≤ α)
    (hM : M₁ ≤ M₂) (h₀ : 0 ≤ M₂) : HasRate D P p α' M₂ := by
  intro y r hr
  refine (h y r hr).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : r ^ (-α) ≤ r ^ (-α') := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  exact mul_le_mul hM h1 (Real.rpow_nonneg (by linarith) _) h₀

/-- `p:step` from `l:var`, `l:orth` and `l:base`. -/
theorem Step.of_statements (hA : Averaging.Stmt) (hO : Orthogonality.Stmt) (hB : Base.Stmt) :
    Step.Stmt := by
  intro c hc
  obtain ⟨m₂, m, hA⟩ := hA c hc
  obtain ⟨m₀, hB⟩ := hB c hc
  have hO := hO c hc
  refine ⟨m + 1 + (m₀ + m₂), fun M => ?_⟩
  obtain ⟨C₂, C, hC₂, hC, hA⟩ := hA M
  obtain ⟨C₀, hC₀, hB⟩ := hB M 2 le_rfl (by norm_num)
  obtain ⟨C₁, hC₁, hO⟩ := hO M
  have k₁ : 1 ≤ C₁ * C := one_le_mul_of_one_le_of_one_le hC₁ hC
  have k₂ : 1 ≤ C₀ * C₂ := one_le_mul_of_one_le_of_one_le hC₀ hC₂
  refine ⟨2 * C₁ * C + 4 * C₀ * C₂, by linarith,
    fun Λ P D h α M' h₁ h₂ hM' hR => ?_⟩
  have hΛ := h.one_le
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have hκ := hc.κ_pos
  have hκ' := hc.κ_le
  have hα : 0 < α := hκ.trans_le h₁
  set β := α + c.κ / 160 with hβ
  have hβ1 : β ≤ 1 := by linarith
  have hβ0 : 0 < β := by linarith
  intro y R hR1
  have hR0 : 0 < R := one_pos.trans_le hR1
  have t₁ : Λ ^ (m + 1) ≤ Λ ^ (m + 1 + (m₀ + m₂)) := pow_le_pow_right₀ hΛ (by omega)
  have t₂ : Λ ^ (m₀ + m₂) ≤ Λ ^ (m + 1 + (m₀ + m₂)) := pow_le_pow_right₀ hΛ (by omega)
  have hRβ : 0 ≤ R ^ (-β) := Real.rpow_nonneg hR0.le _
  have hc1 : 0 ≤ 2 * C₁ * C := by positivity
  have hc2 : 0 ≤ 4 * C₀ * C₂ := by positivity
  have hM0 : 0 ≤ M' := by linarith
  rcases le_or_gt (4 * (C₂ * Λ ^ m₂)) R with hbig | hsmall
  · have hthr : 1 ≤ C₂ * Λ ^ m₂ := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hΛ)
    have hR4 : 4 ≤ R := by linarith
    set R₁ := √(R ^ 2 - 1) with hR₁
    have hsq : R₁ ^ 2 = R ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hhalf : R / 2 ≤ R₁ := Real.le_sqrt_of_sq_le (by nlinarith)
    have hback : √(R₁ ^ 2 + 1) = R := by rw [hsq, sub_add_cancel, Real.sqrt_sq hR0.le]
    have h2 : √2 ≤ R₁ := by
      refine le_trans ?_ hhalf
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h3 := (hO Λ P D h α M' hα (by linarith) hM' hR R₁ h2).2 y
    rw [hback] at h3
    refine h3.trans ?_
    have h4 : ⨆ z : Vec 2, eLpNorm (fun a => opNorm (D.Dev R₁ z a)) 2 P ≤
        ENNReal.ofReal (C * Λ ^ m * M' * (2 * R ^ (-β))) := by
      refine iSup_le fun z => (hA Λ P D h α M' h₁ h₂ hM' hR R₁ (by linarith) z).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      rw [show -α - c.κ / 160 = -β by rw [hβ]; ring]
      calc R₁ ^ (-β) ≤ (R / 2) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
        _ = 2 ^ β * R ^ (-β) := by
            rw [Real.div_rpow hR0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
              mul_comm]
        _ ≤ 2 * R ^ (-β) := by
            refine mul_le_mul_of_nonneg_right ?_ hRβ
            exact (Real.rpow_le_rpow_of_exponent_le one_le_two hβ1).trans_eq (Real.rpow_one 2)
    refine (mul_le_mul_right h4 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C₁ * Λ * (C * Λ ^ m * M' * (2 * R ^ (-β)))
        = 2 * C₁ * C * Λ ^ (m + 1) * (M' * R ^ (-β)) := by ring
      _ ≤ (2 * C₁ * C + 4 * C₀ * C₂) * Λ ^ (m + 1 + (m₀ + m₂)) * (M' * R ^ (-β)) := by
          gcongr
          linarith
      _ = _ := by ring
  · refine (hB Λ P D h y R hR1).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : R ^ (-c.κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
    have h4 : 1 ≤ 4 * (C₂ * Λ ^ m₂) * R ^ (-β) := by
      have h5 : R ^ β ≤ R := (Real.rpow_le_rpow_of_exponent_le hR1 hβ1).trans_eq (Real.rpow_one R)
      calc (1 : ℝ) = R ^ β * R ^ (-β) := by rw [← Real.rpow_add hR0, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right (h5.trans hsmall.le) hRβ
    have h6 : 0 ≤ C₀ * Λ ^ m₀ := by positivity
    calc C₀ * Λ ^ m₀ * R ^ (-c.κ) ≤ C₀ * Λ ^ m₀ * 1 := mul_le_mul_of_nonneg_left h3 h6
      _ ≤ C₀ * Λ ^ m₀ * (4 * (C₂ * Λ ^ m₂) * R ^ (-β)) := mul_le_mul_of_nonneg_left h4 h6
      _ = 4 * C₀ * C₂ * Λ ^ (m₀ + m₂) * (1 * R ^ (-β)) := by ring
      _ ≤ (2 * C₁ * C + 4 * C₀ * C₂) * Λ ^ (m + 1 + (m₀ + m₂)) * (M' * R ^ (-β)) := by
          gcongr
          linarith
      _ = _ := by ring

/-- The rate `min(κ + n κ/160, 3/5)` after `n` steps. -/
theorem rate_iterate (hS : Step.Stmt) (hB : Base.Stmt) (c : Consts) (hc : c.IsValid) (n : ℕ) :
    ∃ m : ℕ, ∀ M : ℝ≥0∞ → ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Λ : ℝ) (P : Measure (CoeffSpace 2)) (D : HomData), IsHomLaw c M Λ P D →
        HasRate D P 2 (min (c.κ + n * (c.κ / 160)) (3 / 5)) (C * Λ ^ m) := by
  have hκ := hc.κ_pos
  have hκ' := hc.κ_le
  induction n with
  | zero =>
    obtain ⟨m, hB⟩ := hB c hc
    refine ⟨m, fun M => ?_⟩
    obtain ⟨C, hC, hB⟩ := hB M 2 le_rfl (by norm_num)
    refine ⟨C, hC, fun Λ P D h => (hB Λ P D h).mono ?_ le_rfl ?_⟩
    · simp
    · have := h.one_le
      positivity
  | succ n ih =>
    obtain ⟨m, ih⟩ := ih
    obtain ⟨m', hS⟩ := hS c hc
    refine ⟨m' + m, fun M => ?_⟩
    obtain ⟨C, hC, ih⟩ := ih M
    obtain ⟨C', hC', hS⟩ := hS M
    refine ⟨C' * C, one_le_mul_of_one_le_of_one_le hC' hC, fun Λ P D h => ?_⟩
    have hΛ := h.one_le
    have h1 := hS Λ P D h _ (C * Λ ^ m)
      (le_min (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by linarith)) (min_le_right _ _)
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hΛ)) (ih Λ P D h)
    refine h1.mono ?_ (le_of_eq (by ring)) (by positivity)
    push_cast
    rcases min_cases (c.κ + n * (c.κ / 160)) (3 / 5 : ℝ) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

theorem aestronglyMeasurable_of_eLpNorm_lt_top {f : CoeffSpace 2 → ℝ} {p : ℝ≥0∞}
    (h : eLpNorm f p P < ∞) : AEStronglyMeasurable f P := by
  by_contra hf
  rw [eLpNorm_of_not_aestronglyMeasurable hf] at h
  exact h.ne rfl

/-- `∫ f^k + g^k ≤ (‖f‖_k + ‖g‖_k)^k` for nonnegative functions, `k = 2, 4`. Measurability follows
from the hypothesis, because `eLpNorm` is infinite otherwise. -/
theorem lintegral_pow_add_le {f g : CoeffSpace 2 → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hg0 : ∀ a, 0 ≤ g a) {k : ℕ} (hk : k ≠ 0) {b : ℝ} (hb : 0 ≤ b)
    (h : eLpNorm f k P + eLpNorm g k P ≤ ENNReal.ofReal b) :
    ∫⁻ a, ENNReal.ofReal (f a ^ k + g a ^ k) ∂P ≤ ENNReal.ofReal (b ^ k) := by
  have hf : AEStronglyMeasurable f P := aestronglyMeasurable_of_eLpNorm_lt_top
    ((le_self_add.trans h).trans_lt ENNReal.ofReal_lt_top)
  have hg : AEStronglyMeasurable g P := aestronglyMeasurable_of_eLpNorm_lt_top
    ((le_add_self.trans h).trans_lt ENNReal.ofReal_lt_top)
  have e : ∀ u : CoeffSpace 2 → ℝ, AEStronglyMeasurable u P → (∀ a, 0 ≤ u a) →
      ∫⁻ a, ENNReal.ofReal (u a ^ k) ∂P = eLpNorm u k P ^ k := by
    intro u hm hu
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := P) (p := (k : NNReal))
      (by exact_mod_cast hk) hm
    simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at h1
    rw [h1]
    refine lintegral_congr fun a => ?_
    rw [Real.enorm_of_nonneg (hu a), ENNReal.ofReal_pow (hu a)]
  calc ∫⁻ a, ENNReal.ofReal (f a ^ k + g a ^ k) ∂P
      = ∫⁻ a, (ENNReal.ofReal (f a ^ k) + ENNReal.ofReal (g a ^ k)) ∂P :=
        lintegral_congr fun a =>
          ENNReal.ofReal_add (pow_nonneg (hf0 a) k) (pow_nonneg (hg0 a) k)
    _ = eLpNorm f k P ^ k + eLpNorm g k P ^ k := by
        rw [lintegral_add_left' (hf.aemeasurable.pow_const k).ennreal_ofReal, e f hf hf0,
          e g hg hg0]
    _ ≤ (eLpNorm f k P + eLpNorm g k P) ^ k := by
        exact pow_add_pow_le (by positivity) (by positivity) hk
    _ ≤ ENNReal.ofReal b ^ k := by gcongr
    _ = ENNReal.ofReal (b ^ k) := (ENNReal.ofReal_pow hb k).symm

/-- `p:decay` from `p:step` and `l:base`. -/
theorem Decay.of_statements (hS : Step.Stmt) (hB : Base.Stmt) : Decay.Stmt := by
  intro c hc
  obtain ⟨m, hI⟩ := rate_iterate hS hB c hc ⌈96 / c.κ⌉₊
  obtain ⟨m', hB⟩ := hB c hc
  refine ⟨2 * m + 4 * m', fun M => ?_⟩
  obtain ⟨C, hC, hI⟩ := hI M
  obtain ⟨C', hC', hB⟩ := hB M 4 (by norm_num) (by norm_num)
  have k₁ : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have k₂ : 1 ≤ C' ^ 4 := one_le_pow₀ hC'
  refine ⟨C ^ 2 + C' ^ 4, by linarith,
    fun Λ P D h r y hr => ?_⟩
  have hκ := hc.κ_pos
  have hΛ := h.one_le
  have hr0 : 0 < r := one_pos.trans_le hr
  have hrate : HasRate D P 2 (3 / 5) (C * Λ ^ m) := by
    refine (hI Λ P D h).mono (le_min ?_ le_rfl) le_rfl (by positivity)
    have h1 : 96 / c.κ ≤ ⌈96 / c.κ⌉₊ := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ c.κ / 160)
    have h3 : 96 / c.κ * (c.κ / 160) = 3 / 5 := by field_simp; norm_num
    linarith
  have t₁ : Λ ^ (2 * m) ≤ Λ ^ (2 * m + 4 * m') := pow_le_pow_right₀ hΛ (by omega)
  have t₂ : Λ ^ (4 * m') ≤ Λ ^ (2 * m + 4 * m') := pow_le_pow_right₀ hΛ (by omega)
  constructor
  · refine (lintegral_pow_add_le (k := 2) (fun a => opNorm_nonneg _) (fun a => opNorm_nonneg _)
      two_ne_zero (b := C * Λ ^ m * r ^ (-(3 / 5) : ℝ)) (by positivity)
      (by exact_mod_cast hrate y r hr)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (r ^ (-(3 / 5) : ℝ)) ^ 2 = r ^ (-(6 / 5) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      norm_num
    calc (C * Λ ^ m * r ^ (-(3 / 5) : ℝ)) ^ 2 = C ^ 2 * Λ ^ (2 * m) * r ^ (-(6 / 5) : ℝ) := by
          rw [mul_pow, h1]; ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  · refine (lintegral_pow_add_le (k := 4) (fun a => opNorm_nonneg _) (fun a => opNorm_nonneg _)
      four_ne_zero (b := C' * Λ ^ m' * r ^ (-c.κ)) (by positivity)
      (by exact_mod_cast hB Λ P D h y r hr)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 : r ^ (-c.κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
    have h2 : 0 ≤ r ^ (-c.κ) := Real.rpow_nonneg hr0.le _
    calc (C' * Λ ^ m' * r ^ (-c.κ)) ^ 4 ≤ (C' * Λ ^ m' * 1) ^ 4 := by gcongr
      _ = C' ^ 4 * Λ ^ (4 * m') := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

end HDHC.Plane
