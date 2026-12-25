module

public import HDHC.Statements.Walk.FluxVariance
public import HDHC.Proofs.Walk.FluxVariance.TailBound
public import HDHC.Proofs.Walk.FluxVariance.MainTerm

/-!
# The variance of voltage and current averages

Proof of `HDHC.FluxVariance.Stmt`. The variance is paired with the variable itself through
`MarkPairing`. On the set of (6.5) one uses `WalkProjection`; the near starts are small by (6.5)
with a large exponent; for the far starts `WalkRange` is used. The inputs are landed proofs. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open W8

theorem FluxVariance.proof : FluxVariance.Stmt := by
  intro d s b prof hd δ hδ
  set δ' : ℝ := min (δ / 4) (1 / 8) with hδ'
  have hδ'0 : 0 < δ' := lt_min (by positivity) (by norm_num)
  have hδ'1 : δ' ≤ 1 / 8 := min_le_right _ _
  have hδ'2 : δ' ≤ δ / 4 := min_le_left _ _
  obtain ⟨cM, hcM⟩ := exists_main_bound d s b prof hd hδ'0
  obtain ⟨cT, hcT⟩ := exists_tail_bound d s b prof hd hδ'0 hδ'1
  obtain ⟨ca, _, haff⟩ := AffineEnvironment.proof d s hd
  refine ⟨max (cM + 1) cT + 1, fun n S _ _ E K U hK hU hE p x₀ t B Lp a c lo hi hV hx0 hLp hlow
    hside h65 => ?_⟩
  have := hE.isProbabilityMeasure
  have ht : 1 ≤ t := hU.trans hV.level_le
  have ht0 : 0 < t := by linarith
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  have hU0 : 0 ≤ U := by linarith
  have hB0 : 0 ≤ B := hV.pos.le
  have h2K : (0 : ℝ) < 2 * K := by linarith
  set o : Observation d := Observation.flux a c with ho
  set Bf : Finset (Fin d → ℤ) := Finset.Icc lo hi with hBf
  have hoB : o.SupportedIn ↑Bf := by
    rw [hBf, Finset.coe_Icc]
    exact hV.supported
  have hac : ∀ z ∉ Bf, a z = 0 ∧ c z = 0 := fun z hz => hoB z (by simpa using hz)
  have hM := isMeasurableEnv hE
  set F : Sample d S → ℝ := E.observe U p t o with hFd
  have hF2 : MemLp F 2 E.law := memLp_observe AffineEnvironment.proof hd hE hK hU p ht hoB
  have hFm : Measurable F := hM.observe U p t hoB
  -- an empty box: the observation vanishes
  by_cases hbox : ∀ i, lo i ≤ hi i
  swap
  · push Not at hbox
    obtain ⟨i, hi⟩ := hbox
    have hBe : ∀ z, z ∉ Bf := fun z hz => by
      rw [hBf, Finset.mem_Icc] at hz
      exact absurd (le_trans (hz.1 i) (hz.2 i)) (not_le.2 hi)
    have hF0 : F = 0 := by
      funext x
      have h1 : ∀ z, cellFlatVolt (d := d) (n := n) (a z) = 0 := fun z => by
        funext j
        simp [cellFlatVolt, (hac z (hBe z)).1, vecDot]
      have h3 : ∀ z, flatCurrent (d := d) (n := n) (c z) = 0 := fun z => by
        funext j
        simp [flatCurrent, (hac z (hBe z)).2, vecDot]
      change (∑' z, ((E.field x z *ᵥ cellVolt (E.volt p t x) z) ⬝ᵥ cellFlatVolt (a z) +
        (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ cellVolt (E.volt p t x) z))) = 0
      simp [h1, h3]
    rw [hF0, evariance_zero]
    exact zero_le
  obtain ⟨D, hD, hDsmall⟩ := h65 δ' hδ'0 (by linarith)
  set R2 : ℝ := (2 * K) ^ b * t ^ 2 with hR2
  have hDfin : D.Finite := finite_of_norm_le (x₀ := x₀) (R := R2) fun y hy => (hD y hy).1
  have hfs := ae_fluxSample (a := a) (c := c) (B := Bf) hE hd hU0 ht hac
  -- the slope energy
  obtain ⟨-, -, -, -, -, -, hefin, -, -⟩ := haff n S E K U hK hU hE p t ht
  set er : ℝ := (E.slopeEnergy p t).toReal with her
  have her0 : 0 ≤ er := ENNReal.toReal_nonneg
  have heq : E.slopeEnergy p t = ENNReal.ofReal er := (ENNReal.ofReal_toReal hefin.ne).symm
  set X : ℝ := t * B * Lp * √(U * er) with hX
  have hX0 : 0 ≤ X := by positivity
  -- the tail
  set Tl : Sample d S → ℝ≥0∞ := tailSum E U t o p x₀ Dᶜ with hTl
  have hTlm : Measurable Tl := measurable_tailSum hE U t o p x₀ _
  set τ : ℝ := (2 * K) ^ cT * X with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hTl2 : ∫⁻ x, Tl x ^ 2 ∂E.law ≤ ENNReal.ofReal τ :=
    hcT n S E K U hK hU hE p x₀ t B Lp a c lo hi hV hx0 hbox hLp hlow hside D
      (fun y hy => (hD y hy).1) hDsmall
  -- the centered variable
  set G : Sample d S → ℝ := fun x => F x - ∫ x', F x' ∂E.law with hG
  have hGm : Measurable G := hFm.sub_const _
  have hG2 : MemLp G 2 E.law := hF2.sub (memLp_const _)
  obtain ⟨huniv, hmain⟩ :=
    hcM n S E K U hK hU hE p x₀ t B Lp a c lo hi hV hLp D hD G hG hGm hG2
  set g : Contact d n → Sample d S → ℝ := fun y x =>
    E.mass x y * vecDot p (y.point - x₀) * E.adjoint U t o x y with hg
  set FD : Sample d S → ℝ := fun x => t⁻¹ * ∑' y : D, g y x with hFD
  set Dfin : Finset (Contact d n) := hDfin.toFinset with hDfin'
  have hDc' : (↑Dfin : Set (Contact d n)) = D := hDfin.coe_toFinset
  have hFDm : Measurable FD := by
    have h1 : FD = fun x => t⁻¹ * ∑ y ∈ Dfin, g y x := by
      funext x
      change t⁻¹ * ∑' y : D, g y x = t⁻¹ * ∑ y ∈ Dfin, g y x
      rw [← hDc', Finset.tsum_subtype' Dfin fun y => g y x]
    rw [h1]
    exact measurable_const.mul (Finset.measurable_sum _ fun y _ =>
      ((hM.mass y).mul measurable_const).mul (hM.adjoint U t o y))
  -- the difference from the full sum is at most the tail
  have hTlfin : ∀ᵐ x ∂E.law, Tl x < ∞ := by
    have h1 := ae_lt_top (hTlm.pow_const 2) (lt_of_le_of_lt hTl2 ENNReal.ofReal_lt_top).ne
    filter_upwards [h1] with x hx
    exact (ENNReal.pow_lt_top_iff.1 hx).resolve_right (by norm_num)
  have hdiff : ∀ᵐ x ∂E.law, ‖F x - FD x‖ₑ ≤ Tl x := by
    filter_upwards [huniv, hTlfin, hfs] with x h1 h3 hx
    have hterm : ∀ y, ‖t⁻¹ * g y x‖ₑ = ENNReal.ofReal
        (t⁻¹ * E.mass x y * |vecDot p (y.point - x₀)| * |E.adjoint U t o x y|) := fun y => by
      change ‖t⁻¹ * (E.mass x y * vecDot p (y.point - x₀) * E.adjoint U t o x y)‖ₑ = _
      rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg ht',
        abs_of_nonneg (hx.toGoodSample.mass_nonneg y), ← mul_assoc, ← mul_assoc]
    have htl : ∑' y : (Dᶜ : Set (Contact d n)), ‖t⁻¹ * g y x‖ₑ = Tl x :=
      tsum_congr fun y => hterm y
    have h4 := enorm_sub_le_tsum_compl hDfin (fun y => g y x) (inv_ne_zero ht0.ne') (F := F x)
      h1 (htl.trans_lt h3)
    exact h4.trans_eq htl
  -- conclusion
  have hrhs : lossFactor K t (max (cM + 1) cT + 1) δ * ENNReal.ofReal (t * B * Lp) *
      (ENNReal.ofReal U * E.slopeEnergy p t) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ((2 * K) ^ (max (cM + 1) cT + 1) * t ^ δ * X) := by
    rw [lossFactor, heq, ← ENNReal.ofReal_mul hU0,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hU0 her0) (by norm_num),
      ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hX]
    congr 1
    ring
  rw [hrhs]
  refine (evariance_le_of_pairing hF2 hFm hFDm hG hTlm hdiff hτ0 hTl2 hmain).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact final_arith hK ht hδ hδ'2 hX0 le_rfl

end HDHC
