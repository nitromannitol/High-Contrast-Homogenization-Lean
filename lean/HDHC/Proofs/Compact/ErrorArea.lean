module

public import HDHC.Proofs.Compact.ErrorResidual
public import HDHC.Proofs.Walk.AdjointObservation.Points

/-!
# The area of the first part of the trial

The area of `Y⁰ = θ̄ (φ - PΦ)`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

theorem abs_kernelMean_one_le {ρ θ : Vec d → ℝ} (hρ : IsBump ρ) (hθ : ∀ y, |θ y| ≤ 1)
    (x : Vec d) : |kernelMean ρ 1 θ x| ≤ 1 := by
  have h1 : Integrable ρ :=
    hρ.contDiff.continuous.integrable_of_hasCompactSupport (hasCompactSupport_bump hρ)
  have h2 : Integrable fun y => ρ (x - y) := h1.comp_sub_left x
  have h3 : ∫ y, ρ (x - y) = 1 := by rw [integral_sub_left_eq_self ρ volume x, hρ.integral]
  rw [← Real.norm_eq_abs, ← h3]
  refine norm_integral_le_of_norm_le h2 (.of_forall fun y => ?_)
  rw [det_one, inv_one, one_mul, inv_one, one_mulVec, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (hρ.nonneg _)]
  exact mul_le_of_le_one_right (hρ.nonneg _) (hθ y)

theorem terminal_mem_cellAt (z : Fin d → ℤ) (a : Terminal d n) :
    intVec z + a.point ∈ cellAt (intVec z) :=
  add_mem_cellAt z fun i => AdjointObservation.abs_point_le a i

/-- The area of `θ̄ (φ - PΦ)` in one sample. -/
theorem area_le {m : ℕ} (X : CutData d n m) (hρ : IsBump X.ρ) (hθ : ∀ y, |X.θ y| ≤ 1)
    (hP : ContDiff ℝ ∞ X.meanPot) (z : Fin d → ℤ) {t : ℝ}
    (ht : ∀ x ∈ cellAt (intVec z), ‖vecGrad X.meanPot x‖ ≤ t) :
    areaNormSq (cellVolt (X.voltage X.meanPot) z) ≤
      3 * areaNormSq (fun i : Terminal d n => X.v (glue z i) - vecDot X.a (glue z i).point -
          X.Φ (intVec z)) + 6 * d * (X.Φ (intVec z) - X.meanPot (intVec z)) ^ 2 +
        6 * d ^ 3 * t ^ 2 := by
  have hz : intVec z ∈ cellAt (intVec z) := by
    have h := add_mem_cellAt z (y := (0 : Vec d)) (fun i => by simp)
    rwa [add_zero] at h
  have ht0 : 0 ≤ t := (norm_nonneg _).trans (ht _ hz)
  set D := X.Φ (intVec z) - X.meanPot (intVec z) with hD
  have h1 : ∀ a : Terminal d n, cellVolt (X.voltage X.meanPot) z a ^ 2 ≤
      3 * (X.v (glue z a) - vecDot X.a (glue z a).point - X.Φ (intVec z)) ^ 2 +
        (3 * D ^ 2 + 3 * (d * t) ^ 2) := fun a => by
    have h2 : |X.meanPot (intVec z) - X.meanPot (glue z a).point| ≤ d * t := by
      rw [glue_point]
      have h3 := norm_sub_le_of_partial hP z (t := d * t) (fun x hx => by
        calc ∑ i, ‖fderiv ℝ X.meanPot x (Pi.single i 1)‖ ≤ ∑ _i : Fin d, t :=
              Finset.sum_le_sum fun i _ => (norm_le_pi_norm (vecGrad X.meanPot x) i).trans (ht x hx)
          _ = d * t := by simp) hz (terminal_mem_cellAt z a)
      rw [Real.norm_eq_abs] at h3
      refine h3.trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [sub_add_cancel_left, norm_neg]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      exact (AdjointObservation.abs_point_le a i).trans (by norm_num)
    set φ := X.v (glue z a) - vecDot X.a (glue z a).point - X.Φ (intVec z) with hφ
    set w := X.meanPot (intVec z) - X.meanPot (glue z a).point with hw
    have h4 : cellVolt (X.voltage X.meanPot) z a =
        X.θbar (glue z a).point * (φ + D + w) := by
      unfold cellVolt CutData.voltage
      rw [hφ, hD, hw]; ring
    have h5 : X.θbar (glue z a).point ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_kernelMean_one_le hρ hθ _)
    have h6 : w ^ 2 ≤ (d * t) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [h4, mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _) h5).trans ?_
    nlinarith [sq_nonneg (φ - D), sq_nonneg (D - w), sq_nonneg (φ - w)]
  have hω := (contactArea_pos d n).le
  calc areaNormSq (cellVolt (X.voltage X.meanPot) z) = ∑ a : Terminal d n, contactArea d n *
        cellVolt (X.voltage X.meanPot) z a ^ 2 := by simp [areaNormSq]
    _ ≤ ∑ a : Terminal d n, contactArea d n * (3 * (X.v (glue z a) -
        vecDot X.a (glue z a).point - X.Φ (intVec z)) ^ 2 + (3 * D ^ 2 + 3 * (d * t) ^ 2)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) hω
    _ = 3 * areaNormSq (fun i : Terminal d n => X.v (glue z i) - vecDot X.a (glue z i).point -
          X.Φ (intVec z)) + (∑ _a : Terminal d n, contactArea d n) *
            (3 * D ^ 2 + 3 * (d * t) ^ 2) := by
        simp only [areaNormSq, Real.norm_eq_abs, sq_abs]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by rw [sum_contactArea]; ring

/-- The area term of `TrialErrors`. -/
theorem area_small (hDC : DifferenceCost.Stmt) (hPM : PotentialMoments.Stmt)
    (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt)
    (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η g Δ : ℝ)
    (m₀ : ℕ) (hd : 3 ≤ d) (hκ : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e)
    (hm₀ : 2 ≤ m₀) (hη : 0 < η) (hη1 : η < 1) (h1 : 6 * Δ < (2 * β - 1) * η)
    (h3 : β * η ≤ β - 1 / 2) (h5 : 3 * Δ - β * η ≤ 0) (h2 : 1 / 2 ≤ β - 3 * Δ) (h4 : η < 2 * g)
    (hCB : CompactBound d 𝔟 E₀ β e m₀) (hG : HasGain d 𝔟 E₀ β e m₀ η g) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ : ℕ, N₀ ≤ N₁ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
      ∀ z : Fin d → ℤ,
        let R := F.radius β e E K * F.U ^ (-(3 * Δ))
        let X := listCut F β e E K N₁ G ρ χ θ b u₁ u₂
        let area : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal ((F.U * R ^ 2)⁻¹) *
          ENNReal.ofReal (areaNormSq (cellVolt ((X x).voltage (X x).meanPot) z))
        Measurable area ∧ ∫⁻ x, area x ∂V.law ≤ lossFactor K F.U C δ := by
  obtain ⟨N₀, hN₀, hdiff⟩ := last_diff hDC hPM hFR hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hκ hE₀ hβ hm₀
    hη hη1 h1 h3 hCB
  refine ⟨N₀, hN₀, fun N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ => ?_⟩
  obtain ⟨p₁, C₁, -, hC₁, hdiff⟩ := hdiff N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ
  obtain ⟨p₂, C₂, -, hC₂, hmean⟩ := mean_fields hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η g Δ m₀ hd hE₀
    hβ hη hη1 h5 h4 hG N₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ
  obtain ⟨τ, -, hcut⟩ := cutoff_facts hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hE₀ hβ h2 N₁ c E hc hE s a
    C₀ δ₁ M cw
  obtain ⟨p₃, -, hFB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨C₃, hC₃, hFB⟩ := hFB ρ hρ 0 0 0 δ le_rfl hδ
  set N := sobConst d with hN
  have hN0 : 0 ≤ N := sobConst_nonneg d
  set k : ℝ := 1 + (3 + 6 * d + 6 * d ^ 3 * N) with hk
  have hk1 : 1 ≤ k := le_add_of_nonneg_right (by positivity)
  set C := max C₁ (max C₂ C₃) with hC
  refine ⟨C + k, by have := le_max_left C₁ (max C₂ C₃); positivity, ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs z R X area
  obtain ⟨hprob, hK, hU, hR1, hUR, -, hθ1, -, -⟩ := hcut n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs
  obtain ⟨d1, d2, -⟩ := hdiff n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs (intVec z)
  have hdm := fun y => (hdiff n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs y).1
  obtain ⟨r1, r2, r3⟩ := hmean n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs
    (meanF χ ((G N₁).L β e E K) b u₁ u₂) (by simp)
  obtain ⟨hpos, -⟩ := hs.isAdmissible hE₀ hβ hc hE hρ hχ
  have hpot := meanPot_facts (n := n) hFR (by omega : 1 ≤ d) hρ hχ (hpos N₁ le_rfl) b u₁ u₂
  obtain ⟨-, -, hosc⟩ := hFB n S V K hs.one_le_n hK F m κ₀ T₀ hs.mass hs.one_le_T hs.T_le hs.decay
    b u₁ u₂ hs.form_eq hs.minimizer
  have hosc := (hosc Fin.elim0 z z (by simp [latticeBox])).1
  simp only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hosc
  set f := meanF χ ((G N₁).L β e E K) b u₁ u₂ with hf
  set D : Sample d S → Vec d → ℝ := firstPhi χ ((G N₁).L β e E K) b u₁ u₂ with hDd
  have hU0 : 0 < F.U := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  let osc : Sample d S → ℝ := fun x => areaNormSq fun i : Terminal d n =>
    (u₁ x + u₂ x) (glue z i) - vecDot b.1 (glue z i).point - potential b.1 (u₁ x + u₂ x) (intVec z)
  have hv := measurable_minimizer_volt hs.minimizer
  have hΦm : ∀ y, Measurable fun x => potential b.1 (u₁ x + u₂ x) y := fun y =>
    (measurable_potential_uncurry hFR (by omega : 1 ≤ d) hρ b.1 hv).of_uncurry_right
  have hDe : ∀ x y, D x y = (X x).Φ y - (X x).meanPot y := fun x y => rfl
  have hPm : ∀ y, Measurable fun x => (X x).meanPot y := fun y => by
    have h6 : (fun x => (X x).meanPot y) =
        fun x => potential b.1 (u₁ x + u₂ x) y - D x y := by
      funext x
      rw [hDe]
      change _ = (X x).Φ y - ((X x).Φ y - (X x).meanPot y)
      ring
    rw [h6]
    exact (hΦm y).sub (hdm y)
  have hsqm : ∀ {g : Terminal d n → Sample d S → ℝ}, (∀ a, Measurable (g a)) →
      Measurable fun x => ENNReal.ofReal (areaNormSq fun a => g a x) := fun hg =>
    (Finset.measurable_fun_sum _ fun a _ =>
      ((hg a).norm.pow_const 2).const_mul _).ennreal_ofReal
  have hoscm : Measurable fun x => ENNReal.ofReal (osc x) :=
    hsqm fun a => ((hv _).sub_const _).sub (hΦm _)
  have haream : Measurable area := by
    refine Measurable.const_mul (hsqm (g := fun a x =>
      cellVolt ((X x).voltage (X x).meanPot) z a) fun a => ?_) _
    have h7 := (((hv (glue z a)).sub_const (vecDot b.1 (glue z a).point)).sub
      (hPm (glue z a).point)).const_mul (kernelMean ρ 1 θ (glue z a).point)
    exact h7
  refine ⟨haream, ?_⟩
  have hcs := measurable_cellSup r1 r2 z
  have hpt : ∀ x, ENNReal.ofReal (areaNormSq (cellVolt ((X x).voltage (X x).meanPot) z)) ≤
      ENNReal.ofReal 3 * ENNReal.ofReal (osc x) +
        (ENNReal.ofReal (6 * d) * ENNReal.ofReal (D x (intVec z) ^ 2) +
          ENNReal.ofReal (6 * d ^ 3) * cellSup (f x) z ^ 2) := fun x => by
    obtain ⟨p1, p2⟩ := hpot x
    have h6 := area_le (X x) hρ hθ1 p1 z (t := (cellSup (f x) z).toReal) (fun y hy => by
      change ‖vecGrad (kernelMean χ ((G N₁).L β e E K) (potential b.1 (u₁ x + u₂ x))) y‖ ≤ _
      rw [p2]
      exact norm_le_cellSup (r1 x) z hy)
    refine (ENNReal.ofReal_le_ofReal h6).trans ?_
    have hosc0 : 0 ≤ osc x := areaNormSq_nonneg _
    change ENNReal.ofReal (3 * osc x + 6 * d * D x (intVec z) ^ 2 +
      6 * d ^ 3 * (cellSup (f x) z).toReal ^ 2) ≤ _
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (p := 6 * (d : ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := 6 * (d : ℝ) ^ 3) (by positivity), add_assoc]
    gcongr
    exact ofReal_toReal_sq_le _
  set ℓ := lossFactor K F.U C δ with hℓ
  have hB0 : ENNReal.ofReal ((2 * K) ^ C₂) ≤ ℓ :=
    (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hU hδ.le))).trans (lossFactor_mono hK hU0.le
        ((le_max_left _ _).trans (le_max_right _ _)))
  have hUR0 : ENNReal.ofReal F.U ≤ ENNReal.ofReal (F.U * R ^ 2) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hU0.le (one_le_pow₀ hR1))
  have i1 : ∫⁻ x, ENNReal.ofReal (osc x) ∂V.law ≤ ℓ * ENNReal.ofReal (F.U * R ^ 2) := by
    refine ((lintegral_mono fun x => ?_).trans hosc).trans (mul_le_mul' (lossFactor_mono hK hU0.le
      ((le_max_right _ _).trans (le_max_right _ _))) hUR0)
    exact (le_add_self).trans le_self_add
  have i2 : ∫⁻ x, ENNReal.ofReal (D x (intVec z) ^ 2) ∂V.law ≤ ℓ * ENNReal.ofReal (F.U * R ^ 2) :=
    d2.trans (mul_le_mul' (lossFactor_mono hK hU0.le (le_max_left _ _)) le_rfl)
  have i3 : ∫⁻ x, cellSup (f x) z ^ 2 ∂V.law ≤
      ENNReal.ofReal N * (ℓ * ENNReal.ofReal (F.U * R ^ 2)) := by
    have s0 := lqNorm_cellSup_sq_le (V := V) le_rfl r1 r2 (B := ENNReal.ofReal ((2 * K) ^ C₂) *
      ENNReal.ofReal F.U) (fun I y => (r3 I.1 (by have := I.1.2; omega) I.2 y).1.trans (by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        split_ifs <;> linarith)) z
    rw [← ofReal_sobConst, lqNorm_one] at s0
    exact s0.trans (by gcongr)
  have hDm2 : Measurable fun x => ENNReal.ofReal (D x (intVec z) ^ 2) :=
    (d1.pow_const 2).ennreal_ofReal
  calc ∫⁻ x, area x ∂V.law = ENNReal.ofReal ((F.U * R ^ 2)⁻¹) * ∫⁻ x, ENNReal.ofReal
        (areaNormSq (cellVolt ((X x).voltage (X x).meanPot) z)) ∂V.law :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((F.U * R ^ 2)⁻¹) *
        (ENNReal.ofReal 3 * (ℓ * ENNReal.ofReal (F.U * R ^ 2)) +
          (ENNReal.ofReal (6 * d) * (ℓ * ENNReal.ofReal (F.U * R ^ 2)) +
            ENNReal.ofReal (6 * d ^ 3) *
              (ENNReal.ofReal N * (ℓ * ENNReal.ofReal (F.U * R ^ 2))))) := by
        gcongr
        refine (lintegral_mono hpt).trans ?_
        rw [lintegral_add_left (hoscm.const_mul _), lintegral_add_left (hDm2.const_mul _),
          lintegral_const_mul _ hoscm, lintegral_const_mul _ hDm2,
          lintegral_const_mul _ (hcs.pow_const 2)]
        gcongr
    _ = (ENNReal.ofReal ((F.U * R ^ 2)⁻¹) * ENNReal.ofReal (F.U * R ^ 2)) *
        ((ENNReal.ofReal 3 + (ENNReal.ofReal (6 * d) +
          ENNReal.ofReal (6 * d ^ 3) * ENNReal.ofReal N)) * ℓ) := by ring
    _ = ENNReal.ofReal (3 + (6 * d + 6 * d ^ 3 * N)) * ℓ := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    _ ≤ ENNReal.ofReal k * ℓ := by gcongr; rw [hk]; linarith
    _ ≤ _ := const_mul_lossFactor_le hK hU0.le hk1

end TrialLoad

end HDHC
