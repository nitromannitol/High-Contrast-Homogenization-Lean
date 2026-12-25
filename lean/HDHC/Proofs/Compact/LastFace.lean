module

public import HDHC.Proofs.Compact.FaceSlope
public import HDHC.Proofs.Compact.FirstMomentExponents
public import HDHC.Proofs.Compact.CellSup

/-!
# The face error of `θ PJ` and the difference `Φ - PΦ`

GAIN and `FaceValues` for `θ PJ`, and the last clause of `DifferenceCost`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

/-- The cutoff on the isotropic scale `R`, and the radius. -/
theorem cutoff_facts (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ) (m₀ : ℕ) (hd : 3 ≤ d)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (h2 : 1 / 2 ≤ β - 3 * Δ) (N₁ : ℕ) (c E : ℝ)
    (hc : 1 ≤ c) (hE : E₀ e c ≤ E) (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) :
    ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
      let R := F.radius β e E K * F.U ^ (-(3 * Δ))
      IsProbabilityMeasure V.law ∧ 1 < K ∧ 1 ≤ F.U ∧ 1 ≤ R ∧ F.U ≤ R ^ 2 ∧
        F.U ^ (2 * (β - 3 * Δ)) ≤ R ^ 2 ∧ (∀ y, |θ y| ≤ 1) ∧
        (∀ y, vecNormSq (vecGrad θ y) ≤ ((2 * K) ^ τ / R) ^ 2) ∧ IsSmoothAt R ((2 * K) ^ τ) θ := by
  obtain ⟨κ, hκ, hlev⟩ := exists_level_bounds hdec hcomp d 𝔟 c hd hc
  refine ⟨max (2 * d + κ) (2 * (1 + d + κ)), le_max_of_le_left (by positivity), ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs R
  obtain ⟨hn, hK, hml, -, -, -, -, -, -, hθ⟩ := hs
  have hF := hml.level
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  obtain ⟨hS1, hS2, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv F hF
  obtain ⟨hR0, hsq, hUR, -⟩ := first_radius (by omega : 1 ≤ d) hU h2 hS1 hS2
  have hA := Level.posDef_A hF
  have hinv := fun v => (hlev n S V K hn hK hml.cellEnv F hF v).2.1
  have hent : ∀ i j, |F.A⁻¹ i j| ≤ (2 * K) ^ κ := fun i j => by
    have h1 : F.A⁻¹ i j = (F.A⁻¹ *ᵥ (Pi.single j 1 : Vec d)) i := by
      rw [mulVec_single_one]; rfl
    have h3 := hinv (Pi.single j 1)
    rw [eLen_single, mul_one, ← Real.sqrt_sq (eLen_nonneg _), ← vecNormSq_eq_eLen_sq] at h3
    rw [h1, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((norm_le_eucNorm _).trans h3)
  have hpow : ∀ {t}, t ≤ max (2 * d + κ) (2 * (1 + d + κ)) →
      (2 * K) ^ t ≤ (2 * K) ^ max (2 * d + κ) (2 * (1 + d + κ)) := fun h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  have hsm : IsSmoothAt R ((2 * K) ^ (2 * (1 + d + κ))) θ :=
    hθ.isSmoothAt_rpow hK hκ hA.det_pos.ne'.isUnit hent (by omega)
  refine ⟨hml.cellEnv.isProbabilityMeasure, hK, hU, (Real.one_le_sqrt.2 hU).trans hsq, hUR, ?_,
    fun y => ?_, fun y => ?_, hsm.contDiff,
    fun k hk j x => (hsm.deriv_le k hk j x).trans (hpow (le_max_right _ _))⟩
  · calc F.U ^ (2 * (β - 3 * Δ)) = (F.U ^ β * F.U ^ (-(3 * Δ))) ^ 2 := by
          rw [← Real.rpow_add hU0, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
          congr 1; push_cast; ring
      _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) (by
          change _ ≤ F.radius β e E K * F.U ^ (-(3 * Δ))
          gcongr) 2
  · have h := hθ.deriv_le 0 (Nat.zero_le _) Fin.elim0 y
    rwa [coordDeriv_zero] at h
  · refine (grad_cutoff_le (by omega) hK hR0 hA (by omega) hθ hinv y).trans ?_
    gcongr
    exact le_max_left _ _

theorem vecNormSq_add_le (v w : Vec d) : vecNormSq (v + w) ≤ 2 * (vecNormSq v + vecNormSq w) := by
  simp only [vecNormSq_eq_eLen_sq]
  have h := pow_le_pow_left₀ (eLen_nonneg _) (eLen_add_le v w) 2
  nlinarith [sq_nonneg (eLen v - eLen w)]

/-- The slope of `θ g` for a random field `g`. -/
theorem lqNorm_slope_smul_le [MeasurableSpace S] {V : CellEnv d S} {q : ℝ} (hq : 1 ≤ q)
    {g : Sample d S → Vec d → Vec d} (hg : ∀ x, ContDiff ℝ ∞ (g x))
    (hm : ∀ y, Measurable fun x => g x y) {θ : Vec d → ℝ} (hθ : ContDiff ℝ ∞ θ) {t : ℝ} {y : Vec d}
    (h0 : |θ y| ≤ 1) (h1 : vecNormSq (vecGrad θ y) ≤ t) {B₀ B₁ : ℝ≥0∞} (l : Fin d)
    (hB₀ : lqNorm q (fun x => ENNReal.ofReal (vecNormSq (g x y))) V.law ≤ B₀)
    (hB₁ : lqNorm q (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (g x) y (Pi.single l 1)))) V.law ≤ B₁) :
    lqNorm q (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (fun y => θ y • g x y) y (Pi.single l 1)))) V.law ≤
      ENNReal.ofReal 2 * (B₁ + ENNReal.ofReal t * B₀) := by
  have hq0 : 0 < q := by linarith
  have ht : fderiv ℝ θ y (Pi.single l 1) ^ 2 ≤ t := by
    refine le_trans ?_ h1
    rw [vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun i => vecGrad θ y i * vecGrad θ y i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ l)
  have ht0 : 0 ≤ t := (sq_nonneg _).trans ht
  have h2 : ∀ x, ENNReal.ofReal (vecNormSq (fderiv ℝ (fun y => θ y • g x y) y (Pi.single l 1))) ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal (vecNormSq (fderiv ℝ (g x) y (Pi.single l 1))) +
        ENNReal.ofReal t * ENNReal.ofReal (vecNormSq (g x y))) := fun x => by
    rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_add (vecNormSq_nonneg _)
      (mul_nonneg ht0 (vecNormSq_nonneg _)), ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : fderiv ℝ (fun y => θ y • g x y) y (Pi.single l 1) =
        θ y • fderiv ℝ (g x) y (Pi.single l 1) + fderiv ℝ θ y (Pi.single l 1) • g x y := by
      rw [fderiv_fun_smul (hθ.differentiable (by simp)).differentiableAt
        ((hg x).differentiable (by simp)).differentiableAt]
      rfl
    rw [e1]
    refine (vecNormSq_add_le _ _).trans ?_
    rw [CompactK1.vecNormSq_smul, CompactK1.vecNormSq_smul]
    have h3 : θ y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h0
    have h4 := vecNormSq_nonneg (fderiv ℝ (g x) y (Pi.single l 1))
    have h5 := vecNormSq_nonneg (g x y)
    gcongr
    exact mul_le_of_le_one_left h4 h3
  have m1 := (measurable_ofReal_vecNormSq.comp (measurable_partial hg hm y l)).aemeasurable
    (μ := V.law)
  have m2 := ((measurable_ofReal_vecNormSq.comp (hm y)).const_mul (ENNReal.ofReal t)).aemeasurable
    (μ := V.law)
  refine (CompactK2.lqNorm_mono_ae hq0.le (.of_forall h2)).trans ?_
  rw [CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
  gcongr
  refine (ENNReal.lintegral_Lp_add_le m1 m2 hq).trans (add_le_add hB₁ ?_)
  exact (CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top _).trans_le
    (mul_le_mul' le_rfl hB₀)

/-- Item 6 of C22: the face error of `θ PJ`. -/
theorem last_face (hFV : FaceValues.Stmt) (hPM : PotentialMoments.Stmt)
    (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt)
    (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η g Δ : ℝ)
    (m₀ : ℕ) (hd : 3 ≤ d) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hη : 0 < η) (hη1 : η < 1)
    (h1 : 3 * Δ - β * η ≤ 0) (h2 : 1 / 2 ≤ β - 3 * Δ) (h4 : η < 2 * g)
    (hG : HasGain d 𝔟 E₀ β e m₀ η g) (N₁ : ℕ) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (ha : 0 < a) (hδ₁ : 0 < δ₁)
    (ρ χ : Vec d → ℝ) (hρ : IsBump ρ) (hχ : IsBump χ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
      ∀ z : Fin d → ℤ,
        let X := listCut F β e E K N₁ G ρ χ θ b u₁ u₂
        IsSmall V K F.U C δ p fun x => ENNReal.ofReal (currentNormSq (fun a : Terminal d n =>
          faceFlux (fun y => (X x).θ y • (X x).meanFlux y) z a -
            flatCurrent ((X x).θ (intVec z) • (X x).meanFlux (intVec z)) a)) := by
  obtain ⟨p, C, hp, hC, hmean⟩ := mean_fields hPM hFR hFB hdec hcomp d 𝔟 E₀ β e η g Δ m₀ hd hE₀ hβ
    hη hη1 h1 h4 hG N₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ
  obtain ⟨τ, hτ, hcut⟩ := cutoff_facts hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hE₀ hβ h2 N₁ c E hc hE s a
    C₀ δ₁ M cw
  obtain ⟨C', hC', hface⟩ := isSmall_faceError hFV d (by omega)
  refine ⟨p, (C + 2 * τ + 2) + C', hp, by positivity, ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs z X
  obtain ⟨hprob, hK, hU, hR1, hUR, -, hθ1, hgrad, -⟩ := hcut n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs
  obtain ⟨r1, r2, r3⟩ := hmean n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs
    (meanJ F ρ χ ((G N₁).L β e E K) b u₁ u₂) (by simp)
  set J := meanJ F ρ χ ((G N₁).L β e E K) b u₁ u₂ with hJ
  have hθ := hs.cutoff.contDiff
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < F.U := by linarith
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  have hB2 : 2 ≤ 2 * K * F.U := by nlinarith
  have hR0 : 0 < F.radius β e E K * F.U ^ (-(3 * Δ)) := by linarith
  have e0 : ∀ y x, coordDeriv 1 Fin.elim0 (J x) y = J x y := fun y x => by rw [coordDeriv_zero]
  have e1 : ∀ y (l : Fin d) x, coordDeriv 1 (fun _ : Fin 1 => l) (J x) y =
      fderiv ℝ (J x) y (Pi.single l 1) := fun y l x => by
    rw [coordDeriv_eq_apply 1 _ (r1 x), iteratedFDeriv_one_apply, one_mulVec]
  have q0 := fun y => r3 0 (Nat.zero_le _) Fin.elim0 y
  have q1 := fun y (l : Fin d) => r3 1 (by omega) (fun _ : Fin 1 => l) y
  simp only [e0, ite_true] at q0
  simp only [e1, one_ne_zero, ite_false, mul_one] at q1
  have hle : ∀ {t : ℝ}, 0 ≤ t → 2 * (t + t) ≤ (2 * K) ^ (2 : ℝ) * t := fun {t} ht => by
    have : (4 : ℝ) ≤ (2 * K) ^ (2 : ℝ) := by norm_num [Real.rpow_two]; nlinarith
    nlinarith
  refine hface n S V K F.U (C + 2 * τ + 2) δ p hK hU hp.le (fun x y => θ y • J x y)
    (fun x => hθ.smul (r1 x)) (fun y => (r2 y).const_smul (θ y)) (fun y l => ?_) (fun y l => ?_) z
  · refine (lqNorm_slope_smul_le le_rfl r1 r2 hθ (hθ1 y) (hgrad y) l (q0 y).1 (q1 y l).1).trans ?_
    have h5 := quotient_loss (C := C) (δ := 0) (τ := τ) hK hU hR0 hUR
    simp only [lossFactor, Real.rpow_zero, mul_one] at h5 ⊢
    rw [ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ((2 * K) ^ (C + 2 * τ)) +
          ENNReal.ofReal ((2 * K) ^ (C + 2 * τ))) := by
          gcongr
          linarith
      _ ≤ ENNReal.ofReal ((2 * K) ^ (C + 2 * τ + 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul zero_le_two, Real.rpow_add h2K0 (C + 2 * τ), mul_comm (_ ^ _)]
          exact ENNReal.ofReal_le_ofReal (hle (by positivity))
      _ ≤ _ := ENNReal.ofReal_le_ofReal
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hU hδ.le))
  · refine (lqNorm_slope_smul_le hp.le r1 r2 hθ (hθ1 y) (hgrad y) l (q0 y).2 (q1 y l).2).trans ?_
    have h5 := quotient_moment (C := C) (τ := τ) hK hU hR1 hτ
    calc _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ((2 * K * F.U) ^ (C + 2 * τ)) +
          ENNReal.ofReal ((2 * K * F.U) ^ (C + 2 * τ))) := by
          gcongr
          linarith
      _ ≤ ENNReal.ofReal ((2 * K * F.U) ^ (C + 2 * τ + 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul zero_le_two,
            Real.rpow_add (by linarith : 0 < 2 * K * F.U) (C + 2 * τ), mul_comm (_ ^ _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h6 : 0 ≤ (2 * K * F.U) ^ (C + 2 * τ) := by positivity
          have : (4 : ℝ) ≤ (2 * K * F.U) ^ (2 : ℝ) := by norm_num [Real.rpow_two]; nlinarith
          nlinarith

/-- The difference `Φ - PΦ` at a point: the last clause of `DifferenceCost`. -/
theorem last_diff (hDC : DifferenceCost.Stmt) (hPM : PotentialMoments.Stmt)
    (hFR : FieldRegularity.Stmt) (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ) (m₀ : ℕ) (hd : 3 ≤ d)
    (hκ : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hm₀ : 2 ≤ m₀)
    (hη : 0 < η) (hη1 : η < 1) (h1 : 6 * Δ < (2 * β - 1) * η) (h3 : β * η ≤ β - 1 / 2)
    (hCB : CompactBound d 𝔟 E₀ β e m₀) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ : ℕ, N₀ ≤ N₁ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
      let R := F.radius β e E K * F.U ^ (-(3 * Δ))
      let D := firstPhi χ ((G N₁).L β e E K) b u₁ u₂
      ∀ y, (Measurable fun x => D x y) ∧
        ∫⁻ x, ENNReal.ofReal (D x y ^ 2) ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (F.U * R ^ 2) ∧
        ∫⁻ x, ENNReal.ofReal (D x y ^ 2) ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal (R ^ 2 * R ^ 2) ∧
        lqNorm p (fun x => ENNReal.ofReal (D x y ^ 2)) V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ C) := by
  obtain ⟨C₂₀, hC₂₀, hDC⟩ := hDC d β e m₀ hd hβ hm₀
  obtain ⟨N₀, hN₀, hexp⟩ := firstMoment_exponents (β := β) (Δ := Δ) hC₂₀ hη h1 h3
  refine ⟨N₀, hN₀, fun N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ => ?_⟩
  obtain ⟨e1, e2, -, -, -, e6, e7⟩ := hexp N₁ hN₁
  obtain ⟨C₁, hC₁, hDC⟩ := hDC 𝔟 E₀ hκ hE₀ hCB N₁ c E (hN₀.trans hN₁) hc hE ρ χ hρ hχ δ hδ
  obtain ⟨p₁, hp₁, hPM⟩ := hPM d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 e1 N₁
    c E hc hE
  obtain ⟨C₂, hC₂, hPM⟩ := hPM ρ χ hρ hχ 0 A hA
  obtain ⟨τ, hτ, hcut⟩ := cutoff_facts hdec hcomp d 𝔟 E₀ β e η Δ m₀ hd hE₀ hβ e2 N₁ c E hc hE s a
    C₀ δ₁ M cw
  refine ⟨p₁ / 2, max (C₁ + A) C₂, by linarith, le_max_of_le_right hC₂, ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs R D y
  obtain ⟨hprob, -, hU, hR1, hUR, hRU, -, -, -⟩ := hcut n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs
  obtain ⟨hn, hK, hml, hT1, hTM, hD, hL, hb, hu, hθ⟩ := hs
  have hF := hml.level
  have hU0 : 0 < F.U := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le (by linarith) hU
  obtain ⟨-, hS0, -, -, -, -, g5, -, -, g8⟩ := hgeo n S V K hn hK hml.cellEnv F G hF hL N₁ le_rfl
  have hLp : ((G N₁).L β e E K).PosDef := (Level.posDef_A (hL.level N₁ le_rfl)).smul hS0
  have hν : vecNormSq (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) : Vec d) = 1 := by
    rw [vecNormSq_eq_eLen_sq, eLen_single, one_pow]
  have hmain := (hDC n S V K hn hK hml.cellEnv F G hF (fun l hl => hL.level l hl) hL.first
    hL.step hL.last b u₁ u₂ θ hb hu y _ hν).2.2.2
  have hS2 : (G N₁).radius β e E K ^ 2 ≤
      (2 * K) ^ A * F.U ^ (6 * Δ - 2 * β * η) * R ^ 2 := by
    have h5 : F.U / (G N₁).U = F.U ^ η := by
      rw [hL.last_U, ← Real.rpow_one_sub' hU0.le (by linarith)]
      congr 1; ring
    rw [h5] at g8
    have h6 : F.U ^ (6 * Δ - (2 * β - 1) * η) = F.U ^ η * F.U ^ (6 * Δ - 2 * β * η) := by
      rw [← Real.rpow_add hU0]; congr 1; ring
    rw [h6] at g8
    have h7 : 0 < F.U ^ η := by positivity
    refine le_of_mul_le_mul_left (g8.trans_eq ?_) h7
    ring
  have hm2 : ∫⁻ x, ENNReal.ofReal (D x y ^ 2) ∂V.law ≤ lossFactor K F.U (C₁ + A) δ *
      ENNReal.ofReal (F.U ^ (1 + 2 * C₂₀ / N₁ + (6 * Δ - 2 * β * η)) * R ^ 2) := by
    refine hmain.trans ?_
    rw [← lossFactor_mul_rpow hK hU0.le, mul_assoc (lossFactor K F.U C₁ δ),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc _ ≤ F.U ^ (2 * C₂₀ / N₁) * F.U * ((2 * K) ^ A * F.U ^ (6 * Δ - 2 * β * η) * R ^ 2) := by
          gcongr
      _ = _ := by
          rw [Real.rpow_add hU0, Real.rpow_add hU0, Real.rpow_one]; ring
  have hloss : lossFactor K F.U (C₁ + A) δ ≤ lossFactor K F.U (max (C₁ + A) C₂) δ :=
    lossFactor_mono hK hU0.le (le_max_left _ _)
  refine ⟨measurable_firstPhi hFR (by omega) hρ hχ _ hu y, hm2.trans ?_, hm2.trans ?_, ?_⟩
  · gcongr
    calc _ ≤ F.U ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hU (by linarith)
      _ = _ := Real.rpow_one _
  · gcongr
    exact (Real.rpow_le_rpow_of_exponent_le hU (by linarith)).trans hRU
  · obtain ⟨-, -, q3, -⟩ := hPM n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu none
      ((G N₁).L β e E K) 0 ((G N₁).L β e E K) (fun N hN => by
        simp only [Option.toFinset_none, insert_empty_eq, Finset.mem_singleton] at hN
        subst hN; exact ⟨hLp, g5⟩) (by simp [IsSkewMat]) (fun _ => rfl)
      (by
        rw [show opNorm (0 : Mat d) = 0 by simp [opNorm], zero_add]
        exact (le_add_of_nonneg_right (opNorm_nonneg _)).trans g5) Fin.elim0 y _ hν
    have q3' := q3 (Or.inr rfl)
    simp only [coordDeriv_zero] at q3'
    exact q3'.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_right _ _)))

end TrialLoad

end HDHC
