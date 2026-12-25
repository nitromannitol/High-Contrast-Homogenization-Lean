module

public import HDHC.Proofs.Closing.Costs
public import HDHC.Proofs.Compact.ErrorSetting
public import HDHC.Proofs.Compact.FaceSlope
public import HDHC.Proofs.Compact.FaceValues
public import HDHC.Proofs.Exterior.StripSlope.Correction
public import HDHC.Proofs.Exterior.StripSlope.Cutoff

/-!
# One difference of the two lists

Helper of `StripSlope.Stmt`. The pair `(φ(z) ∇ξ(z) · (x - z), face B)`, with `B = φ K_Z ∇ξ + σ ∇ξ`,
for random fields `φ`, `σ` with second moments `U D²` and `(U / Z) D²` in the coordinates of `r
A_Z`: `PotentialPrice` (C21) gives the loads, `RandomLoads` at the level `Z` the correction, and
`FaceValues` the error of the face integrals. The cost is at most the loss times `w L^{d-1}`, if `(U
/ Z) D² ‖M_Z‖ / w²` is at most the loss.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d : ℕ}

/-- `(2K)^a U^t` times a constant and a length is at most a loss. -/
theorem ofReal_mul_loss {K U a t δ κ : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hκ : 0 ≤ κ) (ht : t ≤ δ) :
    ENNReal.ofReal (κ * ((2 * K) ^ a * U ^ t)) ≤ lossFactor K U (a + κ) δ := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_add h2K0, mul_comm κ, mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (X6.le_two_mul_rpow hK.le hκ |>.trans le_rfl)
    (Real.rpow_nonneg h2K0.le _)) (Real.rpow_le_rpow_of_exponent_le hU ht)
    (Real.rpow_nonneg hU0.le _) (by positivity)

theorem exists_term_cost (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ)
    (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hsh : IsShape β e)
    (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : WalkConst) (M : ℕ → ℝ) (p a a' κ δ : ℝ), 1 < p → 0 ≤ a → 0 ≤ a' →
      0 ≤ κ → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ (F Z : Level d n S), IsLevel V c F → Z.U ≤ F.U →
      ∀ (mF mZ : Sample d S → Contact d n → ℝ) (κF κZ : ℝ), IsMassLevel 𝔟 s K c V F mF κF →
      IsMassLevel 𝔟 s K c V Z mZ κZ →
      (∀ᵐ x ∂V.law, ∀ z, ∀ f k : Terminal d n → ℝ, IsZeroTotal k →
        unitPrice F.U (F.field x z) f k ≤ κ * unitPrice Z.U (Z.field x z) f k) →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ) (w r D D' : ℝ), 1 ≤ L → 1 ≤ w → F.U ≤ w ^ 2 →
      IsStrip z₀ L w M ξ → Z.radius β e E K ≤ r → Z.U ≤ r ^ 2 →
      ((2 * K) ^ G + 2) * opNorm (Z.L β e E K) < w → 4 * opNorm (Z.L β e E K) ≤ w →
      (∀ v, CompactK2.eLen (Z.A *ᵥ v) ≤ √(opNorm Z.M) * CompactK2.eLen v) → Z.Aᵀ = Z.A →
      0 < opNorm Z.M → 0 < D → 0 < D' →
      F.U / Z.U * (D ^ 2 * opNorm Z.M / w ^ 2) ≤ (2 * K) ^ a * F.U ^ (δ / 3) →
      F.U / Z.U * (D' ^ 2 * opNorm Z.M / w ^ 2) ≤ (2 * K * F.U) ^ a' →
      ∀ (φ : Sample d S → Vec d → ℝ) (σ : Sample d S → Vec d → Mat d),
      (∀ y, Measurable fun x => φ x y) → (∀ y i j, Measurable fun x => σ x y i j) →
      (∀ x, ContDiff ℝ ∞ (φ x)) → (∀ x i j, ContDiff ℝ ∞ fun y => σ x y i j) →
      (∀ y ν, vecNormSq ν = 1 → ∀ k ≤ m₀ + d + 1, ∀ j : Fin k → Fin d,
        lqNorm 1 (fun x => ENNReal.ofReal (coordDeriv (r • Z.A) j (φ x) y ^ 2)) V.law ≤
          ENNReal.ofReal (F.U * D ^ 2) ∧
        lqNorm 1 (fun x => ENNReal.ofReal (vecNormSq (coordDeriv (r • Z.A) j
            (fun y' => (Z.A⁻¹ * σ x y' * Z.A⁻¹) *ᵥ ν) y))) V.law ≤
          ENNReal.ofReal (F.U / Z.U * D ^ 2)) →
      (∀ y ν, vecNormSq ν = 1 → ∀ k ≤ m₀ + d + 1, ∀ j : Fin k → Fin d,
        lqNorm p (fun x => ENNReal.ofReal (coordDeriv (r • Z.A) j (φ x) y ^ 2)) V.law ≤
          ENNReal.ofReal (F.U * D' ^ 2) ∧
        lqNorm p (fun x => ENNReal.ofReal (vecNormSq (coordDeriv (r • Z.A) j
            (fun y' => (Z.A⁻¹ * σ x y' * Z.A⁻¹) *ᵥ ν) y))) V.law ≤
          ENNReal.ofReal (F.U / Z.U * D' ^ 2)) →
      HasTrialCost V F z₀ L
        (fun x z a => φ x (intVec z) * cellFlatVolt (vecGrad ξ (intVec z)) a)
        (fun x z a => faceFlux (fun y => φ x y • (Z.Km *ᵥ vecGrad ξ y) + σ x y *ᵥ vecGrad ξ y) z a)
        (lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1))) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Cp, hCp, hPP⟩ := PotentialPrice.proof d 𝔟 E₀ β e c E (m₀ + d + 1) hd hE₀ hsh hc hE
    (by omega)
  obtain ⟨G, hG, hcorr⟩ := exists_level_correction d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hsh hm₀ hCB
    RandomLoads.proof c E hc hE
  refine ⟨G, hG, fun s M p a a' κ δ hp ha ha' hκ hδ => ?_⟩
  obtain ⟨c₁, _, -, -, hcell⟩ := X6.exists_cellData 𝔟 hd hc
  obtain ⟨k, hk, hprice⟩ := X6.exists_cellPrice (d := d) hd1 c₁
  obtain ⟨CF, hCF, hface⟩ := TrialLoad.isSmall_faceError FaceValues.proof d hd1
  set Θ : ℝ := stripConst d (m₀ + d + 1) M with hΘ
  have hΘ1 : 1 ≤ Θ := one_le_stripConst hd1 _ M
  have hΘ0 : 0 < Θ := by linarith
  have hΘ2 : 0 ≤ Θ ^ 2 := sq_nonneg _
  set C₁ : ℝ := Cp + a + a' + Θ ^ 2 + 4 + CF with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  obtain ⟨CW, hCW, hins⟩ := TrialLoad.weight_insert d hd1 s k p C₁ δ hp hC₁0 hδ
  set M' : ℝ := Cp + a' + Θ ^ 2 with hM'
  have hM'0 : 0 ≤ M' := by positivity
  obtain ⟨Cc, hCc, hcorr⟩ := hcorr s (p - 1) M' (δ / 3) (by linarith) hM'0 (by positivity)
  set T1 : ℝ := Cc + Cp + a + 10 * κ * Θ ^ 2 with hT1
  set T2 : ℝ := CW + 24 * d * k with hT2
  have hT10 : 0 ≤ T1 := by positivity
  have hT20 : 0 ≤ T2 := by
    have : 0 ≤ k := by linarith
    positivity
  refine ⟨T1 + T2 + 2, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F Z hF hZU mF mZ κF κZ hmF hmZ htr z₀ L ξ w r D D' hL hw hUw hξ
    hr hZr hwG hw4 hAn hAs hMn hD hD' hX hX' φ σ hφm hσm hφs hσs hmean hmom
  have := hV.isProbabilityMeasure
  have hZ := hmZ.level
  have hU := hF.one_le
  have hZ1 := hZ.one_le
  have hU0 : 0 < F.U := by linarith
  have hZ0 : 0 < Z.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  have h2KU0 : 0 < 2 * K * F.U := by linarith
  have hw0 : 0 < w := by linarith
  have hZβ : 1 ≤ Z.U ^ β := Real.one_le_rpow hZ1 (by linarith [hsh.half_lt])
  have hr1 : 1 ≤ r := by
    refine le_trans ?_ hr
    exact hZβ.trans (hE₀.one_level β e c E hsh hc hE n S V K hn hK hV Z hZ).1
  have hr0 : 0 < r := by linarith
  set N : ℝ := opNorm Z.M with hN
  have hsN : 0 < √N := Real.sqrt_pos.2 hMn
  set R : ℝ := w / √N with hR
  have hR0 : 0 < R := div_pos hw0 hsN
  have hR2 : ∀ x : ℝ, x / R ^ 2 = x * N / w ^ 2 := fun x => by
    rw [hR, div_pow, Real.sq_sqrt hMn.le]
    field_simp
  have hLlen : ∀ v, CompactK2.eLen (Z.L β e E K *ᵥ v) ≤ w * CompactK2.eLen v := fun v => by
    refine (TrialLoad.eLen_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_
      (CompactK2.eLen_nonneg _))
    exact (le_mul_of_one_le_left (CompactK5.opNorm_nonneg' _) (by norm_num : (1 : ℝ) ≤ 4)).trans
      hw4
  -- the bounds for the multiplier
  have hθ : ∀ y, ∀ i ≤ m₀ + d + 1, ∀ j : Fin i → Fin d,
      √(vecNormSq (coordDeriv (Z.L β e E K) j (fun y' => Z.A *ᵥ vecGrad ξ y') y)) ≤ Θ / R ∧
      ∀ i', √(vecNormSq (coordDeriv (Z.L β e E K) j (fun y' => Z.A *ᵥ hessCol ξ i' y') y)) ≤
        Θ / (R * w) := by
    intro y i hi j
    have h := strip_cutoff_bounds hd1 hw0 hξ hAs (Real.sqrt_nonneg _) hAn hLlen hi j y
    have e1 : Θ / R = Θ * √N / w := by rw [hR]; field_simp
    have e2 : Θ / (R * w) = Θ * √N / w ^ 2 := by rw [hR]; field_simp
    rw [e1, e2]
    exact h
  obtain ⟨af, haf⟩ : ∃ af : Sample d S → Vec d → Vec d,
      af = fun x y => φ x y • vecGrad ξ y := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : Sample d S → Vec d → Vec d,
      Bf = fun x y => φ x y • (Z.Km *ᵥ vecGrad ξ y) + σ x y *ᵥ vecGrad ξ y := ⟨_, rfl⟩
  have hgrad : ContDiff ℝ ∞ (vecGrad ξ) := TrialLoad.contDiff_vecGrad_of_smooth hξ.contDiff
  have hBs : ∀ x, ContDiff ℝ ∞ (Bf x) := by
    intro x
    have hmul : ContDiff ℝ ∞ fun y => Z.Km *ᵥ vecGrad ξ y :=
      (LinearMap.toContinuousLinearMap (Matrix.toLin' Z.Km)).contDiff.comp hgrad
    have hσg : ContDiff ℝ ∞ fun y => σ x y *ᵥ vecGrad ξ y := by
      refine contDiff_pi.2 fun i => ?_
      simp only [mulVec, dotProduct]
      exact ContDiff.sum fun j _ => (hσs x i j).mul (contDiff_pi.1 hgrad j)
    rw [hBf]
    exact ((hφs x).smul hmul).add hσg
  have has : ∀ x, ContDiff ℝ ∞ (af x) := fun x => by
    rw [haf]
    exact (hφs x).smul hgrad
  have ham : ∀ y, Measurable fun x => af x y := fun y => by
    rw [haf]
    exact (hφm y).smul_const _
  have hBm : ∀ y, Measurable fun x => Bf x y := fun y => by
    rw [hBf]
    refine ((hφm y).smul_const _).add (measurable_pi_iff.2 fun i => ?_)
    simp only [mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun j _ => (hσm y i j).mul_const _
  -- the two numbers
  set X : ℝ := F.U / Z.U * (D ^ 2 * N / w ^ 2) with hXd
  set X' : ℝ := F.U / Z.U * (D' ^ 2 * N / w ^ 2) with hXd'
  have hX0 : 0 ≤ X := by positivity
  have hX0' : 0 ≤ X' := by positivity
  set Xb : ℝ := (2 * K) ^ Cp * (Θ ^ 2 * ((2 * K) ^ a * F.U ^ (δ / 3))) with hXb
  have hQ1 : (1 : ℝ) ≤ (2 * K) ^ a * F.U ^ (δ / 3) := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow h2K ha) (Real.one_le_rpow hU (by positivity))
  have hXb1 : 1 ≤ Xb := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K hCp)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΘ1) hQ1)
  have hXXb : (2 * K) ^ Cp * (Θ ^ 2 * X) ≤ Xb :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hΘ2) (Real.rpow_nonneg h2K0.le _)
  have hXXb' : (2 * K) ^ Cp * (Θ ^ 2 * X') ≤ (2 * K * F.U) ^ M' := by
    have h1 : (2 * K) ^ Cp ≤ (2 * K * F.U) ^ Cp :=
      Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) hCp
    have h2 : Θ ^ 2 ≤ (2 * K * F.U) ^ (Θ ^ 2) :=
      (X6.le_two_mul_rpow hK.le hΘ2).trans
        (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) hΘ2)
    have e : (2 * K * F.U) ^ M' =
        (2 * K * F.U) ^ Cp * ((2 * K * F.U) ^ (Θ ^ 2) * (2 * K * F.U) ^ a') := by
      rw [← Real.rpow_add h2KU0, ← Real.rpow_add h2KU0, hM']
      congr 1
      ring
    rw [e]
    exact mul_le_mul h1 (mul_le_mul h2 hX' hX0' (by positivity))
      (mul_nonneg hΘ2 hX0') (by positivity)
  -- `PotentialPrice` for the mean and for the higher moment
  have hPPq := hPP n S V K hn hK hV Z hZ
  have hP1 := hPPq 1 F.U D Θ R w r ξ φ σ le_rfl hZU hD hΘ0.le hR0 hw0 hr hξ.contDiff hφm hσm
    hφs hσs hmean hθ
  have hPp := hPPq p F.U D' Θ R w r ξ φ σ hp.le hZU hD' hΘ0.le hR0 hw0 hr hξ.contDiff hφm hσm
    hφs hσs hmom hθ
  simp only at hP1 hPp
  have hform : ∀ t : ℝ, (2 * K) ^ Cp * (Θ ^ 2 * (F.U / Z.U) * t ^ 2 / R ^ 2) =
      (2 * K) ^ Cp * (Θ ^ 2 * (F.U / Z.U * (t ^ 2 * N / w ^ 2))) := fun t => by
    rw [hR2]
    ring
  -- the correction
  obtain ⟨b, hb⟩ : ∃ b : Sample d S → Vec d → BlockVec d, b = fun x y => (af x y, Bf x y) :=
    ⟨_, rfl⟩
  have hbsupp : ∀ x y, b x y ≠ 0 → y ∈ X3.innerBox z₀ L w ∩ X3.collar z₀ L (4 * w) := by
    intro x y hy
    refine mem_of_vecGrad_ne_zero hξ fun h0 => hy ?_
    rw [hb, haf, hBf]
    simp only [h0, smul_zero, mulVec_zero, add_zero]
    rfl
  have hhyp : ∀ y, ∀ i ≤ m₀ + d + 1, ∀ j : Fin i → Fin d,
      ∫⁻ x, ENNReal.ofReal (Z.form (coordDeriv (Z.L β e E K) j (b x) y)) ∂V.law ≤
          ENNReal.ofReal Xb ∧
        lqNorm (1 + (p - 1)) (fun x => ENNReal.ofReal
            (Z.form (coordDeriv (Z.L β e E K) j (b x) y))) V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ M' * Xb) := by
    intro y i hi j
    have h1 := (hP1 y).1 i hi j
    have h2 := (hPp y).1 i hi j
    rw [TrialLoad.lqNorm_one, hform] at h1
    rw [hform] at h2
    rw [show 1 + (p - 1) = p by ring, hb, haf, hBf]
    refine ⟨h1.trans (ENNReal.ofReal_le_ofReal hXXb), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact hXXb'.trans (le_mul_of_one_le_right (by positivity) hXb1)
  have hbm : ∀ y, Measurable fun x => b x y := fun y => by
    rw [hb]
    exact (ham y).prodMk (hBm y)
  have hbc : ∀ x, ContDiff ℝ (m₀ + d + 1) (b x) := fun x => by
    rw [hb]
    exact ((has x).prodMk (hBs x)).of_le (by exact_mod_cast le_top)
  obtain ⟨y, j, hcor, hmeas, hcost⟩ := hcorr n S V K hn hK Z mZ κZ F.U hmZ hZU z₀ L Xb w
    (4 * w) (5 * w) b hL (by linarith) hbm hbc hbsupp (by linarith) (fun _ => by linarith) hwG
    hw4 hhyp
  -- the error of the face integrals
  have hslope : ∀ (q t : ℝ),
      (∀ y' i, lqNorm q (fun x => ENNReal.ofReal
        (vecNormSq (fderiv ℝ (af x) y' (Pi.single i 1)) +
          vecNormSq (fderiv ℝ (Bf x) y' (Pi.single i 1)))) V.law ≤
        ENNReal.ofReal ((2 * K) ^ Cp * (Θ ^ 2 * F.U * t ^ 2 / R ^ 2 * (1 / r + 1 / w) ^ 2))) →
      0 < q → ∀ y' i, lqNorm q (fun x => ENNReal.ofReal
          (vecNormSq (fderiv ℝ (Bf x) y' (Pi.single i 1)))) V.law ≤
        ENNReal.ofReal (4 * ((2 * K) ^ Cp * (Θ ^ 2 * (F.U / Z.U * (t ^ 2 * N / w ^ 2))))) := by
    intro q t h hq y' i
    refine (CompactK2.lqNorm_mono_ae hq.le (.of_forall fun x => ?_)).trans ((h y' i).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (vecNormSq_nonneg _))
    have h1 : Z.U * (1 / r + 1 / w) ^ 2 ≤ 4 := by
      have h2 : Z.U * (1 / r) ^ 2 ≤ 1 := by
        rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
        exact hZr
      have h3 : Z.U * (1 / w) ^ 2 ≤ 1 := by
        rw [div_pow, one_pow, mul_one_div, div_le_one (by positivity)]
        exact hZU.trans hUw
      have h4 : (1 / r + 1 / w) ^ 2 ≤ 2 * ((1 / r) ^ 2 + (1 / w) ^ 2) := by
        nlinarith only [sq_nonneg (1 / r - 1 / w)]
      calc Z.U * (1 / r + 1 / w) ^ 2 ≤ Z.U * (2 * ((1 / r) ^ 2 + (1 / w) ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 hZ0.le
        _ = 2 * (Z.U * (1 / r) ^ 2) + 2 * (Z.U * (1 / w) ^ 2) := by ring
        _ ≤ 4 := by linarith
    have e : Θ ^ 2 * F.U * t ^ 2 / R ^ 2 * (1 / r + 1 / w) ^ 2 =
        Θ ^ 2 * (F.U / Z.U * (t ^ 2 * N / w ^ 2)) * (Z.U * (1 / r + 1 / w) ^ 2) := by
      rw [hR2]
      field_simp
    rw [e]
    have h5 : 0 ≤ Θ ^ 2 * (F.U / Z.U * (t ^ 2 * N / w ^ 2)) := by positivity
    calc (2 * K) ^ Cp * (Θ ^ 2 * (F.U / Z.U * (t ^ 2 * N / w ^ 2)) *
          (Z.U * (1 / r + 1 / w) ^ 2))
        ≤ (2 * K) ^ Cp * (Θ ^ 2 * (F.U / Z.U * (t ^ 2 * N / w ^ 2)) * 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h5)
            (Real.rpow_nonneg h2K0.le _)
      _ = _ := by ring
  have hP1' : ∀ y' i, lqNorm 1 (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (af x) y' (Pi.single i 1)) +
        vecNormSq (fderiv ℝ (Bf x) y' (Pi.single i 1)))) V.law ≤
      ENNReal.ofReal ((2 * K) ^ Cp * (Θ ^ 2 * F.U * D ^ 2 / R ^ 2 * (1 / r + 1 / w) ^ 2)) := by
    intro y' i
    rw [haf, hBf]
    exact (hP1 y').2 i
  have hPp' : ∀ y' i, lqNorm p (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (af x) y' (Pi.single i 1)) +
        vecNormSq (fderiv ℝ (Bf x) y' (Pi.single i 1)))) V.law ≤
      ENNReal.ofReal ((2 * K) ^ Cp * (Θ ^ 2 * F.U * D' ^ 2 / R ^ 2 * (1 / r + 1 / w) ^ 2)) := by
    intro y' i
    rw [haf, hBf]
    exact (hPp y').2 i
  set C₂ : ℝ := Cp + a + a' + Θ ^ 2 + 4 with hC₂
  have hΘK : Θ ^ 2 ≤ (2 * K) ^ (Θ ^ 2) := X6.le_two_mul_rpow hK.le hΘ2
  have h4K : (4 : ℝ) ≤ (2 * K) ^ (4 : ℝ) := X6.le_two_mul_rpow hK.le (by norm_num)
  have herr1 : ∀ y' i, lqNorm 1 (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (Bf x) y' (Pi.single i 1)))) V.law ≤ lossFactor K F.U C₂ (δ / 3) := by
    intro y' i
    refine (hslope 1 D hP1' one_pos y' i).trans ?_
    have h1 : 4 * ((2 * K) ^ Cp * (Θ ^ 2 * X)) ≤ 4 * Xb :=
      mul_le_mul_of_nonneg_left hXXb (by norm_num)
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    have e : (2 * K) ^ (Cp + a + Θ ^ 2 + 4) =
        (2 * K) ^ (4 : ℝ) * ((2 * K) ^ Cp * ((2 * K) ^ (Θ ^ 2) * (2 * K) ^ a)) := by
      rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
      congr 1
      ring
    have h2 : 4 * Xb ≤ (2 * K) ^ (Cp + a + Θ ^ 2 + 4) * F.U ^ (δ / 3) := by
      rw [e, hXb]
      have h3 : Θ ^ 2 * ((2 * K) ^ a * F.U ^ (δ / 3)) ≤
          (2 * K) ^ (Θ ^ 2) * ((2 * K) ^ a * F.U ^ (δ / 3)) :=
        mul_le_mul_of_nonneg_right hΘK (by positivity)
      calc 4 * ((2 * K) ^ Cp * (Θ ^ 2 * ((2 * K) ^ a * F.U ^ (δ / 3))))
          ≤ (2 * K) ^ (4 : ℝ) * ((2 * K) ^ Cp *
              ((2 * K) ^ (Θ ^ 2) * ((2 * K) ^ a * F.U ^ (δ / 3)))) :=
            mul_le_mul h4K (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h2K0.le _))
              (by positivity) (by positivity)
        _ = _ := by ring
    refine h2.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K ?_) (Real.rpow_nonneg hU0.le _))
    rw [hC₂]
    linarith
  have herrp : ∀ y' i, lqNorm p (fun x => ENNReal.ofReal
      (vecNormSq (fderiv ℝ (Bf x) y' (Pi.single i 1)))) V.law ≤
      ENNReal.ofReal ((2 * K * F.U) ^ C₂) := by
    intro y' i
    refine (hslope p D' hPp' (by linarith) y' i).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : 4 * ((2 * K) ^ Cp * (Θ ^ 2 * X')) ≤ 4 * (2 * K * F.U) ^ M' :=
      mul_le_mul_of_nonneg_left hXXb' (by norm_num)
    refine h1.trans ?_
    have h2 : (4 : ℝ) ≤ (2 * K * F.U) ^ (4 : ℝ) :=
      h4K.trans (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) (by norm_num))
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [← Real.rpow_add h2KU0]
    refine Real.rpow_le_rpow_of_exponent_le h2KU ?_
    rw [hC₂, hM']
    linarith
  obtain ⟨Er, hEr⟩ : ∃ Er : (Fin d → ℤ) → Sample d S → ℝ≥0∞, Er = fun z x => ENNReal.ofReal
      (currentNormSq (fun a : Terminal d n =>
        faceFlux (Bf x) z a - flatCurrent (Bf x (intVec z)) a)) := ⟨_, rfl⟩
  have hsmall : ∀ z, TrialLoad.IsSmall V K F.U (C₂ + CF) (δ / 3) p (Er z) := fun z => by
    rw [hEr]
    exact hface n S V K F.U C₂ (δ / 3) p hK hU hp.le Bf hBs hBm herr1 herrp z
  have hErm : ∀ z, Measurable (Er z) := fun z => (hsmall z).measurable
  have hC₁C : C₂ + CF = C₁ := by rw [hC₂, hC₁]
  have hweight : ∀ z, ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ k) * Er z x ∂V.law ≤
      lossFactor K F.U CW δ := by
    intro z
    refine hins 𝔟 c n S V K F mF κF hK hmF z _ (hErm z) ?_ ?_
    · refine (hsmall z).mean.trans ?_
      rw [hC₁C]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (Real.rpow_nonneg h2K0.le _))
    · rw [← hC₁C]; exact (hsmall z).moment
  -- the price on one cell
  obtain ⟨hreg, -⟩ := hcell n S V K hn hK hV F hF
  set near := X6.nearCells z₀ L (4 * w + 1) with hnear
  have hwm : Measurable V.weight := hV.measurable_weight
  have hgm : ∀ z, Measurable fun x => ENNReal.ofReal (V.weight (x z) ^ k) * Er z x := fun z =>
    (((hwm.comp (measurable_pi_apply z)).pow_const k).ennreal_ofReal).mul (hErm z)
  set P : Sample d S → ℝ≥0∞ := fun x =>
    ∑ z ∈ cubeCells z₀ L, loadPrice Z x (b x) (y x) (j x) z with hPd
  set Q : Sample d S → ℝ≥0∞ := fun x =>
    ∑ z ∈ near, ENNReal.ofReal (2 * k) * (ENNReal.ofReal (V.weight (x z) ^ k) * Er z x) with hQd
  have hQm : Measurable Q := Finset.measurable_fun_sum _ fun z _ => (hgm z).const_mul _
  refine ⟨y, j, hcor, hasCost_of_ae (g := fun x => ENNReal.ofReal (2 * κ) * P x + Q x)
    ((hmeas.const_mul _).add hQm.aemeasurable) ?_ ?_⟩
  swap
  · filter_upwards [hreg, htr, hcor.isCorrection] with x hx htrx hcx
    have hcell' : ∀ z ∈ cubeCells z₀ L, ENNReal.ofReal (centeredPrice F.U (F.field x z)
        (fun a => φ x (intVec z) * cellFlatVolt (vecGrad ξ (intVec z)) a + cellVolt (y x) z a)
        (fun a => faceFlux (fun y' => φ x y' • (Z.Km *ᵥ vecGrad ξ y') + σ x y' *ᵥ vecGrad ξ y')
          z a + j x z a)) ≤
        ENNReal.ofReal (2 * κ) * loadPrice Z x (b x) (y x) (j x) z +
          if z ∈ near then ENNReal.ofReal (2 * k) *
            (ENNReal.ofReal (V.weight (x z) ^ k) * Er z x) else 0 := by
      intro z hz
      obtain ⟨hH, hAx⟩ := hx z
      set f : Terminal d n → ℝ := cellFlatVolt (b x (intVec z)).1 + cellVolt (y x) z with hf
      set h₁ : Terminal d n → ℝ := flatCurrent (b x (intVec z)).2 + j x z with hh₁
      set er : Terminal d n → ℝ := fun a =>
        faceFlux (Bf x) z a - flatCurrent (Bf x (intVec z)) a with her
      have hz1 : IsZeroTotal h₁ :=
        PriceN2.isZeroTotal_add (isZeroTotal_flatCurrent _) (hcx.isCurrentField.1 z)
      have e1 : (fun a => φ x (intVec z) * cellFlatVolt (vecGrad ξ (intVec z)) a +
          cellVolt (y x) z a) = f + 0 := by
        rw [add_zero, hf]
        funext a
        rw [Pi.add_apply, hb, haf]
        simp only [cellFlatVolt, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      have e2 : (fun a => faceFlux (fun y' => φ x y' • (Z.Km *ᵥ vecGrad ξ y') +
          σ x y' *ᵥ vecGrad ξ y') z a + j x z a) = h₁ + er := by
        funext a
        rw [hh₁, her, hb, hBf]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2]
      have h1 := centeredPrice_add_le hAx.isNetwork hAx.isIrreducible F.U f 0 h₁ er
      have h2 : centeredPrice F.U (F.field x z) f h₁ ≤
          κ * unitPrice Z.U (Z.field x z) f h₁ := by
        rw [centeredPrice_of_isZeroTotal F.U (F.field x z) f hz1]
        exact htrx z f h₁ hz1
      have h3 : centeredPrice F.U (F.field x z) 0 er ≤
          k * V.weight (x z) ^ k * currentNormSq er := by
        have h4 := hprice n F.U (V.weight (x z)) hU hH (F.field x z) hAx 0 er 0 le_rfl
          (fun a a' => by simp)
        simpa using h4
      have h5 : ENNReal.ofReal (κ * unitPrice Z.U (Z.field x z) f h₁) =
          ENNReal.ofReal κ * loadPrice Z x (b x) (y x) (j x) z := by
        rw [ENNReal.ofReal_mul hκ]
        rfl
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ENNReal.ofReal_mul zero_le_two]
      refine (mul_le_mul_right ENNReal.ofReal_add_le _).trans ?_
      rw [mul_add, ENNReal.ofReal_mul zero_le_two, mul_assoc]
      refine add_le_add (mul_le_mul_right ((ENNReal.ofReal_le_ofReal h2).trans h5.le) _) ?_
      split_ifs with hzn
      · have h6 : ENNReal.ofReal (currentNormSq er) = Er z x := by rw [hEr, her]
        refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h3) _).trans_eq ?_
        rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)), h6,
          ENNReal.ofReal_mul (by linarith : 0 ≤ k), ENNReal.ofReal_mul zero_le_two]
        ring
      · have h0 : ∀ y' : Vec d, (∀ i, |y' i - z i| ≤ 1 / 2) → Bf x y' = 0 := by
          intro y' hy'
          rw [hBf]
          simp only [vecGrad_eq_zero_far hξ hz hzn hy', mulVec_zero, smul_zero, add_zero]
        have h4 : er = 0 := by
          funext a
          have h7 : faceFlux (Bf x) z a = 0 := by
            have h8 : ∫ t in closedCell d,
                vecDot (Bf x (intVec z + squarePoint a t)) a.normal = 0 := by
              refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
              rw [h0 _ fun i => ?_]
              · simp [vecDot]
              have h9 := K9.squarePoint_mem a ht i
              have e : (intVec z + squarePoint a t) i - z i = squarePoint a t i := by
                simp [intVec]
              rwa [e]
            rw [faceFlux, h8, mul_zero]
          rw [her]
          dsimp only
          rw [h7, h0 (intVec z) fun i => by simp [intVec]]
          simp [flatCurrent, vecDot]
        rw [h4, centeredPrice_zero, ENNReal.ofReal_zero, mul_zero]
    refine (Finset.sum_le_sum hcell').trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 (X6.nearCells_subset _ _ _)]
  -- the sum of the costs
  rw [lintegral_add_right _ hQm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set ℓ : ℝ := w * (L : ℝ) ^ (d - 1) with hℓ
  have hℓ0 : 0 ≤ ℓ := mul_nonneg hw0.le (by positivity)
  have hA : ENNReal.ofReal (2 * κ) * ∫⁻ x, P x ∂V.law ≤
      lossFactor K F.U T1 δ * ENNReal.ofReal ℓ := by
    refine (mul_le_mul_right hcost _).trans ?_
    have e : ENNReal.ofReal (2 * κ) * (lossFactor K F.U Cc (δ / 3) *
        ENNReal.ofReal (5 * w * Xb * (L : ℝ) ^ (d - 1))) =
        ENNReal.ofReal ((10 * κ * Θ ^ 2) * ((2 * K) ^ (Cc + Cp + a) * F.U ^ (δ / 3 + δ / 3))) *
          ENNReal.ofReal ℓ := by
      rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_add hU0, Real.rpow_add h2K0, Real.rpow_add h2K0, hXb, hℓ]
      ring
    rw [e, hT1]
    exact mul_le_mul_left (ofReal_mul_loss hK hU (by positivity) (by linarith)) _
  have hB : ∫⁻ x, Q x ∂V.law ≤ lossFactor K F.U T2 δ * ENNReal.ofReal ℓ := by
    rw [hQd, lintegral_finsetSum _ fun z _ => (hgm z).const_mul _]
    have h1 : ∀ z, ∫⁻ x, ENNReal.ofReal (2 * k) *
        (ENNReal.ofReal (V.weight (x z) ^ k) * Er z x) ∂V.law ≤
          ENNReal.ofReal (2 * k) * lossFactor K F.U CW δ := by
      intro z
      rw [lintegral_const_mul _ (hgm z)]
      exact mul_le_mul_right (hweight z) _
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (near.card : ℝ≥0∞) * ENNReal.ofReal (2 * k) ≤
        ENNReal.ofReal (24 * d * k) * ENNReal.ofReal ℓ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith : 0 ≤ k))]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_right (card_nearCells_strip hd1 z₀ L hw)
        (by linarith : (0 : ℝ) ≤ 2 * k)).trans_eq ?_
      rw [hℓ]
      ring
    rw [← mul_assoc]
    refine (mul_le_mul_left h2 _).trans ?_
    rw [mul_right_comm, hT2]
    refine mul_le_mul_left ?_ _
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (by linarith : 0 ≤ k))]
    exact ofReal_mul_loss hK hU (mul_nonneg (by positivity) (by linarith : 0 ≤ k)) le_rfl
  refine (add_le_add hA hB).trans ?_
  have hm1 : lossFactor K F.U T1 δ ≤ lossFactor K F.U (T1 + T2) δ :=
    lossFactor_mono hK hU0.le (by linarith)
  have hm2 : lossFactor K F.U T2 δ ≤ lossFactor K F.U (T1 + T2) δ :=
    lossFactor_mono hK hU0.le (by linarith)
  refine (add_le_add (mul_le_mul_left hm1 _) (mul_le_mul_left hm2 _)).trans ?_
  rw [← two_mul, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h := const_mul_lossFactor_le (C := T1 + T2) (δ := δ) hK hU0.le (κ := 2) one_le_two
  rwa [ENNReal.ofReal_ofNat] at h

end HDHC.X7.Slope
