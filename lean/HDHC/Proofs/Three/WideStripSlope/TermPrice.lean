module

public import HDHC.Proofs.Closing.Costs
public import HDHC.Proofs.Compact.ChainBounds
public import HDHC.Proofs.Compact.ChainMoments
public import HDHC.Proofs.Three.WideStripSlope.Geometry
public import HDHC.Proofs.Three.WideStripSlope.Levels
public import HDHC.Proofs.Three.WideStripSlope.Pairs
public import HDHC.Proofs.Three.WideStripSlope.TermNumerics

/-!
# The price of the load of one term

Helper of `WideStripSlope.Stmt`. For random data `φ`, `σ` with the second moments of a term of the
chain at a level `Z ≤ U`, `PotentialPrice.Stmt` bounds the load `(φ ∇ξ, φ K ∇ξ + σ ∇ξ)` in the norm
`𝒢_Z` by the loss, and its derivatives in the Euclidean norm by the loss; at a higher moment both
are polynomial.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X7.Slope (stripConst one_le_stripConst vecNormSq_nonneg')

namespace HDHC.H8

open TrialLoad
open HDHC.CompactK2 (eLen eLen_nonneg)

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- The bounds of `PotentialPrice.Stmt` for the second argument: derivatives of `φ` and of
`A⁻¹ σ A⁻¹` in the coordinates of `S A`. -/
def MomentBound (V : CellEnv d S) (W : Level d n S) (φ : Sample d S → Vec d → ℝ)
    (σ : Sample d S → Vec d → Mat d) (h : ℕ) (q U D Sz : ℝ) : Prop :=
  ∀ y ν, vecNormSq ν = 1 → ∀ k ≤ h, ∀ j : Fin k → Fin d,
    lqNorm q (fun x => ENNReal.ofReal (coordDeriv (Sz • W.A) j (φ x) y ^ 2)) V.law ≤
      ENNReal.ofReal (U * D ^ 2) ∧
    lqNorm q (fun x => ENNReal.ofReal (vecNormSq (coordDeriv (Sz • W.A) j
        (fun y' => (W.A⁻¹ * σ x y' * W.A⁻¹) *ᵥ ν) y))) V.law ≤
      ENNReal.ofReal (U / W.U * D ^ 2)

theorem lqNorm_mono' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ} (hp : 0 ≤ p)
    {f g : Ω → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : lqNorm p f μ ≤ lqNorm p g μ := by
  unfold lqNorm
  exact ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) hp)
    (div_nonneg zero_le_one hp)

omit [MeasurableSpace S] in
/-- The hypothesis of `PotentialPrice.Stmt` on the cutoff, for a multiplier of a wide strip. -/
theorem strip_cutoff_level {β E K A U Cw w Sz : ℝ} {W : Level d n S} (hd : 1 ≤ d)
    (hW : IsLevelData β E K A U W) (hsize : TermSizes β E Cw K U W.U Sz (opNorm W.M) w)
    (hA : A ≤ Cw) (hW0 : 0 ≤ W.U) {z₀ : Fin d → ℤ} {L : ℕ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}
    (hw : w = (2 * K) ^ Cw * U ^ (β + 1 / 2)) (hξ : IsWideStrip z₀ L w M ξ) (h : ℕ) :
    ∀ y, ∀ k ≤ h, ∀ j : Fin k → Fin d,
      √(vecNormSq (coordDeriv (W.L β (1 / 2) E K) j (fun y' => W.A *ᵥ vecGrad ξ y') y)) ≤
        stripConst d h M / (w / √(opNorm W.M)) ∧
      ∀ i, √(vecNormSq (coordDeriv (W.L β (1 / 2) E K) j
          (fun y' => W.A *ᵥ hessCol ξ i y') y)) ≤
        stripConst d h M / (w / √(opNorm W.M) * w) := by
  intro y k hk j
  have h2K : 1 ≤ 2 * K := by linarith [hsize.one_lt_K]
  have hw0 := hsize.width_pos
  have hLw : ∀ v, eLen (W.L β (1 / 2) E K *ᵥ v) ≤ w * eLen v := by
    intro v
    refine (hW.length v).trans (mul_le_mul_of_nonneg_right ?_ (eLen_nonneg _))
    rw [hw]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K hA)
      (Real.rpow_le_rpow hW0 hsize.Z_le (by linarith [hsize.half_le]))
      (Real.rpow_nonneg hW0 _) (Real.rpow_nonneg (by linarith) _)
  obtain ⟨h1, h2⟩ := strip_cutoff_bounds hd hw0 hξ (A := W.A) (Lm := W.L β (1 / 2) E K)
    hW.symm (Real.sqrt_nonneg _) hW.root hLw hk j y
  have hsm : 0 < √(opNorm W.M) := Real.sqrt_pos.2 hW.norm_pos
  have e1 : stripConst d h M / (w / √(opNorm W.M)) =
      stripConst d h M * √(opNorm W.M) / w := by
    field_simp
  have e2 : stripConst d h M / (w / √(opNorm W.M) * w) =
      stripConst d h M * √(opNorm W.M) / w ^ 2 := by
    field_simp
  exact ⟨h1.trans_eq e1.symm, fun i => (h2 i).trans_eq e2.symm⟩

/-- **The price and the slopes of one term.** -/
theorem term_price (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β c E : ℝ) (h : ℕ) (hd : 3 ≤ d)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β (1 / 2)) (hc : 1 ≤ c) (hE : E₀ (1 / 2) c ≤ E)
    (hh : 1 ≤ h) : ∃ CP : ℝ, 0 ≤ CP ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ W : Level d n S, IsLevel V c W →
    ∀ (A U Cw w Sz : ℝ), IsLevelData β E K A U W →
      TermSizes β E Cw K U W.U Sz (opNorm W.M) w → A ≤ Cw → w = (2 * K) ^ Cw * U ^ (β + 1 / 2) →
      Sz = W.radius β (1 / 2) E K →
    ∀ (z₀ : Fin d → ℤ) (L : ℕ) (M : ℕ → ℝ) (ξ : Vec d → ℝ), IsWideStrip z₀ L w M ξ →
    ∀ (φ : Sample d S → Vec d → ℝ) (σ : Sample d S → Vec d → Mat d),
      (∀ y, Measurable fun x => φ x y) → (∀ y i j, Measurable fun x => σ x y i j) →
      (∀ x, ContDiff ℝ ∞ (φ x)) → (∀ x i j, ContDiff ℝ ∞ fun y => σ x y i j) →
    ∀ (CD Cm δ p X : ℝ), 0 ≤ CD → 0 ≤ Cm → 1 ≤ p → 0 < X → X ≤ (2 * K) ^ CD * U ^ (δ / 2) →
      MomentBound V W φ σ h 1 U (√X * Sz) Sz →
      MomentBound V W φ σ h p U (√((2 * K * U) ^ Cm)) Sz →
      let bl : Sample d S → Vec d → BlockVec d := fun x y => termLoad (φ x) ξ (σ x) W.Km y
      let Θ := stripConst d h M
      (∀ y, ∀ i ≤ h, ∀ J : Fin i → Fin d,
        ∫⁻ x, ENNReal.ofReal (W.form (coordDeriv (W.L β (1 / 2) E K) J (bl x) y)) ∂V.law ≤
          lossFactor K U (CP + 2 * Θ + CD + 2 * |E|) (δ / 2)) ∧
      (∀ y, ∀ i ≤ h, ∀ J : Fin i → Fin d,
        lqNorm p (fun x => ENNReal.ofReal
          (W.form (coordDeriv (W.L β (1 / 2) E K) J (bl x) y))) V.law ≤
            ENNReal.ofReal ((2 * K * U) ^ (CP + 2 * Θ + 1 + Cm))) ∧
      (∀ (y : Vec d) (i : Fin d), lqNorm 1 (fun x => ENNReal.ofReal
        (vecNormSq (fderiv ℝ (fun y' => (bl x y').2) y (Pi.single i 1)))) V.law ≤
          lossFactor K U (CP + 2 * Θ + CD + 4 * |E| + 2) (δ / 2)) ∧
      ∀ (y : Vec d) (i : Fin d), lqNorm p (fun x => ENNReal.ofReal
        (vecNormSq (fderiv ℝ (fun y' => (bl x y').2) y (Pi.single i 1)))) V.law ≤
          ENNReal.ofReal ((2 * K * U) ^ (CP + 2 * Θ + Cm + 3)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨CP, hCP, hPP⟩ := PotentialPrice.proof d 𝔟 E₀ β (1 / 2) c E h hd hE₀ hβ hc hE hh
  refine ⟨CP, hCP, ?_⟩
  intro n S _ _ V K hn hK hV W hW A U Cw w Sz hWd hsize hA hw hSz z₀ L M ξ hξ φ σ hφm hσm
    hφs hσs CD Cm δ p X hCD hCm hp hX0 hXle hsec hhigh bl Θ
  have h2K0 : 0 < 2 * K := by linarith
  have hU := hsize.one_le_U
  have hU0 : 0 < U := by linarith
  have hW1 := hW.one_le
  have hW0 : 0 < W.U := by linarith
  have hB0 : 0 < 2 * K * U := mul_pos h2K0 hU0
  have hΘ : 1 ≤ Θ := one_le_stripConst hd1 _ _
  have hΘ0 : 0 ≤ Θ := by linarith
  have hw0 := hsize.width_pos
  have hR1 := hsize.one_le_R
  have hR0 : 0 < w / √(opNorm W.M) := by linarith
  have hSz0 : 0 < Sz := by linarith [hsize.one_le_S]
  have hcut := strip_cutoff_level hd1 hWd hsize hA hW0.le hw hξ h
  set D : ℝ := √X * Sz with hDdef
  have hD0 : 0 < D := mul_pos (Real.sqrt_pos.2 hX0) hSz0
  have hD2 : D ^ 2 = X * Sz ^ 2 := by rw [hDdef, mul_pow, Real.sq_sqrt hX0.le]
  obtain ⟨D₂, hD₂⟩ : ∃ D₂ : ℝ, D₂ = √((2 * K * U) ^ Cm) := ⟨_, rfl⟩
  have hD₂0 : 0 < D₂ := hD₂ ▸ Real.sqrt_pos.2 (Real.rpow_pos_of_pos hB0 _)
  have hD₂2 : D₂ ^ 2 = (2 * K * U) ^ Cm := by
    rw [hD₂, Real.sq_sqrt (Real.rpow_nonneg hB0.le _)]
  rw [← hD₂] at hhigh
  have h1 := hPP n S V K hn hK hV W hW 1 U D Θ (w / √(opNorm W.M)) w Sz ξ φ σ le_rfl
    hsize.Z_le hD0 hΘ0 hR0 hw0 hSz.ge hξ.contDiff hφm hσm hφs hσs hsec hcut
  have h2 := hPP n S V K hn hK hV W hW p U D₂ Θ (w / √(opNorm W.M)) w Sz ξ φ σ hp
    hsize.Z_le hD₂0 hΘ0 hR0 hw0 hSz.ge hξ.contDiff hφm hσm hφs hσs hhigh hcut
  have hslope : ∀ (q B : ℝ), 0 ≤ q → (∀ (y : Vec d) (i : Fin d), lqNorm q (fun x =>
      ENNReal.ofReal (vecNormSq (fderiv ℝ (fun y' => φ x y' • vecGrad ξ y') y (Pi.single i 1)) +
        vecNormSq (fderiv ℝ (fun y' => (bl x y').2) y (Pi.single i 1)))) V.law ≤
          ENNReal.ofReal B) → ∀ (y : Vec d) (i : Fin d), lqNorm q (fun x => ENNReal.ofReal
        (vecNormSq (fderiv ℝ (fun y' => (bl x y').2) y (Pi.single i 1)))) V.law ≤
          ENNReal.ofReal B := by
    intro q B hq hb y i
    refine (lqNorm_mono' hq fun x => ENNReal.ofReal_le_ofReal ?_).trans (hb y i)
    exact le_add_of_nonneg_left (vecNormSq_nonneg' _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y k hk J
    have h3 := (h1 y).1 k hk J
    rw [TrialLoad.lqNorm_one] at h3
    refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hD2]
    exact hsize.form_bound hΘ hX0.le hXle
  · intro y k hk J
    have h3 := (h2 y).1 k hk J
    refine h3.trans (le_trans (ENNReal.ofReal_le_ofReal ?_)
      (moment_numerics hK hU hW1 hR1 hCP hΘ0))
    have hΘK : Θ ^ 2 ≤ ((2 * K) ^ Θ) ^ 2 :=
      pow_le_pow_left₀ hΘ0 (HDHC.le_two_mul_rpow hK hΘ) 2
    rw [hD₂2]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      (Real.rpow_nonneg h2K0.le _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΘK
      (div_nonneg hU0.le hW0.le)) (Real.rpow_nonneg hB0.le _)
  · intro y i
    have h3 := hslope 1 _ zero_le_one (fun y i => (h1 y).2 i)
    refine (h3 y i).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hD2]
    exact hsize.slope_bound hΘ hX0.le hXle
  · intro y i
    have h3 := hslope p _ (by linarith) (fun y i => (h2 y).2 i)
    refine (h3 y i).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hD₂2]
    exact hsize.slope_poly hΘ hCP

end HDHC.H8
