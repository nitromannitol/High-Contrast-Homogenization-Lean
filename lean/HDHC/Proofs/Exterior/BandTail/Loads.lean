module

public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Exterior.Levels
public import HDHC.Proofs.Exterior.StripFlat.Cells
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.Walk.StationaryCancellation.Pairs

/-!
# TAIL for an arbitrary load

Helper of `BandTail.Stmt`. `HasTail` is stated for the loads with `𝒢_U(b) = 1`. The fields of `X_U`
are linear in the load and in the two solutions, so the bound holds for every load with the factor
`𝒢_U(b)`; for `𝒢_U(b) = 0` the load is zero, the solutions are constants by (6.19) and the two
fields vanish.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X6

variable {d n : ℕ}

/-! ## The fields are linear -/

theorem interp_smul (t : ℝ) (v : Contact d n → ℝ) (y : Vec d) :
    interp (t • v) y = t * interp v y := by
  have h : ∀ z, areaMean (cellVolt (t • v) z) = t * areaMean (cellVolt v z) := by
    intro z
    simp only [areaMean, cellVolt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [interp, cornerInterp]
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  simp only [h, ← Finset.mul_sum]
  ring

theorem potential_smul (t : ℝ) (a : Vec d) (v : Contact d n → ℝ) :
    potential (t • a) (t • v) = t • potential a v := by
  funext y
  have h : (fun c : Contact d n => (t • v) c - vecDot (t • a) c.point) =
      t • fun c : Contact d n => v c - vecDot a c.point := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, vecDot, mul_sub, Finset.mul_sum, mul_assoc]
  unfold potential
  rw [h, interp_smul]
  rfl

theorem gradField_smul (t : ℝ) (a : Vec d) (v : Contact d n → ℝ) (x : Vec d) :
    gradField (t • a) (t • v) x = t • gradField a v x := by
  funext i
  simp only [gradField, potential_smul, fderiv_const_smul_field, Pi.smul_apply,
    _root_.smul_apply]

theorem fluxField_smul (t : ℝ) (ρ : Vec d → ℝ) (c : Vec d)
    (H : (Fin d → ℤ) → Terminal d n → ℝ) (x : Vec d) :
    fluxField ρ (t • c) (t • H) x = t • fluxField ρ c H x := by
  have hc : ∀ a : Terminal d n, flatCurrent (t • c) a = t * flatCurrent c a := by
    intro a
    simp only [flatCurrent, vecDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  have h : ∀ z, cellFlux ρ (t • c) ((t • H) z) z x = t • cellFlux ρ c (H z) z x := by
    intro z
    simp only [cellFlux, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [fluxField, h]
  exact tsum_const_smul'' t

variable {S : Type}

theorem pairCurrent_smul (F : Level d n S) (t : ℝ) (u₁ u₂ : Contact d n → ℝ) (x : Sample d S) :
    pairCurrent F (t • u₁) (t • u₂) x = t • pairCurrent F u₁ u₂ x := by
  funext z
  have h : ∀ v : Contact d n → ℝ, cellVolt (t • v) z = t • cellVolt v z := fun _ => rfl
  simp only [pairCurrent, h, mulVec_smul, Pi.smul_apply, ← smul_sub]
  rw [smul_comm]

theorem minGrad_smul (t : ℝ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (x : Sample d S) (y : Vec d) :
    minGrad (t • b) (t • u₁) (t • u₂) x y = t • minGrad b u₁ u₂ x y := by
  have h : (t • u₁) x + (t • u₂) x = t • (u₁ x + u₂ x) := by
    simp only [Pi.smul_apply, smul_add]
  simp only [minGrad, h, Prod.smul_fst, gradField_smul]

theorem minFlux_smul (F : Level d n S) (ρ : Vec d → ℝ) (t : ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) (y : Vec d) :
    minFlux F ρ (t • b) (t • u₁) (t • u₂) x y = t • minFlux F ρ b u₁ u₂ x y := by
  simp only [minFlux, Prod.smul_snd, Pi.smul_apply, pairCurrent_smul, fluxField_smul]

theorem kernelMean_const_smul (χ : Vec d → ℝ) (L : Mat d) (t : ℝ) (g : Vec d → Vec d)
    (x : Vec d) : kernelMean χ L (fun y => t • g y) x = t • kernelMean χ L g x := by
  simp only [kernelMean]
  rw [← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => smul_comm _ _ _)

theorem vecNormSq_smul (t : ℝ) (v : Vec d) : vecNormSq (t • v) = t ^ 2 * vecNormSq v := by
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem vecNormSq_zero' : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]

theorem isMinimizer_smul [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S} {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F b u₁ u₂) (t : ℝ) :
    IsMinimizer V F (t • b) (t • u₁) (t • u₂) := by
  have hslope : ∀ σ : ℝ, splitSlope F.T F.Km (t • b).1 (t • b).2 σ =
      t • splitSlope F.T F.Km b.1 b.2 σ := by
    intro σ
    simp only [splitSlope, Prod.smul_fst, Prod.smul_snd, mulVec_smul, ← smul_sub]
    module
  have key : ∀ (E : WalkEnv d n S) (p : Vec d) (u : Sample d S → Contact d n → ℝ),
      E.IsSolution F.U p u → E.IsSolution F.U (t • p) (t • u) := by
    intro E p u h
    have h1 := WalkW10.isStationaryPair_smul
      (show IsStationaryPair E.law p u (E.physCurrent F.U u) from h) t t
    have e : E.physCurrent F.U (t • u) = t • E.physCurrent F.U u := by
      funext x z
      have hv : cellVolt (t • u x) z = t • cellVolt (u x) z := rfl
      simp only [WalkEnv.physCurrent, Pi.smul_apply]
      rw [hv, mulVec_smul, smul_comm]
    unfold WalkEnv.IsSolution
    rw [e]
    exact h1
  exact ⟨by rw [hslope]; exact key _ _ _ hu.forward, by rw [hslope]; exact key _ _ _ hu.adjoint⟩

/-! ## The zero load -/

theorem gradField_const (hd : 1 ≤ d) (κ : ℝ) (y : Vec d) :
    gradField (0 : Vec d) (fun _ : Contact d n => κ) y = 0 := by
  have h0 : gradField (0 : Vec d) (0 : Contact d n → ℝ) y = 0 := by
    have h := gradField_smul (0 : ℝ) (0 : Vec d) (0 : Contact d n → ℝ) y
    rwa [zero_smul, zero_smul, zero_smul] at h
  have h := PairFields.gradField_shift hd (0 : Vec d) 0 (v := (0 : Contact d n → ℝ))
    (v' := fun _ => κ) (κ := κ) (fun _ => by simp) y
  rw [h, show intVec (0 : Fin d → ℤ) = (0 : Vec d) by funext i; simp [intVec], add_zero, h0]

/-- For the zero load both fields of `X_U` vanish, almost surely. -/
theorem fields_eq_zero {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {𝔟 : CompactBase}
    (hd : 3 ≤ d) {c : ℝ} (hc : 1 ≤ c) {V : CellEnv d S} {K : ℝ} (hn : 1 ≤ n) (hK : 1 < K)
    (hV : IsCellEnv 𝔟 K V) {F : Level d n S} (hF : IsLevel V c F)
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F 0 u₁ u₂) (ρ : Vec d → ℝ) :
    ∀ᵐ x ∂V.law, ∀ y, minGrad 0 u₁ u₂ x y = 0 ∧ minFlux F ρ 0 u₁ u₂ x y = 0 := by
  obtain ⟨s, hs⟩ := LevelEnvironment.proof d 𝔟 c (by omega) hc
  obtain ⟨m, κ₀, hE, -⟩ := hs n S V K hn hK hV F hF.one_le hF.measurable_net hF.inClass
    hF.rate_bounded
  have hET := (EnvironmentTranspose.proof d n s S (F.walkEnv V m κ₀) K F.U hE).1
  have hslope : ∀ σ : ℝ, splitSlope F.T F.Km (0 : BlockVec d).1 (0 : BlockVec d).2 σ = 0 := by
    intro σ
    simp [splitSlope]
  have key : ∀ (E : WalkEnv d n S), E.IsEnvironment s K F.U →
      ∀ u : Sample d S → Contact d n → ℝ, E.IsSolution F.U 0 u →
      ∀ᵐ x ∂E.law, ∀ y y', u x y = u x y' := by
    intro E hE u hsol
    have h0 : E.IsSolution F.U 0 (0 : Sample d S → Contact d n → ℝ) := by
      have h1 := WalkW10.isStationaryPair_smul
        (show IsStationaryPair E.law 0 u (E.physCurrent F.U u) from hsol) 0 0
      have e : E.physCurrent F.U (0 : Sample d S → Contact d n → ℝ) =
          (0 : ℝ) • E.physCurrent F.U u := by
        funext x z
        have hv : cellVolt (0 : Contact d n → ℝ) z = 0 := rfl
        simp only [WalkEnv.physCurrent, zero_smul, Pi.zero_apply]
        rw [hv, mulVec_zero, smul_zero]
      unfold WalkEnv.IsSolution
      rw [e]
      simpa only [zero_smul] using h1
    have h := (StationaryCancellation.proof d s (by omega) n S E K F.U hK.le hF.one_le hE).2 0 u 0
      hsol h0
    filter_upwards [h] with x hx y y'
    have := hx y y'
    simp only [Pi.zero_apply, sub_self] at this
    linarith
  have h1 := key _ hE u₁ (by
    have h := hu.forward
    rw [hslope] at h
    exact h)
  have h2 := key _ hET u₂ (by
    have h := hu.adjoint
    rw [hslope] at h
    exact h)
  replace h2 : ∀ᵐ x ∂V.law, ∀ y y', u₂ x y = u₂ x y' := h2
  replace h1 : ∀ᵐ x ∂V.law, ∀ y y', u₁ x y = u₁ x y' := h1
  filter_upwards [h1, h2, hF.isNetwork] with x hx1 hx2 hnet y
  have hne : Nonempty (Terminal d n) :=
    ⟨⟨⟨0, by omega⟩, true, fun _ => ⟨0, by positivity⟩⟩⟩
  obtain ⟨a₀⟩ := hne
  set y₀ : Contact d n := glue 0 a₀ with hy₀
  have e1 : u₁ x = fun _ => u₁ x y₀ := funext fun y => hx1 y y₀
  have e2 : u₂ x = fun _ => u₂ x y₀ := funext fun y => hx2 y y₀
  constructor
  · have e : u₁ x + u₂ x = fun _ => u₁ x y₀ + u₂ x y₀ := by
      funext y
      rw [Pi.add_apply, hx1 y y₀, hx2 y y₀]
    simp only [minGrad, e, Prod.fst_zero]
    exact gradField_const (by omega) _ _
  · have hH : pairCurrent F (u₁ x) (u₂ x) x = 0 := by
      funext z
      have hA := (hnet z).1
      have hrow : ∀ i, ∑ j, F.field x z i j = 0 := fun i => by
        simp only [Level.field, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.row_sum,
          mul_zero]
      have hcol : ∀ i, ∑ j, F.field x z j i = 0 := fun i => by
        simp only [Level.field, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, hA.col_sum,
          mul_zero]
      have h1 : F.field x z *ᵥ cellVolt (u₁ x) z = 0 := by
        funext i
        have : cellVolt (u₁ x) z = fun _ => u₁ x y₀ := funext fun a => hx1 _ _
        rw [this]
        simp only [mulVec, dotProduct, ← Finset.sum_mul, hrow, zero_mul, Pi.zero_apply]
      have h2 : (F.field x z)ᵀ *ᵥ cellVolt (u₂ x) z = 0 := by
        funext i
        have : cellVolt (u₂ x) z = fun _ => u₂ x y₀ := funext fun a => hx2 _ _
        rw [this]
        simp only [mulVec, dotProduct, transpose_apply, ← Finset.sum_mul, hcol, zero_mul,
          Pi.zero_apply]
      simp only [pairCurrent, h1, h2, sub_zero, smul_zero, Pi.zero_apply]
    have h := fluxField_smul (0 : ℝ) ρ (0 : Vec d) (0 : (Fin d → ℤ) → Terminal d n → ℝ) y
    rw [zero_smul, zero_smul, zero_smul] at h
    simp only [minFlux, hH, Prod.snd_zero]
    exact h

/-! ## The tail for every load -/

/-- `HasTail` for every load, with the factor `𝒢_U(b)`. -/
theorem exists_tail_loads {𝔟 : CompactBase} {h : ℕ} {ζ c : ℝ} (hd : 3 ≤ d) (hc : 1 ≤ c)
    (htail : HasTail d 𝔟 h ζ c) {ρ : Vec d → ℝ} (hρ : IsBump ρ) {M₁ a : ℝ} (hM : 0 ≤ M₁)
    (ha : 0 ≤ a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, IsMinimizer V F b u₁ u₂ → ∀ (A : Mat d) (l : ℝ) (χ : Vec d → ℝ), A.PosDef →
      opNorm A + opNorm A⁻¹ ≤ (2 * K * F.U) ^ M₁ → 1 ≤ l → HasRadiusGE (l • A) 1 →
      IsKernel (h + 1) χ → ∀ (x : Vec d) (z : Fin d → ℤ),
        ∫⁻ s', ENNReal.ofReal (V.weight (s' z) ^ a *
            (vecNormSq (kernelMean χ (l • A) (minGrad b u₁ u₂ s') x) +
              vecNormSq (kernelMean χ (l • A) (minFlux F ρ b u₁ u₂ s') x))) ∂V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ C * l ^ (-1 - ζ) * F.form b) := by
  obtain ⟨C, hC, htail⟩ := htail ρ hρ M₁ a hM ha
  refine ⟨C, hC, ?_⟩
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hu A l χ hA hnorm hl hrad hχ x z
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have hsq : 0 < √F.U := Real.sqrt_pos.2 hU0
  have hf : 0 ≤ F.form b := div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
  rcases hf.eq_or_lt with h0 | h0
  · have hb : b = 0 := eq_zero_of_meanForm hF.isMeanMatrix.posDef <| by
      have h1 := h0.symm
      rw [Level.form, div_eq_zero_iff] at h1
      exact h1.resolve_right hsq.ne'
    subst hb
    refine le_of_eq_of_le ?_ zero_le
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [fields_eq_zero hd hc hn hK hV hF hu ρ] with s' hs'
    have e1 : minGrad 0 u₁ u₂ s' = fun _ => 0 := funext fun y => (hs' y).1
    have e2 : minFlux F ρ 0 u₁ u₂ s' = fun _ => 0 := funext fun y => (hs' y).2
    rw [e1, e2]
    simp [kernelMean, vecNormSq_zero']
  · set t : ℝ := √(F.form b) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 h0
    have ht2 : t ^ 2 = F.form b := Real.sq_sqrt hf
    have hform : F.form (t⁻¹ • b) = 1 := by
      have h1 : F.form (t⁻¹ • b) = t⁻¹ ^ 2 * F.form b := by
        rw [Level.form, Level.form, Prod.smul_fst, Prod.smul_snd, meanForm_smul, mul_div_assoc]
      rw [h1, ← ht2, inv_pow, inv_mul_cancel₀ (pow_pos ht0 2).ne']
    have h1 := htail n S V K hn hK hV F hF (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) hform
      (isMinimizer_smul hu _) A l χ hA hnorm hl hrad hχ x z
    have key : ∀ s' : Sample d S, ENNReal.ofReal (V.weight (s' z) ^ a *
          (vecNormSq (kernelMean χ (l • A) (minGrad b u₁ u₂ s') x) +
            vecNormSq (kernelMean χ (l • A) (minFlux F ρ b u₁ u₂ s') x))) =
        ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (V.weight (s' z) ^ a *
          (vecNormSq (kernelMean χ (l • A) (minGrad (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) s') x) +
            vecNormSq (kernelMean χ (l • A)
              (minFlux F ρ (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) s') x))) := by
      intro s'
      have e1 : minGrad (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) s' =
          fun y => t⁻¹ • minGrad b u₁ u₂ s' y := funext fun y => minGrad_smul _ _ _ _ _ _
      have e2 : minFlux F ρ (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) s' =
          fun y => t⁻¹ • minFlux F ρ b u₁ u₂ s' y := funext fun y => minFlux_smul _ _ _ _ _ _ _ _
      rw [e1, e2, kernelMean_const_smul, kernelMean_const_smul, vecNormSq_smul, vecNormSq_smul,
        ← ENNReal.ofReal_mul (sq_nonneg t)]
      congr 1
      field_simp
    rw [lintegral_congr key, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg t), ht2, mul_comm]

end HDHC.X6
