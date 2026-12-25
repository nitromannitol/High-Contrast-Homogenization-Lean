module

public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Compact.AssemblyFirstMoment
public import HDHC.Proofs.Compact.CutCorrection.Totals
public import HDHC.Proofs.Compact.DifferenceCost.Calculus
public import HDHC.Proofs.Walk.InterpolationBounds.Corner
public import HDHC.Statements.Compact.FieldBounds
public import HDHC.Statements.Compact.FieldRegularity
public import HDHC.Statements.Compact.LevelDecay

/-!
# The two fields of the minimizing pair: measurability, regularity and second moments

Helpers of `DifferenceCost.Stmt` and `DifferenceCostLong.Stmt`, from `FieldRegularity`,
`FieldBounds` (C4) and `LevelDecay`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.DiffCost

variable {d n : ℕ}

/-- A function continuous in the space variable and measurable in the sample is jointly
measurable. -/
theorem measurable_uncurry_sample {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {g : Ω → Vec d → E}
    (hc : ∀ x, Continuous (g x)) (hm : ∀ w, Measurable fun x => g x w) :
    Measurable (Function.uncurry g) := by
  have h1 : StronglyMeasurable (Function.uncurry fun (w : Vec d) (x : Ω) => g x w) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (w : Vec d) (x : Ω) => g x w) hc fun w => (hm w).stronglyMeasurable
  exact h1.measurable.comp (measurable_swap (α := Ω) (β := Vec d))

theorem measurable_potential {Ω : Type*} [MeasurableSpace Ω] (a : Vec d)
    {v : Ω → Contact d n → ℝ} (hv : ∀ c, Measurable fun x => v x c) (y : Vec d) :
    Measurable fun x => potential a (v x) y := by
  obtain ⟨z, hz⟩ := Interp.exists_mem_closedCell y
  unfold potential interp
  simp only [Interp.cornerInterp_eq_sum _ hz]
  refine Finset.measurable_fun_sum _ fun q _ => (Measurable.const_mul ?_ _).const_mul _
  refine Finset.measurable_fun_sum _ fun z' _ => ?_
  simp only [areaMean, smul_eq_mul, cellVolt]
  exact (Finset.measurable_fun_sum _ fun c _ => ((hv _).sub_const _).const_mul _).const_mul _

section

variable {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}

theorem measurable_pairCurrent (hF : IsLevel V c F) {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (h₁ : ∀ y, Measurable fun x => u₁ x y) (h₂ : ∀ y, Measurable fun x => u₂ x y)
    (z : Fin d → ℤ) (a : Terminal d n) :
    Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z a := by
  have hf : ∀ i j, Measurable fun x : Sample d S => F.field x z i j := fun i j => by
    simp only [Level.field, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.mul ((hF.measurable_net i j).comp (measurable_pi_apply z))
  simp only [pairCurrent, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mulVec, dotProduct,
    transpose_apply, cellVolt]
  exact measurable_const.mul
    ((Finset.measurable_fun_sum _ fun j _ => (hf a j).mul (h₁ _)).sub
      (Finset.measurable_fun_sum _ fun j _ => (hf j a).mul (h₂ _)))

end

/-- The data of one sample that the estimates of C20 use. -/
structure FieldFacts {S : Type*} [MeasurableSpace S] (V : CellEnv d S) (F : Level d n S)
    (ρ : Vec d → ℝ) (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) : Prop where
  lipschitz : ∀ x, LocallyLipschitz (potential b.1 (u₁ x + u₂ x))
  measurable_potential : ∀ y, Measurable fun x => potential b.1 (u₁ x + u₂ x) y
  measurable_grad : Measurable (Function.uncurry (minGrad b u₁ u₂))
  smooth : ∀ x, ContDiff ℝ ∞ (minFlux F ρ b u₁ u₂ x)
  measurable_flux : Measurable (Function.uncurry (minFlux F ρ b u₁ u₂))
  divFree : ∀ᵐ x ∂V.law, IsDivFree (minFlux F ρ b u₁ u₂ x)

/-- `T₀ = (2K)^k U^5` is at most `(2KU)^{k+5}`. -/
theorem time_bounds {K U k : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hk : 0 ≤ k) :
    1 ≤ (2 * K) ^ k * U ^ (5 : ℝ) ∧ (2 * K) ^ k * U ^ (5 : ℝ) ≤ (2 * K * U) ^ (k + 5) := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  refine ⟨one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K hk)
    (Real.one_le_rpow hU (by norm_num)), ?_⟩
  rw [Real.mul_rpow (by linarith : (0 : ℝ) ≤ 2 * K) (by linarith : (0 : ℝ) ≤ U)]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
    (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)

/-- Every minimizing pair has these facts. -/
theorem exists_fieldFacts (hdec : LevelDecay.Stmt) (hfb : FieldBounds.Stmt)
    (hreg : FieldRegularity.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ) (hd : 3 ≤ d) (hc : 1 ≤ c)
    (ρ : Vec d → ℝ) (hρ : IsBump ρ) :
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ → FieldFacts V F ρ b u₁ u₂ := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, hk, hδ₁, -, h⟩ := hdec d 𝔟 c (1 / 4) 5 hd hc (by norm_num)
    (lt_min (by norm_num) (by linarith)) (by rw [div_lt_iff₀ (by linarith)]; linarith)
  obtain ⟨p₁, -, hb'⟩ := hfb d 𝔟 s c (1 / 4) C₀ δ₁ (k + 5) cw hd hc (by norm_num) hδ₁
  obtain ⟨C, -, hb'⟩ := hb' ρ hρ 0 0 0 1 le_rfl one_pos
  intro n S _ _ V K hn hK hV F hF b u₁ u₂ hb hu
  obtain ⟨m, κ₀, hm, hD⟩ := h n S V K hn hK hV F hF
  have hT := time_bounds hK hF.one_le hk
  obtain ⟨hJ, hG, -⟩ := hb' n S V K hn hK F m κ₀ _ hm hT.1 hT.2 hD b u₁ u₂ hb hu
  have hr := hreg d n ρ (by omega) hρ
  have hsm : ∀ x, ContDiff ℝ ∞ (minFlux F ρ b u₁ u₂ x) := fun x =>
    (hr.2 b.2 (pairCurrent F (u₁ x) (u₂ x) x)).1
  refine ⟨fun x => (hr.1 b.1 _).1, fun y => ?_, hG, hsm, ?_, ?_⟩
  · exact measurable_potential b.1 (v := fun x => u₁ x + u₂ x)
      (fun c => (hu.forward.measurable_volt c).add (hu.adjoint.measurable_volt c)) y
  · exact measurable_uncurry_sample (fun x => (hsm x).continuous) hJ
  · have h4 := hu.isCurrentField
    refine h4.mono fun x hx => ?_
    intro g hg hgc
    have h5 := (hr.2 b.2 (pairCurrent F (u₁ x) (u₂ x) x)).2 hx g hg hgc
    exact h5

/-- The second moments of `F` and of the derivatives of order at most one of `J`, from (7.6). -/
theorem exists_fieldMoments (hdec : LevelDecay.Stmt) (hfb : FieldBounds.Stmt)
    (hreg : FieldRegularity.Stmt) (d : ℕ) (𝔟 : CompactBase) (c : ℝ) (hd : 3 ≤ d) (hc : 1 ≤ c)
    (ρ : Vec d → ℝ) (hρ : IsBump ρ) (δ : ℝ) (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      (∀ᵐ w : Vec d, ∫⁻ x, ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x w)) ∂V.law ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ δ * F.U)) ∧
      ∀ k ≤ 1, ∀ (j : Fin k → Fin d) (w : Vec d),
        ∫⁻ x, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (minFlux F ρ b u₁ u₂ x) w)) ∂V.law ≤
          ENNReal.ofReal ((2 * K) ^ C * F.U ^ δ * F.U) := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨s, k, C₀, δ₁, cw, hk, hδ₁, -, h⟩ := hdec d 𝔟 c (1 / 4) 5 hd hc (by norm_num)
    (lt_min (by norm_num) (by linarith)) (by rw [div_lt_iff₀ (by linarith)]; linarith)
  obtain ⟨p₁, -, hb'⟩ := hfb d 𝔟 s c (1 / 4) C₀ δ₁ (k + 5) cw hd hc (by norm_num) hδ₁
  obtain ⟨C0, hC0, hb0⟩ := hb' ρ hρ 0 0 0 δ le_rfl hδ
  obtain ⟨C1, hC1, hb1⟩ := hb' ρ hρ 1 0 0 δ le_rfl hδ
  set N : ℝ := (7 : ℝ) ^ d with hN
  have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  refine ⟨C0 + C1 + N ^ 2, by positivity, fun n S _ _ V K hn hK hV F hF b u₁ u₂ hb hu => ?_⟩
  have := hV.isProbabilityMeasure
  obtain ⟨m, κ₀, hm, hD⟩ := h n S V K hn hK hV F hF
  have hT := time_bounds hK hF.one_le hk
  have hFU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  set Cf : ℝ := C0 + C1 + N ^ 2 with hCf
  have hUδ : 0 ≤ F.U ^ δ := Real.rpow_nonneg hFU.le _
  have hmono : ∀ C' : ℝ, C' ≤ Cf → lossFactor K F.U C' δ * ENNReal.ofReal F.U ≤
      ENNReal.ofReal ((2 * K) ^ Cf * F.U ^ δ * F.U) := by
    intro C' h'
    rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) hUδ)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K h') hUδ) hFU.le)
  have hC0f : C0 ≤ Cf := by
    have := sq_nonneg N; rw [hCf]; linarith
  have hbox : ∀ z : Fin d → ℤ, z ∈ latticeBox 0 z := fun z => by
    simp [latticeBox]
  have hw : ∀ (x : Sample d S) (z : Fin d → ℤ),
      ENNReal.ofReal (V.weight (x z) ^ (0 : ℝ)) = 1 := fun x z => by
    rw [Real.rpow_zero, ENNReal.ofReal_one]
  constructor
  · obtain ⟨-, hG, hX⟩ := hb0 n S V K hn hK F m κ₀ _ hm hT.1 hT.2 hD b u₁ u₂ hb hu
    have hcell : ∀ z : Fin d → ℤ, ∀ᵐ w ∂volume.restrict {y : Vec d | y - intVec z ∈ closedCell d},
        ∫⁻ x, ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x w)) ∂V.law ≤
          ENNReal.ofReal ((2 * K) ^ Cf * F.U ^ δ * F.U) := by
      intro z
      set f : Sample d S → Vec d → ℝ≥0∞ :=
        fun x w => ENNReal.ofReal (vecNormSq (minGrad b u₁ u₂ x w)) with hf
      have hfm : Measurable (Function.uncurry f) := by
        have h1 : Continuous fun v : Vec d => vecNormSq v := by
          unfold vecNormSq vecDot; fun_prop
        exact (h1.measurable.comp hG).ennreal_ofReal
      set E : Sample d S → ℝ≥0∞ := fun x =>
        essSup (f x) (volume.restrict {y : Vec d | y - intVec z ∈ closedCell d}) with hE
      have hEle : ∫⁻ x, E x ∂V.law ≤ ENNReal.ofReal ((2 * K) ^ Cf * F.U ^ δ * F.U) := by
        have h1 := (hX (fun i => i.elim0) z z (hbox z)).1
        simp only [hw, one_mul] at h1
        refine le_trans (lintegral_mono fun x => ?_) (h1.trans (hmono _ hC0f))
        exact le_self_add.trans le_self_add
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
        hfm.lintegral_prod_left' fun A hA _ => ?_
      rw [lintegral_lintegral_swap (f := fun w x => f x w)
        (hfm.comp measurable_swap).aemeasurable, setLIntegral_const]
      calc ∫⁻ x, ∫⁻ w in A, f x w ∂volume.restrict _ ∂V.law
          ≤ ∫⁻ x, E x * (volume.restrict {y : Vec d | y - intVec z ∈ closedCell d}) A ∂V.law := by
            refine lintegral_mono fun x => ?_
            rw [← setLIntegral_const]
            exact lintegral_mono_ae (ae_restrict_of_ae (ENNReal.ae_le_essSup _))
        _ = (∫⁻ x, E x ∂V.law) *
              (volume.restrict {y : Vec d | y - intVec z ∈ closedCell d}) A := by
            refine lintegral_mul_const' _ _ ?_
            have h2 : {y : Vec d | y - intVec z ∈ closedCell d} ⊆
                Metric.closedBall (intVec z) (1 / 2) := by
              intro y hy
              rw [Metric.mem_closedBall, dist_eq_norm,
                pi_norm_le_iff_of_nonneg (by norm_num)]
              exact hy
            rw [Measure.restrict_apply hA]
            exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne
              (measure_mono (Set.inter_subset_right.trans h2))
        _ ≤ _ := mul_le_mul_left hEle _
    have h2 := (ae_restrict_iUnion_iff
      (fun z : Fin d → ℤ => {y : Vec d | y - intVec z ∈ closedCell d}) _).2 hcell
    have h3 : (⋃ z : Fin d → ℤ, {y : Vec d | y - intVec z ∈ closedCell d}) = Set.univ :=
      Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 (Interp.exists_mem_closedCell y)
    rwa [h3, Measure.restrict_univ] at h2
  · intro k hk j w
    obtain ⟨C', hC', hC'f, hbk⟩ : ∃ C' : ℝ, 0 ≤ C' ∧ C' + N ^ 2 ≤ Cf ∧
        ∀ (j : Fin k → Fin d) (z : Fin d → ℤ),
          ∫⁻ x, (⨆ y, ENNReal.ofReal (vecNormSq (coordDeriv 1 j
              (cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z) y))) ∂V.law ≤
            lossFactor K F.U C' δ * ENNReal.ofReal F.U := by
      interval_cases k
      · refine ⟨C0, hC0, by rw [hCf]; linarith, fun j z => ?_⟩
        obtain ⟨-, -, hX⟩ := hb0 n S V K hn hK F m κ₀ _ hm hT.1 hT.2 hD b u₁ u₂ hb hu
        have h1 := (hX j z z (hbox z)).1
        simp only [hw, one_mul] at h1
        exact le_trans (lintegral_mono fun x => le_add_self) h1
      · refine ⟨C1, hC1, by rw [hCf]; linarith, fun j z => ?_⟩
        obtain ⟨-, -, hX⟩ := hb1 n S V K hn hK F m κ₀ _ hm hT.1 hT.2 hD b u₁ u₂ hb hu
        have h1 := (hX j z z (hbox z)).1
        simp only [hw, one_mul] at h1
        exact le_trans (lintegral_mono fun x => le_add_self) h1
    set q : Fin d → ℤ := fun i => ⌊w i⌋ with hq
    set Z := latticeBox 3 q with hZ
    have hcard : (Z.card : ℝ) = N := by
      rw [hZ, latticeBox, Pi.card_Icc, hN]
      have h1 : ∀ i, (Finset.Icc (q i - (3 : ℕ)) (q i + (3 : ℕ))).card = 7 := fun i => by
        rw [Int.card_Icc]; omega
      rw [Finset.prod_congr rfl fun i _ => h1 i]
      simp
    have hr := hreg d n ρ (by omega) hρ
    set J : (Fin d → ℤ) → Sample d S → Vec d → Vec d := fun z x =>
      cellFlux ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x z) z with hJ
    have hsm : ∀ z x, ContDiff ℝ ∞ (J z x) := by
      intro z x
      set H : (Fin d → ℤ) → Terminal d n → ℝ := Function.update
        (fun _ => flatCurrent b.2) z (pairCurrent F (u₁ x) (u₂ x) x z) with hH
      have e : fluxField ρ b.2 H = J z x := by
        funext y
        rw [fluxField, tsum_eq_single z]
        · simp [hH, hJ]
        · intro z' hz'
          simp [hH, hz', cellFlux]
      rw [← e]
      exact (hr.2 b.2 H).1
    have hmeas : ∀ z, Measurable fun x => coordDeriv 1 j (J z x) w := by
      intro z
      refine measurable_coordDeriv 1 (hsm z) (fun y => ?_) j w
      simp only [hJ, cellFlux]
      refine Finset.measurable_fun_sum _ fun a _ => Measurable.smul_const ?_ _
      exact ((measurable_pairCurrent hF hu.forward.measurable_volt hu.adjoint.measurable_volt
        z a).sub_const _).mul_const _
    have hsum : ∀ x, coordDeriv 1 j (minFlux F ρ b u₁ u₂ x) w =
        ∑ z ∈ Z, coordDeriv 1 j (J z x) w := by
      intro x
      have h1 : minFlux F ρ b u₁ u₂ x =ᶠ[nhds w] fun y => ∑ z ∈ Z, J z x y := by
        filter_upwards [Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
        rw [minFlux, fluxField, tsum_eq_sum (s := Z)]
        intro z hz
        by_contra h0
        refine hz ?_
        have h2 := CutCorrection.abs_sub_le_of_cellFlux_ne_zero hρ h0
        have h3 : ∀ i, |y i - w i| < 1 / 2 := fun i => by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          exact lt_of_le_of_lt (norm_le_pi_norm (y - w) i) hy
        rw [hZ, latticeBox, Finset.mem_Icc]
        have h4 : ∀ i, q i - 3 ≤ z i ∧ z i ≤ q i + 3 := fun i => by
          have a1 := abs_le.1 (h2 i)
          have a2 := abs_lt.1 (h3 i)
          have a3 := Int.floor_le (w i)
          have a4 := Int.lt_floor_add_one (w i)
          constructor
          · have : ((q i - 3 : ℤ) : ℝ) < (z i : ℝ) + 1 := by
              rw [hq]; push_cast; linarith [a1.2, a2.1, a2.2, a1.1]
            have : q i - 3 < z i + 1 := by exact_mod_cast this
            omega
          · have : (z i : ℝ) < ((q i + 3 : ℤ) : ℝ) + 1 := by
              rw [hq]; push_cast; linarith [a1.2, a2.1, a2.2, a1.1]
            have : z i < q i + 3 + 1 := by exact_mod_cast this
            omega
        exact ⟨fun i => (h4 i).1, fun i => (h4 i).2⟩
      have h5 : ContDiff ℝ ∞ fun y => ∑ z ∈ Z, J z x y := ContDiff.sum fun z _ => hsm z x
      have h7 : ContDiff ℝ ∞ (minFlux F ρ b u₁ u₂ x) :=
        (hr.2 b.2 (pairCurrent F (u₁ x) (u₂ x) x)).1
      have h6 : coordDeriv 1 j (minFlux F ρ b u₁ u₂ x) w =
          coordDeriv 1 j (fun y => ∑ z ∈ Z, J z x y) w := by
        rw [coordDeriv_eq_apply 1 j h7 w, coordDeriv_eq_apply 1 j h5 w,
          (h1.iteratedFDeriv ℝ k).eq_of_nhds]
      rw [h6, coordDeriv_eq_apply 1 j h5 w,
        iteratedFDeriv_fun_sum_apply fun z _ => (hsm z x).contDiffAt.of_le
          (by exact_mod_cast le_top),
        _root_.sum_apply]
      exact Finset.sum_congr rfl fun z _ => (coordDeriv_eq_apply 1 j (hsm z x) w).symm
    have hcs : ∀ x, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (minFlux F ρ b u₁ u₂ x) w)) ≤
        ENNReal.ofReal N * ∑ z ∈ Z, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (J z x) w)) := by
      intro x
      rw [hsum x, ← ENNReal.ofReal_sum_of_nonneg fun z _ => vecNormSq_nonneg _,
        ← ENNReal.ofReal_mul (by positivity), ← hcard]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [vecNormSq, vecDot, Finset.sum_apply, ← sq]
      rw [Finset.sum_comm (s := Z), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq
    have hm' : ∀ z, Measurable fun x =>
        ENNReal.ofReal (vecNormSq (coordDeriv 1 j (J z x) w)) := fun z => by
      have h1 : Continuous fun v : Vec d => vecNormSq v := by
        unfold vecNormSq vecDot; fun_prop
      exact (h1.measurable.comp (hmeas z)).ennreal_ofReal
    refine (lintegral_mono hcs).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun z _ => hm' z]
    have h7 : ∑ z ∈ Z, ∫⁻ x, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (J z x) w)) ∂V.law ≤
        ENNReal.ofReal N * (lossFactor K F.U C' δ * ENNReal.ofReal F.U) := by
      refine (Finset.sum_le_card_nsmul Z _ (lossFactor K F.U C' δ * ENNReal.ofReal F.U)
        fun z _ => ?_).trans_eq ?_
      · refine le_trans (lintegral_mono fun x => ?_) (hbk j z)
        exact le_iSup (fun y => ENNReal.ofReal (vecNormSq (coordDeriv 1 j (J z x) y))) w
      · rw [nsmul_eq_mul, ← hcard, ENNReal.ofReal_natCast]
    refine (mul_le_mul_right h7 _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← sq, lossFactor,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) hUδ),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h8 : N ^ 2 ≤ (2 * K) ^ (N ^ 2) := le_two_mul_rpow hK (one_le_pow₀ hN1)
    have h9 : (2 * K) ^ (N ^ 2) * (2 * K) ^ C' ≤ (2 * K) ^ Cf := by
      rw [← Real.rpow_add h2K0]
      exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
    calc N ^ 2 * ((2 * K) ^ C' * F.U ^ δ * F.U)
        = N ^ 2 * (2 * K) ^ C' * F.U ^ δ * F.U := by ring
      _ ≤ (2 * K) ^ Cf * F.U ^ δ * F.U := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hUδ) hFU.le
          exact (mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg h2K0.le _)).trans h9

end HDHC.DiffCost
