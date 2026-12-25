module

public import HDHC.Proofs.Compact.LowerLevelMeans.CorrectedTest
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.IterationLimit.Cells
public import HDHC.Proofs.Walk.WalkProjection.Moments
public import HDHC.Statements.Compact.LevelDecay

/-!
# The remainder of a flux observation

`LowerLevelFields`, second part: the observation of `u - u_t` is the corrected test with `g = u -
u_t`, `φ = φ_t`. The energy of one cell has the mean `≲ (T₀ / t)^a 𝒟(u)` by `DEC`; its higher moment
is polynomial in `U`, by the higher moment of `u` and by `AffineEnvironment`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK12

variable {d n : ℕ}

/-- The observation does not see constants. -/
theorem fluxValue_congr_diff {U : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    (hA : ∀ z, IsNetwork (A z)) (a c : (Fin d → ℤ) → Vec d) {v w : Contact d n → ℝ}
    (h : ∀ y y', v y - v y' = w y - w y') :
    Observation.fluxValue U A a c v = Observation.fluxValue U A a c w := by
  refine tsum_congr fun z => ?_
  rcases isEmpty_or_nonempty (Terminal d n) with hn | ⟨⟨a₀⟩⟩
  · rw [show cellVolt v z = cellVolt w z from funext fun a => hn.elim a]
  set k : ℝ := cellVolt v z a₀ - cellVolt w z a₀ with hk
  have e : cellVolt v z = cellVolt w z + fun _ => k := by
    funext x
    have := h (glue z x) (glue z a₀)
    simp only [Pi.add_apply, hk, cellVolt]
    linarith
  have h1 : A z *ᵥ (fun _ => k) = 0 := by
    funext x
    change ∑ y, A z x y * k = 0
    rw [← Finset.sum_mul, (hA z).row_sum, zero_mul]
  have h2 : flatCurrent (c z) ⬝ᵥ (fun _ : Terminal d n => k) = 0 := by
    change ∑ x, flatCurrent (c z) x * k = 0
    rw [← Finset.sum_mul]
    have := WalkW10.sum_flatCurrent (n := n) (c z)
    rw [this, zero_mul]
  rw [e, mulVec_add, h1, add_zero, dotProduct_add, h2, add_zero]

theorem glueSum_sub_fields (f g : (Fin d → ℤ) → Terminal d n → ℝ) (y : Contact d n) :
    glueSum (fun z => f z - g z) y = glueSum f y - glueSum g y := by
  have hs : ∀ h : (Fin d → ℤ) → Terminal d n → ℝ,
      Summable fun z => ∑ a, if glue z a = y then h z a else 0 := by
    intro h
    refine summable_of_ne_finset_zero (s := contactCells y) fun z hz => ?_
    refine Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => ?_
    exact hz (AdjointObservation.mem_contactCells_of_glue ha)
  unfold glueSum
  rw [← (hs f).tsum_sub (hs g)]
  refine tsum_congr fun z => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem energy_sub_le_two {X : Type*} [Fintype X] {Λ : Matrix X X ℝ} (h : IsNetwork Λ)
    (f g : X → ℝ) : energy Λ (f - g) ≤ 2 * energy Λ f + 2 * energy Λ g := by
  have hj : ∀ x y, x ≠ y → 0 ≤ -Λ x y := fun x y hxy =>
    neg_nonneg.2 (h.offDiag_nonpos x y hxy)
  have key : ∑ x, ∑ y, -Λ x y * ‖(f - g) x - (f - g) y‖ ^ 2 ≤
      2 * (∑ x, ∑ y, -Λ x y * ‖f x - f y‖ ^ 2) +
        2 * ∑ x, ∑ y, -Λ x y * ‖g x - g y‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have h1 : ‖(f - g) x - (f - g) y‖ ^ 2 ≤ 2 * ‖f x - f y‖ ^ 2 + 2 * ‖g x - g y‖ ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      nlinarith [sq_nonneg (f x - f y + (g x - g y))]
    refine (mul_le_mul_of_nonneg_left h1 (hj x y hxy)).trans_eq ?_
    ring
  rw [h.energy_eq, h.energy_eq, h.energy_eq]
  linarith

theorem energy_neg_eq {X : Type*} [Fintype X] (Λ : Matrix X X ℝ) (f : X → ℝ) :
    energy Λ (-f) = energy Λ f := by
  simp [energy, pairing]

/-- **The second part of C18.2**: the observation of the remainder `u - u_t`. -/
theorem exists_remainder (hlow : LowerLevelLoads.Stmt) (d : ℕ) (𝔟 : CompactBase)
    (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare)
    (hE₀ : IsThreshold d 𝔟 E₀) (hs : IsShape β e) (hm : 2 ≤ m₀)
    (hC : CompactBound d 𝔟 E₀ β e m₀) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E)
    (s : WalkConst) (N : ℕ) (A M δ a C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hδ : 0 < δ) (ha : 0 < a) (hδ₁ : 0 < δ₁) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F W : Level d n S), IsLevel V c W →
      ∀ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ), IsMassLevel 𝔟 s K c V F m κ₀ →
      IsChainBelow V 𝔟.compare c N F W →
      ∀ (r : ℝ) (χ : Vec d → ℝ) (y : Vec d), W.radius β e E K ≤ r → IsKernel (m₀ + d + 2) χ →
      ∀ T₀ : ℝ, 1 ≤ T₀ → HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ (side : Bool) (b₁ : BlockVec d), W.form (b₁.1, sideSign side • b₁.2) ≤ 1 →
      ∀ (p : Vec d) (u : Sample d S → Contact d n → ℝ),
        (F.sideEnv V m κ₀ side).IsSolution F.U p u → ∀ j : ℕ,
        (2 * K) ^ (-A) * (F.U * W.radius β e E K ^ 2) ≤ dyadicTime T₀ j →
        dyadicTime T₀ j ≤ (2 * K * F.U) ^ M →
        ∫⁻ x, ENNReal.ofReal (Observation.fluxValue F.U ((F.sideEnv V m κ₀ side).field x)
            (fun z => sampleWeight χ (r • W.A) y z • b₁.1)
            (fun z => sampleWeight χ (r • W.A) y z • b₁.2)
            (fun y' => u x y' - (F.sideEnv V m κ₀ side).volt p (dyadicTime T₀ j) x y') ^ 2)
          ∂V.law ≤
          lossFactor K F.U C δ * ENNReal.ofReal ((T₀ / dyadicTime T₀ j) ^ a) *
            (F.sideEnv V m κ₀ side).meanEnergy u := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨_, cq, haff⟩ := AffineEnvironment.proof d s hd1
  set p₁ : ℝ := 1 + δ₁ with hp₁
  have hp1 : 1 ≤ p₁ := by linarith
  have hp0 : 0 < p₁ := by linarith
  set C₂ : ℝ := |C₀| + |cq p₁| + 2 * M + 4 with hC₂
  set C₁ : ℝ := C₂ + M * a + |C₀| with hC₁
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂]
    positivity
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    have := mul_nonneg hM ha.le
    positivity
  obtain ⟨Ct, hCt, htest⟩ := exists_correctedTest hlow d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hC c E
    hc hE s N A δ p₁ C₁ hA hδ (by linarith) hC₁0
  refine ⟨Ct + (|C₀| + 2), by positivity, fun n S _ _ V K hn hK F W hW m κ₀ hF hchain r χ y
    hr hχ T₀ hT₀ hD side b₁ hb₁ p u hu j hat htM => ?_⟩
  set t : ℝ := dyadicTime T₀ j with ht
  set Es := F.sideEnv V m κ₀ side with hEs
  have hlaw : Es.law = V.law := sideEnv_law side
  have henv : Es.IsEnvironment s K F.U := isEnvironment_side hF side
  set b₁' : BlockVec d := (b₁.1, sideSign side • b₁.2) with hb₁'
  have hU1 := hF.level.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K2 : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2KU : (2 : ℝ) ≤ 2 * K * F.U := by
    have := mul_le_mul h2K2 hU1 zero_le_one h2K0.le
    linarith
  have h2KU0 : (0 : ℝ) < 2 * K * F.U := by linarith
  have h2KU1 : (1 : ℝ) ≤ 2 * K * F.U := by linarith
  have hT₀t : T₀ ≤ t := by
    rw [ht, dyadicTime]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  have ht1 : 1 ≤ t := hT₀.trans hT₀t
  have ht0 : 0 < t := by linarith
  have hEmem : Es ∈ ({F.walkEnv V m κ₀, (F.walkEnv V m κ₀).transpose} :
      Set (WalkEnv d n S)) := by
    rw [hEs]
    cases side
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨u', hu'⟩ := hD Es hEmem p
  have hdiff := (StationaryCancellation.proof_of (StationaryParts.proof_of GlobalNetwork.proof)
    d s hd1 n S Es K F.U hK.le hU1 henv).2 _ _ _ hu hu'.isSolution
  obtain ⟨hcm, hcs, hvd, -, -, -, -, -, hbound⟩ := haff n S Es K F.U hK.le hU1 henv p t ht1
  set v : Sample d S → Contact d n → ℝ := Es.volt p t with hv
  set φ : Sample d S → Contact d n → ℝ := Es.corr p t with hφ
  have hvm : ∀ y', Measurable fun x => v x y' := by
    intro y'
    have e : (fun x => v x y') = fun x => φ x y' + vecDot p y'.point := by
      funext x
      simp [hφ, hv, WalkEnv.corr]
    rw [e]
    exact (hcm y').add_const _
  set g : Sample d S → Contact d n → ℝ := fun x y' => u' x y' - v x y' with hg
  have hgm : ∀ y', Measurable fun x => g x y' := fun y' =>
    (hu'.isSolution.measurable_volt y').sub (hvm y')
  have hgd : HasStationaryDiff Es.law g := by
    intro w
    filter_upwards [hu'.isSolution.volt_diff w, hvd w] with x h1 h2 y₁ y₂
    have e1 := h1 y₁ y₂
    have e2 := h2 y₁ y₂
    simp only [hg]
    linarith
  set D : ℝ≥0∞ := Es.meanEnergy u' with hDdef
  have hDu : Es.meanEnergy u = D := by
    refine lintegral_congr_ae ?_
    filter_upwards [hdiff, henv.isNetworkField] with x hx hn
    rw [cellE_eq_of_diff (hn.regular 0).isNetwork hx]
  have hDt : D ≠ (⊤ : ℝ≥0∞) := hu'.energy_lt_top.ne
  -- the observation of `u - u_t` is that of `g`
  have hobs : ∀ᵐ x ∂V.law, ∀ a' c' : (Fin d → ℤ) → Vec d,
      Observation.fluxValue F.U (Es.field x) a' c' (fun y' => u x y' - v x y') =
        Observation.fluxValue F.U (Es.field x) a' c' (g x) := by
    have hn := henv.isNetworkField
    rw [hlaw] at hn hdiff
    filter_upwards [hdiff, hn] with x hx hxn a' c'
    refine fluxValue_congr_diff (fun z => (hxn.regular z).isNetwork) a' c' fun y₁ y₂ => ?_
    have := hx y₁ y₂
    simp only [hg]
    linarith
  -- the equation of `g`
  have heq : ∀ᵐ x ∂V.law, ∀ y' : Contact d n,
      glueSum (fun z => Es.field x z *ᵥ cellVolt (g x) z) y' = t⁻¹ * m x y' * φ x y' := by
    have h1 := hu'.isSolution.isCurrentField
    have h2 := henv.isNetworkField
    have h3 := henv.isSpeedMass
    rw [hlaw] at h1 h2 h3
    filter_upwards [h1, h2, h3] with x hx hxn hxs y'
    have hmass : Es.mass x = m x := by rw [hEs]; cases side <;> rfl
    have hnet : ∀ z, IsNetwork (Es.field x z) := fun z => (hxn.regular z).isNetwork
    have hu0 : glueSum (fun z => Es.field x z *ᵥ cellVolt (u' x) z) y' = 0 := by
      have h4 := hx.2 y'
      have e : glueSum (Es.physCurrent F.U u' x) y' =
          √F.U * glueSum (fun z => Es.field x z *ᵥ cellVolt (u' x) z) y' := by
        unfold glueSum
        rw [← tsum_mul_left]
        refine tsum_congr fun z => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [mul_ite, mul_zero]
        rfl
      rw [e] at h4
      exact (mul_eq_zero.1 h4).resolve_left (Real.sqrt_pos.2 hU0).ne'
    have hv0 : glueSum (fun z => Es.field x z *ᵥ cellVolt (v x) z) y' =
        -(t⁻¹ * m x y' * φ x y') := by
      have h4 := ((AffineResolvent.proof d hd1).1 1).choose_spec n _ F.U Es.rateBound _ _
        (Es.field x) (Es.weights x) (Es.mass x) hxn hxs t ht1
      have h5 := (h4.2 p y').1
      rw [(GlobalNetwork.proof d n hd1 (Es.field x) hnet).2.2.1] at h5
      rw [hmass] at h5
      have e1 : v x = affineVolt Es.rateBound t (Es.field x) (m x) p := by
        rw [← hmass]
        rfl
      have e2 : φ x = affineCorr Es.rateBound t (Es.field x) (m x) p := by
        rw [← hmass]
        rfl
      rw [e1, e2]
      exact h5
    have e : (fun z => Es.field x z *ᵥ cellVolt (g x) z) =
        fun z => Es.field x z *ᵥ cellVolt (u' x) z - Es.field x z *ᵥ cellVolt (v x) z := by
      funext z
      rw [← mulVec_sub]
      rfl
    rw [e, glueSum_sub_fields, hu0, hv0, zero_sub, neg_neg]
  -- the mass and the energies
  have hmass : ∀ x, Es.mass x = m x := fun x => by rw [hEs]; cases side <;> rfl
  have hm0 : ∀ᵐ x ∂Es.law, ∀ y', 0 ≤ m x y' := by
    filter_upwards [henv.isSpeedMass] with x hx y'
    rw [hmass] at hx
    exact (AdjointObservation.contactArea_pos d n).le.trans (hx.area_le y')
  set X : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x =>
    ENNReal.ofReal (2 * cellE (Es.field x) z (g x) +
      t⁻¹ * faceSum z fun y' => m x y' * φ x y' ^ 2) with hX
  have hfm : ∀ z, Measurable fun x => faceSum z fun y' => m x y' * φ x y' ^ 2 := by
    intro z
    have h := W9.measurable_faceMass henv hcm z
    simpa only [hmass] using h
  have hXm : ∀ z, Measurable (X z) := fun z =>
    (((W9.measurable_cellE henv hgm z).const_mul 2).add
      ((hfm z).const_mul t⁻¹)).ennreal_ofReal
  have hXle : ∀ᵐ x ∂V.law, ∀ z, ENNReal.ofReal (2 * cellE (Es.field x) z (g x) +
      t⁻¹ * faceSum z fun y' => m x y' * φ x y' ^ 2) ≤ X z x :=
    Filter.Eventually.of_forall fun x z => le_rfl
  have hcell0 : ∀ z (F' : ℝ → ℝ≥0∞), Measurable F' →
      ∀ w : Sample d S → Contact d n → ℝ, (∀ y', Measurable fun x => w x y') →
      HasStationaryDiff Es.law w →
        ∫⁻ x, F' (cellE (Es.field x) z (w x)) ∂Es.law =
          ∫⁻ x, F' (cellE (Es.field x) 0 (w x)) ∂Es.law := fun z F' hF' w hw1 hw2 =>
    W9.lintegral_cellE_comp henv hw1 hw2 z hF'
  have hface0 : ∀ z (F' : ℝ → ℝ≥0∞), Measurable F' →
      ∫⁻ x, F' (faceSum z fun y' => m x y' * φ x y' ^ 2) ∂Es.law =
        ∫⁻ x, F' (faceSum 0 fun y' => m x y' * φ x y' ^ 2) ∂Es.law := by
    intro z F' hF'
    have h := W9.lintegral_faceMass_comp henv hcm hcs z hF'
    simpa only [hmass] using h
  -- the mean of one cell
  set e' : ℝ≥0∞ := ENNReal.ofReal (2 * ((2 * K) ^ C₀ * 2 ^ (-(a * j)))) * D with he'
  have hXe : ∀ z, ∫⁻ x, X z x ∂V.law ≤ e' := by
    intro z
    rw [← hlaw]
    have h1 : ∫⁻ x, X z x ∂Es.law ≤
        ∫⁻ x, (ENNReal.ofReal (2 * cellE (Es.field x) z (g x)) +
          ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m x y' * φ x y' ^ 2)) ∂Es.law :=
      lintegral_mono fun x => ENNReal.ofReal_add_le
    rw [lintegral_add_left (f := fun x => ENNReal.ofReal (2 * cellE (Es.field x) z (g x)))
      ((W9.measurable_cellE henv hgm z).const_mul 2).ennreal_ofReal] at h1
    have h2 := hcell0 z (fun a' => ENNReal.ofReal (2 * a'))
      (measurable_id.const_mul 2).ennreal_ofReal g hgm hgd
    have h3 := hface0 z (fun a' => ENNReal.ofReal (t⁻¹ * a'))
      (measurable_id.const_mul _).ennreal_ofReal
    rw [h2, h3] at h1
    have h4 : ∫⁻ x, ENNReal.ofReal (2 * cellE (Es.field x) 0 (g x)) ∂Es.law =
        2 * Es.meanEnergy (fun x y' => v x y' - u' x y') := by
      rw [WalkEnv.meanEnergy, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      have e : cellE (Es.field x) 0 (g x) =
          cellE (Es.field x) 0 (fun y' => v x y' - u' x y') := by
        unfold cellE
        rw [← energy_neg_eq]
        exact congrArg _ (funext fun a' => by simp [hg, cellVolt])
      rw [e]
    have h5 : ∫⁻ x, ENNReal.ofReal (t⁻¹ * faceSum 0 fun y' => m x y' * φ x y' ^ 2) ∂Es.law =
        ENNReal.ofReal t⁻¹ * Es.meanSq φ := by
      rw [WalkEnv.meanSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), hmass]
    rw [h4, h5] at h1
    have h6 := hu'.decay j
    change ENNReal.ofReal t⁻¹ * Es.meanSq φ +
      Es.meanEnergy (fun x y' => v x y' - u' x y') ≤ _ at h6
    refine h1.trans ?_
    have h7 : 2 * Es.meanEnergy (fun x y' => v x y' - u' x y') +
        ENNReal.ofReal t⁻¹ * Es.meanSq φ ≤
        2 * (ENNReal.ofReal t⁻¹ * Es.meanSq φ +
          Es.meanEnergy (fun x y' => v x y' - u' x y')) := by
      rw [mul_add, add_comm (2 * (ENNReal.ofReal t⁻¹ * _))]
      exact add_le_add le_rfl (le_mul_of_one_le_left' one_le_two)
    refine h7.trans ((mul_le_mul_right h6 2).trans_eq ?_)
    rw [he', ← mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  -- the higher moment of one cell
  have hXp : ∀ z, (∫⁻ x, X z x ^ p₁ ∂V.law) ^ (1 / p₁) ≤
      ENNReal.ofReal ((2 * K * F.U) ^ C₁) * e' := by
    intro z
    rw [← hlaw]
    set f₁ : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (cellE (Es.field x) z (u' x)) with hf₁
    set f₂ : Sample d S → ℝ≥0∞ := fun x => ENNReal.ofReal (cellE (Es.field x) z (v x)) with hf₂
    set f₃ : Sample d S → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (faceSum z fun y' => m x y' * φ x y' ^ 2) with hf₃
    have hm1 : Measurable f₁ :=
      (W9.measurable_cellE henv hu'.isSolution.measurable_volt z).ennreal_ofReal
    have hm2 : Measurable f₂ := (W9.measurable_cellE henv hvm z).ennreal_ofReal
    have hm3 : Measurable f₃ := (hfm z).ennreal_ofReal
    have hXf : ∀ᵐ x ∂Es.law, X z x ≤ 4 * f₁ x + 4 * f₂ x + f₃ x := by
      filter_upwards [henv.isNetworkField, hm0] with x hxn hx0
      have hnet := (hxn.regular z).isNetwork
      have h1 : cellE (Es.field x) z (g x) ≤
          2 * cellE (Es.field x) z (u' x) + 2 * cellE (Es.field x) z (v x) := by
        have e : cellVolt (g x) z = cellVolt (u' x) z - cellVolt (v x) z := rfl
        unfold cellE
        rw [e]
        exact energy_sub_le_two hnet _ _
      have h2 : 0 ≤ faceSum z fun y' => m x y' * φ x y' ^ 2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (hx0 _) (sq_nonneg _)
      have h3 : t⁻¹ * (faceSum z fun y' => m x y' * φ x y' ^ 2) ≤
          faceSum z fun y' => m x y' * φ x y' ^ 2 :=
        mul_le_of_le_one_left h2 (inv_le_one_of_one_le₀ ht1)
      have h4 : 0 ≤ cellE (Es.field x) z (u' x) := hnet.energy_nonneg _
      have h5 : 0 ≤ cellE (Es.field x) z (v x) := hnet.energy_nonneg _
      simp only [hX, hf₁, hf₂, hf₃]
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (mul_nonneg (by norm_num) h4)
          (mul_nonneg (by norm_num) h5), ← ENNReal.ofReal_add
          (add_nonneg (mul_nonneg (by norm_num) h4) (mul_nonneg (by norm_num) h5)) h2]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith
    have hscale : ∀ f : Sample d S → ℝ≥0∞, (∫⁻ x, (4 * f x) ^ p₁ ∂Es.law) ^ (1 / p₁) =
        4 * lqNorm p₁ f Es.law := by
      intro f
      unfold lqNorm
      have e1 : ∀ x, (4 * f x) ^ p₁ = 4 ^ p₁ * f x ^ p₁ := fun x =>
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      rw [lintegral_congr e1, lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    have hmink : (∫⁻ x, X z x ^ p₁ ∂Es.law) ^ (1 / p₁) ≤
        4 * lqNorm p₁ f₁ Es.law + 4 * lqNorm p₁ f₂ Es.law + lqNorm p₁ f₃ Es.law := by
      refine (ENNReal.rpow_le_rpow (lintegral_mono_ae (hXf.mono fun x hx =>
        ENNReal.rpow_le_rpow hx hp0.le)) (one_div_nonneg.2 hp0.le)).trans ?_
      refine (ENNReal.lintegral_Lp_add_le (f := fun x => 4 * f₁ x + 4 * f₂ x) (g := f₃)
        ((hm1.const_mul 4).add (hm2.const_mul 4)).aemeasurable hm3.aemeasurable hp1).trans
        (add_le_add ?_ le_rfl)
      refine (ENNReal.lintegral_Lp_add_le (f := fun x => 4 * f₁ x) (g := fun x => 4 * f₂ x)
        (hm1.const_mul 4).aemeasurable (hm2.const_mul 4).aemeasurable hp1).trans_eq ?_
      rw [hscale, hscale]
    have hshift : ∀ (w : Sample d S → Contact d n → ℝ), (∀ y', Measurable fun x => w x y') →
        HasStationaryDiff Es.law w →
        lqNorm p₁ (fun x => ENNReal.ofReal (cellE (Es.field x) z (w x))) Es.law =
          lqNorm p₁ (fun x => ENNReal.ofReal (cellE (Es.field x) 0 (w x))) Es.law := by
      intro w hw1 hw2
      unfold lqNorm
      exact congrArg (· ^ (1 / p₁)) (hcell0 z (fun a' => ENNReal.ofReal a' ^ p₁)
        (measurable_id.ennreal_ofReal.pow_const _) w hw1 hw2)
    have h3 : lqNorm p₁ f₃ Es.law = lqNorm p₁ (fun x =>
        ENNReal.ofReal (faceSum 0 fun y' => Es.mass x y' * Es.corr p t x y' ^ 2)) Es.law := by
      unfold lqNorm
      have h := hface0 z (fun a' => ENNReal.ofReal a' ^ p₁)
        (measurable_id.ennreal_ofReal.pow_const _)
      simp only [hmass]
      exact congrArg (· ^ (1 / p₁)) h
    have h1 := hshift u' hu'.isSolution.measurable_volt hu'.isSolution.volt_diff
    have h2 := hshift v hvm hvd
    rw [h1, h2, h3] at hmink
    refine hmink.trans ?_
    set N₁ := lqNorm p₁ (fun x => ENNReal.ofReal (cellE (Es.field x) 0 (u' x))) Es.law with hN₁
    -- the higher moment of the solution
    have hN : N₁ ≤ ENNReal.ofReal ((2 * K * F.U) ^ |C₀|) * D := by
      have hm' : Measurable fun x => ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) :=
        (W9.measurable_cellE henv hu'.isSolution.measurable_volt 0).ennreal_ofReal
      by_cases hD0 : D = 0
      · have h0 : ∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ∂Es.law = 0 := hD0
        rw [lintegral_eq_zero_iff hm'] at h0
        have h4 : ∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ^ p₁ ∂Es.law = 0 := by
          refine lintegral_eq_zero_of_ae_eq_zero (h0.mono fun x hx => ?_)
          change ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) = 0 at hx
          change ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ^ p₁ = 0
          rw [hx]
          exact ENNReal.zero_rpow_of_pos hp0
        rw [hN₁, lqNorm, h4, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)]
        exact zero_le
      have h4 := hu'.higher hD0
      have e2 : ∀ x, ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ^ p₁ =
          D ^ p₁ * (ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) / D) ^ p₁ := by
        intro x
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_div_cancel hD0 hDt]
      have h5 : ∫⁻ x, ENNReal.ofReal (cellE (Es.field x) 0 (u' x)) ^ p₁ ∂Es.law ≤
          D ^ p₁ * ENNReal.ofReal ((2 * K * F.U) ^ C₀) := by
        rw [lintegral_congr e2, lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hp0.le hDt)]
        exact mul_le_mul_right h4 _
      rw [hN₁, lqNorm]
      refine (ENNReal.rpow_le_rpow h5 (one_div_nonneg.2 hp0.le)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_comm,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h2KU0 _), ← Real.rpow_mul h2KU0.le]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      refine Real.rpow_le_rpow_of_exponent_le h2KU1 ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self C₀) (one_div_nonneg.2 hp0.le)).trans ?_
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [div_le_one hp0]
      exact hp1
    -- the affine voltage
    have hA2 : lqNorm p₁ (fun x => ENNReal.ofReal (cellE (Es.field x) 0 (v x))) Es.law +
        lqNorm p₁ (fun x => ENNReal.ofReal
          (faceSum 0 fun y' => Es.mass x y' * Es.corr p t x y' ^ 2)) Es.law ≤
        ENNReal.ofReal ((2 * K) ^ cq p₁ * t ^ 2) *
          (ENNReal.ofReal ((2 * K) ^ C₀ * F.U) * D) := by
      refine (hbound p₁ hp1).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (sq_nonneg _))]
      exact mul_le_mul_right hu'.slope_le _
    set N₂ := lqNorm p₁ (fun x => ENNReal.ofReal (cellE (Es.field x) 0 (v x))) Es.law with hN₂
    set N₃ := lqNorm p₁ (fun x => ENNReal.ofReal
      (faceSum 0 fun y' => Es.mass x y' * Es.corr p t x y' ^ 2)) Es.law with hN₃
    have h6 : 4 * N₁ + 4 * N₂ + N₃ ≤ 4 * N₁ + 4 * (N₂ + N₃) := by
      rw [mul_add, add_assoc]
      exact add_le_add le_rfl (add_le_add le_rfl (le_mul_of_one_le_left' (by norm_num)))
    refine h6.trans ?_
    refine (add_le_add (mul_le_mul_right hN 4) (mul_le_mul_right hA2 4)).trans ?_
    -- the numbers
    set Q : ℝ := (2 * K * F.U) ^ (|C₀| + |cq p₁| + 2 * M + 1) with hQ
    have hQ0 : 0 ≤ Q := Real.rpow_nonneg h2KU0.le _
    have hq1 : (2 * K * F.U) ^ |C₀| ≤ Q :=
      Real.rpow_le_rpow_of_exponent_le h2KU1 (by
        have := abs_nonneg (cq p₁)
        linarith)
    have hq2 : (2 * K) ^ cq p₁ * t ^ 2 * ((2 * K) ^ C₀ * F.U) ≤ Q := by
      have h7 : (2 * K) ^ cq p₁ ≤ (2 * K * F.U) ^ |cq p₁| :=
        (Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _)).trans
          (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU1) (abs_nonneg _))
      have h8 : t ^ 2 ≤ (2 * K * F.U) ^ (2 * M) := by
        have h := pow_le_pow_left₀ ht0.le htM 2
        rw [← Real.rpow_mul_natCast h2KU0.le] at h
        refine h.trans_eq (congrArg _ ?_)
        push_cast
        ring
      have h9 : (2 * K) ^ C₀ * F.U ≤ (2 * K * F.U) ^ (|C₀| + 1) := by
        rw [Real.rpow_add h2KU0, Real.rpow_one]
        exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _)).trans
          (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU1) (abs_nonneg _)))
          (le_mul_of_one_le_left hU0.le h2K) hU0.le (Real.rpow_nonneg h2KU0.le _)
      have h10 : Q = (2 * K * F.U) ^ |cq p₁| * (2 * K * F.U) ^ (2 * M) *
          (2 * K * F.U) ^ (|C₀| + 1) := by
        rw [hQ, ← Real.rpow_add h2KU0, ← Real.rpow_add h2KU0]
        congr 1
        ring
      rw [h10]
      exact mul_le_mul (mul_le_mul h7 h8 (sq_nonneg _) (Real.rpow_nonneg h2KU0.le _)) h9
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) hU0.le)
        (mul_nonneg (Real.rpow_nonneg h2KU0.le _) (Real.rpow_nonneg h2KU0.le _))
    have h11 : ENNReal.ofReal ((2 * K * F.U) ^ |C₀|) * D ≤ ENNReal.ofReal Q * D :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hq1) _
    have h12 : ENNReal.ofReal ((2 * K) ^ cq p₁ * t ^ 2) *
        (ENNReal.ofReal ((2 * K) ^ C₀ * F.U) * D) ≤ ENNReal.ofReal Q * D := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul
        (mul_nonneg (Real.rpow_nonneg h2K0.le _) (sq_nonneg _))]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hq2) _
    refine (add_le_add (mul_le_mul_right h11 4) (mul_le_mul_right h12 4)).trans ?_
    have h8Q : 8 * Q ≤ (2 * K * F.U) ^ C₂ := by
      have e : C₂ = (|C₀| + |cq p₁| + 2 * M + 1) + 3 := by
        rw [hC₂]
        ring
      rw [e, Real.rpow_add h2KU0 (|C₀| + |cq p₁| + 2 * M + 1), ← hQ, mul_comm Q]
      refine mul_le_mul_of_nonneg_right ?_ hQ0
      have h13 : (2 : ℝ) ^ (3 : ℝ) ≤ (2 * K * F.U) ^ (3 : ℝ) :=
        Real.rpow_le_rpow zero_le_two h2KU (by norm_num)
      refine le_trans (le_of_eq ?_) h13
      norm_num
    have h14 : 4 * (ENNReal.ofReal Q * D) + 4 * (ENNReal.ofReal Q * D) =
        ENNReal.ofReal (8 * Q) * D := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
      ring
    rw [h14]
    have h15 : (2 * K * F.U) ^ C₂ ≤
        (2 * K * F.U) ^ C₁ * (2 * ((2 * K) ^ C₀ * 2 ^ (-(a * j)))) := by
      have h16 : (2 * K * F.U) ^ (-(M * a)) ≤ 2 ^ (-(a * j)) := by
        have h17 : (2 : ℝ) ^ (a * j) ≤ (2 * K * F.U) ^ (M * a) := by
          have h18 : (2 : ℝ) ^ j ≤ t := by
            rw [ht, dyadicTime]
            exact le_mul_of_one_le_right (by positivity) hT₀
          have h19 := Real.rpow_le_rpow (by positivity) (h18.trans htM) ha.le
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul h2KU0.le, mul_comm (j : ℝ)] at h19
          exact h19
        rw [Real.rpow_neg h2KU0.le, Real.rpow_neg zero_le_two]
        exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _) h17
      have h20 : (2 * K * F.U) ^ (-|C₀|) ≤ (2 * K) ^ C₀ := by
        have h21 : (2 * K) ^ (-|C₀|) ≤ (2 * K) ^ C₀ :=
          Real.rpow_le_rpow_of_exponent_le h2K (neg_abs_le _)
        refine le_trans ?_ h21
        rw [Real.rpow_neg h2KU0.le, Real.rpow_neg h2K0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h2K0 _)
          (Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU1) (abs_nonneg _))
      have h22 : (2 * K * F.U) ^ C₂ =
          (2 * K * F.U) ^ C₁ * ((2 * K * F.U) ^ (-|C₀|) * (2 * K * F.U) ^ (-(M * a))) := by
        rw [← Real.rpow_add h2KU0, ← Real.rpow_add h2KU0]
        congr 1
        rw [hC₁]
        ring
      rw [h22]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h2KU0.le _)
      refine (mul_le_mul h20 h16 (Real.rpow_nonneg h2KU0.le _)
        (Real.rpow_nonneg h2K0.le _)).trans ?_
      exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg zero_le_two _)) one_le_two
    rw [he', ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2KU0.le _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h8Q.trans h15)) _
  -- the corrected test
  have hsol := htest n S V K hn hK F W hW m κ₀ t hF hchain hat ht0 r χ y hr hχ b₁' hb₁ side g
    φ X e' heq hXm hXle hXe hXp
  have hss : sideSign side • b₁'.2 = b₁.2 := by
    rw [hb₁', smul_smul, sideSign_mul_self, one_smul]
  have hb1 : b₁'.1 = b₁.1 := rfl
  rw [hss, hb1] at hsol
  refine le_trans (le_of_eq (lintegral_congr_ae (hobs.mono fun x hx => ?_))) (hsol.trans ?_)
  · dsimp only
    rw [hx]
    rfl
  have hratio : (T₀ / t) ^ a = 2 ^ (-(a * j)) := by
    have e : T₀ / t = (2 ^ (j : ℝ))⁻¹ := by
      rw [ht, dyadicTime, Real.rpow_natCast]
      have : T₀ ≠ 0 := by linarith
      field_simp
    rw [e, Real.inv_rpow (Real.rpow_nonneg zero_le_two _), ← Real.rpow_mul zero_le_two,
      ← Real.rpow_neg zero_le_two, mul_comm a]
  rw [he', hDu, hratio, ← mul_assoc]
  refine mul_le_mul_left ?_ D
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 2 * (2 * K) ^ C₀ ≤ (2 * K) ^ (|C₀| + 2) := by
    rw [Real.rpow_add h2K0, mul_comm ((2 * K) ^ |C₀|)]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le h2K (le_abs_self _))
      (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _)
    exact self_le_two_mul_rpow hK one_le_two
  rw [Real.rpow_add h2K0 Ct]
  calc (2 * K) ^ Ct * F.U ^ δ * (2 * ((2 * K) ^ C₀ * 2 ^ (-(a * j))))
      = (2 * K) ^ Ct * (2 * (2 * K) ^ C₀) * F.U ^ δ * 2 ^ (-(a * j)) := by ring
    _ ≤ (2 * K) ^ Ct * (2 * K) ^ (|C₀| + 2) * F.U ^ δ * 2 ^ (-(a * j)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h2K0.le _))
          (Real.rpow_nonneg hU0.le _)) (Real.rpow_nonneg zero_le_two _)

end HDHC.CompactK12
