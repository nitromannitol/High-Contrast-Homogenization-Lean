module

public import HDHC.Proofs.Exterior.OneLevelCube.Totals
public import HDHC.Proofs.Exterior.RampExistence
public import HDHC.Statements.Exterior.OneLevelCube
public import HDHC.Proofs.Compact.FieldBounds.Environment
public import HDHC.Proofs.Closing.Walk

/-!
# The price of the cube for one level (`d ≥ 3`)

Target `HDHC.OneLevelCube.Stmt`; by the route, section 2, which does not use C11b. The trial pair is
the flat pair, plus the first cut of the minimizing pair with a ramp, plus the returned bands of the
dyadic lengths `2^j < 2L`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

open HDHC HDHC.X4 HDHC.PairBounds HDHC.MeanPotential in
/-- E32a: the price of the cube for one level. -/
theorem HDHC.OneLevelCube.proof : OneLevelCube.Stmt := by
  intro d s hd3
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨cl, hcl, hloc⟩ := LocalPrices.proof d (max 1 s.c) hd1 (le_max_left _ _)
  have hcl0 : 0 ≤ cl := zero_le_one.trans hcl
  refine ⟨cl, hcl0, fun ρ p hρ hp0 hp2 hp1 => ?_⟩
  obtain ⟨M, hramp⟩ := RampExistence.proof d hd1
  obtain ⟨C₀, δ₁, cw, hδ₁, hdecay⟩ :=
    WalkEnv.exists_hasDecay_of_limitVoltage LimitVoltage.proof d hd3 s
  obtain ⟨p₁, -, hmaj⟩ :=
    WalkEnv.exists_cellMajorant d s (1 / 4) C₀ δ₁ cw hd1 (by norm_num) hδ₁
  obtain ⟨CY, -, hYex⟩ := hmaj ρ hρ 0 4 (2 * cl) 1 (by positivity) one_pos
  obtain ⟨r₀, hr₀, hadm⟩ := exists_isAdmissiblePair_trial hd2
  obtain ⟨Λ, hΛ1, hΛ⟩ := (KernelDerivative.proof d ρ hd1 hρ.contDiff
    (hasCompactSupport_bump hρ) hρ.support).2 d 2
  obtain ⟨cQ, hcQ1, hQ⟩ := UnitPriceBounds.proof d (max 1 s.c) hd1
  have hcQ : 0 ≤ cQ := by linarith
  -- the constants
  set s1 : ℕ := ⌈r₀⌉₊ + 1 with hs1
  set R0 : ℕ := 2 * s1 + 7 with hR0
  set M1 : ℝ := max (M 1) 0 with hM1
  have hM10 : 0 ≤ M1 := le_max_right _ _
  set e0 : ℝ := |cw (1 / 4 / 2) (2 * cl) 0 1| + |CY| + |C₀| + |s.cH (max cQ 1)| +
    |s.cH (2 * cl)| + 3 with he0
  have a1 := abs_nonneg (cw (1 / 4 / 2) (2 * cl) 0 1)
  have a2 := abs_nonneg CY
  have a3 := abs_nonneg C₀
  have a4 := abs_nonneg (s.cH (max cQ 1))
  have a5 := abs_nonneg (s.cH (2 * cl))
  have he03 : 3 ≤ e0 := by linarith
  have hecw : cw (1 / 4 / 2) (2 * cl) 0 1 ≤ e0 := by
    linarith [le_abs_self (cw (1 / 4 / 2) (2 * cl) 0 1)]
  have heY : CY ≤ e0 := by linarith [le_abs_self CY]
  have heC : C₀ ≤ e0 := by linarith [le_abs_self C₀]
  have heQ : s.cH (max cQ 1) ≤ e0 := by linarith [le_abs_self (s.cH (max cQ 1))]
  have hew : s.cH (2 * cl) ≤ e0 := by linarith [le_abs_self (s.cH (2 * cl))]
  set cload : ℝ := 1 + 2 * d * cQ with hcload
  set s0 : ℝ := (supConst d).toReal with hs0
  set KA : ℝ := constA d cl M1 cload with hKA
  set KB : ℝ := constB d cl M1 cload with hKB
  set Kb : ℝ := constBand d cl M1 * (64 * s0 * Λ ^ 2) with hKb
  set Kr : ℝ := constRem d cl * (4 * s0 * Λ ^ 2) with hKr
  set Kmax : ℝ := 2 * d * R0 * (KA + KB) + 4 * d * Kb + Kr with hKmax
  set Cp : ℝ := (3 + 2 / |(2 : ℝ) ^ ((1 - p) / 2) - 1|) ^ 2 with hCp
  obtain ⟨cA, -, hcAle⟩ := exists_le_rpow (Cp * Kmax)
  refine ⟨cA + 3 * e0, ?_⟩
  intro n S _ _ E K U hK hU hE hmass T Km hM b u₁ u₂ hu A₀ hA0 hdec z₀ L hL
  -- the data of the environment
  have hU0 : 0 < U := by linarith
  set Q : ℝ := 2 * K * U with hQdef
  have hQ2 : 2 ≤ Q := by
    have : 2 * 1 * 1 ≤ 2 * K * U := by gcongr
    linarith
  have hQ1 : 1 ≤ Q := by linarith
  set W : ℝ := Q ^ e0 with hW
  have hW1 : 1 ≤ W := Real.one_le_rpow hQ1 (by linarith)
  set 𝒢 : ℝ := meanForm T Km b.1 b.2 / √U with h𝒢
  have h𝒢0 : 0 ≤ 𝒢 := div_nonneg (meanForm_nonneg' hM _ _) (Real.sqrt_nonneg _)
  obtain ⟨T₀, hD⟩ := hdecay n S E K U hK hU hE hmass
  have hS : IsCubeSetting E s K U cl W 𝒢 cload b u₁ u₂ :=
    isCubeSetting_of hd1 hcl (fun n U H hU hH A hA => (hloc n U H hU hH A hA).2) hcQ hQ hδ₁
      he03 hecw heC heQ hew hK hU hE hM hD hu
  have hsol : E.HasSolutions K U C₀ := fun E' hE' q => by
    obtain ⟨w, hw⟩ := hD E' hE' q
    exact ⟨w, hw.isSolution, hw.slope_le⟩
  have hprob := hE.isProbabilityMeasure
  have hu₁ := hS.meas₁
  have hu₂ := hS.meas₂
  set v : Sample d S → Contact d n → ℝ := fun x => u₁ x + u₂ x with hv
  set H : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ := E.pairCurrent U u₁ u₂ with hH
  have hFJ : IsFieldPair (fun x => vecGrad (potential b.1 (v x)))
      (fun x => fluxField ρ b.2 (H x)) := isFieldPair_of hρ hu₁ hu₂ hS.cur_meas
  -- the ramps
  have hs10 : (0 : ℝ) < s1 := by
    have : 0 < s1 := by omega
    exact_mod_cast this
  have hs11 : (1 : ℝ) ≤ s1 := by
    have : 1 ≤ s1 := by omega
    exact_mod_cast this
  obtain ⟨θ, hθ⟩ := hramp z₀ L s1 hs10
  have h2j : ∀ j : ℕ, (0 : ℝ) < 2 ^ j := fun j => by positivity
  choose r hr using fun j : ℕ => hramp z₀ L (2 ^ j) (h2j j)
  have hθm : IsCutMultiplier θ M1 := ⟨hθ.contDiff, hθ.nonneg, hθ.le_one, fun y i => by
    refine (ramp_grad_le hθ hs10 y i).trans ?_
    refine (div_le_div_of_nonneg_right (le_max_left (M 1) 0) hs10.le).trans ?_
    exact div_le_self hM10 hs11⟩
  have hrd : ∀ j y i, |vecGrad (r j) y i| ≤ M1 / 2 ^ j := fun j y i =>
    (ramp_grad_le (hr j) (h2j j) y i).trans
      (div_le_div_of_nonneg_right (le_max_left (M 1) 0) (h2j j).le)
  have hθc : HasCompactSupport θ :=
    HasCompactSupport.intro (isCompact_innerBox (z₀ := z₀) (L := L) (a := (s1 : ℝ))) hθ.eq_zero
  have hrc : ∀ j, HasCompactSupport (r j) := fun j =>
    HasCompactSupport.intro (isCompact_innerBox (z₀ := z₀) (L := L) (a := (2 : ℝ) ^ j))
      (hr j).eq_zero
  set N : ℕ := Nat.clog 2 L with hNdef
  have hLN : L ≤ 2 ^ N := Nat.le_pow_clog one_lt_two L
  have hN2 : 2 ^ N ≤ 2 * L := by
    rcases hL.eq_or_lt with h | h
    · rw [hNdef, ← h]
      decide
    have h1 : 2 ^ (N - 1) < L := Nat.pow_pred_clog_lt_self one_lt_two h
    have h2 : 0 < N := Nat.clog_pos one_lt_two h
    have h3 : 2 ^ N = 2 * 2 ^ (N - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  -- the trial pair
  set f : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    fun x => trialVolt ρ θ r N b (v x) (H x) with hf
  set h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    fun x => trialCurrent ρ θ r N b (v x) (H x) with hh
  have hfhm := measurable_trial hE hd1 hρ hU0 T Km hθ.contDiff hθc (fun j => (hr j).contDiff)
    hrc N b hu₁ hu₂
  have hfm : ∀ z a, Measurable fun x => f x z a := hfhm.1
  have hhm : ∀ z a, Measurable fun x => h x z a := hfhm.2
  have hadmx : ∀ᵐ x ∂E.law, IsAdmissiblePair (cubeCells z₀ L) b (f x) (h x) := by
    filter_upwards [hS.cur] with x hx
    have hr₀s : r₀ ≤ s1 := by
      rw [hs1]
      push_cast
      linarith [Nat.le_ceil r₀]
    exact hadm n ρ θ r N b (v x) (H x) z₀ L hL hρ hx hθ.contDiff hθc
      (fun y hy => hθ.eq_zero y fun h' => hy (innerBox_anti hr₀s h'))
      (fun j => (hr j).contDiff) fun j => (hr j).eq_zero
  -- the majorants of the sizes of the pair near a cell
  have hYall : ∀ w z' : Fin d → ℤ, ∃ Y : Sample d S → ℝ≥0∞, z' ∈ latticeBox 4 w →
      Measurable Y ∧ (∀ᵐ x ∂E.law,
        cellSize ρ b.1 b.2 (v x) (H x w) (Fin.elim0 : Fin 0 → Fin d) w ≤ Y x) ∧
      ∫⁻ x, ENNReal.ofReal (E.weights x z' ^ (2 * cl)) * Y x ∂E.law ≤
        ENNReal.ofReal (W * 𝒢) := by
    intro w z'
    by_cases hz : z' ∈ latticeBox 4 w
    swap
    · exact ⟨0, fun h' => absurd h' hz⟩
    obtain ⟨Y, hYm, hYle, hYint, -⟩ := hYex n S E K U T₀ hK hU hE T Km hM hD b u₁ u₂ hu w z' hz
    refine ⟨Y, fun _ => ⟨hYm, hYle Fin.elim0, hYint.trans ?_⟩⟩
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 * K) ^ CY * U ^ 2 ≤ W := rpow_mul_le hK hU heY (by norm_num; linarith)
    rw [Real.rpow_one, ← h𝒢]
    have e : (2 * K) ^ CY * U * (U * 𝒢) = (2 * K) ^ CY * U ^ 2 * 𝒢 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 h𝒢0
  choose Y hY using hYall
  have hself : ∀ z : Fin d → ℤ, z ∈ latticeBox 4 z := fun z =>
    PotentialMoments.mem_latticeBox.2 fun i => by simp
  have hsymm : ∀ {w z : Fin d → ℤ}, w ∈ latticeBox 4 z → z ∈ latticeBox 4 w := by
    intro w z hw
    rw [PotentialMoments.mem_latticeBox] at hw ⊢
    intro i
    rw [abs_sub_comm]
    exact hw i
  -- the decay of the two means
  have hs00 : 0 ≤ s0 := ENNReal.toReal_nonneg
  have hA00 : 0 ≤ A₀ := zero_le_one.trans hA0
  set Φ : ℕ → ℝ := fun m => decayBound d Λ A₀ p 𝒢 m with hΦ
  have hfield : ∀ (m : ℕ) (w : Fin d → ℤ) (y : Vec d),
      ∫⁻ x, ENNReal.ofReal (E.weights x w ^ cl) *
        fieldSup ρ ((2 : ℝ) ^ m) (vecGrad (potential b.1 (v x)))
          (fluxField ρ b.2 (H x)) y ^ 2 ∂E.law ≤ ENNReal.ofReal (Φ m) := fun m w y =>
    lintegral_fieldSup_le_decayBound hE hρ hu₁ hu₂ hS.cur_meas hΛ1 (fun k hk j => hΛ k hk j)
      hdec m w y
  -- the costs
  set B0 : ℝ≥0∞ := ENNReal.ofReal (Kmax * W ^ 3 * A₀ * 𝒢 * (L : ℝ) ^ (d - 1)) with hB0
  have hcload0 : 0 ≤ cload := hS.cload_nonneg
  have hKA0 : 0 ≤ KA := by rw [hKA]; unfold constA; positivity
  have hKB0 : 0 ≤ KB := by
    rw [hKB]
    unfold constB
    exact mul_nonneg (mul_nonneg hcl0 (partBConst_pos' hd1 hM10).le)
      (add_nonneg hcload0 (by positivity))
  have hcb0 : 0 ≤ constBand d cl M1 := by unfold constBand; positivity
  have hcr0 : 0 ≤ constRem d cl := by unfold constRem; positivity
  have hKb0 : 0 ≤ Kb := by rw [hKb]; positivity
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  have hdR : (1 : ℝ) ≤ 2 * d * R0 := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos two_pos (show 0 < d by omega))
      (show 0 < R0 by omega)
  have hsumK : KA + KB ≤ 2 * d * R0 * (KA + KB) :=
    le_mul_of_one_le_left (add_nonneg hKA0 hKB0) hdR
  have h4b : 0 ≤ 4 * (d : ℝ) * Kb := by positivity
  have hfit : ∀ (c n0 β t : ℝ), 0 ≤ n0 → c ≤ Kmax →
      n0 * β ≤ t ^ 2 * (c * W ^ 3 * A₀ * 𝒢 * (L : ℝ) ^ (d - 1)) →
      ENNReal.ofReal n0 * ENNReal.ofReal β ≤ ENNReal.ofReal (t ^ 2) * B0 := by
    intro c n0 β t hn0 hc hle
    rw [hB0, ← ENNReal.ofReal_mul hn0, ← ENNReal.ofReal_mul (sq_nonneg t)]
    refine ENNReal.ofReal_le_ofReal (hle.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)))
    have : 0 ≤ W := zero_le_one.trans hW1
    gcongr
  have hcut : ∀ (c : ℝ), 0 ≤ c → c ≤ KA + KB →
      2 * d * R0 * (L : ℝ) ^ (d - 1) * (c * W ^ 3 * 𝒢) ≤
        1 ^ 2 * ((2 * d * R0 * (KA + KB)) * W ^ 3 * A₀ * 𝒢 * (L : ℝ) ^ (d - 1)) := by
    intro c hc0 hc
    have hW0 : 0 ≤ W := zero_le_one.trans hW1
    have h1 : c * W ^ 3 * 𝒢 ≤ (KA + KB) * W ^ 3 * A₀ * 𝒢 := by
      refine mul_le_mul_of_nonneg_right ?_ h𝒢0
      exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hW0 3)).trans
        (le_mul_of_one_le_right (mul_nonneg (add_nonneg hKA0 hKB0) (pow_nonneg hW0 3)) hA0)
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    ring
  have hKcut : 2 * d * R0 * (KA + KB) ≤ Kmax := by
    rw [hKmax]
    linarith
  have hθ1 : ∀ z ∈ cubeCells z₀ L, z ∉ boundaryCells z₀ L R0 →
      ∀ y : Vec d, (∀ i, |y i - z i| ≤ 6) → θ y = 1 := fun z hz hz' y hy =>
    hθ.eq_one y (mem_innerBox_of_deep hz hz' hy (by rw [hR0]; push_cast; linarith))
  have hcostA := (hasCost_partA (z₀ := z₀) (L := L) hS T Km hρ hθm hM10 hθ1
      (Y := fun z => Y z z) (fun z => (hY z z (hself z)).1) (fun z => (hY z z (hself z)).2.1)
      (fun z => (hY z z (hself z)).2.2)).mono
    (hfit _ _ _ 1 (by positivity) hKcut (hcut KA hKA0 (le_add_of_nonneg_right hKB0)))
  have hcostB := (hasCost_partB (z₀ := z₀) (L := L) hS T Km hd1 hρ hθm hM10 hθ1 (Y := Y)
      (fun z w hw => hY w z (hsymm hw))).mono
    (hfit _ _ _ 1 (by positivity) hKcut (hcut KB hKB0 (le_add_of_nonneg_left hKA0)))
  set q : ℝ := (2 : ℝ) ^ ((1 - p) / 2) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hcostj : ∀ j < N, HasCost (cubeEnv E) (cubeLevel E U T Km) z₀ L
      (fun x => cellVolt (bandVolt (fun y => r j y - 1) (bandPot ρ 1 (2 ^ j)
        (potential b.1 (v x)))))
      (fun x => bandCurrent (fun y => r j y - 1) (bandTensor ρ 1 (2 ^ j) 0 (potential b.1 (v x))
        (fluxField ρ b.2 (H x)))) (ENNReal.ofReal ((q ^ j) ^ 2) * B0) := by
    intro j _
    refine (hasCost_band (z₀ := z₀) (L := L) hS T Km hd2 hρ hM10 j (hr j).contDiff (hr j).nonneg
      (hr j).le_one (hrd j) (hr j).eq_one
      (decayBound_succ_le hA00 h𝒢0 hp0.le j) (hfield j) (hfield (j + 1))).mono
      (hfit (4 * d * Kb) _ _ (q ^ j) (by positivity) ?_ ?_)
    · rw [hKmax]
      have : 0 ≤ 2 * (d : ℝ) * R0 * (KA + KB) := le_trans (add_nonneg hKA0 hKB0) hsumK
      linarith
    · have e1 : (q ^ j) ^ 2 = (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-p) := by
        rw [hq, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        congr 1
        push_cast
        ring
      have hW3 : 1 ≤ W ^ 3 := one_le_pow₀ hW1
      have h0 : 0 ≤ 4 * d * Kb * A₀ * 𝒢 * (L : ℝ) ^ (d - 1) * (q ^ j) ^ 2 := by positivity
      refine le_trans (le_of_eq ?_) ((le_mul_of_one_le_right h0 hW3).trans (le_of_eq ?_))
      · rw [e1, hKb, hs0]
        simp only [decayBound]
        push_cast
        ring
      · ring
  set t : ℝ := (L : ℝ) ^ ((1 - p) / 2) with ht
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have ht0 : 0 < t := Real.rpow_pos_of_pos hL0 _
  have hcostR := (hasCost_rem (z₀ := z₀) (L := L) hS T Km hd1 hρ (h2j N) (hfield N)).mono
    (hfit Kr _ _ t (by positivity) (by
      rw [hKmax]
      have : 0 ≤ 2 * (d : ℝ) * R0 * (KA + KB) := le_trans (add_nonneg hKA0 hKB0) hsumK
      linarith) (by
      have h1 : ((2 : ℝ) ^ N) ^ (-p) ≤ (L : ℝ) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hL0 (by exact_mod_cast hLN) (by linarith)
      have e1 : (L : ℝ) ^ d * (L : ℝ) ^ (-p) = t ^ 2 * (L : ℝ) ^ (d - 1) := by
        rw [ht, ← Real.rpow_natCast ((L : ℝ) ^ ((1 - p) / 2)), ← Real.rpow_mul hL0.le,
          ← Real.rpow_natCast (L : ℝ) d, ← Real.rpow_natCast (L : ℝ) (d - 1),
          ← Real.rpow_add hL0, ← Real.rpow_add hL0, Nat.cast_sub hd1]
        congr 1
        push_cast
        ring
      have hW3 : 1 ≤ W ^ 3 := one_le_pow₀ hW1
      have h0 : 0 ≤ t ^ 2 * (Kr * A₀ * 𝒢 * (L : ℝ) ^ (d - 1)) := by positivity
      have h2 : (L : ℝ) ^ d * (constRem d cl * Φ N) ≤
          (L : ℝ) ^ d * (L : ℝ) ^ (-p) * (Kr * A₀ * 𝒢) := by
        have h3 : constRem d cl * Φ N = Kr * A₀ * 𝒢 * ((2 : ℝ) ^ N) ^ (-p) := by
          rw [hKr, hs0]
          simp only [hΦ, decayBound]
          ring
        rw [h3]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
          (by positivity)).trans (le_of_eq ?_)
        ring
      rw [e1] at h2
      refine h2.trans (le_trans (le_of_eq ?_) ((le_mul_of_one_le_right h0 hW3).trans
        (le_of_eq ?_))) <;> ring))
  -- the sum of the pieces
  have hzero : ∀ᵐ x ∂E.law, ∀ z ∈ cubeCells z₀ L, IsZeroTotal (h x z - H x z) := by
    filter_upwards [hadmx, hS.cur] with x h1 h2 z hz
    exact PriceN2.isZeroTotal_sub (h1.zeroTotal z hz) (h2.1 z)
  have hef : ∀ᵐ x ∂E.law, ∀ z a, (f x z - cellVolt (v x) z) a =
      partAVolt ρ θ b.1 (v x) z a + partBVolt ρ θ b.1 (v x) z a +
        ∑ j ∈ Finset.range N, cellVolt (bandVolt (fun y => r j y - 1)
          (bandPot ρ 1 (2 ^ j) (potential b.1 (v x)))) z a +
        cellVolt (fun y => -kernelMean ρ (((2 : ℝ) ^ N) • (1 : Mat d)) (potential b.1 (v x))
          y.point) z a := by
    filter_upwards [hS.cur] with x hx z a
    have h1 := (trial_sub (θ := θ) (r := r) (N := N) (b := b) (v := v x) (H := H x) hd2 hρ
      hθ.contDiff hx (fun j => (hr j).contDiff) z a).1
    rw [cellVolt_apply_point
      (fun y => -kernelMean ρ (((2 : ℝ) ^ N) • (1 : Mat d)) (potential b.1 (v x)) y)]
    exact h1.trans (sub_eq_add_neg _ _)
  have heh : ∀ᵐ x ∂E.law, ∀ z a, (h x z - H x z) a =
      partACurrent ρ θ (H x) z a + partBCurrent ρ θ b.2 (H x) z a +
        ∑ j ∈ Finset.range N, bandCurrent (fun y => r j y - 1) (bandTensor ρ 1 (2 ^ j) 0
          (potential b.1 (v x)) (fluxField ρ b.2 (H x))) z a +
        -faceFlux (kernelMean ρ (((2 : ℝ) ^ N) • (1 : Mat d)) (fluxField ρ b.2 (H x))) z a := by
    filter_upwards [hS.cur] with x hx z a
    have h1 := (trial_sub (θ := θ) (r := r) (N := N) (b := b) (v := v x) (H := H x) hd2 hρ
      hθ.contDiff hx (fun j => (hr j).contDiff) z a).2
    exact h1.trans (sub_eq_add_neg _ _)
  have hfield0 := cubeLevel_field (E := E) hU0 T Km
  obtain ⟨g, hgm, hgint, hgle⟩ := total_cost (V := cubeEnv E) (F := cubeLevel E U T Km) hd1
    (c₁ := max 1 s.c) (le_max_left _ _) hU (hS.reg.mono fun x hx z => by
      rw [hfield0]
      exact ⟨_, (hx z).1, (hx z).2⟩) ht0 hq0 (B := B0)
    (f := fun x z => f x z - cellVolt (v x) z) (h := fun x z => h x z - H x z)
    hcostA hcostB hcostR hcostj hzero hef heh
  have hgae : ∀ᵐ x ∂E.law, ∑ z ∈ cubeCells z₀ L, ENNReal.ofReal (unitPrice U (E.field x z)
      (f x z - cellVolt (v x) z) (h x z - H x z)) ≤ g x := by
    filter_upwards [hgle] with x hx
    simp only [hfield0] at hx
    exact hx
  -- the constant
  set C : ℝ := Q ^ (cA + 3 * e0) * A₀ * (L : ℝ) ^ ((d : ℝ) - min p 1) * 𝒢 with hC
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ Q ^ (cA + 3 * e0) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ (L : ℝ) ^ ((d : ℝ) - min p 1) := Real.rpow_nonneg hL0.le _
    positivity
  have hg : ∫⁻ x, g x ∂E.law ≤ ENNReal.ofReal C := by
    refine hgint.trans ?_
    rw [hB0, ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hKmax0 : 0 ≤ Kmax := (add_nonneg hKA0 hKB0).trans (hsumK.trans hKcut)
    exact ENNReal.ofReal_le_ofReal (total_constant_le hp0 hp1 hd1 hL hN2 hKmax0 hA00 h𝒢0 hQ2
      (hcAle Q hQ2))
  refine ⟨⟨f, h, hfm, hhm, hadmx, ?_⟩, ?_⟩
  · exact (lintegral_mono_ae hgae).trans hg
  · have hsq : (0 : ℝ) < √U := Real.sqrt_pos.2 hU0
    have hG : 0 ≤ meanForm T Km b.1 b.2 := meanForm_nonneg' hM _ _
    refine (cubePrice_le_of_price CubeIdentity.proof hd1 hK hU hE hsol hM hu hG hL hfm hhm
      hadmx (lintegral_physPrice_lt_top hS _) hC0 ⟨g, hgm, hg, hgae⟩).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have e1 : ((L : ℝ) ^ d)⁻¹ * (L : ℝ) ^ ((d : ℝ) - min p 1) = (L : ℝ) ^ (-min p 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]
      congr 1
      ring
    have e2 : √U * 𝒢 = meanForm T Km b.1 b.2 := by
      rw [h𝒢, mul_div_cancel₀ _ hsq.ne']
    rw [add_mul, one_mul, hC, ← e1, ← e2]
    ring
