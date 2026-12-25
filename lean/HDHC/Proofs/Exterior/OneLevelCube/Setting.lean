module

public import HDHC.Proofs.Exterior.OneLevelCube.Pieces
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Proofs.Compact.KernelDerivative
public import HDHC.Proofs.Compact.LocalPrices
public import HDHC.Proofs.Compact.AssemblyFirstMoment
public import HDHC.Proofs.Compact.FieldBounds.AdmissibleMass
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Proofs.Walk.Closing

/-!
# The setting, the trial pair and the sum of the costs

The facts of `IsCubeSetting` hold for the minimizing pair of an environment with decay; the trial
pair is measurable; the costs of its pieces add up.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open PairBounds MeanPotential

variable {d n : ℕ}

theorem ramp_grad_le {z₀ : Fin d → ℤ} {L : ℕ} {a : ℝ} {M : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L a M r) (ha : 0 < a) (y : Vec d) (i : Fin d) :
    |vecGrad r y i| ≤ M 1 / a := by
  have h := hr.deriv_le a ha.le le_rfl 1 (fun _ => i) y
  rw [PriceRules.coordDeriv_smul_matrix a 1 _ hr.contDiff, pow_one, smul_eq_mul,
    KernelDerivative.coordDeriv_one_eq, iteratedFDeriv_one_apply, abs_mul, abs_of_pos ha] at h
  rw [le_div_iff₀ ha, mul_comm]
  exact h

/-- The sum of the weights of the pieces. -/
theorem sum_times_sq_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) {L N : ℕ} (hL : 1 ≤ L)
    (hN : 2 ^ N ≤ 2 * L) :
    (1 + 1 + (L : ℝ) ^ ((1 - p) / 2) + ∑ j ∈ Finset.range N, ((2 : ℝ) ^ ((1 - p) / 2)) ^ j) ^ 2 ≤
      (3 + 2 / |(2 : ℝ) ^ ((1 - p) / 2) - 1|) ^ 2 * (L : ℝ) ^ max 0 (1 - p) := by
  set e := (1 - p) / 2 with he
  set q := (2 : ℝ) ^ e with hq
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  set X := (L : ℝ) ^ max 0 e with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hL1 (le_max_left _ _)
  have hXe : (L : ℝ) ^ e ≤ X := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hsum : ∑ j ∈ Finset.range N, q ^ j ≤ 2 / |q - 1| * X := by
    rcases lt_or_gt_of_ne hp1 with h | h
    · have he0 : 0 < e := by rw [he]; linarith
      have hq1 : 1 < q := Real.one_lt_rpow one_lt_two he0
      have he1 : e ≤ 1 := by rw [he]; linarith
      have hqN : q ^ N ≤ 2 * X := by
        have h1 : q ^ N = ((2 : ℝ) ^ N) ^ e := by
          rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2 N,
            ← Real.rpow_mul zero_le_two, mul_comm]
        have h2 : ((2 : ℝ) ^ N) ≤ 2 * L := by exact_mod_cast hN
        rw [h1]
        refine (Real.rpow_le_rpow (by positivity) h2 he0.le).trans ?_
        rw [Real.mul_rpow zero_le_two hL0.le]
        refine mul_le_mul ?_ hXe (Real.rpow_nonneg hL0.le _) zero_le_two
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two he1).trans_eq (Real.rpow_one _)
      rw [geom_sum_eq hq1.ne', abs_of_pos (by linarith : 0 < q - 1), div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      linarith
    · have he0 : e < 0 := by rw [he]; linarith
      have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two he0
      have h1 : ∑ j ∈ Finset.range N, q ^ j ≤ 1 / (1 - q) := by
        rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        linarith [pow_nonneg hq0.le N]
      refine h1.trans ?_
      rw [abs_of_neg (by linarith : q - 1 < 0), neg_sub]
      refine (div_le_div_of_nonneg_right one_le_two (by linarith)).trans ?_
      exact le_mul_of_one_le_right (div_nonneg zero_le_two (by linarith)) hX1
  have hbound : 1 + 1 + (L : ℝ) ^ e + ∑ j ∈ Finset.range N, q ^ j ≤ (3 + 2 / |q - 1|) * X := by
    rw [add_mul]
    linarith
  have h0 : 0 ≤ 1 + 1 + (L : ℝ) ^ e + ∑ j ∈ Finset.range N, q ^ j := by
    have h1 := Real.rpow_nonneg hL0.le e
    have h2 : 0 ≤ ∑ j ∈ Finset.range N, q ^ j := Finset.sum_nonneg fun j _ => pow_nonneg hq0.le _
    linarith
  refine (pow_le_pow_left₀ h0 hbound 2).trans (le_of_eq ?_)
  have hXX : X ^ 2 = (L : ℝ) ^ max 0 (1 - p) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    rw [Nat.cast_ofNat, max_mul_of_nonneg _ _ zero_le_two, zero_mul, he,
      div_mul_cancel₀ _ (two_ne_zero' ℝ)]
  rw [mul_pow, hXX]

/-- A power of `2K` times a power of `U` is below a large enough power of `2KU`. -/
theorem rpow_mul_le {K U x e : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) {k : ℕ} (hx : x ≤ e)
    (hk : (k : ℝ) ≤ e) : (2 * K) ^ x * U ^ k ≤ (2 * K * U) ^ e := by
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  rw [Real.mul_rpow (x := 2 * K) (y := U) (z := e) (by linarith) (by linarith)]
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K hx) ?_ (by positivity)
    (Real.rpow_nonneg (by linarith) _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hU hk

variable {S : Type} [MeasurableSpace S]

/-- The setting of the pieces, for the minimizing pair of an environment with decay. -/
theorem isCubeSetting_of [StandardBorelSpace S] (hd : 1 ≤ d) {s : WalkConst}
    {cl cQ e0 C₀ δ₁ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ} (hcl : 1 ≤ cl)
    (hloc : ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n,
      IsRegularCellMap U (max 1 s.c) H A → IsPriceBound U H cl A ∧ IsProductBound U H cl A)
    (hcQ : 0 ≤ cQ)
    (hQ : ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n,
      IsRegularCellMap U (max 1 s.c) H A →
      (∀ v h v' h' : Terminal d n → ℝ, IsZeroTotal h → IsZeroTotal h' →
        |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h')) ∧
      (∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v) ∧
      (∀ v h : Terminal d n → ℝ, IsZeroTotal h → energy A v ≤ unitPrice U A v h) ∧
      ∀ (ℓ h : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
        unitPrice U A ℓ h ≤ cQ * H ^ cQ * (b ^ 2 + currentNormSq h))
    (hδ₁ : 0 < δ₁) (he0 : 3 ≤ e0)
    (hecw : cw (1 / 4 / 2) (2 * cl) 0 1 ≤ e0) (heC : C₀ ≤ e0) (heQ : s.cH (max cQ 1) ≤ e0)
    (hew : s.cH (2 * cl) ≤ e0)
    {E : WalkEnv d n S} {K U T₀ : ℝ} {T Km : Mat d} {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U)
    (hE : E.IsEnvironment s K U) (hM : E.IsMeanMatrix U T Km)
    (hD : HasDecay E K U T₀ (1 / 4) C₀ δ₁ cw) (hu : E.IsMinPair U T Km b u₁ u₂) :
    IsCubeSetting E s K U cl ((2 * K * U) ^ e0) (meanForm T Km b.1 b.2 / √U)
      (1 + 2 * d * cQ) b u₁ u₂ := by
  have hU0 : 0 < U := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have hQ1 : 1 ≤ 2 * K * U := by
    have : 1 * 1 ≤ 2 * K * U := by gcongr
    linarith
  set W : ℝ := (2 * K * U) ^ e0 with hW
  have hW1 : 1 ≤ W := Real.one_le_rpow hQ1 (by linarith)
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hpow : ∀ (x : ℝ) (k : ℕ), x ≤ e0 → k ≤ 3 → (2 * K) ^ x * U ^ k ≤ W := by
    intro x k hx hk
    refine rpow_mul_le hK hU hx (le_trans ?_ he0)
    exact_mod_cast hk
  set 𝒢 : ℝ := meanForm T Km b.1 b.2 / √U with h𝒢
  have h𝒢0 : 0 ≤ 𝒢 := div_nonneg (meanForm_nonneg' hM _ _) (Real.sqrt_nonneg _)
  have hsol : E.HasSolutions K U C₀ := fun E' hE' q => by
    obtain ⟨w, hw⟩ := hD E' hE' q
    exact ⟨w, hw.isSolution, hw.slope_le⟩
  have hprob := hE.isProbabilityMeasure
  have hu₁ : ∀ y, Measurable fun x => u₁ x y := hu.forward.measurable_volt
  have hu₂ : ∀ y, Measurable fun x => u₂ x y := hu.adjoint.measurable_volt
  have hreg : ∀ᵐ x ∂E.law, ∀ z, 1 ≤ E.weights x z ∧
      IsRegularCellMap U (max 1 s.c) (E.weights x z) (E.field x z) := by
    filter_upwards [hE.isNetworkField] with x hx z
    exact ⟨hx.one_le_H z, (hx.regular z).mono hU0.le (hx.one_le_H z) (le_max_right _ _)
      (zero_le_one.trans (le_max_left _ _))⟩
  have hload : vecNormSq b.1 + vecNormSq b.2 ≤ (1 + 2 * d * cQ) * W * 𝒢 := by
    have h1 := load_bound hd (by norm_num : (0 : ℝ) < 1 / 4) hδ₁ hK hU hE hM hD hu hcQ hQ
    refine h1.trans ?_
    rw [← h𝒢]
    have h2 := hpow C₀ 1 heC (by omega)
    have h3 := hpow (s.cH (max cQ 1)) 1 heQ (by omega)
    rw [pow_one] at h2 h3
    have h4 : ((2 * K) ^ C₀ + 2 * d * cQ * (2 * K) ^ s.cH (max cQ 1)) * U ≤
        (1 + 2 * d * cQ) * W := by
      have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * d * cQ by positivity)
      linear_combination h2 + h5
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h4 h𝒢0)
    ring
  have henergy : ∀ u : Sample d S → Contact d n → ℝ,
      (∃ q, (q, u) ∈ ({(splitSlope T Km b.1 b.2 1, u₁), (splitSlope T Km b.1 b.2 (-1), u₂)} :
        Set (Vec d × (Sample d S → Contact d n → ℝ)))) →
      (∀ y, Measurable fun x => u x y) → HasStationaryDiff E.law u → ∀ z,
      ∫⁻ x, ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
        ENNReal.ofReal (cellE (E.field x) z (u x)) ∂E.law ≤
          ENNReal.ofReal W * E.meanEnergy u := by
    rintro u ⟨q, hq⟩ hum hud z
    have h1 := (pair_facts hd (by norm_num : (0 : ℝ) < 1 / 4) hδ₁ hK hU hE hD hu _ hq).2.1
      (2 * cl) 1 0 (by linarith) one_pos
    refine lintegral_weight_cellE_le hE hum hud (by linarith) (h1.trans ?_) z
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have := hpow (cw (1 / 4 / 2) (2 * cl) 0 1) 1 hecw (by omega)
    rwa [Real.rpow_one, ← pow_one U]
  refine
    { env := hE
      one_le_U := hU
      one_le_cl := hcl
      one_le_W := hW1
      U_le := by simpa using hpow 0 1 (by linarith) (by omega)
      Gm_nonneg := h𝒢0
      cload_nonneg := by positivity
      reg := hreg
      loc := fun H A hH hA => hloc n U H hU hH A hA
      cur := ((MeanPrice.proof d s C₀ hd n S E K U hK hU hE hsol).2 T Km hM b.1 b.2 u₁ u₂
        hu.forward hu.adjoint).1.isCurrentField
      meas₁ := hu₁
      meas₂ := hu₂
      cur_meas := fun z a =>
        (hu.forward.measurable_current z a).sub (hu.adjoint.measurable_current z a)
      mom := fun z => ?_
      energy := fun z => ?_
      load := hload }
  · refine (lintegral_weight_le hE z (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa using hpow (s.cH (2 * cl)) 0 hew (by omega)
  · have hE1 := henergy u₁ ⟨_, Set.mem_insert _ _⟩ hu₁ hu.forward.volt_diff z
    have hE2 := henergy u₂ ⟨_, Set.mem_insert_of_mem _ rfl⟩ hu₂ hu.adjoint.volt_diff z
    have hEsum := sum_meanEnergy hd hK hU hE hM hD hu
    rw [← h𝒢] at hEsum
    refine (add_le_add hE1 hE2).trans (le_of_eq ?_)
    rw [← mul_add, hEsum, ← ENNReal.ofReal_mul hW0]

/-- The trial pair is measurable in the sample. -/
theorem measurable_trial {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ} (hE : E.IsEnvironment s K U)
    (hd : 1 ≤ d) {ρ : Vec d → ℝ} (hρ : IsBump ρ) (hU0 : 0 < U) (T Km : Mat d) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) {r : ℕ → Vec d → ℝ}
    (hr : ∀ j, ContDiff ℝ ∞ (r j)) (hrc : ∀ j, HasCompactSupport (r j)) (N : ℕ) (b : BlockVec d)
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu₁ : ∀ y, Measurable fun x => u₁ x y)
    (hu₂ : ∀ y, Measurable fun x => u₂ x y) :
    (∀ z a, Measurable fun x =>
      trialVolt ρ θ r N b (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x) z a) ∧
    ∀ z a, Measurable fun x =>
      trialCurrent ρ θ r N b (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x) z a := by
  set F0 : Level d n S := ⟨U, fun y => √U • E.map y, T, Km⟩ with hF0
  set v : Sample d S → Contact d n → ℝ := fun x => u₁ x + u₂ x with hv
  set H : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ := E.pairCurrent U u₁ u₂ with hH
  have hfield : ∀ x z, F0.field x z = E.field x z := fun x z => by
    change (√U)⁻¹ • (√U • E.map (x z)) = E.map (x z)
    rw [inv_smul_smul₀ (Real.sqrt_pos.2 hU0).ne']
  have hcur : ∀ x, (fun z => pairCurrent F0 (u₁ x) (u₂ x) x z) = H x := fun x => by
    funext z
    change √U • (F0.field x z *ᵥ cellVolt (u₁ x) z - (F0.field x z)ᵀ *ᵥ cellVolt (u₂ x) z) =
      √U • (E.field x z *ᵥ cellVolt (u₁ x) z) - √U • ((E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z)
    rw [hfield, smul_sub]
  have hnetm : ∀ x y, Measurable fun s' => F0.net s' x y := fun x y =>
    (hE.measurable_map x y).const_smul (√U)
  have hmeas := fun (χθ : Vec d → ℝ) (hχ : ContDiff ℝ ∞ χθ) (hχc : HasCompactSupport χθ) =>
    TrialMeasurable.proof d n 0 S F0 ρ ρ χθ b u₁ u₂ hd hρ hρ hχ hχc hnetm hu₁ hu₂
  have hmcut : ∀ (z : Fin d → ℤ) (a : Terminal d n), Measurable (fun x => cellVolt
        ((cutData ρ θ b (v x) (H x)).voltage (cutData ρ θ b (v x) (H x)).meanPot) z a) ∧
      Measurable fun x => (cutData ρ θ b (v x) (H x)).current z a := by
    intro z a
    have h1 := (hmeas θ hθ hθc).1 (fun _ => 1) (fun i => i.elim0) (fun _ => Matrix.PosDef.one)
    have e : ∀ x, minCut F0 ρ ρ θ b u₁ u₂ (fun _ : Fin 1 => (1 : Mat d)) (fun i => i.elim0) x =
        cutData ρ θ b (v x) (H x) := fun x => by
      simp only [minCut, cutData, hv, ← hcur x]
    simp only [e] at h1
    exact ⟨h1.1 (glue z a), h1.2 z a⟩
  have hmband : ∀ (j : ℕ) (z : Fin d → ℤ) (a : Terminal d n), Measurable (fun x => cellVolt
        (bandVolt (r j) (bandPot ρ 1 (2 ^ j) (potential b.1 (v x)))) z a) ∧
      Measurable fun x => bandCurrent (r j)
        (bandTensor ρ 1 (2 ^ j) 0 (potential b.1 (v x)) (fluxField ρ b.2 (H x))) z a := by
    intro j z a
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have h1 := (hmeas (r j) (hr j) (hrc j)).2 1 0 (2 ^ j) Matrix.PosDef.one h2j
    have e : ∀ x, minBandTensor F0 ρ ρ 1 (2 ^ j) 0 b u₁ u₂ x =
        bandTensor ρ 1 (2 ^ j) 0 (potential b.1 (v x)) (fluxField ρ b.2 (H x)) := fun x => by
      rw [minBandTensor, minFlux, ← hcur x]
    refine ⟨h1.1 (glue z a), ?_⟩
    have h2 := h1.2 z a
    simp only [e] at h2
    exact h2
  refine ⟨fun z a => ?_, fun z a => ?_⟩
  · simp only [trialVolt]
    exact ((hmcut z a).1.const_add _).add
      (Finset.measurable_fun_sum _ fun j _ => (hmband j z a).1)
  · simp only [trialCurrent]
    exact ((hmcut z a).2.const_add _).add
      (Finset.measurable_fun_sum _ fun j _ => (hmband j z a).2)

/-- The costs of the two parts of the first cut, of the remainder and of the bands add up. -/
theorem total_cost {V : CellEnv d S} {F : Level d n S} (hd : 1 ≤ d) {c₁ : ℝ} (hc₁ : 1 ≤ c₁)
    (hU : 1 ≤ F.U)
    (hreg : ∀ᵐ x ∂V.law, ∀ z, ∃ H : ℝ, 1 ≤ H ∧ IsRegularCellMap F.U c₁ H (F.field x z))
    {z₀ : Fin d → ℤ} {L N : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 0 < q) {B : ℝ≥0∞}
    {f h fA hA fB hB fR hR : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    {fj hj : ℕ → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ}
    (cA : HasCost V F z₀ L fA hA (ENNReal.ofReal (1 ^ 2) * B))
    (cB : HasCost V F z₀ L fB hB (ENNReal.ofReal (1 ^ 2) * B))
    (cR : HasCost V F z₀ L fR hR (ENNReal.ofReal (t ^ 2) * B))
    (cj : ∀ j < N, HasCost V F z₀ L (fj j) (hj j) (ENNReal.ofReal ((q ^ j) ^ 2) * B))
    (hz : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L, IsZeroTotal (h x z))
    (ef : ∀ᵐ x ∂V.law, ∀ z a,
      f x z a = fA x z a + fB x z a + ∑ j ∈ Finset.range N, fj j x z a + fR x z a)
    (eh : ∀ᵐ x ∂V.law, ∀ z a,
      h x z a = hA x z a + hB x z a + ∑ j ∈ Finset.range N, hj j x z a + hR x z a) :
    ∃ g : Sample d S → ℝ≥0∞, Measurable g ∧
      ∫⁻ x, g x ∂V.law ≤
        ENNReal.ofReal ((1 + 1 + t + ∑ j ∈ Finset.range N, q ^ j) ^ 2) * B ∧
      ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L,
        ENNReal.ofReal (unitPrice F.U (F.field x z) (f x z) (h x z)) ≤ g x := by
  set tt : Fin 3 ⊕ Fin N → ℝ := Sum.elim ![1, 1, t] fun j => q ^ (j : ℕ) with htt
  set ff : Fin 3 ⊕ Fin N → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    Sum.elim ![fA, fB, fR] fun j => fj j with hff
  set hh : Fin 3 ⊕ Fin N → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    Sum.elim ![hA, hB, hR] fun j => hj j with hhh
  have htt0 : ∀ i, 0 < tt i := by
    rintro (i | j)
    · fin_cases i
      · exact one_pos
      · exact one_pos
      · exact ht
    · exact pow_pos hq _
  have hc : ∀ i, HasCost V F z₀ L (ff i) (hh i) (ENNReal.ofReal (tt i ^ 2) * B) := by
    rintro (i | j)
    · fin_cases i
      · exact cA
      · exact cB
      · exact cR
    · exact cj j j.isLt
  have esum : ∀ (g : Fin 3 ⊕ Fin N → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) x z a,
      (∑ i, g i x z) a = g (.inl 0) x z a + g (.inl 1) x z a +
        ∑ j : Fin N, g (.inr j) x z a + g (.inl 2) x z a := by
    intro g x z a
    rw [Finset.sum_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
    ring
  have ea : ∀ᵐ x ∂V.law, ∀ z, ∑ i, ff i x z = f x z ∧ ∑ i, hh i x z = h x z := by
    filter_upwards [ef, eh] with x e1 e2 z
    constructor <;> funext a
    · rw [esum, e1, ← Fin.sum_univ_eq_sum_range (fun j => fj j x z a)]
      rfl
    · rw [esum, e2, ← Fin.sum_univ_eq_sum_range (fun j => hj j x z a)]
      rfl
  have et : ∑ i, tt i = 1 + 1 + t + ∑ j ∈ Finset.range N, q ^ j := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, ← Fin.sum_univ_eq_sum_range (fun j => q ^ j)]
    rfl
  have hz' : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L, IsZeroTotal (∑ i, hh i x z) := by
    filter_upwards [hz, ea] with x h1 h2 z hzc
    rw [(h2 z).2]
    exact h1 z hzc
  obtain ⟨g, hg, hint, hle⟩ := unitCost_sum (V := V) (F := F) LocalPrices.proof hd hc₁ hU hreg
    htt0 hc hz'
  rw [et] at hint
  refine ⟨g, hg, hint, ?_⟩
  filter_upwards [hle, ea] with x h1 h2
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) h1
  rw [(h2 z).1, (h2 z).2]

/-- The price of the minimizing pair on a finite set of cells has a finite expectation. -/
theorem lintegral_physPrice_lt_top {E : WalkEnv d n S} {s : WalkConst}
    {K U cl W Gm cload : ℝ} {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (Z : Finset (Fin d → ℤ)) :
    ∫⁻ x, ∑ z ∈ Z, ENNReal.ofReal (unitPrice U (E.field x z) (cellVolt (u₁ x + u₂ x) z)
      (E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z)) ∂E.law < ⊤ := by
  have hU0 : 0 < U := zero_lt_one.trans_le hS.one_le_U
  have hcl := hS.one_le_cl
  set G : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun z x => 4 *
    (ENNReal.ofReal (E.weights x z ^ (2 * cl)) * ENNReal.ofReal (cellE (E.field x) z (u₁ x)) +
      ENNReal.ofReal (E.weights x z ^ (2 * cl)) * ENNReal.ofReal (cellE (E.field x) z (u₂ x)))
    with hG
  have hm : ∀ z (u : Sample d S → Contact d n → ℝ), (∀ y, Measurable fun x => u x y) →
      Measurable fun x => ENNReal.ofReal (E.weights x z ^ (2 * cl)) *
        ENNReal.ofReal (cellE (E.field x) z (u x)) := fun z u hum =>
    (measurable_weight_rpow hS.env z _).mul
      (WalkW10.measurable_cellE hS.env z hum).ennreal_ofReal
  have hle : ∀ᵐ x ∂E.law, ∑ z ∈ Z, ENNReal.ofReal (unitPrice U (E.field x z)
      (cellVolt (u₁ x + u₂ x) z)
      (E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z)) ≤ ∑ z ∈ Z, G z x := by
    filter_upwards [hS.reg] with x hx
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 := (hx z).1
    have hA := (hx z).2.isNetwork
    have hI := (hx z).2.isIrreducible
    have hE10 : 0 ≤ cellE (E.field x) z (u₁ x) := hA.energy_nonneg _
    have hE20 : 0 ≤ cellE (E.field x) z (u₂ x) := hA.energy_nonneg _
    have hpair : unitPrice U (E.field x z) (cellVolt (u₁ x + u₂ x) z)
        (E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z) ≤
          4 * (cellE (E.field x) z (u₁ x) + cellE (E.field x) z (u₂ x)) := by
      have e : E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z =
          √U • (E.field x z *ᵥ cellVolt (u₁ x) z - (E.field x z)ᵀ *ᵥ cellVolt (u₂ x) z) := by
        rw [smul_sub]
        rfl
      rw [e]
      exact unitPrice_pair_le hA hI hU0 _ _
    have hw : 1 ≤ ENNReal.ofReal (E.weights x z ^ (2 * cl)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow h1 (by linarith))
    refine (ENNReal.ofReal_le_ofReal hpair).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add hE10 hE20, ENNReal.ofReal_ofNat]
    refine mul_le_mul' le_rfl (add_le_add ?_ ?_) <;> exact le_mul_of_one_le_left' hw
  refine (lintegral_mono_ae hle).trans_lt ?_
  have hGm : ∀ z ∈ Z, Measurable (G z) := fun z _ =>
    ((hm z u₁ hS.meas₁).add (hm z u₂ hS.meas₂)).const_mul 4
  rw [lintegral_finsetSum _ hGm]
  refine ENNReal.sum_lt_top.2 fun z _ => ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (hm z u₁ hS.meas₁)]
  exact ENNReal.mul_lt_top (by simp) ((hS.energy z).trans_lt ENNReal.ofReal_lt_top)

end HDHC.X4
