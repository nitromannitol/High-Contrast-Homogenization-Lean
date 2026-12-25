module

public import HDHC.Defs.Compact.Decay
public import HDHC.Proofs.Compact.FieldIdentities.Environment
public import HDHC.Proofs.Compact.FieldBounds.Sample
public import HDHC.Proofs.Walk.ConstantMono
public import HDHC.Proofs.Walk.MeanPrice
public import HDHC.Proofs.Walk.EnvironmentTranspose

/-!
# The minimizing pair of a walk environment: energies, weights and the load

Used for node C4, part 3. The moments of the near weight, and what the decay `DEC` and the mean
price give for a minimizing pair: `𝒟(u_+) + 𝒟(u_-) = 𝒢 / 2`, the bounds of the two energies with
powers of the near weight and of higher order, and `|b.1|² + |b.2|² ≤ C U 𝒢`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.PairBounds

open PairFields

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-! ## Arithmetic -/

theorem card_latticeBox (k : ℕ) (z : Fin d → ℤ) :
    (latticeBox k z).card = (latticeBox k (0 : Fin d → ℤ)).card := by
  simp only [latticeBox, Pi.card_Icc, Int.card_Icc, Pi.zero_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  omega

theorem exists_le_rpow (A : ℝ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ B : ℝ, 2 ≤ B → A ≤ B ^ c := by
  refine ⟨max A 0, le_max_right _ _, fun B hB => ?_⟩
  have h1 : max A 0 < (2 : ℝ) ^ max A 0 := by
    have h := Real.add_one_le_exp (Real.log 2 * max A 0 - 0)
    have h2 : (1 : ℝ) + max A 0 * 1 ≤ (1 + 1) ^ max A 0 ∨ max A 0 < 1 := by
      rcases le_or_gt 1 (max A 0) with h | h
      · exact Or.inl (one_add_mul_self_le_rpow_one_add (by norm_num) h)
      · exact Or.inr h
    rcases h2 with h2 | h2
    · rw [show (1 : ℝ) + 1 = 2 by norm_num] at h2
      linarith
    · exact h2.trans_le (Real.one_le_rpow one_le_two (le_max_right _ _))
  exact (le_max_left A 0).trans (h1.le.trans
    (Real.rpow_le_rpow zero_le_two hB (le_max_right _ _)))

/-! ## Stationarity -/

theorem measurePreserving_shiftSample (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) :
    MeasurePreserving (shiftSample a) E.law E.law :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _, hE.stationary a⟩

theorem lintegral_shift (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) {f : Sample d S → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ x, f (shiftSample a x) ∂E.law = ∫⁻ x, f x ∂E.law :=
  (measurePreserving_shiftSample hE a).lintegral_comp hf

theorem cellE_congr_diff {A : (Fin d → ℤ) → CellMap d n} {z : Fin d → ℤ}
    (hA : IsNetwork (A z)) {v w : Contact d n → ℝ} (h : ∀ y y', v y - v y' = w y - w y') :
    cellE A z v = cellE A z w := by
  simp only [cellE, hA.energy_eq, cellVolt, h]

/-- The energy of the cell `C_w` is the energy of `C_0` of the shifted sample. -/
theorem ae_cellE_shift (hE : E.IsEnvironment s K U) {v : Sample d S → Contact d n → ℝ}
    (hv : HasStationaryDiff E.law v) (w : Fin d → ℤ) : ∀ᵐ x ∂E.law,
      cellE (E.field (shiftSample w x)) 0 (v (shiftSample w x)) = cellE (E.field x) w (v x) := by
  filter_upwards [hv w, hE.isNetworkField] with x hx hn
  have hmap : E.field (shiftSample w x) 0 = E.field x w := by simp [WalkEnv.field, shiftSample]
  have h : ∀ c : Terminal d n, shiftContact w (glue 0 c) = glue w c := by
    intro c
    rw [← glue_add, zero_add]
  have hnet := (hn.regular w).isNetwork
  simp only [cellE, hmap, hnet.energy_eq, cellVolt, hx, h]

/-! ## The weights -/

theorem measurable_nearWeight (hE : E.IsEnvironment s K U) (R : ℕ) :
    Measurable (E.nearWeight R) := by
  have h : E.nearWeight R = (latticeBox R (0 : Fin d → ℤ)).sup
      fun z x => ENNReal.ofReal (E.weights x z) := by
    funext x
    rw [Finset.sup_apply]
    rfl
  rw [h]
  refine Finset.sup_induction measurable_const (fun f hf g hg => hf.sup hg) fun z _ => ?_
  exact (hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal

theorem weight_le_nearWeight (x : Sample d S) {R : ℕ} {w z : Fin d → ℤ}
    (h : w - z ∈ latticeBox R (0 : Fin d → ℤ)) :
    ENNReal.ofReal (E.weight (x w)) ≤ E.nearWeight R (shiftSample z x) := by
  have e : ENNReal.ofReal (E.weights (shiftSample z x) (w - z)) =
        ENNReal.ofReal (E.weight (x w)) := by
    simp [WalkEnv.weights, shiftSample]
  rw [← e]
  exact Finset.le_sup (f := fun v => ENNReal.ofReal (E.weights (shiftSample z x) v)) h

theorem ae_one_le_weight (hE : E.IsEnvironment s K U) :
    ∀ᵐ x ∂E.law, ∀ z, 1 ≤ E.weight (x z) :=
  hE.isNetworkField.mono fun _ hx z => hx.one_le_H z

theorem lintegral_weight_rpow_le (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) {t : ℝ}
    (ht : 1 ≤ t) : ∫⁻ x, ENNReal.ofReal (E.weight (x z)) ^ t ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ s.cH t) := by
  have hm : Measurable fun x : Sample d S => ENNReal.ofReal (E.weights x 0) ^ t :=
    (hE.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const t
  have e : ∀ x : Sample d S, ENNReal.ofReal (E.weight (x z)) ^ t =
      ENNReal.ofReal (E.weights (shiftSample z x) 0) ^ t := by
    intro x
    simp [WalkEnv.weights, shiftSample]
  simp_rw [e]
  rw [lintegral_shift hE z (f := fun x => ENNReal.ofReal (E.weights x 0) ^ t) hm]
  exact hE.moment t ht

theorem lintegral_nearWeight_rpow_le (hE : E.IsEnvironment s K U) (R : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x, E.nearWeight R x ^ t ∂E.law ≤
      (latticeBox R (0 : Fin d → ℤ)).card * ENNReal.ofReal ((2 * K) ^ s.cH t) := by
  have ht0 : 0 < t := by linarith
  have h : ∀ x, E.nearWeight R x ^ t ≤
      ∑ z ∈ latticeBox R (0 : Fin d → ℤ), ENNReal.ofReal (E.weight (x z)) ^ t := by
    intro x
    have h2 : E.nearWeight R x ≤
        (∑ z ∈ latticeBox R (0 : Fin d → ℤ), ENNReal.ofReal (E.weight (x z)) ^ t) ^ (1 / t) := by
      refine Finset.sup_le fun z hz => ?_
      have h3 := ENNReal.rpow_le_rpow (Finset.single_le_sum
        (f := fun z => ENNReal.ofReal (E.weight (x z)) ^ t) (fun _ _ => zero_le) hz)
        (one_div_nonneg.2 ht0.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel ht0.ne', ENNReal.rpow_one] at h3
    have h4 := ENNReal.rpow_le_rpow h2 ht0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel ht0.ne', ENNReal.rpow_one] at h4
  refine (lintegral_mono h).trans ?_
  have hm : ∀ z, Measurable fun x : Sample d S => ENNReal.ofReal (E.weight (x z)) ^ t :=
    fun z => (hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal.pow_const t
  rw [lintegral_finsetSum _ fun z _ => hm z]
  refine (Finset.sum_le_sum fun z _ => lintegral_weight_rpow_le hE z ht).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

theorem lqNorm_nearWeight_le (hE : E.IsEnvironment s K U) (R : ℕ) {γ r : ℝ}
    (hr : 0 < r) (hr1 : 1 / r ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    (h : (latticeBox R (0 : Fin d → ℤ)).card * ENNReal.ofReal ((2 * K) ^ s.cH (max (γ * r) 1)) ≤
      ENNReal.ofReal M) :
    lqNorm r (fun x => E.nearWeight R x ^ γ) E.law ≤ ENNReal.ofReal M := by
  have h1 : ∫⁻ x, (E.nearWeight R x ^ γ) ^ r ∂E.law ≤ ENNReal.ofReal M := by
    refine le_trans (lintegral_mono_ae ?_)
      ((lintegral_nearWeight_rpow_le hE R (le_max_right (γ * r) 1)).trans h)
    filter_upwards [ae_one_le_weight hE] with x hx
    have h3 : 1 ≤ E.nearWeight R x := by
      have h4 := weight_le_nearWeight (E := E) (R := R) x (w := 0) (z := 0) (by
        simp only [sub_self, latticeBox, Finset.mem_Icc, Pi.le_def, Pi.zero_apply]
        exact ⟨fun i => by omega, fun i => by omega⟩)
      have h5 : shiftSample 0 x = x := funext fun w => by simp [shiftSample]
      rw [h5] at h4
      exact (ENNReal.one_le_ofReal.2 (hx 0)).trans h4
    rw [← ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow_of_exponent_le h3 (le_max_left _ _)
  refine (ENNReal.rpow_le_rpow h1 (one_div_nonneg.2 hr.le)).trans ?_
  refine (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hM) hr1).trans ?_
  rw [ENNReal.rpow_one]

/-! ## The decay of a solution -/

variable [StandardBorelSpace S]

/-- What the decay gives for a solution of slope `p` of one orientation: the slope bound, the
bound of the energy with powers of the near weight, and the higher moment. -/
theorem solution_facts {T₀ a C₀ δ₁ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ} (hd : 1 ≤ d) (ha : 0 < a)
    (hδ₁ : 0 < δ₁) (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) {p : Vec d}
    {u : Sample d S → Contact d n → ℝ} (hu : E.IsSolution U p u)
    (hdec : ∃ u', IsDecayVoltage E K U T₀ a C₀ δ₁ cw p u') :
    ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ C₀ * U) * E.meanEnergy u ∧
    (∀ (t δ : ℝ) (R : ℕ), 1 ≤ t → 0 < δ →
      ∫⁻ x, E.nearWeight R x ^ t * ENNReal.ofReal (cellE (E.field x) 0 (u x)) ∂E.law ≤
        ENNReal.ofReal ((2 * K) ^ cw (a / 2) t R δ * U ^ δ) * E.meanEnergy u) ∧
    (E.meanEnergy u ≠ ∞ →
      ∫⁻ x, ENNReal.ofReal (cellE (E.field x) 0 (u x)) ^ (1 + δ₁) ∂E.law ≤
        ENNReal.ofReal ((2 * K * U) ^ C₀) * E.meanEnergy u ^ (1 + δ₁)) := by
  obtain ⟨u', hu'⟩ := hdec
  have hsame : ∀ᵐ x ∂E.law, cellE (E.field x) 0 (u x) = cellE (E.field x) 0 (u' x) := by
    filter_upwards [(PairFields.stationaryCancellation d s hd n S E K U hK hU hE).2 p u u' hu
      hu'.isSolution, hE.isNetworkField] with x hx hn
    exact cellE_congr_diff (hn.regular 0).isNetwork hx
  have hD : E.meanEnergy u = E.meanEnergy u' :=
    lintegral_congr_ae (hsame.mono fun x hx => congrArg ENNReal.ofReal hx)
  refine ⟨?_, fun t δ R ht hδ => ?_, fun htop => ?_⟩
  · rw [hD]; exact hu'.slope_le
  · rw [hD]
    refine le_trans (le_of_eq (lintegral_congr_ae (hsame.mono fun x hx => ?_)))
      (hu'.weighted (a / 2) t δ R (by positivity) (by linarith) ht hδ).2
    simp only [hx]
  · have hmeas : Measurable fun x => ENNReal.ofReal (cellE (E.field x) 0 (u x)) :=
      (WalkW10.measurable_cellE hE 0 hu.measurable_volt).ennreal_ofReal
    have hq : 0 < 1 + δ₁ := by linarith
    by_cases h0 : E.meanEnergy u = 0
    · have h1 : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (u x)) = 0 :=
        (lintegral_eq_zero_iff hmeas).1 h0
      have h2 : ∫⁻ x, ENNReal.ofReal (cellE (E.field x) 0 (u x)) ^ (1 + δ₁) ∂E.law = 0 := by
        rw [lintegral_congr_ae (g := fun _ => 0) (h1.mono fun x hx => by
          simp only [hx, ENNReal.zero_rpow_of_pos hq]), lintegral_zero]
      rw [h2]; exact zero_le
    · have h1 := hu'.higher (hD ▸ h0)
      rw [← hD] at h1
      have h2 : ∀ᵐ x ∂E.law, ENNReal.ofReal (cellE (E.field x) 0 (u x)) ^ (1 + δ₁) =
          E.meanEnergy u ^ (1 + δ₁) *
            (ENNReal.ofReal (cellE (E.field x) 0 (u' x)) / E.meanEnergy u) ^ (1 + δ₁) := by
        filter_upwards [hsame] with x hx
        rw [← hx, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_div_cancel h0 htop]
      rw [lintegral_congr_ae h2, lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hq.le htop), mul_comm]
      exact mul_le_mul' h1 le_rfl

/-! ## The minimizing pair -/

/-- The energy of the two solutions on the cell `C_0`. -/
@[expose] noncomputable def twoEnergy (E : WalkEnv d n S) (u₁ u₂ : Sample d S → Contact d n → ℝ)
    (x : Sample d S) : ℝ≥0∞ :=
  ENNReal.ofReal (cellE (E.field x) 0 (u₁ x)) + ENNReal.ofReal (cellE (E.field x) 0 (u₂ x))

variable {T Km : Mat d} {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}
  {T₀ a C₀ δ₁ : ℝ} {cw : ℝ → ℝ → ℕ → ℝ → ℝ}

omit [StandardBorelSpace S] in
theorem meanForm_nonneg' (hM : E.IsMeanMatrix U T Km) (p q : Vec d) : 0 ≤ meanForm T Km p q := by
  have h1 := hM.posDef.posSemidef.dotProduct_mulVec_nonneg p
  have h2 := hM.posDef.inv.posSemidef.dotProduct_mulVec_nonneg (q - Km *ᵥ p)
  simp only [star_trivial] at h1 h2
  exact add_nonneg h1 h2

/-- `𝒟(u_+) + 𝒟(u_-) = 𝒢 / 2`, from the mean price. -/
theorem sum_meanEnergy (hd : 1 ≤ d) (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U)
    (hM : E.IsMeanMatrix U T Km) (hdec : HasDecay E K U T₀ a C₀ δ₁ cw)
    (hu : E.IsMinPair U T Km b u₁ u₂) :
    E.meanEnergy u₁ + E.meanEnergy u₂ =
      ENNReal.ofReal (meanForm T Km b.1 b.2 / √U / 2) := by
  have hsol : E.HasSolutions K U C₀ := fun E' hE' p => by
    obtain ⟨v, hv⟩ := hdec E' hE' p
    exact ⟨v, hv.isSolution, hv.slope_le⟩
  have hmp := MeanPrice.proof_of (StationaryParts.proof_of GlobalNetwork.proof)
  have h := ((hmp d s C₀ hd n S E K U hK hU hE hsol).2 T Km hM b.1 b.2 u₁ u₂ hu.forward
    hu.adjoint).2.2.2.1
  rw [WalkW10.meanEnergy_transpose] at h
  have hsU : 0 < √U := Real.sqrt_pos.2 (by linarith)
  have hG := meanForm_nonneg' hM b.1 b.2
  have e : ENNReal.ofReal (meanForm T Km b.1 b.2) =
      2 * ENNReal.ofReal (√U) * ENNReal.ofReal (meanForm T Km b.1 b.2 / √U / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [e] at h
  refine (ENNReal.mul_right_inj ?_ ?_).1 h
  · exact mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.2 hsU).ne'
  · exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top

/-- The decay facts for both solutions, all for the energy of the forward environment. -/
theorem pair_facts (hd : 1 ≤ d) (ha : 0 < a) (hδ₁ : 0 < δ₁) (hK : 1 ≤ K) (hU : 1 ≤ U)
    (hE : E.IsEnvironment s K U) (hdec : HasDecay E K U T₀ a C₀ δ₁ cw)
    (hu : E.IsMinPair U T Km b u₁ u₂) :
    ∀ v ∈ ({(splitSlope T Km b.1 b.2 1, u₁), (splitSlope T Km b.1 b.2 (-1), u₂)} :
        Set (Vec d × (Sample d S → Contact d n → ℝ))),
      ENNReal.ofReal (vecNormSq v.1) ≤ ENNReal.ofReal ((2 * K) ^ C₀ * U) * E.meanEnergy v.2 ∧
      (∀ (t δ : ℝ) (R : ℕ), 1 ≤ t → 0 < δ →
        ∫⁻ x, E.nearWeight R x ^ t * ENNReal.ofReal (cellE (E.field x) 0 (v.2 x)) ∂E.law ≤
          ENNReal.ofReal ((2 * K) ^ cw (a / 2) t R δ * U ^ δ) * E.meanEnergy v.2) ∧
      (E.meanEnergy v.2 ≠ ∞ →
        ∫⁻ x, ENNReal.ofReal (cellE (E.field x) 0 (v.2 x)) ^ (1 + δ₁) ∂E.law ≤
          ENNReal.ofReal ((2 * K * U) ^ C₀) * E.meanEnergy v.2 ^ (1 + δ₁)) := by
  intro v hv
  rcases hv with rfl | rfl
  · exact solution_facts hd ha hδ₁ hK hU hE hu.forward (hdec E (Or.inl rfl) _)
  · have hEt := (EnvironmentTranspose.proof d n s S E K U hE).1
    have h := solution_facts hd ha hδ₁ hK hU hEt hu.adjoint (hdec E.transpose (Or.inr rfl) _)
    have hc : ∀ (x : Sample d S) (w : Contact d n → ℝ),
        cellE (E.transpose.field x) 0 w = cellE (E.field x) 0 w := fun x w =>
      WalkW10.cellE_transpose (E.field x) 0 w
    have hm : E.transpose.meanEnergy u₂ = E.meanEnergy u₂ := WalkW10.meanEnergy_transpose _
    have hn : E.transpose.nearWeight = E.nearWeight (d := d) := rfl
    have hl : E.transpose.law = E.law := rfl
    simp only [hc, hm, hn, hl] at h
    exact h

/-- `|b.1|² + |b.2|² ≤ C U 𝒢`. -/
theorem load_bound (hd : 1 ≤ d) (ha : 0 < a) (hδ₁ : 0 < δ₁) (hK : 1 ≤ K) (hU : 1 ≤ U)
    (hE : E.IsEnvironment s K U) (hM : E.IsMeanMatrix U T Km)
    (hdec : HasDecay E K U T₀ a C₀ δ₁ cw) (hu : E.IsMinPair U T Km b u₁ u₂) {cQ : ℝ}
    (hcQ : 0 ≤ cQ)
    (hQ : ∀ (n : ℕ) (U H : ℝ), 1 ≤ U → 1 ≤ H → ∀ A : CellMap d n,
      IsRegularCellMap U (max 1 s.c) H A →
      (∀ v h v' h' : Terminal d n → ℝ, IsZeroTotal h → IsZeroTotal h' →
        |pairPairing v h v' h'| / √U ≤ √(unitPrice U A v h * unitPrice U A v' h')) ∧
      (∀ v, unitPrice U A v (√U • A *ᵥ v) = 2 * energy A v) ∧
      (∀ v h : Terminal d n → ℝ, IsZeroTotal h → energy A v ≤ unitPrice U A v h) ∧
      ∀ (ℓ h : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → IsZeroTotal h →
        unitPrice U A ℓ h ≤ cQ * H ^ cQ * (b ^ 2 + currentNormSq h)) :
    vecNormSq b.1 + vecNormSq b.2 ≤ ((2 * K) ^ C₀ + 2 * d * cQ * (2 * K) ^ s.cH (max cQ 1)) *
      (U * (meanForm T Km b.1 b.2 / √U)) := by
  set g := meanForm T Km b.1 b.2 / √U with hg
  have hg0 : 0 ≤ g := div_nonneg (meanForm_nonneg' hM _ _) (Real.sqrt_nonneg _)
  have h2K : 0 < 2 * K := by linarith
  have hsum := sum_meanEnergy hd hK hU hE hM hdec hu
  rw [← hg] at hsum
  have hfacts := pair_facts hd ha hδ₁ hK hU hE hdec hu
  have h1 := (hfacts _ (Or.inl rfl)).1
  have h2 := (hfacts _ (Or.inr rfl)).1
  -- the slope
  have hslope : vecNormSq b.1 ≤ (2 * K) ^ C₀ * (U * g) := by
    have h3 : ENNReal.ofReal (vecNormSq (splitSlope T Km b.1 b.2 1) +
        vecNormSq (splitSlope T Km b.1 b.2 (-1))) ≤
        ENNReal.ofReal ((2 * K) ^ C₀ * U * (g / 2)) := by
      rw [ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _),
        ENNReal.ofReal_mul (p := (2 * K) ^ C₀ * U) (by positivity), ← hsum, mul_add]
      exact add_le_add h1 h2
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    have e : b.1 = splitSlope T Km b.1 b.2 1 + splitSlope T Km b.1 b.2 (-1) := by
      funext i
      simp only [splitSlope, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul, neg_smul,
        Pi.neg_apply]
      ring
    have h4 : ∀ p q : Vec d, vecNormSq (p + q) ≤ 2 * (vecNormSq p + vecNormSq q) := by
      intro p q
      simp only [vecNormSq, vecDot, ← Finset.sum_add_distrib, Finset.mul_sum, Pi.add_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (p i - q i)]
    have h5 := h4 (splitSlope T Km b.1 b.2 1) (splitSlope T Km b.1 b.2 (-1))
    rw [← e] at h5
    linarith
  -- the current
  have hflux : vecNormSq b.2 ≤ 2 * d * cQ * (2 * K) ^ s.cH (max cQ 1) * (U * g) := by
    have hX := isGood_of_isMinPair hd hK hU hE hM hu
    have := hE.isProbabilityMeasure
    set H := E.pairCurrent U u₁ u₂ with hH
    have hcs : ∀ a, MemLp (fun x => H x 0 a) 2 E.law := hX.cur_sq
    set M := (2 * K) ^ s.cH (max cQ 1) with hMdef
    have hM0 : 0 ≤ M := Real.rpow_nonneg h2K.le _
    have hcomp : ∀ i, b.2 i * b.2 i ≤ 2 * cQ * M * (U * g) := by
      intro i
      have hint : ∀ j, Integrable (fun x => cellMoment (H x 0) j) E.law := fun j =>
        integrable_finsetSum _ fun a _ => ((hcs a).integrable one_le_two).const_mul _
      have hbi : b.2 i = ∫ x, cellMoment (H x 0) i ∂E.law := by
        rw [← eval_integral hint i]
        exact (congrFun hX.moment i).symm
      set P := 4 * cQ * U with hP
      have hP0 : 0 ≤ P := by positivity
      have hptw : ∀ᵐ x ∂E.law, ‖cellMoment (H x 0) i‖ₑ ≤ ENNReal.ofReal (√P) *
          ((ENNReal.ofReal (E.weight (x 0)) ^ cQ) ^ (1 / 2 : ℝ) *
            twoEnergy E u₁ u₂ x ^ (1 / 2 : ℝ)) := by
        filter_upwards [hE.isNetworkField, (EnvironmentTranspose.proof d n s S E K U hE).1
          |>.isNetworkField] with x hx hxt
        have hx' := hx.mono_const (le_max_right 1 s.c)
        have hxt' := hxt.mono_const (le_max_right 1 s.c)
        have hH1 : 1 ≤ E.weight (x 0) := hx'.one_le_H 0
        have hξ : HasLipBound (fun a : Terminal d n => a.point i) 1 := by
          intro a a'
          rw [one_mul, eucDist, Real.le_sqrt (abs_nonneg _) (vecNormSq_nonneg _), sq_abs]
          exact FieldFlux.sq_le_vecNormSq (a.point - a'.point) i
        have h3 := sq_pair_current_le hcQ hQ hU hH1 (hx'.regular 0) (hxt'.regular 0) zero_le_one
          hξ (cellVolt (u₁ x) 0) (cellVolt (u₂ x) 0)
        have e : (∑ a, (√U • (E.field x 0 *ᵥ cellVolt (u₁ x) 0 -
            (E.field x 0)ᵀ *ᵥ cellVolt (u₂ x) 0)) a * a.point i) = cellMoment (H x 0) i := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_comm, smul_sub]
          rfl
        rw [e] at h3
        have he1 : 0 ≤ cellE (E.field x) 0 (u₁ x) := (hx'.regular 0).isNetwork.energy_nonneg _
        have he2 : 0 ≤ cellE (E.field x) 0 (u₂ x) := (hx'.regular 0).isNetwork.energy_nonneg _
        have hw : 0 ≤ E.weight (x 0) ^ cQ := Real.rpow_nonneg (zero_le_one.trans hH1) _
        have h4 : (cellMoment (H x 0) i) ^ 2 ≤ P * (E.weight (x 0) ^ cQ *
            (cellE (E.field x) 0 (u₁ x) + cellE (E.field x) 0 (u₂ x))) := by
          refine h3.trans (le_of_eq ?_)
          rw [hP]
          simp only [cellE]
          ring
        have h5 := Real.abs_le_sqrt h4
        rw [Real.sqrt_mul hP0, Real.sqrt_mul hw] at h5
        rw [Real.enorm_eq_ofReal_abs]
        refine (ENNReal.ofReal_le_ofReal h5).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          twoEnergy, ← ENNReal.ofReal_add he1 he2,
          ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hH1) hcQ,
          ENNReal.ofReal_rpow_of_nonneg hw (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (add_nonneg he1 he2) (by norm_num),
          Real.sqrt_eq_rpow (E.weight (x 0) ^ cQ),
          Real.sqrt_eq_rpow (cellE (E.field x) 0 (u₁ x) + cellE (E.field x) 0 (u₂ x))]
      have hem : Measurable (twoEnergy E u₁ u₂) :=
        (WalkW10.measurable_cellE hE 0 hu.forward.measurable_volt).ennreal_ofReal.add
          (WalkW10.measurable_cellE hE 0 hu.adjoint.measurable_volt).ennreal_ofReal
      have hwm : Measurable fun x : Sample d S => ENNReal.ofReal (E.weight (x 0)) ^ cQ :=
        (hE.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal.pow_const cQ
      have hW : ∫⁻ x, ENNReal.ofReal (E.weight (x 0)) ^ cQ ∂E.law ≤ ENNReal.ofReal M := by
        refine le_trans (lintegral_mono_ae ?_)
          (lintegral_weight_rpow_le hE 0 (le_max_right cQ 1))
        filter_upwards [ae_one_le_weight hE] with x hx
        exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 (hx 0))
          (le_max_left _ _)
      have hE1 : ∫⁻ x, twoEnergy E u₁ u₂ x ∂E.law = ENNReal.ofReal (g / 2) := by
        rw [← hsum]
        exact lintegral_add_left
          (WalkW10.measurable_cellE hE 0 hu.forward.measurable_volt).ennreal_ofReal _
      have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq E.law Real.HolderConjugate.two_two
        (hwm.pow_const (1 / 2 : ℝ)).aemeasurable (hem.pow_const (1 / 2 : ℝ)).aemeasurable
      have hsq : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = y := by
        intro y
        rw [← ENNReal.rpow_mul]; norm_num
      simp only [Pi.mul_apply, hsq] at hCS
      have h6 : ‖b.2 i‖ₑ ≤ ENNReal.ofReal (√P * (√M * √(g / 2))) := by
        rw [hbi]
        refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae hptw).trans ?_)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        refine mul_le_mul' le_rfl (hCS.trans (mul_le_mul' ?_ (le_of_eq ?_)))
        · rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num)]
          exact ENNReal.rpow_le_rpow hW (by norm_num)
        · rw [hE1, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity)
            (by norm_num)]
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
      have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hP0, Real.sq_sqrt hM0,
        Real.sq_sqrt (by positivity), hP] at h7
      rw [← sq]
      refine h7.trans (le_of_eq ?_)
      ring
    unfold vecNormSq vecDot
    refine (Finset.sum_le_sum fun i _ => hcomp i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [add_mul]
  linarith

end HDHC.PairBounds
