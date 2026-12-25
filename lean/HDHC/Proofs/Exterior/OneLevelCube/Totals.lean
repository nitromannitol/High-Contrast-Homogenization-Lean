module

public import HDHC.Proofs.Exterior.OneLevelCube.Setting

/-!
# The costs of the four kinds of pieces on the cube

The two parts of the first cut and the returned bands live near the boundary of the cube; the
remainder lives on all of its cells and is small. The last lemma sums the weights of the pieces.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X4

open PairBounds MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U cl W Gm cload : ℝ} {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}

/-- The cells of an environment with their weights. -/
@[expose] def cubeEnv (E : WalkEnv d n S) : CellEnv d S := ⟨E.law, E.weight⟩

/-- The environment as one level with the scale `U`. -/
@[expose] noncomputable def cubeLevel (E : WalkEnv d n S) (U : ℝ) (T Km : Mat d) : Level d n S :=
  ⟨U, fun y => √U • E.map y, T, Km⟩

theorem cubeLevel_field (hU : 0 < U) (T Km : Mat d) (x : Sample d S) (z : Fin d → ℤ) :
    (cubeLevel E U T Km).field x z = E.field x z := by
  change (√U)⁻¹ • (√U • E.map (x z)) = E.map (x z)
  rw [inv_smul_smul₀ (Real.sqrt_pos.2 hU).ne']

/-- The bound of the weighted second moments of the two means at the length `2^m`. -/
@[expose] noncomputable def decayBound (d : ℕ) (Λ A₀ p Gm : ℝ) (m : ℕ) : ℝ :=
  4 * (supConst d).toReal * Λ ^ 2 * (A₀ * (2 ^ m : ℝ) ^ (-p) * Gm)

theorem decayBound_succ_le {Λ A₀ p : ℝ} (hA : 0 ≤ A₀) (hG : 0 ≤ Gm) (hp : 0 ≤ p) (m : ℕ) :
    decayBound d Λ A₀ p Gm (m + 1) ≤ decayBound d Λ A₀ p Gm m := by
  have h1 : ((2 : ℝ) ^ (m + 1)) ^ (-p) ≤ ((2 : ℝ) ^ m) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
      (by linarith)
  unfold decayBound
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hA) hG) (by positivity)

/-- The decay of the two means at the dyadic lengths gives that of their suprema on the cells. -/
theorem lintegral_fieldSup_le_decayBound (hE : E.IsEnvironment s K U) {ρ : Vec d → ℝ}
    (hρ : IsBump ρ) (hu₁ : ∀ y, Measurable fun x => u₁ x y)
    (hu₂ : ∀ y, Measurable fun x => u₂ x y)
    (hH : ∀ z a, Measurable fun x => E.pairCurrent U u₁ u₂ x z a)
    {a Λ A₀ p : ℝ} (hΛ : 1 ≤ Λ) (hker : ∀ k ≤ d, ∀ j : Fin k → Fin d,
      IsKernel 2 fun x => Λ⁻¹ * coordDeriv 1 j ρ x)
    (hdec : ∀ (m : ℕ) (χ : Vec d → ℝ), IsKernel 2 χ → ∀ (y : Vec d) (z : Fin d → ℤ),
      E.fieldMean U ρ b u₁ u₂ χ (((2 : ℝ) ^ m) • (1 : Mat d)) a y z ≤
        ENNReal.ofReal (A₀ * (2 ^ m : ℝ) ^ (-p) * Gm))
    (m : ℕ) (w : Fin d → ℤ) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (E.weights x w ^ a) *
        fieldSup ρ ((2 : ℝ) ^ m) (vecGrad (potential b.1 (u₁ x + u₂ x)))
          (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y ^ 2 ∂E.law ≤
      ENNReal.ofReal (decayBound d Λ A₀ p Gm m) := by
  refine (lintegral_weight_fieldSup_le hE hρ (isFieldPair_of hρ hu₁ hu₂ hH) hΛ hker m
    (B := A₀ * (2 ^ m : ℝ) ^ (-p) * Gm) (hdec m) w y).trans (le_of_eq ?_)
  unfold decayBound
  rw [ENNReal.ofReal_mul (p := 4 * (supConst d).toReal * Λ ^ 2) (by positivity),
    ENNReal.ofReal_mul (p := 4 * (supConst d).toReal) (by positivity),
    ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_toReal (supConst_ne_top d),
    ENNReal.ofReal_ofNat]

variable {ρ θ : Vec d → ℝ} {M1 : ℝ} {z₀ : Fin d → ℤ} {L : ℕ}

theorem boundaryCells_subset (z₀ : Fin d → ℤ) (L R : ℕ) :
    boundaryCells z₀ L R ⊆ cubeCells z₀ L := by
  classical
  exact Finset.filter_subset _ _

theorem card_boundaryCells_le_real (z₀ : Fin d → ℤ) (L R : ℕ) :
    ((boundaryCells z₀ L R).card : ℝ) ≤ 2 * d * R * (L : ℝ) ^ (d - 1) := by
  exact_mod_cast card_boundaryCells_le z₀ L R

theorem hasCost_partA (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (T Km : Mat d)
    (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M1) (hM1 : 0 ≤ M1) {R : ℕ}
    (hθ1 : ∀ z ∈ cubeCells z₀ L, z ∉ boundaryCells z₀ L R →
      ∀ y : Vec d, (∀ i, |y i - z i| ≤ 6) → θ y = 1)
    {Y : (Fin d → ℤ) → Sample d S → ℝ≥0∞} (hYm : ∀ z, Measurable (Y z))
    (hYae : ∀ z, ∀ᵐ x ∂E.law, cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x z)
      (Fin.elim0 : Fin 0 → Fin d) z ≤ Y z x)
    (hYint : ∀ z, ∫⁻ x, ENNReal.ofReal (E.weights x z ^ (2 * cl)) * Y z x ∂E.law ≤
      ENNReal.ofReal (W * Gm)) :
    HasCost (cubeEnv E) (cubeLevel E U T Km) z₀ L (fun x => partAVolt ρ θ b.1 (u₁ x + u₂ x))
      (fun x => partACurrent ρ θ (E.pairCurrent U u₁ u₂ x))
      (ENNReal.ofReal (2 * d * R * (L : ℝ) ^ (d - 1)) *
        ENNReal.ofReal (constA d cl M1 cload * W ^ 3 * Gm)) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hS.one_le_U
  refine hasCost_of_cellBound (boundaryCells_subset z₀ L R) (card_boundaryCells_le_real z₀ L R)
    ?_ fun z _ => ?_
  · refine hS.network.mono fun x hx z hz hz' => ?_
    have h1 := partA_eq_zero (ρ := ρ) (θ := θ) (z := z) hρ (hθ1 z hz hz') b.1 (u₁ x + u₂ x)
      (E.pairCurrent U u₁ u₂ x)
    rw [cubeLevel_field hU0, h1.1, h1.2]
    exact centeredPrice_zero (hx z) _
  · simp only [cubeLevel_field hU0]
    exact cellBound_partA hS hρ hθ hM1 (hYm z) (hYae z) (hYint z)

theorem hasCost_partB (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (T Km : Mat d)
    (hd : 1 ≤ d) (hρ : IsBump ρ) (hθ : IsCutMultiplier θ M1) (hM1 : 0 ≤ M1) {R : ℕ}
    (hθ1 : ∀ z ∈ cubeCells z₀ L, z ∉ boundaryCells z₀ L R →
      ∀ y : Vec d, (∀ i, |y i - z i| ≤ 6) → θ y = 1)
    {Y : (Fin d → ℤ) → (Fin d → ℤ) → Sample d S → ℝ≥0∞}
    (hY : ∀ z, ∀ w ∈ latticeBox 4 z, Measurable (Y w z) ∧
      (∀ᵐ x ∂E.law, cellSize ρ b.1 b.2 (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x w)
        (Fin.elim0 : Fin 0 → Fin d) w ≤ Y w z x) ∧
      ∫⁻ x, ENNReal.ofReal (E.weights x z ^ (2 * cl)) * Y w z x ∂E.law ≤
        ENNReal.ofReal (W * Gm)) :
    HasCost (cubeEnv E) (cubeLevel E U T Km) z₀ L (fun x => partBVolt ρ θ b.1 (u₁ x + u₂ x))
      (fun x => partBCurrent ρ θ b.2 (E.pairCurrent U u₁ u₂ x))
      (ENNReal.ofReal (2 * d * R * (L : ℝ) ^ (d - 1)) *
        ENNReal.ofReal (constB d cl M1 cload * W ^ 3 * Gm)) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hS.one_le_U
  refine hasCost_of_cellBound (boundaryCells_subset z₀ L R) (card_boundaryCells_le_real z₀ L R)
    ?_ fun z _ => ?_
  · refine hS.network.mono fun x hx z hz hz' => ?_
    have h1 := partB_eq_zero (ρ := ρ) (θ := θ) (z := z) hρ hθ.le_one (hθ1 z hz hz') b.1 b.2
      (u₁ x + u₂ x) (E.pairCurrent U u₁ u₂ x)
    rw [cubeLevel_field hU0, h1.1, h1.2]
    exact centeredPrice_zero (hx z) _
  · simp only [cubeLevel_field hU0]
    refine cellBound_partB hS hd hρ hθ hM1 (Y := fun w => Y w z) (fun w hw => (hY z w hw).1) ?_
      fun w hw => (hY z w hw).2.2
    exact (ae_ball_iff (latticeBox 4 z).countable_toSet).2 fun w hw => (hY z w hw).2.1

theorem hasCost_band (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (T Km : Mat d)
    (hd : 2 ≤ d) (hρ : IsBump ρ) (hM1 : 0 ≤ M1) (j : ℕ) {r : Vec d → ℝ}
    (hr : ContDiff ℝ ∞ r) (hr0 : ∀ y, 0 ≤ r y) (hr1 : ∀ y, r y ≤ 1)
    (hrd : ∀ y i, |vecGrad r y i| ≤ M1 / 2 ^ j)
    (hr2 : ∀ y ∈ innerBox z₀ L (2 * 2 ^ j), r y = 1) {Φ Φ' : ℝ} (hΦ : Φ' ≤ Φ)
    (h1 : ∀ (z : Fin d → ℤ) (y : Vec d), ∫⁻ x, ENNReal.ofReal (E.weights x z ^ cl) *
      fieldSup ρ (2 ^ j) (vecGrad (potential b.1 (u₁ x + u₂ x)))
        (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y ^ 2 ∂E.law ≤ ENNReal.ofReal Φ)
    (h2 : ∀ (z : Fin d → ℤ) (y : Vec d), ∫⁻ x, ENNReal.ofReal (E.weights x z ^ cl) *
      fieldSup ρ (2 ^ (j + 1)) (vecGrad (potential b.1 (u₁ x + u₂ x)))
        (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y ^ 2 ∂E.law ≤ ENNReal.ofReal Φ') :
    HasCost (cubeEnv E) (cubeLevel E U T Km) z₀ L
      (fun x => cellVolt (bandVolt (fun y => r y - 1)
        (bandPot ρ 1 (2 ^ j) (potential b.1 (u₁ x + u₂ x)))))
      (fun x => bandCurrent (fun y => r y - 1) (bandTensor ρ 1 (2 ^ j) 0
        (potential b.1 (u₁ x + u₂ x)) (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x))))
      (ENNReal.ofReal (2 * d * (2 ^ (j + 1) : ℕ) * (L : ℝ) ^ (d - 1)) *
        ENNReal.ofReal (constBand d cl M1 * (16 * Φ))) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hS.one_le_U
  have hcb0 : 0 ≤ constBand d cl M1 := by
    have := zero_le_one.trans hS.one_le_cl
    unfold constBand
    positivity
  refine hasCost_of_cellBound (boundaryCells_subset z₀ L (2 ^ (j + 1)))
    (card_boundaryCells_le_real z₀ L _) ?_ fun z _ => ?_
  · change ∀ᵐ x ∂E.law, _
    filter_upwards [hS.network, hS.cur] with x hx hcx z hz hz'
    have h3 : ∀ y : Vec d, y - intVec z ∈ closedCell d → r y = 1 := by
      intro y hy
      refine hr2 y (mem_innerBox_of_deep hz hz' (t := 1 / 2) (fun i => hy i) ?_)
      push_cast
      rw [pow_succ']
    have h4 := band_eq_zero (n := n) hr hr1
      (f := bandPot ρ 1 (2 ^ j) (potential b.1 (u₁ x + u₂ x)))
      ((returned_bands (n := n) hd hρ hcx b (u₁ x + u₂ x)).1 j).2.1 h3
    rw [cubeLevel_field hU0, h4.1, h4.2]
    exact centeredPrice_zero (hx z) _
  · simp only [cubeLevel_field hU0]
    rw [ENNReal.ofReal_mul hcb0, ENNReal.ofReal_mul (p := 16) (by norm_num), ENNReal.ofReal_ofNat]
    refine cellBound_band hS hd hρ hM1 hr hr0 hr1 j rfl hrd h1 (fun w y => ?_) z
    rw [← pow_succ']
    exact (h2 w y).trans (ENNReal.ofReal_le_ofReal hΦ)

theorem hasCost_rem (hS : IsCubeSetting E s K U cl W Gm cload b u₁ u₂) (T Km : Mat d)
    (hd : 1 ≤ d) (hρ : IsBump ρ) {N : ℝ} (hN : 0 < N) {Φ : ℝ}
    (h1 : ∀ (z : Fin d → ℤ) (y : Vec d), ∫⁻ x, ENNReal.ofReal (E.weights x z ^ cl) *
      fieldSup ρ N (vecGrad (potential b.1 (u₁ x + u₂ x)))
        (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x)) y ^ 2 ∂E.law ≤ ENNReal.ofReal Φ) :
    HasCost (cubeEnv E) (cubeLevel E U T Km) z₀ L
      (fun x => cellVolt fun y => -kernelMean ρ (N • 1) (potential b.1 (u₁ x + u₂ x)) y.point)
      (fun x z a => -faceFlux (kernelMean ρ (N • 1)
        (fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x))) z a)
      (ENNReal.ofReal ((L : ℝ) ^ d) * ENNReal.ofReal (constRem d cl * Φ)) := by
  have hU0 : 0 < U := zero_lt_one.trans_le hS.one_le_U
  have hcr0 : 0 ≤ constRem d cl := by
    have := zero_le_one.trans hS.one_le_cl
    unfold constRem
    positivity
  have hcard : ((cubeCells z₀ L).card : ℝ) ≤ (L : ℝ) ^ d := by
    rw [cubeCells_card]
    push_cast
    exact le_rfl
  refine hasCost_of_cellBound subset_rfl hcard
    (Filter.Eventually.of_forall fun x z hz hz' => absurd hz hz') fun z _ => ?_
  simp only [cubeLevel_field hU0]
  rw [ENNReal.ofReal_mul hcr0]
  exact cellBound_rem hS hd hρ hN h1 z

/-- The square of the sum of the weights times the common factor of the costs has the form of the
statement. -/
theorem total_constant_le {p Kmax A₀ Q e0 cA : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (hd : 1 ≤ d)
    {N : ℕ} (hL : 1 ≤ L) (hN : 2 ^ N ≤ 2 * L) (hK : 0 ≤ Kmax) (hA : 0 ≤ A₀) (hG : 0 ≤ Gm)
    (hQ : 2 ≤ Q) (hcA : (3 + 2 / |(2 : ℝ) ^ ((1 - p) / 2) - 1|) ^ 2 * Kmax ≤ Q ^ cA) :
    (1 + 1 + (L : ℝ) ^ ((1 - p) / 2) + ∑ j ∈ Finset.range N, ((2 : ℝ) ^ ((1 - p) / 2)) ^ j) ^ 2 *
        (Kmax * (Q ^ e0) ^ 3 * A₀ * Gm * (L : ℝ) ^ (d - 1)) ≤
      Q ^ (cA + 3 * e0) * A₀ * (L : ℝ) ^ ((d : ℝ) - min p 1) * Gm := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ0 : 0 < Q := by linarith
  set W : ℝ := Q ^ e0 with hW
  have hW0 : 0 ≤ W := Real.rpow_nonneg hQ0.le _
  set Cp : ℝ := (3 + 2 / |(2 : ℝ) ^ ((1 - p) / 2) - 1|) ^ 2 with hCp
  have hsum := sum_times_sq_le hp0 hp1 hL hN
  rw [← hCp] at hsum
  refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans ?_
  have e1 : (L : ℝ) ^ max 0 (1 - p) * (L : ℝ) ^ (d - 1) = (L : ℝ) ^ ((d : ℝ) - min p 1) := by
    rw [← Real.rpow_natCast (L : ℝ) (d - 1), ← Real.rpow_add hL0, Nat.cast_sub hd]
    congr 1
    rcases le_total p 1 with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      push_cast
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
      push_cast
      ring
  have e2 : Q ^ (cA + 3 * e0) = Q ^ cA * W ^ 3 := by
    rw [Real.rpow_add hQ0, hW, ← Real.rpow_natCast (Q ^ e0), ← Real.rpow_mul hQ0.le]
    congr 2
    push_cast
    ring
  have h2 : 0 ≤ W ^ 3 * A₀ * Gm * (L : ℝ) ^ ((d : ℝ) - min p 1) := by
    have := Real.rpow_nonneg hL0.le ((d : ℝ) - min p 1)
    positivity
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hcA h2).trans (le_of_eq ?_))
  · rw [← e1]
    ring
  · rw [e2]
    ring

end HDHC.X4
