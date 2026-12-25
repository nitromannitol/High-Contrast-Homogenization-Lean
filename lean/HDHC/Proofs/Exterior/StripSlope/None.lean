module

public import HDHC.Proofs.Closing.Means
public import HDHC.Proofs.Exterior.StripSlope.Levels
public import HDHC.Proofs.Exterior.StripSlope.NoneCell
public import HDHC.Proofs.Exterior.TrialMeasurable
public import HDHC.Proofs.Compact.ChainBounds
public import HDHC.Proofs.Compact.FieldIdentities.Potential

/-!
# The term `I - P_{Z_0}` of the first slope

Helper of `StripSlope.Stmt`. By `DifferenceCost` (C20a) the potential and the skew potential of this
term have second moments `≲ U`; a cell near the faces costs `U / w² ≤ 1`, and no correction is
needed.

The argument is copied from `Proofs/Three/WideStripSlope/None.lean`, where it is proved for the
dimension three.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d n : ℕ}

theorem sum_near_le (hd : 1 ≤ d) (z₀ : Fin d → ℤ) (L : ℕ) {w K U k κ T C δ : ℝ}
    (hw : 1 ≤ w) (hK : 1 < K) (hU : 1 ≤ U) (hk : 0 ≤ k) (hκ : 0 ≤ κ)
    (hT : T = k * (1 + κ) * (12 * d)) (hT1 : 1 ≤ T) :
    ((X6.nearCells z₀ L (4 * w + 1)).card : ℝ≥0∞) *
        (ENNReal.ofReal (k * κ) * lossFactor K U C δ) ≤
      lossFactor K U (C + T) δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)) := by
  have h2 := card_nearCells_strip hd z₀ L hw
  have h3 : 0 ≤ w * (L : ℝ) ^ (d - 1) := mul_nonneg (by linarith) (by positivity)
  have h4 : ((X6.nearCells z₀ L (4 * w + 1)).card : ℝ≥0∞) * ENNReal.ofReal (k * κ) ≤
      ENNReal.ofReal T * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : 0 ≤ k * κ := mul_nonneg hk hκ
    refine (mul_le_mul_of_nonneg_right h2 h5).trans ?_
    have h6 : k * κ ≤ k * (1 + κ) := mul_le_mul_of_nonneg_left (by linarith) hk
    have h7 : 0 ≤ 12 * (d : ℝ) * (w * (L : ℝ) ^ (d - 1)) := mul_nonneg (by positivity) h3
    refine (mul_le_mul_of_nonneg_left h6 h7).trans_eq ?_
    rw [hT]
    ring
  rw [← mul_assoc]
  refine (mul_le_mul_left h4 _).trans ?_
  rw [mul_right_comm, mul_comm (ENNReal.ofReal T)]
  exact mul_le_mul_left
    (const_mul_lossFactor_le hK (by linarith) hT1 |>.trans_eq' (mul_comm _ _)) _

theorem exists_none_cost (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ)
    (hd : 3 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β (1 / 4))
    (he : e = 1 / 4) (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ β e m₀) (ρ χ : Vec d → ℝ)
    (hρ : IsBump ρ) (hχ : IsBump χ) (N : ℕ) (hN : 1 ≤ N) (c E : ℝ) (hc : 1 ≤ c)
    (hE : E₀ e c ≤ E) (δ : ℝ) (hδ : 0 < δ) (M : ℕ → ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ G : ℕ → Level d n S, (∀ i ≤ N, IsLevel V c (G i)) → (G 0).U = 1 →
      (∀ i < N, IsReduction V 𝔟.compare (G i) (G (i + 1)) ∧
        (G (i + 1)).U ≤ F.U ^ (1 / (N : ℝ)) * (G i).U) →
      IsReduction V 𝔟.compare (G N) F →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ) (w : ℝ), 1 ≤ w → F.U ≤ w ^ 2 →
      IsStrip z₀ L w M ξ →
      let L₀ := (G 0).L β e E K
      HasTrialCost V F z₀ L
        (fun x z a => meanDiff χ none L₀ (potential b.1 (u₁ x + u₂ x)) (intVec z) *
          cellFlatVolt (vecGrad ξ (intVec z)) a)
        (fun x z a => faceFlux (fun y => skewPotential χ L₀
          (fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)) y *ᵥ vecGrad ξ y) z a)
        (lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1))) := by
  subst he
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₂₀, -, hDC⟩ := DifferenceCost.proof d β (1 / 4) m₀ hd hβ hm₀
  obtain ⟨CD, hCD, hDC⟩ := hDC 𝔟 E₀ h𝔟 hE₀ hCB N c E hN hc hE ρ χ hρ hχ (δ / 2) (by positivity)
  obtain ⟨s, C₀, δ₁, MT, cw, hδ₁, -, hmass⟩ := exists_mass_decay d 𝔟 c hd hc
  obtain ⟨Cl, hCl, hlev⟩ := exists_level_data d 𝔟 E₀ β hd hE₀ hβ c E hc hE
  obtain ⟨p₁, hp₁, hPM⟩ := PotentialMoments.proof d 𝔟 s c (1 / 4) C₀ δ₁ MT cw hd hc (by norm_num)
    hδ₁
  obtain ⟨Cm, hCm, hPM⟩ := hPM ρ χ hρ hχ 0 (Cl + Cl + 1) (by linarith)
  obtain ⟨c₁, _, -, -, hcell⟩ := X6.exists_cellData 𝔟 hd hc
  obtain ⟨k, hk, hprice⟩ := X6.exists_cellPrice (d := d) hd1 c₁
  have hp1 : 1 < p₁ / 2 := by linarith
  have hC₁0 : 0 ≤ CD + Cm + 3 * d + 6 := by positivity
  obtain ⟨Cw, hCw, hins⟩ := TrialLoad.weight_insert d hd1 s k (p₁ / 2) (CD + Cm + 3 * d + 6) δ
    hp1 hC₁0 hδ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((d : ℝ) * (|M 1| * d)) ^ 2 := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ sq_nonneg _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = k * (1 + κ) * (12 * d) := ⟨_, rfl⟩
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hT1 : 1 ≤ T := hT ▸
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk
      (le_add_of_nonneg_right hκ0)) (by linarith)
  refine ⟨Cw + T, by linarith, ?_⟩
  intro n S _ _ V K hn hK hV F hF G hlevel hstart hstep hlast b u₁ u₂ hb hu z₀ L ξ w hw hUw hξ L₀
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have hw0 : 0 < w := by linarith
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  obtain ⟨m, κ₀, T₀, hml, hT01, hT0M, hdecay⟩ := hmass n S V K hn hK hV F hF
  have := hml.cellEnv.isProbabilityMeasure
  obtain ⟨hreg, -⟩ := hcell n S V K hn hK hV F hF
  have hG0U : (G 0).U ≤ F.U := hstart ▸ hU
  have hG0 := hlev n S V K hn hK hV F.U (G 0) (hlevel 0 (Nat.zero_le _)) hG0U
  have hsc := hG0.scaled ((G 0).radius β (1 / 4) E K) Cl hG0.one_le_radius hCl hG0.radius_le
  have hLp : L₀.PosDef := hsc.1
  have hDCx := hDC n S V K hn hK hV F G hF hlevel hstart hstep hlast b u₁ u₂ ξ hb hu
  obtain ⟨Lm, hLm⟩ : ∃ Lm : Fin (N + 1) → Mat d, Lm = fun i : Fin (N + 1) =>
    (G i).L β (1 / 4) E K := ⟨_, rfl⟩
  obtain ⟨Km, hKm⟩ : ∃ Km : Fin N → Bool → Mat d, Km = fun (i : Fin N) (_ : Bool) => (G i).Km :=
    ⟨_, rfl⟩
  rw [← hLm, ← hKm] at hDCx
  have hL0 : Lm 0 = L₀ := by rw [hLm]; rfl
  -- the data of the term
  have hv : ∀ y, Measurable fun x => (u₁ x + u₂ x) y := TrialLoad.measurable_minimizer_volt hu
  have hu₁ : ∀ y, Measurable fun x => u₁ x y :=
    fun y => WalkEnv.IsSolution.measurable_volt' hu.forward y
  have hu₂ : ∀ y, Measurable fun x => u₂ x y :=
    fun y => WalkEnv.IsSolution.measurable_volt' hu.adjoint y
  have hχm : Measurable χ := hχ.contDiff.continuous.measurable
  have hΦm : Measurable (Function.uncurry fun x => potential b.1 (u₁ x + u₂ x)) :=
    TrialLoad.measurable_potential_uncurry FieldRegularity.proof hd1 hρ b.1 hv
  have hHm : ∀ z a, Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z a := fun z a =>
    PotentialMoments.measurable_pairCurrent F hF.measurable_net hu₁ hu₂ z a
  have hJ0 : Measurable fun p : Sample d S × Vec d =>
      fluxField ρ b.2 (pairCurrent F (u₁ p.1) (u₂ p.1) p.1) p.2 :=
    X5.measurable_fluxField_joint hρ b.2 (H := fun x => pairCurrent F (u₁ x) (u₂ x) x) hHm
  obtain ⟨φ, hφ⟩ : ∃ φ : Sample d S → Vec d → ℝ,
      φ = fun x => meanDiff χ none L₀ (potential b.1 (u₁ x + u₂ x)) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Sample d S → Vec d → Mat d, σ = fun x => skewPotential χ L₀
      (fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)) := ⟨_, rfl⟩
  have hφm : ∀ y, Measurable fun x => φ x y := by
    intro y
    rw [hφ]
    exact (TrialLoad.measurable_meanDiff hχm none L₀
      (g := fun x => potential b.1 (u₁ x + u₂ x)) hΦm).of_uncurry_right
  have hσm : ∀ i j, Measurable fun p : Sample d S × Vec d => σ p.1 p.2 i j := by
    intro i j
    rw [hσ]
    exact X5.measurable_skewPotential_param hχm L₀
      (D := fun x => fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)) hJ0 i j
  have hσs : ∀ x i j, ContDiff ℝ ∞ fun y => σ x y i j := by
    intro x i j
    have hJs : ContDiff ℝ ∞ (fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)) :=
      ((FieldRegularity.proof d n ρ hd1 hρ).2 b.2 (pairCurrent F (u₁ x) (u₂ x) x)).1
    rw [hσ]
    exact MeanPotential.contDiff_skewPotential hχ hLp hJs i j
  -- the second moments
  have hvec : ∀ j : Fin d, vecNormSq (Pi.single j (1 : ℝ) : Vec d) = 1 := by
    intro j
    simp [vecNormSq, vecDot, Pi.single_apply]
  have hdrift : ∀ x : Sample d S, driftField χ none 0
      (minCut F ρ χ ξ b u₁ u₂ Lm Km x).F (minCut F ρ χ ξ b u₁ u₂ Lm Km x).J =
      fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x) := fun x => by
    rw [driftField_first]
    rfl
  have hσ1 : ∀ (y : Vec d) (j : Fin d), meanNormSq V (fun x => σ x y *ᵥ Pi.single j 1) ≤
      lossFactor K F.U CD (δ / 2) * ENNReal.ofReal F.U := by
    intro y j
    have h := (hDCx y _ (hvec j)).2.2.1 0 (Nat.zero_le _) Fin.elim0
    simp only [coordDeriv_zero, chainTerm, hdrift] at h
    rw [hσ, ← hL0]
    exact h
  have hφ1 : ∀ y, ∫⁻ x, ENNReal.ofReal (φ x y ^ 2) ∂V.law ≤
      lossFactor K F.U CD (δ / 2) * ENNReal.ofReal F.U := by
    intro y
    have h := (hDCx y _ (hvec ⟨0, hd1⟩)).2.1
    rw [hφ, ← hL0]
    exact h
  -- the higher moments
  have hnorm0 : ∀ L' ∈ insert L₀ (none : Option (Mat d)).toFinset, L'.PosDef ∧
      opNorm L' + opNorm L'⁻¹ ≤ (2 * K * F.U) ^ (Cl + Cl + 1) := by
    intro L' hL'
    simp only [Option.toFinset_none, insert_empty_eq, Finset.mem_singleton] at hL'
    rw [hL']
    exact ⟨hLp, hsc.2.trans (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith))⟩
  have hskew0 : IsSkewMat (0 : Mat d) := by
    unfold IsSkewMat
    simp
  have hKn : opNorm (0 : Mat d) + opNorm (1 : Mat d) ≤ (2 * K * F.U) ^ (Cl + Cl + 1) := by
    have h0 : opNorm (0 : Mat d) = 0 := by simp [opNorm]
    have h1 : opNorm (1 : Mat d) ≤ 1 := by
      refine TrialLoad.opNorm_le_of_eLen zero_le_one fun v => ?_
      rw [one_mulVec, one_mul]
    rw [h0, zero_add]
    exact h1.trans (Real.one_le_rpow hB1 (by linarith))
  have hmom := fun (y ν : Vec d) (hν : vecNormSq ν = 1) =>
    hPM n S V K hn hK F m κ₀ T₀ hml hT01 hT0M hdecay b u₁ u₂ hb hu none L₀ 0 1 hnorm0 hskew0
      (fun _ => rfl) hKn Fin.elim0 y ν hν
  have hdrift' : ∀ x : Sample d S, driftField χ none 0 (minGrad b u₁ u₂ x)
      (minFlux F ρ b u₁ u₂ x) = fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x) := fun x => by
    rw [driftField_first]
    rfl
  have hσp : ∀ (y : Vec d) (j : Fin d),
      lqNorm (p₁ / 2) (fun x => ENNReal.ofReal (vecNormSq (σ x y *ᵥ Pi.single j 1))) V.law ≤
        ENNReal.ofReal ((2 * K * F.U) ^ Cm) := by
    intro y j
    have h := (hmom y _ (hvec j)).2.2.2
    simp only [coordDeriv_zero, hdrift'] at h
    rw [hσ]
    exact h
  have hφp : ∀ y, lqNorm (p₁ / 2) (fun x => ENNReal.ofReal (φ x y ^ 2)) V.law ≤
      ENNReal.ofReal ((2 * K * F.U) ^ Cm) := by
    intro y
    have h := (hmom y _ (hvec ⟨0, hd1⟩)).2.2.1 (Or.inr rfl)
    simp only [coordDeriv_zero] at h
    rw [hφ]
    exact h
  have hZ := fun z => first_moments (n := n) hd1 V (σ := σ) (φ := φ) hK hU hCD hCm hp1.le
    hσm hφm hσ1 hφ1 hσp hφp z
  obtain ⟨Z, hZdef⟩ : ∃ Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞, Z = fun z x =>
      ENNReal.ofReal F.U⁻¹ * ENNReal.ofReal (φ x (intVec z) ^ 2) + faceSq n F.U (σ x) z :=
    ⟨_, rfl⟩
  have hZm : ∀ z, Measurable (Z z) := fun z => by rw [hZdef]; exact (hZ z).1
  have hweight : ∀ z, ∫⁻ x, ENNReal.ofReal (V.weight (x z) ^ k) * Z z x ∂V.law ≤
      lossFactor K F.U Cw δ := by
    intro z
    refine hins 𝔟 c n S V K F m κ₀ hK hml z _ (hZm z) ?_ ?_
    · rw [hZdef]; exact (hZ z).2.1
    · rw [hZdef]; exact (hZ z).2.2
  -- the price on one cell
  have hpoint : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L,
      ENNReal.ofReal (centeredPrice F.U (F.field x z)
          (fun a => φ x (intVec z) * cellFlatVolt (vecGrad ξ (intVec z)) a)
          (fun a => faceFlux (fun y => σ x y *ᵥ vecGrad ξ y) z a)) ≤
        if z ∈ X6.nearCells z₀ L (4 * w + 1) then ENNReal.ofReal (k * κ) *
          (ENNReal.ofReal (V.weight (x z) ^ k) * Z z x) else 0 := by
    filter_upwards [hreg] with x hx z hz
    obtain ⟨hH, hAx⟩ := hx z
    rw [hZdef]
    exact price_first (n := n) (κ := κ) (H := V.weight (x z)) (k := k) hd1 hξ hw0 hU hUw hκ hH
      (by linarith) hz (F.field x z)
      (fun ℓ r b' hb' hl => hprice n F.U (V.weight (x z)) hU hH (F.field x z) hAx ℓ r b' hb' hl)
      _ (hσs x)
  -- the sum over the cells, with no correction
  have hwm : Measurable V.weight := hml.cellEnv.measurable_weight
  have hgm : ∀ z, Measurable fun x => ENNReal.ofReal (V.weight (x z) ^ k) * Z z x := fun z =>
    (((hwm.comp (measurable_pi_apply z)).pow_const k).ennreal_ofReal).mul (hZm z)
  refine ⟨fun _ => 0, fun _ => 0, ⟨fun _ => measurable_const, fun _ _ => measurable_const,
    .of_forall fun _ => IsCorrection.zero _⟩,
    hasCost_of_ae (g := fun x => ∑ z ∈ X6.nearCells z₀ L (4 * w + 1), ENNReal.ofReal (k * κ) *
      (ENNReal.ofReal (V.weight (x z) ^ k) * Z z x))
      (Finset.measurable_fun_sum _ fun z _ => (hgm z).const_mul _).aemeasurable ?_ ?_⟩
  swap
  · filter_upwards [hpoint] with x hx
    have e0 : ∀ z : Fin d → ℤ, cellVolt (0 : Contact d n → ℝ) z = 0 := fun _ => rfl
    have h1 : ∀ z ∈ cubeCells z₀ L, ENNReal.ofReal (centeredPrice F.U (F.field x z)
        (fun a => meanDiff χ none L₀ (potential b.1 (u₁ x + u₂ x)) (intVec z) *
          cellFlatVolt (vecGrad ξ (intVec z)) a + cellVolt (0 : Contact d n → ℝ) z a)
        (fun a => faceFlux (fun y => skewPotential χ L₀
          (fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)) y *ᵥ vecGrad ξ y) z a +
            (0 : (Fin d → ℤ) → Terminal d n → ℝ) z a)) ≤
        if z ∈ X6.nearCells z₀ L (4 * w + 1) then ENNReal.ofReal (k * κ) *
          (ENNReal.ofReal (V.weight (x z) ^ k) * Z z x) else 0 := by
      intro z hz
      simp only [e0, Pi.zero_apply, add_zero]
      have h := hx z hz
      rw [hφ, hσ] at h
      exact h
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (X6.nearCells_subset _ _ _)]
  rw [lintegral_finsetSum _ fun z _ => (hgm z).const_mul _]
  have h1 : ∀ z, ∫⁻ x, ENNReal.ofReal (k * κ) *
      (ENNReal.ofReal (V.weight (x z) ^ k) * Z z x) ∂V.law ≤
        ENNReal.ofReal (k * κ) * lossFactor K F.U Cw δ := by
    intro z
    rw [lintegral_const_mul _ (hgm z)]
    exact mul_le_mul_right (hweight z) _
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact sum_near_le hd1 z₀ L hw hK hU (by linarith) hκ0 hT hT1

end HDHC.X7.Slope
