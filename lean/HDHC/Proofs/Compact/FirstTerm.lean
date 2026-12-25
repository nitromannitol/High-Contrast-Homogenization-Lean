module

public import HDHC.Proofs.Compact.ErrorSetting

/-!
# The term `I - P_0` at flat price

The second and the third clause of `DifferenceCost`, and `PotentialMoments` for the identity as
inner mean.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

/-- The gradient of the cutoff is at most a power of `2K` over `R`. -/
theorem grad_cutoff_le {F : Level d n S} {K R A : ℝ} {x₀ : Vec d} {m : ℕ} {θ : Vec d → ℝ}
    (hd : 1 ≤ d) (hK : 1 < K) (hR : 0 < R) (hF : F.A.PosDef) (hm : 1 ≤ m)
    (hθ : IsCutoff (R • F.A) x₀ m θ) (h1 : ∀ v, eLen (F.A⁻¹ *ᵥ v) ≤ (2 * K) ^ A * eLen v)
    (y : Vec d) : vecNormSq (vecGrad θ y) ≤ ((2 * K) ^ (2 * d + A) / R) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK0 : 0 < 2 * K := by linarith
  have hdet : (R • F.A).det ≠ 0 := (hF.smul hR).det_pos.ne'
  have h2 : ∀ i, |vecGrad θ y i| ≤ d * ((2 * K) ^ A / R) := fun i => by
    have h3 := hθ.abs_iteratedFDeriv_le hdet hm y fun _ => Pi.single i 1
    rw [iteratedFDeriv_one_apply] at h3
    refine h3.trans ?_
    rw [Fin.prod_univ_one, inv_smul_mat hR.ne' hF.det_pos.ne'.isUnit, smul_mulVec, eLen_smul,
      abs_of_pos (inv_pos.2 hR), inv_mul_eq_div]
    have h4 := h1 (Pi.single i 1)
    rw [eLen_single, mul_one] at h4
    gcongr
  have h5 := sqrt_vecNormSq_le (by positivity) h2
  have h6 : (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := HDHC.le_two_mul_rpow hK hd1
  have h7 : √(vecNormSq (vecGrad θ y)) ≤ (2 * K) ^ (2 * d + A) / R := by
    refine h5.trans ?_
    rw [Real.rpow_add hK0, two_mul (d : ℝ), Real.rpow_add hK0]
    calc (d : ℝ) * (d * ((2 * K) ^ A / R)) = d * d * (2 * K) ^ A / R := by ring
      _ ≤ _ := by gcongr
  have h8 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h7 2
  rwa [Real.sq_sqrt (vecNormSq_nonneg _)] at h8

/-- A vector is a multiple of a unit vector. -/
theorem exists_unit (hd : 1 ≤ d) (w : Vec d) :
    ∃ ν : Vec d, vecNormSq ν = 1 ∧ w = √(vecNormSq w) • ν := by
  by_cases h0 : w = 0
  · refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_, ?_⟩
    · rw [vecNormSq_eq_eLen_sq, eLen_single, one_pow]
    · subst h0; simp [vecNormSq, vecDot]
  · have h1 : 0 < vecNormSq w := lt_of_le_of_ne (vecNormSq_nonneg _)
      fun h => h0 (vecNormSq_eq_zero.1 h.symm)
    have h2 : 0 < √(vecNormSq w) := Real.sqrt_pos.2 h1
    refine ⟨(√(vecNormSq w))⁻¹ • w, ?_, by rw [smul_smul, mul_inv_cancel₀ h2.ne', one_smul]⟩
    rw [CompactK1.vecNormSq_smul, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

/-- A matrix field applied to a vector of length at most `t`, by its values on unit vectors. -/
theorem lqNorm_mulVec_le [MeasurableSpace S] {V : CellEnv d S} (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q)
    {σ : Sample d S → Mat d} {B : ℝ≥0∞} (hB : ∀ ν, vecNormSq ν = 1 →
      lqNorm q (fun x => ENNReal.ofReal (vecNormSq (σ x *ᵥ ν))) V.law ≤ B) {w : Vec d} {t : ℝ}
    (hw : vecNormSq w ≤ t) :
    lqNorm q (fun x => ENNReal.ofReal (vecNormSq (σ x *ᵥ w))) V.law ≤ ENNReal.ofReal t * B := by
  obtain ⟨ν, hν, hwν⟩ := exists_unit hd w
  have h1 : ∀ x, ENNReal.ofReal (vecNormSq (σ x *ᵥ w)) =
      ENNReal.ofReal (vecNormSq w) * ENNReal.ofReal (vecNormSq (σ x *ᵥ ν)) := fun x => by
    rw [← ENNReal.ofReal_mul (vecNormSq_nonneg _)]
    nth_rw 1 [hwν]
    rw [mulVec_smul, CompactK1.vecNormSq_smul, Real.sq_sqrt (vecNormSq_nonneg _)]
  simp only [h1]
  rw [CompactK2.lqNorm_const_mul hq ENNReal.ofReal_ne_top]
  gcongr
  exact hB ν hν

/-- The factor `(2K)^{2τ} U / R² ≤ (2K)^{2τ}` in a mean with loss. -/
theorem quotient_loss {K U R τ C δ : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hR : 0 < R) (hUR : U ≤ R ^ 2) :
    ENNReal.ofReal (((2 * K) ^ τ / R) ^ 2) * (lossFactor K U C δ * ENNReal.ofReal U) ≤
      lossFactor K U (C + 2 * τ) δ := by
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h1 : ENNReal.ofReal (((2 * K) ^ τ / R) ^ 2) * ENNReal.ofReal U ≤
      ENNReal.ofReal ((2 * K) ^ (2 * τ)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ((2 * K) ^ τ) ^ 2 = (2 * K) ^ (2 * τ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
    rw [div_pow, h2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
  calc _ = lossFactor K U C δ * (ENNReal.ofReal (((2 * K) ^ τ / R) ^ 2) * ENNReal.ofReal U) := by
        ring
    _ ≤ lossFactor K U C δ * ENNReal.ofReal ((2 * K) ^ (2 * τ)) := by gcongr
    _ = _ := lossFactor_mul_rpow hK hU0.le

/-- The same factor in a moment; here only `1 ≤ R` is used. -/
theorem quotient_moment {K U R τ C : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hR : 1 ≤ R) (hτ : 0 ≤ τ) :
    ENNReal.ofReal (((2 * K) ^ τ / R) ^ 2) * ENNReal.ofReal ((2 * K * U) ^ C) ≤
      ENNReal.ofReal ((2 * K * U) ^ (C + 2 * τ)) := by
  have h2K0 : 0 < 2 * K := by linarith
  have hB0 : 0 < 2 * K * U := by positivity
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ((2 * K) ^ τ / R) ^ 2 ≤ (2 * K * U) ^ (2 * τ) := by
    calc ((2 * K) ^ τ / R) ^ 2 ≤ ((2 * K) ^ τ) ^ 2 := by
          gcongr; exact div_le_self (by positivity) hR
      _ = (2 * K) ^ (2 * τ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow h2K0.le (le_mul_of_one_le_right h2K0.le hU) (by positivity)
  rw [add_comm C, Real.rpow_add hB0]
  gcongr

/-- The function `φ` and the skew potential `σ` of the term `I - P_0`. -/
noncomputable def firstPhi (χ : Vec d → ℝ) (L : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → ℝ :=
  meanDiff χ none L (potential b.1 (u₁ x + u₂ x))

/-- The field `σ ∇θ` of the term `I - P_0`. -/
noncomputable def firstSigma (F : Level d n S) (ρ χ : Vec d → ℝ) (L : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → Mat d :=
  skewPotential χ L (driftField χ none 0 (minGrad b u₁ u₂ x) (minFlux F ρ b u₁ u₂ x))

theorem measurable_firstPhi [MeasurableSpace S] {V : CellEnv d S} (hFR : FieldRegularity.Stmt)
    (hd : 1 ≤ d) {F : Level d n S} {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) (L : Mat d)
    {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : IsMinimizer V F b u₁ u₂)
    (y : Vec d) : Measurable fun x => firstPhi χ L b u₁ u₂ x y :=
  (measurable_meanDiff hχ.contDiff.continuous.measurable none L
    (measurable_potential_uncurry hFR hd hρ b.1 (measurable_minimizer_volt hu))).of_uncurry_right

theorem firstSigma_regular [MeasurableSpace S] (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d)
    (F : Level d n S) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) {L : Mat d}
    (hL : L.PosDef) {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (hJm : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y)
    (hFm : Measurable (fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2)) :
    (∀ x i j, ContDiff ℝ ∞ fun y => firstSigma F ρ χ L b u₁ u₂ x y i j) ∧
      ∀ y i j, Measurable fun x => firstSigma F ρ χ L b u₁ u₂ x y i j := by
  have hreg := hFR d n ρ hd hρ
  have hJc : ∀ x, ContDiff ℝ ∞ (minFlux F ρ b u₁ u₂ x) := fun x => (hreg.2 _ _).1
  have hDc : ∀ x, ContDiff ℝ ∞ (driftField χ none 0 (minGrad b u₁ u₂ x)
      (minFlux F ρ b u₁ u₂ x)) := fun x => by
    have h3 : driftField χ none 0 (minGrad b u₁ u₂ x) (minFlux F ρ b u₁ u₂ x) =
        minFlux F ρ b u₁ u₂ x := by
      funext y
      simp [driftField, optMean]
    rw [h3]; exact hJc x
  have hJm' : Measurable (Function.uncurry (minFlux F ρ b u₁ u₂)) :=
    measurable_uncurry_of_continuous (fun x => (hJc x).continuous) hJm
  have hχm : Measurable χ := hχ.contDiff.continuous.measurable
  exact ⟨fun x i j => contDiff_skewPotential hχ hL (hDc x) i j,
    fun y i j => measurable_skewPotential hχm L (measurable_driftField hχm none 0 hFm hJm') y i j⟩

/-- A matrix field applied to the gradient of the cutoff. -/
theorem mulVec_grad_regular [MeasurableSpace S] {σ : Sample d S → Vec d → Mat d} {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hs : ∀ x i j, ContDiff ℝ ∞ fun y => σ x y i j)
    (hm : ∀ y i j, Measurable fun x => σ x y i j) :
    (∀ x, ContDiff ℝ ∞ fun y => σ x y *ᵥ vecGrad θ y) ∧
      ∀ y, Measurable fun x => σ x y *ᵥ vecGrad θ y := by
  constructor
  · refine fun x => contDiff_pi.2 fun i => ?_
    simp only [mulVec, dotProduct]
    exact ContDiff.sum fun j _ => (hs x i j).mul
      (contDiff_pi.1 (contDiff_vecGrad_of_smooth hθ) j)
  · refine fun y => measurable_pi_iff.2 fun i => ?_
    simp only [mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun j _ => (hm y i j).mul_const _

/-- The bounds of `φ` and `σ` of the term `I - P_0`, in the mean and in a higher moment. -/
theorem first_bounds (hDC : DifferenceCost.Stmt) (hPM : PotentialMoments.Stmt)
    (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt)
    (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ)
    (m₀ : ℕ) (hd : 3 ≤ d) (hκ : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e)
    (hm₀ : 2 ≤ m₀) (hη : 0 < η) (hη1 : η < 1) (h1 : 3 * Δ - β * η ≤ 0) (h2 : 1 / 2 ≤ β - 3 * Δ)
    (hCB : CompactBound d 𝔟 E₀ β e m₀) (N₁ : ℕ) (hN₁ : 1 ≤ N₁) (c E : ℝ) (hc : 1 ≤ c)
    (hE : E₀ e c ≤ E) (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (ha : 0 < a)
    (hδ₁ : 0 < δ₁) (ρ χ : Vec d → ℝ) (hρ : IsBump ρ) (hχ : IsBump χ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p A C : ℝ, 1 < p ∧ 0 ≤ A ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
        let R := F.radius β e E K * F.U ^ (-(3 * Δ))
        let L := (G 0).L β e E K
        IsProbabilityMeasure V.law ∧ 1 < K ∧ 1 ≤ F.U ∧ 0 < R ∧ F.U ≤ R ^ 2 ∧ 1 ≤ R ∧ L.PosDef ∧
        (∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y) ∧
        Measurable (fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2) ∧
        (∀ y, vecNormSq (vecGrad θ y) ≤ ((2 * K) ^ (2 * d + A) / R) ^ 2) ∧
        ∀ y ν : Vec d, vecNormSq ν = 1 →
          lqNorm 1 (fun x => ENNReal.ofReal (firstPhi χ L b u₁ u₂ x y ^ 2)) V.law ≤
            lossFactor K F.U C δ * ENNReal.ofReal F.U ∧
          lqNorm 1 (fun x => ENNReal.ofReal
              (vecNormSq (firstSigma F ρ χ L b u₁ u₂ x y *ᵥ ν))) V.law ≤
            lossFactor K F.U C δ * ENNReal.ofReal F.U ∧
          lqNorm p (fun x => ENNReal.ofReal (firstPhi χ L b u₁ u₂ x y ^ 2)) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ C) ∧
          lqNorm p (fun x => ENNReal.ofReal
              (vecNormSq (firstSigma F ρ χ L b u₁ u₂ x y *ᵥ ν))) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ C) := by
  obtain ⟨C₂₀, hC₂₀, hDC⟩ := hDC d β e m₀ hd hβ hm₀
  obtain ⟨C₁, hC₁, hDC⟩ := hDC 𝔟 E₀ hκ hE₀ hCB N₁ c E hN₁ hc hE ρ χ hρ hχ δ hδ
  obtain ⟨p₁, hp₁, hPM⟩ := hPM d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨p₂, -, hFB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨CF, -, hFB⟩ := hFB ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 h1 N₁
    c E hc hE
  obtain ⟨C₂, hC₂, hPM⟩ := hPM ρ χ hρ hχ 0 A hA
  refine ⟨p₁ / 2, A, max C₁ C₂, by linarith, hA, le_max_of_le_left hC₁, ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs R L
  obtain ⟨hn, hK, hml, hT1, hTM, hD, hL, hb, hu, hθ⟩ := hs
  have hF := hml.level
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  obtain ⟨hS1, hS2, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv F hF
  obtain ⟨hR0, hsq, hUR, -⟩ := first_radius (by omega : 1 ≤ d) hU h2 hS1 hS2
  obtain ⟨-, hS0, -, -, -, g3, g5, -⟩ :=
    hgeo n S V K hn hK hml.cellEnv F G hF hL 0 (Nat.zero_le _)
  have hLp : L.PosDef := (Level.posDef_A (hL.level 0 (Nat.zero_le _))).smul hS0
  obtain ⟨hJm, hFm, -⟩ := hFB n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le (by linarith) hU
  have hmax : ENNReal.ofReal ((2 * K * F.U) ^ C₂) ≤
      ENNReal.ofReal ((2 * K * F.U) ^ max C₁ C₂) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hB1 (le_max_right _ _))
  have hloss : lossFactor K F.U C₁ δ ≤ lossFactor K F.U (max C₁ C₂) δ :=
    lossFactor_mono hK hU0.le (le_max_left _ _)
  refine ⟨hml.cellEnv.isProbabilityMeasure, hK, hU, hR0, hUR, (Real.one_le_sqrt.2 hU).trans hsq,
    hLp, hJm, hFm, grad_cutoff_le (by omega) hK hR0 (Level.posDef_A hF) (by omega) hθ g3, ?_⟩
  intro y ν hν
  obtain ⟨-, q1, q2, -⟩ := hDC n S V K hn hK hml.cellEnv F G hF (fun l hl => hL.level l hl)
    hL.first hL.step hL.last b u₁ u₂ θ hb hu y ν hν
  obtain ⟨-, -, q3, q4⟩ := hPM n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu none L 0 L
    (fun N hN => by
      simp only [Option.toFinset_none, insert_empty_eq, Finset.mem_singleton] at hN
      subst hN; exact ⟨hLp, g5⟩) (by simp [IsSkewMat]) (fun _ => rfl)
    (by
      rw [show opNorm (0 : Mat d) = 0 by simp [opNorm], zero_add]
      exact (le_add_of_nonneg_right (opNorm_nonneg _)).trans g5) Fin.elim0 y ν hν
  have q2' := q2 0 (Nat.zero_le _) Fin.elim0
  have q3' := q3 (Or.inr rfl)
  simp only [coordDeriv_zero] at q2' q3' q4
  refine ⟨?_, ?_, q3'.trans hmax, q4.trans hmax⟩
  · rw [lqNorm_one]; exact q1.trans (by gcongr)
  · rw [lqNorm_one]; exact q2'.trans (by gcongr)

/-- The two first terms of `cellError`. -/
theorem first_terms (hDC : DifferenceCost.Stmt) (hPM : PotentialMoments.Stmt)
    (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt)
    (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ)
    (m₀ : ℕ) (hd : 3 ≤ d) (hκ : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e)
    (hm₀ : 2 ≤ m₀) (hη : 0 < η) (hη1 : η < 1) (h1 : 3 * Δ - β * η ≤ 0) (h2 : 1 / 2 ≤ β - 3 * Δ)
    (hCB : CompactBound d 𝔟 E₀ β e m₀) (N₁ : ℕ) (hN₁ : 1 ≤ N₁) (c E : ℝ) (hc : 1 ≤ c)
    (hE : E₀ e c ≤ E) (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (ha : 0 < a)
    (hδ₁ : 0 < δ₁) (ρ χ : Vec d → ℝ) (hρ : IsBump ρ) (hχ : IsBump χ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
      ∀ z : Fin d → ℤ,
        let X := listCut F β e E K N₁ G ρ χ θ b u₁ u₂
        IsSmall V K F.U C δ p (fun x => ENNReal.ofReal
          ((X x).termPot none (intVec z) ^ 2 * vecNormSq (vecGrad θ (intVec z)))) ∧
        IsSmall V K F.U C δ p (fun x => ENNReal.ofReal
          (currentNormSq (fun a : Terminal d n => faceFlux ((X x).termField none) z a))) := by
  obtain ⟨p, A, C, hp, hA, hC, hmain⟩ := first_bounds hDC hPM hFB hdec hcomp d 𝔟 E₀ β e η Δ m₀
    hd hκ hE₀ hβ hm₀ hη hη1 h1 h2 hCB N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ
  set τ : ℝ := 2 * d + A with hτ
  have hτ0 : 0 ≤ τ := by positivity
  refine ⟨p, C + 2 * τ + (1 + 2 * d), hp, by positivity, ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs z X
  obtain ⟨hprob, hK, hU, hR0, hUR, hR1, hLp, hJm, hFm, hgrad, hB⟩ :=
    hmain n S V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs
  have hU0 : 0 < F.U := by linarith
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le (by linarith) hU
  have hq0 : 0 < p := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  constructor
  · obtain ⟨ν, hν, -⟩ := exists_unit (by omega : 1 ≤ d) (0 : Vec d)
    obtain ⟨q1, -, q3, -⟩ := hB (intVec z) ν hν
    have hφ := ((measurable_firstPhi hFR (by omega : 1 ≤ d) hρ hχ ((G 0).L β e E K) hs.minimizer
      (intVec z)).pow_const 2).ennreal_ofReal
    have e1 : (fun x => ENNReal.ofReal
        ((X x).termPot none (intVec z) ^ 2 * vecNormSq (vecGrad θ (intVec z)))) = fun x =>
          ENNReal.ofReal (vecNormSq (vecGrad θ (intVec z))) *
            ENNReal.ofReal (firstPhi χ ((G 0).L β e E K) b u₁ u₂ x (intVec z) ^ 2) := by
      funext x
      rw [← ENNReal.ofReal_mul (vecNormSq_nonneg _), mul_comm]
      rfl
    rw [e1]
    refine ⟨hφ.const_mul _, ?_, ?_⟩
    · rw [lintegral_const_mul _ hφ]
      rw [lqNorm_one] at q1
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (hgrad _)) q1).trans
        ((quotient_loss hK hU hR0 hUR).trans (lossFactor_mono hK hU0.le (by linarith)))
    · rw [CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top]
      exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (hgrad _)) q3).trans
        ((quotient_moment hK hU hR1 hτ0).trans (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith))))
  · obtain ⟨hσs, hσm⟩ := firstSigma_regular hFR (by omega : 1 ≤ d) F hρ hχ hLp hJm hFm
    obtain ⟨hfs, hfm⟩ := mulVec_grad_regular hs.cutoff.contDiff hσs hσm
    have hY := isSmall_faceFlux (n := n) (C := C + 2 * τ) (δ := δ) hK hU hp.le
      (fun x => (hfs x).continuous) hfm
      (fun y => (lqNorm_mulVec_le (by omega) one_pos (fun ν hν => (hB y ν hν).2.1)
        (hgrad y)).trans (quotient_loss hK hU hR0 hUR))
      (fun y => (lqNorm_mulVec_le (by omega) hq0 (fun ν hν => (hB y ν hν).2.2.2)
        (hgrad y)).trans (quotient_moment hK hU hR1 hτ0)) z
    have h3 : ∀ x, (X x).termField none =
        fun y => firstSigma F ρ χ ((G 0).L β e E K) b u₁ u₂ x y *ᵥ vecGrad θ y := fun x => by
      funext y
      change firstPhi χ ((G 0).L β e E K) b u₁ u₂ x y • ((0 : Mat d) *ᵥ vecGrad θ y) +
        firstSigma F ρ χ ((G 0).L β e E K) b u₁ u₂ x y *ᵥ vecGrad θ y = _
      rw [zero_mulVec, smul_zero, zero_add]
    simp only [h3]
    exact hY

end TrialLoad

end HDHC
