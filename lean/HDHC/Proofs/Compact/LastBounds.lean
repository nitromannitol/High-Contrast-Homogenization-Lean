module

public import HDHC.Proofs.Compact.LastLoad

/-!
# The bounds of the last load
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

/-- The numbers of GAIN: `U^{1-2g} / W ≤ 1` for `W = U^{1-η}` and `η < 2g`. -/
theorem gain_quotient {K U W C g η : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hW : W = U ^ (1 - η))
    (hg : η < 2 * g) : (2 * K) ^ C * U ^ (1 - 2 * g) / W ≤ (2 * K) ^ C := by
  have hU0 : 0 < U := by linarith
  have h2K : 0 < 2 * K := by linarith
  rw [hW, div_le_iff₀ (by positivity)]
  gcongr

/-- The factor of Leibniz as a power of `2K`. -/
theorem cutoff_numerics {K τ C : ℝ} {h : ℕ} (hK : 1 < K) :
    ((2 : ℝ) ^ h) ^ 2 * ((2 * K) ^ τ) ^ 2 * (2 * K) ^ C ≤ (2 * K) ^ (2 * (h : ℝ) + 2 * τ + C) := by
  have h2K0 : 0 < 2 * K := by linarith
  have h5 : ((2 : ℝ) ^ h) ^ 2 ≤ (2 * K) ^ (2 * (h : ℝ)) := by
    calc ((2 : ℝ) ^ h) ^ 2 ≤ ((2 * K) ^ h) ^ 2 := by gcongr; linarith
      _ = _ := by
        rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have h6 : ((2 * K) ^ τ) ^ 2 = (2 * K) ^ (2 * τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
  rw [h6, Real.rpow_add h2K0, Real.rpow_add h2K0]
  gcongr

/-- A crude bound of the form of a level. -/
theorem form_le_crude {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c t : ℝ}
    {W : Level d n S} (hW : IsLevel V c W) (ht : 1 ≤ t) (h1 : opNorm W.A ≤ t)
    (h2 : opNorm W.A⁻¹ ≤ t) (h3 : opNorm W.Km ≤ t) (b : BlockVec d) :
    W.form b ≤ 3 * t ^ 4 * (vecNormSq b.1 + vecNormSq b.2) := by
  have ht0 : 0 ≤ t := by linarith
  have hop : ∀ {X : Mat d}, opNorm X ≤ t → ∀ v, eLen (X *ᵥ v) ≤ t * eLen v := fun hX v =>
    (eLen_mulVec_le _ v).trans (mul_le_mul_of_nonneg_right hX (eLen_nonneg _))
  rw [form_eq_sq hW]
  simp only [vecNormSq_eq_eLen_sq]
  set p := eLen b.1
  set q := eLen b.2
  have hp : 0 ≤ p := eLen_nonneg _
  have hq : 0 ≤ q := eLen_nonneg _
  have e1 : eLen (W.A *ᵥ b.1) ^ 2 / W.U ≤ t ^ 2 * p ^ 2 := by
    refine (div_le_self (sq_nonneg _) hW.one_le).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (eLen_nonneg _) (hop h1 _) 2
  have e2 : eLen (W.A⁻¹ *ᵥ (b.2 - W.Km *ᵥ b.1)) ≤ t * (q + t * p) := by
    refine (hop h2 _).trans (mul_le_mul_of_nonneg_left ?_ ht0)
    have h4 : eLen (b.2 - W.Km *ᵥ b.1) ≤ eLen b.2 + eLen (W.Km *ᵥ b.1) := by
      have h := eLen_add_le b.2 (-1 • (W.Km *ᵥ b.1) : Vec d)
      have e0 : (-1 • (W.Km *ᵥ b.1) : Vec d) = (-1 : ℝ) • (W.Km *ᵥ b.1) := by simp
      rw [e0, eLen_smul, abs_neg, abs_one, one_mul] at h
      rwa [neg_one_smul, ← sub_eq_add_neg] at h
    exact h4.trans (add_le_add le_rfl (hop h3 _))
  have e3 : eLen (W.A⁻¹ *ᵥ (b.2 - W.Km *ᵥ b.1)) ^ 2 ≤ 2 * t ^ 2 * q ^ 2 + 2 * t ^ 4 * p ^ 2 := by
    refine (pow_le_pow_left₀ (eLen_nonneg _) e2 2).trans ?_
    nlinarith [sq_nonneg (t * (q - t * p))]
  have h5 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg p)
  have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg q)
  have h8 : 0 ≤ t ^ 4 * q ^ 2 := by positivity
  nlinarith

/-- Item 5 of C22: smoothness, measurability and the mean prices of the last load. -/
theorem last_mean (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt)
    (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η g Δ : ℝ)
    (m₀ : ℕ) (hd : 3 ≤ d) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hη : 0 < η) (hη1 : η < 1)
    (h1 : 3 * Δ - β * η ≤ 0) (h4 : η < 2 * g) (hG : HasGain d 𝔟 E₀ β e m₀ η g) (N₁ : ℕ)
    (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) (s : WalkConst) (a C₀ δ₁ M : ℝ)
    (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (ha : 0 < a) (hδ₁ : 0 < δ₁) (ρ χ : Vec d → ℝ) (hρ : IsBump ρ)
    (hχ : IsBump χ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ)
      (G : ℕ → Level d n S), IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw → IsFirstList 𝔟 V c η N₁ F G →
      ∀ (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ), F.form b = 1 →
        IsMinimizer V F b u₁ u₂ → ∀ (x₀ : Vec d) (θ : Vec d → ℝ),
        IsCutoff ((F.radius β e E K * F.U ^ (-(3 * Δ))) • F.A) x₀ (m₀ + d + 3) θ →
          (∀ x, ContDiff ℝ ∞ ((listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load none)) ∧
          (∀ y, Measurable fun x => (listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load none y) ∧
          ∀ y, ∀ k ≤ m₀ + d + 1, ∀ J : Fin k → Fin d,
            ∫⁻ x, ENNReal.ofReal ((G N₁).form (coordDeriv ((G N₁).L β e E K) J
              ((listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load none) y)) ∂V.law ≤
              ENNReal.ofReal ((2 * K) ^ C) := by
  obtain ⟨p₂, -, hFB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨CF, -, hFB⟩ := hFB ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 h1 N₁
    c E hc hE
  obtain ⟨Cg, hCg, hG⟩ := hG χ ρ hχ hρ c E hc hE
  set τ : ℝ := d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set h := m₀ + d + 1 with hh
  refine ⟨2 * h + 2 * τ + (1 + Cg), by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ hθ
  have hF := hml.level
  have hU := hF.one_le
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  obtain ⟨hR0, hS0, -, g1, -⟩ := hgeo n S V K hn hK hml.cellEnv F G hF hL N₁ le_rfl
  have hW := hL.level N₁ le_rfl
  have hW0 : 0 < (G N₁).U := by linarith [hW.one_le]
  have hLp : ((G N₁).L β e E K).PosDef := (Level.posDef_A hW).smul hS0
  obtain ⟨hJm, hFm, -⟩ := hFB n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu
  have hload := load_none hFR (by omega : 1 ≤ d) F β e E K N₁ G hρ hχ θ b u₁ u₂ hLp
  have hgs := contDiff_lastField hFR (by omega : 1 ≤ d) F hρ hχ hLp b u₁ u₂
  have hgm := measurable_lastField hFR (by omega : 1 ≤ d) F hρ hχ ((G N₁).L β e E K) hJm hFm
  set f := lastField F ρ χ ((G N₁).L β e E K) b u₁ u₂ with hf
  have hθg : ∀ x, ContDiff ℝ ∞ fun y => θ y • f x y := fun x => hθ.contDiff.smul (hgs x)
  refine ⟨fun x => ?_, fun y => ?_, ?_⟩
  · rw [hload x]; exact (hθg x).const_smul (-1 : ℝ)
  · simp only [hload]
    exact ((hgm y).const_smul (θ y)).const_smul (-1 : ℝ)
  intro y k hk J
  have hgain := hG n S V K hn hK hml.cellEnv F (G N₁) hF hW hL.last hL.last_U b u₁ u₂ hb hu
  have hB : ∀ k ≤ h, ∀ J : Fin k → Fin d, lqNorm 1 (fun x => ENNReal.ofReal
      ((G N₁).form (coordDeriv ((G N₁).L β e E K) J (f x) y))) V.law ≤
        ENNReal.ofReal ((2 * K) ^ (1 + Cg)) := fun k hk J => by
    obtain ⟨q1, q2⟩ := hgain k (by omega) J y
    have hq := gain_quotient (C := Cg) hK hU hL.last_U h4
    rw [lqNorm_one]
    have hm1 : Measurable fun x => ENNReal.ofReal (vecNormSq ((G N₁).A *ᵥ coordDeriv
        ((G N₁).L β e E K) J (kernelMean χ ((G N₁).L β e E K) (minGrad b u₁ u₂ x)) y)) := by
      have e1 : ∀ x, coordDeriv ((G N₁).L β e E K) J
          (kernelMean χ ((G N₁).L β e E K) (minGrad b u₁ u₂ x)) y =
            (coordDeriv ((G N₁).L β e E K) J (f x) y).1 := fun x =>
        coordDeriv_clm _ J (hgs x) (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) y
      simp only [e1]
      have h2 := (measurable_coordDeriv ((G N₁).L β e E K) hgs hgm J y).fst
      have h3 : Continuous fun v : Vec d => vecNormSq ((G N₁).A *ᵥ v) := by
        simp only [vecNormSq, vecDot, mulVec, dotProduct]; fun_prop
      exact (h3.measurable.comp h2).ennreal_ofReal
    calc _ = ∫⁻ x, (ENNReal.ofReal (vecNormSq ((G N₁).A *ᵥ coordDeriv ((G N₁).L β e E K) J
            (kernelMean χ ((G N₁).L β e E K) (minGrad b u₁ u₂ x)) y)) / ENNReal.ofReal (G N₁).U +
          ENNReal.ofReal (vecNormSq ((G N₁).A⁻¹ *ᵥ coordDeriv ((G N₁).L β e E K) J
            (kernelMean χ ((G N₁).L β e E K) fun y =>
              minFlux F ρ b u₁ u₂ x y - (G N₁).Km *ᵥ minGrad b u₁ u₂ x y) y))) ∂V.law := by
          refine lintegral_congr fun x => ?_
          rw [form_lastField hFR (by omega) F hW hρ hχ hLp b u₁ u₂ x J y,
            ENNReal.ofReal_add (div_nonneg (vecNormSq_nonneg _) hW0.le) (vecNormSq_nonneg _),
            ENNReal.ofReal_div_of_pos hW0]
      _ ≤ ENNReal.ofReal ((2 * K) ^ Cg) + ENNReal.ofReal ((2 * K) ^ Cg) := by
          rw [lintegral_add_left (hm1.div_const _)]
          simp only [div_eq_mul_inv]
          rw [lintegral_mul_const _ hm1, ← div_eq_mul_inv]
          refine add_le_add ?_ (q2.trans (ENNReal.ofReal_le_ofReal hq))
          refine (ENNReal.div_le_div_right q1 _).trans ?_
          rw [← ENNReal.ofReal_div_of_pos hW0]
          exact ENNReal.ofReal_le_ofReal hq
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), Real.rpow_add h2K0,
            Real.rpow_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ (2 * K) ^ Cg := by positivity
          nlinarith
  have hmain := lqNorm_form_cutoff_le hW ((G N₁).L β e E K) le_rfl hgs hgm hθ.contDiff
    (t := (2 * K) ^ τ) (fun k hk J => cutoff_deriv_le (by omega) hK hA hR0 (Level.posDef_A hF)
      hθ g1 y hk J) hB hk J
  rw [lqNorm_one] at hmain
  refine (le_of_eq (lintegral_congr fun x => ?_)).trans (hmain.trans ?_)
  · rw [hload x, form_coordDeriv_sign _ _ _ (Or.inr rfl) (hθg x)]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact cutoff_numerics hK

/-- Item 5 of C22: the higher moment of the last load. -/
theorem last_moment (hPM : PotentialMoments.Stmt) (hFR : FieldRegularity.Stmt)
    (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ) (m₀ : ℕ) (hd : 3 ≤ d)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hη : 0 < η) (hη1 : η < 1)
    (h1 : 3 * Δ - β * η ≤ 0) (N₁ : ℕ) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) (s : WalkConst)
    (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (ha : 0 < a) (hδ₁ : 0 < δ₁) : ∃ p₁ : ℝ, 2 < p₁ ∧
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ)
      (G : ℕ → Level d n S), IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw → IsFirstList 𝔟 V c η N₁ F G →
      ∀ (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ), F.form b = 1 →
        IsMinimizer V F b u₁ u₂ → ∀ (x₀ : Vec d) (θ : Vec d → ℝ),
        IsCutoff ((F.radius β e E K * F.U ^ (-(3 * Δ))) • F.A) x₀ (m₀ + d + 3) θ →
        ∀ (y : Vec d), ∀ k ≤ m₀ + d + 1, ∀ J : Fin k → Fin d,
          lqNorm (p₁ / 2) (fun x => ENNReal.ofReal ((G N₁).form (coordDeriv ((G N₁).L β e E K) J
            ((listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load none) y))) V.law ≤
              ENNReal.ofReal ((2 * K * F.U) ^ C) := by
  obtain ⟨p₁, hp₁, hPM⟩ := hPM d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  refine ⟨p₁, hp₁, fun ρ χ hρ hχ => ?_⟩
  obtain ⟨p₂, -, hFB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨CF, -, hFB⟩ := hFB ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 h1 N₁
    c E hc hE
  choose C hC hPM using fun k => hPM ρ χ hρ hχ k A hA
  set τ : ℝ := d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set h := m₀ + d + 1 with hh
  set C' : ℝ := ∑ k ∈ Finset.range (h + 1), C k with hC'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun k _ => hC k
  refine ⟨2 * h + 2 * τ + (3 + 4 * A + C'), by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ hθ y k hk J
  have hF := hml.level
  have hU := hF.one_le
  have h2K : 1 ≤ 2 * K := by linarith
  obtain ⟨hR0, hS0, -, g1, -, -, g5, g6, g7, -⟩ :=
    hgeo n S V K hn hK hml.cellEnv F G hF hL N₁ le_rfl
  have hW := hL.level N₁ le_rfl
  have hS1 : 1 ≤ (G N₁).radius β e E K :=
    (Real.one_le_rpow hW.one_le (by linarith [hβ.half_lt])).trans
      (hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv _ hW).1
  have hLp : ((G N₁).L β e E K).PosDef := (Level.posDef_A hW).smul hS0
  obtain ⟨hJm, hFm, -⟩ := hFB n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu
  have hload := load_none hFR (by omega : 1 ≤ d) F β e E K N₁ G hρ hχ θ b u₁ u₂ hLp
  have hgs := contDiff_lastField hFR (by omega : 1 ≤ d) F hρ hχ hLp b u₁ u₂
  have hgm := measurable_lastField hFR (by omega : 1 ≤ d) F hρ hχ ((G N₁).L β e E K) hJm hFm
  set B := 2 * K * F.U with hBd
  have hKB : 2 * K ≤ B := le_mul_of_one_le_right (by linarith) hU
  have hB2 : 2 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hBA : 1 ≤ B ^ A := Real.one_le_rpow (by linarith) hA
  have hop0 := opNorm_nonneg ((G N₁).L β e E K)⁻¹
  have hL0 := opNorm_nonneg ((G N₁).L β e E K)
  have hAn : opNorm (G N₁).A ≤ B ^ A := by
    have e1 : opNorm ((G N₁).L β e E K) = (G N₁).radius β e E K * opNorm (G N₁).A :=
      CompactK1.opNorm_smul_of_nonneg hS0.le _
    have := le_mul_of_one_le_left (opNorm_nonneg (G N₁).A) hS1
    linarith
  have hcr := fun v => form_le_crude hW hBA hAn (g7.trans (Real.rpow_le_rpow (by linarith) hKB hA))
    g6 v
  have hq : 1 < p₁ / 2 := by linarith
  have hB : ∀ k ≤ h, ∀ J : Fin k → Fin d, lqNorm (p₁ / 2) (fun x => ENNReal.ofReal
      ((G N₁).form (coordDeriv ((G N₁).L β e E K) J
        (lastField F ρ χ ((G N₁).L β e E K) b u₁ u₂ x) y))) V.law ≤
        ENNReal.ofReal (B ^ (3 + 4 * A + C')) := fun k hk J => by
    have hν : vecNormSq (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) : Vec d) = 1 := by
      rw [vecNormSq_eq_eLen_sq, eLen_single, one_pow]
    obtain ⟨q1, q2, -⟩ := hPM k n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu none
      ((G N₁).L β e E K) 0 ((G N₁).L β e E K) (fun N hN => by
        simp only [Option.toFinset_none, insert_empty_eq, Finset.mem_singleton] at hN
        subst hN; exact ⟨hLp, g5⟩) (by simp [IsSkewMat]) (fun _ => rfl)
      (by rw [show opNorm (0 : Mat d) = 0 by simp [opNorm]]; linarith) J y _ hν
    have hCk : B ^ C k ≤ B ^ C' := Real.rpow_le_rpow_of_exponent_le (by linarith)
      (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_range.2 (by omega)))
    have hsq : Measurable fun v : Vec d => ENNReal.ofReal (vecNormSq v) := by
      have : Continuous fun v : Vec d => vecNormSq v := by
        simp only [vecNormSq, vecDot]; fun_prop
      exact this.measurable.ennreal_ofReal
    have hder := measurable_coordDeriv ((G N₁).L β e E K) hgs hgm J y
    have e1 : ∀ x, (coordDeriv ((G N₁).L β e E K) J
        (lastField F ρ χ ((G N₁).L β e E K) b u₁ u₂ x) y).1 =
        coordDeriv ((G N₁).L β e E K) J (kernelMean χ ((G N₁).L β e E K) (minGrad b u₁ u₂ x)) y :=
      fun x => (coordDeriv_clm _ J (hgs x) (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) y).symm
    have e2 : ∀ x, (coordDeriv ((G N₁).L β e E K) J
        (lastField F ρ χ ((G N₁).L β e E K) b u₁ u₂ x) y).2 =
        coordDeriv ((G N₁).L β e E K) J (kernelMean χ ((G N₁).L β e E K)
          (minFlux F ρ b u₁ u₂ x)) y :=
      fun x => (coordDeriv_clm _ J (hgs x) (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) y).symm
    simp only [← e1] at q1
    simp only [← e2] at q2
    calc _ ≤ lqNorm (p₁ / 2) (fun x => ENNReal.ofReal (3 * (B ^ A) ^ 4) *
          (ENNReal.ofReal (vecNormSq (coordDeriv ((G N₁).L β e E K) J
              (lastField F ρ χ ((G N₁).L β e E K) b u₁ u₂ x) y).1) +
            ENNReal.ofReal (vecNormSq (coordDeriv ((G N₁).L β e E K) J
              (lastField F ρ χ ((G N₁).L β e E K) b u₁ u₂ x) y).2))) V.law := by
          refine CompactK2.lqNorm_mono_ae (by linarith) (.of_forall fun x => ?_)
          rw [← ENNReal.ofReal_add (vecNormSq_nonneg _) (vecNormSq_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hcr _)
      _ ≤ ENNReal.ofReal (3 * (B ^ A) ^ 4) *
          (ENNReal.ofReal (B ^ C k) + ENNReal.ofReal (B ^ C k)) := by
          rw [CompactK2.lqNorm_const_mul (by linarith) ENNReal.ofReal_ne_top]
          gcongr
          exact (ENNReal.lintegral_Lp_add_le (hsq.comp hder.fst).aemeasurable
            (hsq.comp hder.snd).aemeasurable hq.le).trans (add_le_add q1 q2)
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h8 : 6 ≤ B ^ (3 : ℝ) := by
            calc (6 : ℝ) ≤ 2 ^ (3 : ℝ) := by norm_num
              _ ≤ _ := Real.rpow_le_rpow (by norm_num) hB2 (by norm_num)
          have h9 : (B ^ A) ^ 4 = B ^ (4 * A) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hB0.le]; congr 1; push_cast; ring
          rw [h9, Real.rpow_add hB0, Real.rpow_add hB0]
          calc 3 * B ^ (4 * A) * (B ^ C k + B ^ C k) = 6 * B ^ (4 * A) * B ^ C k := by ring
            _ ≤ _ := by gcongr
  have hmain := lqNorm_form_cutoff_le hW ((G N₁).L β e E K) hq.le hgs hgm hθ.contDiff
    (t := (2 * K) ^ τ) (fun k hk J => cutoff_deriv_le (by omega) hK hA hR0 (Level.posDef_A hF)
      hθ g1 y hk J) hB hk J
  refine (le_of_eq (congrArg (fun X => lqNorm (p₁ / 2) X V.law) (funext fun x => ?_))).trans
    (hmain.trans ?_)
  · have hθg : ContDiff ℝ ∞ fun y => θ y • lastField F ρ χ ((G N₁).L β e E K) b u₁ u₂ x y :=
      hθ.contDiff.smul (hgs x)
    rw [hload x, form_coordDeriv_sign _ _ _ (Or.inr rfl) hθg]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ((2 : ℝ) ^ h) ^ 2 * ((2 * (B / 2)) ^ τ) ^ 2 *
          (2 * (B / 2)) ^ (3 + 4 * A + C') := by
          rw [mul_div_cancel₀ B two_ne_zero]; gcongr
      _ ≤ (2 * (B / 2)) ^ (2 * (h : ℝ) + 2 * τ + (3 + 4 * A + C')) := by
          rcases hB2.eq_or_lt with h0 | h0
          · linarith
          · exact cutoff_numerics (by linarith)
      _ = _ := by rw [mul_div_cancel₀ B two_ne_zero]

end TrialLoad

end HDHC
