module

public import HDHC.Proofs.Compact.FaceSlope

/-!
# The slope of the terms of the chain

The slope clause of `PotentialPrice` for the fields `B_{i,ς}`, in the mean and in a higher moment.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

theorem inv_add_inv_le {K S R A : ℝ} (hK : 1 < K) (hA : 0 ≤ A) (hR : 0 < R) (hS : 0 < S)
    (h : S ≤ (2 * K) ^ A * R) : (1 / S + 1 / R) ^ 2 ≤ (2 * K) ^ (2 * A + 2) / S ^ 2 := by
  have h2K0 : 0 < 2 * K := by linarith
  have hA1 : 1 ≤ (2 * K) ^ A := Real.one_le_rpow (by linarith) hA
  have h1 : 1 / R ≤ (2 * K) ^ A / S := by
    rw [div_le_div_iff₀ hR hS]; linarith
  have h2 : 1 / S ≤ (2 * K) ^ A / S := by gcongr
  have h3 : 1 / S + 1 / R ≤ 2 * K * (2 * K) ^ A / S := by
    have h4 : 2 * ((2 * K) ^ A / S) ≤ 2 * K * (2 * K) ^ A / S := by
      rw [mul_div_assoc]; gcongr; linarith
    linarith
  calc (1 / S + 1 / R) ^ 2 ≤ (2 * K * (2 * K) ^ A / S) ^ 2 := by gcongr
    _ = _ := by
      rw [div_pow, mul_pow, Real.rpow_add h2K0, mul_comm 2 A, Real.rpow_mul h2K0.le]
      norm_num [mul_comm]

/-- The numbers of item 4: `U^{1 + γ} ≤ R²` up to powers of `2K`. -/
theorem slope_numerics {K U R S CP τ C₁ A δ γ D : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hR : 0 < R)
    (hS : 0 < S) (hA : 0 ≤ A) (hSR : S ≤ (2 * K) ^ A * R)
    (hD : D ^ 2 = (2 * K) ^ C₁ * U ^ δ * U ^ γ * S ^ 2) (hg : U ^ (1 + γ) ≤ R ^ 2) :
    ENNReal.ofReal ((2 * K) ^ CP * (((2 * K) ^ τ) ^ 2 * U * D ^ 2 / R ^ 2 *
        (1 / S + 1 / R) ^ 2)) ≤ lossFactor K U (CP + 2 * τ + C₁ + (2 * A + 2)) δ := by
  have hU0 : 0 < U := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  rw [lossFactor]
  refine ENNReal.ofReal_le_ofReal ?_
  have h6 : ((2 * K) ^ τ) ^ 2 = (2 * K) ^ (2 * τ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
  have h7 : U ^ (1 + γ) / R ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hg
  calc _ ≤ (2 * K) ^ CP * (((2 * K) ^ τ) ^ 2 * U * D ^ 2 / R ^ 2 *
        ((2 * K) ^ (2 * A + 2) / S ^ 2)) := by
        gcongr; exact inv_add_inv_le hK hA hR hS hSR
    _ = (2 * K) ^ CP * (2 * K) ^ (2 * τ) * (2 * K) ^ C₁ * (2 * K) ^ (2 * A + 2) * U ^ δ *
        (U ^ (1 + γ) / R ^ 2) := by
        rw [hD, h6, Real.rpow_add hU0, Real.rpow_one]; field_simp
    _ ≤ (2 * K) ^ CP * (2 * K) ^ (2 * τ) * (2 * K) ^ C₁ * (2 * K) ^ (2 * A + 2) * U ^ δ * 1 := by
        gcongr
    _ = _ := by
        rw [mul_one, Real.rpow_add h2K0 (CP + 2 * τ + C₁), Real.rpow_add h2K0 (CP + 2 * τ),
          Real.rpow_add h2K0 CP]

/-- The numbers of the moment of the slope. -/
theorem slope_moment_numerics {K U R S CP τ C : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hR : 1 ≤ R)
    (hS : 1 ≤ S) (hCP : 0 ≤ CP) (hτ : 0 ≤ τ) :
    ENNReal.ofReal ((2 * K) ^ CP * (((2 * K) ^ τ) ^ 2 * U * (2 * K * U) ^ C / R ^ 2 *
        (1 / S + 1 / R) ^ 2)) ≤ ENNReal.ofReal ((2 * K * U) ^ (CP + 2 * τ + 3 + C)) := by
  have h2K : 1 ≤ 2 * K := by linarith
  have hKB : 2 * K ≤ 2 * K * U := le_mul_of_one_le_right (by linarith) hU
  have hB0 : 0 < 2 * K * U := by linarith
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (2 * K) ^ CP ≤ (2 * K * U) ^ CP := Real.rpow_le_rpow (by linarith) hKB hCP
  have h2 : ((2 * K) ^ τ) ^ 2 ≤ (2 * K * U) ^ (2 * τ) := by
    calc ((2 * K) ^ τ) ^ 2 = (2 * K) ^ (2 * τ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow (by linarith) hKB (by positivity)
  have h3 : U ≤ 2 * K * U := le_mul_of_one_le_left (by linarith) h2K
  have h4 : (1 / S + 1 / R) ^ 2 ≤ (2 * K * U) ^ 2 := by
    have h5 : 1 / S ≤ 1 := div_le_one_of_le₀ hS (by linarith)
    have h6 : 1 / R ≤ 1 := div_le_one_of_le₀ hR (by linarith)
    gcongr; linarith
  calc _ ≤ (2 * K) ^ CP * (((2 * K) ^ τ) ^ 2 * U * (2 * K * U) ^ C * (1 / S + 1 / R) ^ 2) := by
        gcongr
        exact div_le_self (by positivity) (one_le_pow₀ hR)
    _ ≤ (2 * K * U) ^ CP * ((2 * K * U) ^ (2 * τ) * (2 * K * U) * (2 * K * U) ^ C *
        (2 * K * U) ^ 2) := by gcongr
    _ = _ := by
        rw [Real.rpow_add hB0, Real.rpow_add hB0, Real.rpow_add hB0,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring

variable {d n : ℕ} {S : Type*}

/-- The field `φ K ∇θ + σ ∇θ`. -/
noncomputable def termB (φ θ : Vec d → ℝ) (σ : Vec d → Mat d) (K' : Mat d) (y : Vec d) : Vec d :=
  φ y • (K' *ᵥ vecGrad θ y) + σ y *ᵥ vecGrad θ y

/-- `PotentialPrice` for the slope of `B` alone. -/
theorem slope_of_price [MeasurableSpace S] {V : CellEnv d S} {q : ℝ} (hq : 1 ≤ q)
    {a B : Sample d S → Vec d → Vec d} {y v : Vec d} {t : ℝ≥0∞}
    (h : lqNorm q (fun x => ENNReal.ofReal (vecNormSq (fderiv ℝ (a x) y v) +
      vecNormSq (fderiv ℝ (B x) y v))) V.law ≤ t) :
    lqNorm q (fun x => ENNReal.ofReal (vecNormSq (fderiv ℝ (B x) y v))) V.law ≤ t :=
  (CompactK2.lqNorm_mono_ae (by linarith) (.of_forall fun _ => ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (vecNormSq_nonneg _)))).trans h

/-- Item 4 of C22: the slopes of the fields of the chain. -/
theorem chain_slope (hDC : DifferenceCost.Stmt) (hPP : PotentialPrice.Stmt)
    (hPM : PotentialMoments.Stmt) (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt)
    (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase)
    (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (hκ : 2000 ≤ 𝔟.compare)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hm₀ : 2 ≤ m₀) (hη : 0 < η) (hη1 : η < 1)
    (h1 : 6 * Δ < (2 * β - 1) * η) (h3 : β * η ≤ β - 1 / 2) (hCB : CompactBound d 𝔟 E₀ β e m₀) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ : ℕ, N₀ ≤ N₁ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E →
    ∀ (s : WalkConst) (a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < a → 0 < δ₁ →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
      ∀ (i : Fin N₁) (ς : Bool),
        let B := fun x => (listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).termField (some (i, ς))
        (∀ x, ContDiff ℝ ∞ (B x)) ∧ (∀ y, Measurable fun x => B x y) ∧
        ∀ (y : Vec d) (l : Fin d),
          lqNorm 1 (fun x => ENNReal.ofReal
            (vecNormSq (fderiv ℝ (B x) y (Pi.single l 1)))) V.law ≤ lossFactor K F.U C δ ∧
          lqNorm p (fun x => ENNReal.ofReal
            (vecNormSq (fderiv ℝ (B x) y (Pi.single l 1)))) V.law ≤
              ENNReal.ofReal ((2 * K * F.U) ^ C) := by
  obtain ⟨C₂₀, hC₂₀, hDC⟩ := hDC d β e m₀ hd hβ hm₀
  obtain ⟨N₀, hN₀, hexp⟩ := firstMoment_exponents (β := β) (Δ := Δ) hC₂₀ hη h1 h3
  refine ⟨N₀, hN₀, fun N₁ hN₁ c E hc hE s a C₀ δ₁ M cw ha hδ₁ ρ χ hρ hχ δ hδ => ?_⟩
  obtain ⟨e1, e2, -, e4, -⟩ := hexp N₁ hN₁
  obtain ⟨p₁, hp₁, hmom⟩ := term_moments hPM d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨p₂, -, hFB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨CF, -, hFB⟩ := hFB ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨C₁, hC₁, hDC⟩ := hDC 𝔟 E₀ hκ hE₀ hCB N₁ c E (hN₀.trans hN₁) hc hE ρ χ hρ hχ δ hδ
  obtain ⟨CP, hCP, hPP⟩ := hPP d 𝔟 E₀ β e c E (m₀ + d + 1) hd hE₀ hβ hc hE (by omega)
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 e1 N₁
    c E hc hE
  obtain ⟨C, hC, hmom⟩ := hmom ρ χ hρ hχ (m₀ + d + 1) A hA
  set τ : ℝ := d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  refine ⟨p₁ / 2, max (CP + 2 * τ + C₁ + (2 * A + 2)) (CP + 2 * τ + 3 + C), by linarith,
    le_max_of_le_left (by positivity), ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs i ς
  obtain ⟨hn, hK, hml, hT1, hTM, hD, hL, hb, hu, hθ⟩ := hs
  have hF := hml.level
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  obtain ⟨hS1, hS2, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv F hF
  obtain ⟨-, hsq, -, -⟩ := first_radius (by omega : 1 ≤ d) hU e2 hS1 hS2
  have hR1 := (Real.one_le_sqrt.2 hU).trans hsq
  have hRU : F.U ^ (1 + 2 * C₂₀ / N₁) ≤ (F.radius β e E K * F.U ^ (-(3 * Δ))) ^ 2 := by
    calc F.U ^ (1 + 2 * C₂₀ / N₁) ≤ F.U ^ (2 * (β - 3 * Δ)) :=
          Real.rpow_le_rpow_of_exponent_le hU (by linarith)
      _ = (F.U ^ β * F.U ^ (-(3 * Δ))) ^ 2 := by
          rw [← Real.rpow_add hU0, ← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
          congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  set R := F.radius β e E K * F.U ^ (-(3 * Δ)) with hR
  have hi := i.2.le
  have hG := fun (l : ℕ) (hl : l ≤ N₁) => hgeo n S V K hn hK hml.cellEnv F G hF hL l hl
  obtain ⟨hR0, hS0, hSR, g1, g2, g3, g5, g6, g7, -⟩ := hG i hi
  have hZ := hL.level i hi
  have hZ0 : 0 < (G i).U := by linarith [hZ.one_le]
  have hSZ1 : 1 ≤ (G i).radius β e E K :=
    (Real.one_le_rpow hZ.one_le (by linarith [hβ.half_lt])).trans
      (hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv (G i) hZ).1
  have hZU : (G i).U ≤ F.U := (hL.U_le hi).trans
    ((Real.rpow_le_rpow_of_exponent_le hU (by linarith : 1 - η ≤ 1)).trans_eq (Real.rpow_one _))
  obtain ⟨hJm, hFm, -⟩ := hFB n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu
  obtain ⟨t, l, l', hl, hl', -, hT, -⟩ := load_some F β e E K N₁ G ρ χ θ b u₁ u₂ i ς
  have hLp : ∀ l ≤ N₁, ((G l).L β e E K).PosDef := fun l hl =>
    (Level.posDef_A (hL.level l hl)).smul (hG l hl).2.1
  have hφs := contDiff_termPhi hFR (by omega : 1 ≤ d) hρ hχ (hLp l hl) (hLp l' hl') b u₁ u₂
  have hσs := contDiff_termSigma hFR (by omega : 1 ≤ d) F hρ hχ (hLp l hl) (hLp l' hl') (G i).Km
    b u₁ u₂
  have hφm := measurable_termPhi hFR (by omega : 1 ≤ d) hρ hχ ((G l).L β e E K)
    ((G l').L β e E K) hu
  have hσm := measurable_termSigma hFR (by omega : 1 ≤ d) F hρ hχ ((G l).L β e E K)
    ((G l').L β e E K) (G i).Km hJm hFm
  have hbase' := hmom n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu ((G l).L β e E K)
    ((G l').L β e E K) (G i).Km ((G i).L β e E K) (G i).A⁻¹ (hLp l hl) (hLp l' hl')
    (hG l hl).2.2.2.2.2.2.1 (hG l' hl').2.2.2.2.2.2.1 hZ.isMeanMatrix.skew g6
    ((le_add_of_nonneg_right (opNorm_nonneg _)).trans g5) g7 hσs
  have hbase := fun (y ν : Vec d) (hν : vecNormSq ν = 1) =>
    (hDC n S V K hn hK hml.cellEnv F G hF (fun l hl => hL.level l hl) hL.first hL.step hL.last
      b u₁ u₂ θ hb hu y ν hν).1 i ς
  set φ := termPhi χ ((G l).L β e E K) ((G l').L β e E K) b u₁ u₂ with hφd
  set σ := termSigma F ρ χ ((G l).L β e E K) ((G l').L β e E K) (G i).Km b u₁ u₂ with hσd
  have hpot : ∀ x, (minCut F ρ χ θ b u₁ u₂ (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) x).termPot (some (i, ς)) = φ x := fun x => by
    change meanDiff χ (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).inner
      (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).outer (potential b.1 (u₁ x + u₂ x)) = _
    rw [hT]
    rfl
  have hsk : ∀ x, skewPotential χ (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).outer
      (driftField χ (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).inner
      (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
      (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).skew
      (minGrad b u₁ u₂ x) (minFlux F ρ b u₁ u₂ x)) = σ x := fun x => by rw [hT]; rfl
  have hBe : ∀ x, (listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).termField (some (i, ς)) =
      termB (φ x) θ (σ x) (G i).Km := fun x => by
    funext y
    change (minCut F ρ χ θ b u₁ u₂ (fun i : Fin (N₁ + 1) => (G i).L β e E K)
        (fun (i : Fin N₁) _ => (G i).Km) x).termPot (some (i, ς)) y •
        ((chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K) (fun (i : Fin N₁) _ => (G i).Km)
        (some (i, ς))).skew *ᵥ vecGrad θ y) + skewPotential χ (chainTerm
        (fun i : Fin (N₁ + 1) => (G i).L β e E K) (fun (i : Fin N₁) _ => (G i).Km)
        (some (i, ς))).outer (driftField χ (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K)
        (fun (i : Fin N₁) _ => (G i).Km) (some (i, ς))).inner
        (chainTerm (fun i : Fin (N₁ + 1) => (G i).L β e E K) (fun (i : Fin N₁) _ => (G i).Km)
        (some (i, ς))).skew (minGrad b u₁ u₂ x) (minFlux F ρ b u₁ u₂ x)) y *ᵥ vecGrad θ y = _
    rw [hpot, hsk, hT]
    rfl
  simp only [hBe]
  have hgs : ∀ x, ContDiff ℝ ∞ (termLoad (φ x) θ (σ x) (G i).Km) := fun x =>
    contDiff_load _ (hφs x) (hσs x) hθ.contDiff
  refine ⟨fun x => (hgs x).snd, fun y => (measurable_termLoad hφm hσm θ _ y).snd,
    fun y k => ⟨?_, ?_⟩⟩
  · obtain ⟨D, hD0, hD2⟩ := exists_mean_scale (K := K) (U := F.U) (C₁ := C₁) (δ := δ)
      (γ := 2 * C₂₀ / N₁) (S := (G i).radius β e E K) hK hU hS0
    have hconv : ∀ w : ℝ, 0 ≤ w → lossFactor K F.U C₁ δ *
        ENNReal.ofReal (F.U ^ (2 * C₂₀ / N₁) * F.U * w * (G i).radius β e E K ^ 2) =
          ENNReal.ofReal (F.U * w * D ^ 2) := fun w hw => by
      rw [lossFactor, ← ENNReal.ofReal_mul (by positivity), hD2]
      congr 1; ring
    have hmain := (hPP n S V K hn hK hml.cellEnv (G i) hZ 1 F.U D ((2 * K) ^ τ) R R
      ((G i).radius β e E K) θ φ σ le_rfl hZU hD0 (by positivity) hR0 hR0 le_rfl hθ.contDiff
      hφm hσm hφs hσs
      (fun y ν hν k hk J => by
        obtain ⟨q1, q2⟩ := hbase y ν hν k (by omega) J
        rw [lqNorm_one, lqNorm_one]
        constructor
        · have h5 := hconv 1 zero_le_one
          rw [mul_one, mul_one] at h5
          rw [← h5]
          refine (le_of_eq (lintegral_congr fun x => ?_)).trans q1
          rw [← hpot x]
          rfl
        · have h5 := hconv ((G i).U)⁻¹ (by positivity)
          have e5 : F.U ^ (2 * C₂₀ / N₁) * F.U * (G i).U⁻¹ =
              F.U ^ (2 * C₂₀ / N₁) * F.U / (G i).U := (div_eq_mul_inv _ _).symm
          rw [div_eq_mul_inv F.U, ← h5, e5]
          refine (le_of_eq (lintegral_congr fun x => ?_)).trans q2
          rw [← hsk x]
          rfl)
      (fun y k hk J => cutoff_bounds (by omega) hK hA hR0 (Level.posDef_A hF) hθ g1 g2 g3 y hk J)
      y).2 k
    exact (slope_of_price le_rfl hmain).trans ((slope_numerics hK hU hR0 hS0 hA hSR hD2 hRU).trans
      (lossFactor_mono hK hU0.le (le_max_left _ _)))
  · have hB0 : 0 < 2 * K * F.U := by positivity
    have hD2 : √((2 * K * F.U) ^ C) ^ 2 = (2 * K * F.U) ^ C := Real.sq_sqrt (by positivity)
    have hD20 : 0 ≤ (2 * K * F.U) ^ C := by positivity
    have hmain := (hPP n S V K hn hK hml.cellEnv (G i) hZ (p₁ / 2) F.U √((2 * K * F.U) ^ C)
      ((2 * K) ^ τ) R R ((G i).radius β e E K) θ φ σ (by linarith) hZU
      (Real.sqrt_pos.2 (by positivity)) (by positivity) hR0 hR0 le_rfl hθ.contDiff hφm hσm hφs hσs
      (fun y ν hν k hk J => by
        obtain ⟨q1, q2⟩ := hbase' y ν hν k hk J
        rw [hD2]
        exact ⟨q1.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hD20 hU)),
          q2.trans (ENNReal.ofReal_le_ofReal
            (le_mul_of_one_le_left hD20 ((one_le_div hZ0).2 hZU)))⟩)
      (fun y k hk J => cutoff_bounds (by omega) hK hA hR0 (Level.posDef_A hF) hθ g1 g2 g3 y hk J)
      y).2 k
    rw [hD2] at hmain
    exact (slope_of_price (by linarith) hmain).trans
      ((slope_moment_numerics hK hU hR1 hSZ1 hCP hτ0).trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le (by linarith) hU)
          (le_max_right _ _))))

end TrialLoad

end HDHC
