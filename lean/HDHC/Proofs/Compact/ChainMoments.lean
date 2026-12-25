module

public import HDHC.Proofs.Compact.ChainBounds

/-!
# The loads of the chain: the higher moment

The moment hypothesis of `RandomLoads` for the loads of the chain, from `PotentialMoments` and
`PotentialPrice`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

/-- The matrix `A⁻¹ σ A⁻¹` applied to a unit vector, by `σ` applied to another unit vector. -/
theorem conj_bound {X : Mat d} {t : ℝ} (ht : 0 ≤ t) (hX : opNorm X ≤ t) (Λ : Mat d)
    {ν : Vec d} (hν : vecNormSq ν = 1) : ∃ ν' : Vec d, vecNormSq ν' = 1 ∧
      ∀ σ : Vec d → Mat d, (∀ i j, ContDiff ℝ ∞ fun y => σ y i j) → ∀ (k : ℕ) (J : Fin k → Fin d)
        (y : Vec d), vecNormSq (coordDeriv Λ J (fun y' => (X * σ y' * X) *ᵥ ν) y) ≤
          t ^ 4 * vecNormSq (coordDeriv Λ J (fun y' => σ y' *ᵥ ν') y) := by
  have hν1 : eLen ν = 1 := by
    have h := vecNormSq_eq_eLen_sq ν
    rw [hν] at h
    nlinarith [eLen_nonneg ν]
  set v := X *ᵥ ν with hv
  set r := eLen v with hr
  have hr0 : 0 ≤ r := eLen_nonneg _
  have hrt : r ≤ t := by
    have h := eLen_mulVec_le X ν
    rw [hν1, mul_one] at h
    exact h.trans hX
  obtain ⟨ν', hν', hvν⟩ : ∃ ν' : Vec d, vecNormSq ν' = 1 ∧ v = r • ν' := by
    by_cases h0 : r = 0
    · refine ⟨ν, hν, ?_⟩
      rw [h0, zero_smul]
      refine vecNormSq_eq_zero.1 ?_
      rw [vecNormSq_eq_eLen_sq, ← hr, h0]; norm_num
    · refine ⟨r⁻¹ • v, ?_, by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
      rw [vecNormSq_eq_eLen_sq, eLen_smul, ← hr, abs_of_nonneg (inv_nonneg.2 hr0),
        inv_mul_cancel₀ h0, one_pow]
  refine ⟨ν', hν', fun σ hσ k J y => ?_⟩
  let T : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.toLin' (r • X))
  have hs : ContDiff ℝ ∞ fun y' => σ y' *ᵥ ν' := contDiff_pi.2 fun i => by
    simp only [mulVec, dotProduct]
    exact ContDiff.sum fun j _ => (hσ i j).mul contDiff_const
  have h1 : (fun y' => (X * σ y' * X) *ᵥ ν) = fun y' => T (σ y' *ᵥ ν') := by
    funext y'
    change _ = (r • X) *ᵥ (σ y' *ᵥ ν')
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hv, hvν, mulVec_smul, mulVec_smul, smul_mulVec]
  rw [h1, coordDeriv_clm Λ J hs T y]
  set w := coordDeriv Λ J (fun y' => σ y' *ᵥ ν') y
  have h2 : eLen (T w) ≤ t ^ 2 * eLen w := by
    change eLen ((r • X) *ᵥ w) ≤ _
    rw [smul_mulVec, eLen_smul, abs_of_nonneg hr0]
    calc r * eLen (X *ᵥ w) ≤ t * (t * eLen w) := by
          refine mul_le_mul hrt ((eLen_mulVec_le X w).trans ?_) (eLen_nonneg _) ht
          exact mul_le_mul_of_nonneg_right hX (eLen_nonneg _)
      _ = _ := by ring
  rw [vecNormSq_eq_eLen_sq, vecNormSq_eq_eLen_sq]
  calc _ ≤ (t ^ 2 * eLen w) ^ 2 := pow_le_pow_left₀ (eLen_nonneg _) h2 2
    _ = _ := by ring

/-- The moments of `φ` and `σ` in the form that `PotentialPrice` takes. -/
theorem term_moments (hPM : PotentialMoments.Stmt) (d : ℕ) (𝔟 : CompactBase) (s : WalkConst)
    (c a C₀ δ₁ M : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (hd : 3 ≤ d) (hc : 1 ≤ c) (ha : 0 < a)
    (hδ₁ : 0 < δ₁) : ∃ p₁ : ℝ, 2 < p₁ ∧ ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ (h : ℕ) (A : ℝ),
    0 ≤ A → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ → ∀ (L L' K' Λ X : Mat d),
        L.PosDef → L'.PosDef → opNorm L + opNorm L⁻¹ ≤ (2 * K * F.U) ^ A →
        opNorm L' + opNorm L'⁻¹ ≤ (2 * K * F.U) ^ A → IsSkewMat K' →
        opNorm K' ≤ (2 * K * F.U) ^ A → opNorm Λ ≤ (2 * K * F.U) ^ A → opNorm X ≤ (2 * K) ^ A →
        (∀ x i j, ContDiff ℝ ∞ fun y => termSigma F ρ χ L L' K' b u₁ u₂ x y i j) →
        ∀ (y ν : Vec d), vecNormSq ν = 1 → ∀ k ≤ h, ∀ J : Fin k → Fin d,
          lqNorm (p₁ / 2) (fun x => ENNReal.ofReal
              (coordDeriv Λ J (termPhi χ L L' b u₁ u₂ x) y ^ 2)) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ C) ∧
          lqNorm (p₁ / 2) (fun x => ENNReal.ofReal (vecNormSq (coordDeriv Λ J
              (fun y' => (X * termSigma F ρ χ L L' K' b u₁ u₂ x y' * X) *ᵥ ν) y))) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ C) := by
  obtain ⟨p₁, hp₁, hPM⟩ := hPM d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  refine ⟨p₁, hp₁, fun ρ χ hρ hχ h A hA => ?_⟩
  choose C hC hPM using fun k => hPM ρ χ hρ hχ k (A + 1) (by linarith)
  set C' : ℝ := ∑ k ∈ Finset.range (h + 1), C k with hC'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun k _ => hC k
  refine ⟨C' + 4 * A, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu L L' K' Λ X hL hL' hLn hLn' hK'
    hKn hΛ hX hσ y ν hν k hk J
  have hU := hml.level.one_le
  have h2K : 1 ≤ 2 * K := by linarith
  set B := 2 * K * F.U with hB
  have hKB : 2 * K ≤ B := le_mul_of_one_le_right (by linarith) hU
  have hB2 : 2 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hdbl : 2 * B ^ A ≤ B ^ (A + 1) := by
    rw [Real.rpow_add_one hB0.ne', mul_comm]; gcongr
  have hBA : 0 ≤ B ^ A := by positivity
  have hCk : B ^ C k ≤ B ^ C' := Real.rpow_le_rpow_of_exponent_le (by linarith)
    (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_range.2 (by omega)))
  obtain ⟨ν', hν', hconj⟩ := conj_bound (Real.rpow_nonneg (by linarith) A) hX Λ hν
  obtain ⟨-, -, r1, r2⟩ := hPM k n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu (some L) L'
    K' Λ (fun N hN => by
      simp only [Option.toFinset_some, Finset.mem_insert, Finset.mem_singleton] at hN
      rcases hN with rfl | rfl
      · exact ⟨hL', hLn'.trans (by linarith)⟩
      · exact ⟨hL, hLn.trans (by linarith)⟩) hK' (by simp) (by linarith) J y ν' hν'
  have hq : 0 < p₁ / 2 := by linarith
  constructor
  · refine (r1 (Or.inl (by simp))).trans (ENNReal.ofReal_le_ofReal (hCk.trans ?_))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · have h4 : (((2 * K) ^ A) ^ 4 : ℝ) ≤ B ^ (4 * A) := by
      calc (((2 * K) ^ A) ^ 4 : ℝ) = (2 * K) ^ (4 * A) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow (by linarith) hKB (by positivity)
    calc _ ≤ lqNorm (p₁ / 2) (fun x => ENNReal.ofReal (((2 * K) ^ A) ^ 4) *
          ENNReal.ofReal (vecNormSq (coordDeriv Λ J
            (fun y' => termSigma F ρ χ L L' K' b u₁ u₂ x y' *ᵥ ν') y))) V.law := by
          refine CompactK2.lqNorm_mono_ae hq.le (.of_forall fun x => ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hconj _ (hσ x) k J y)
      _ = _ := CompactK2.lqNorm_const_mul hq ENNReal.ofReal_ne_top _
      _ ≤ ENNReal.ofReal (((2 * K) ^ A) ^ 4) * ENNReal.ofReal (B ^ C k) := by gcongr; exact r2
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), add_comm C', Real.rpow_add hB0]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul h4 hCk (by positivity) (by positivity))

/-- The numbers of the moment. -/
theorem moment_numerics {K U Z R CP τ C : ℝ} (hK : 1 < K) (hU : 1 ≤ U) (hZ : 1 ≤ Z) (hR : 1 ≤ R)
    (hCP : 0 ≤ CP) (hτ : 0 ≤ τ) :
    ENNReal.ofReal ((2 * K) ^ CP * (((2 * K) ^ τ) ^ 2 * (U / Z) * (2 * K * U) ^ C / R ^ 2)) ≤
      ENNReal.ofReal ((2 * K * U) ^ (CP + 2 * τ + 1 + C)) := by
  have h2K : 1 ≤ 2 * K := by linarith
  have hKB : 2 * K ≤ 2 * K * U := le_mul_of_one_le_right (by linarith) hU
  have hB0 : 0 < 2 * K * U := by linarith
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (2 * K) ^ CP ≤ (2 * K * U) ^ CP := Real.rpow_le_rpow (by linarith) hKB hCP
  have h2 : ((2 * K) ^ τ) ^ 2 ≤ (2 * K * U) ^ (2 * τ) := by
    calc ((2 * K) ^ τ) ^ 2 = (2 * K) ^ (2 * τ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring
      _ ≤ _ := Real.rpow_le_rpow (by linarith) hKB (by positivity)
  have h3 : U / Z ≤ 2 * K * U := (div_le_self (by linarith) hZ).trans
    (le_mul_of_one_le_left (by linarith) h2K)
  calc _ ≤ (2 * K) ^ CP * (((2 * K) ^ τ) ^ 2 * (U / Z) * (2 * K * U) ^ C) := by
        gcongr
        exact div_le_self (by positivity) (one_le_pow₀ hR)
    _ ≤ (2 * K * U) ^ CP * ((2 * K * U) ^ (2 * τ) * (2 * K * U) * (2 * K * U) ^ C) := by gcongr
    _ = _ := by
        rw [Real.rpow_add hB0, Real.rpow_add hB0, Real.rpow_add hB0, Real.rpow_one]; ring

/-- Item 3 of C22: the higher moment of the derivatives of the loads of the chain. -/
theorem chain_moment (hPM : PotentialMoments.Stmt) (hPP : PotentialPrice.Stmt)
    (hFR : FieldRegularity.Stmt) (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt)
    (hcomp : MeanComparison.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η Δ : ℝ)
    (m₀ : ℕ) (hd : 3 ≤ d) (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e)
    (hη : 0 < η) (hη1 : η < 1) (h1 : 3 * Δ - β * η ≤ 0) (h2 : 1 / 2 ≤ β - 3 * Δ) (N₁ : ℕ)
    (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) (s : WalkConst) (a C₀ δ₁ M : ℝ)
    (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (ha : 0 < a) (hδ₁ : 0 < δ₁) : ∃ p₁ : ℝ, 2 < p₁ ∧
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ)
      (G : ℕ → Level d n S), IsMassLevel 𝔟 s K c V F m κ₀ → 1 ≤ T₀ → T₀ ≤ (2 * K * F.U) ^ M →
      HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw → IsFirstList 𝔟 V c η N₁ F G →
      ∀ (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ), F.form b = 1 →
        IsMinimizer V F b u₁ u₂ → ∀ (x₀ : Vec d) (θ : Vec d → ℝ),
        IsCutoff ((F.radius β e E K * F.U ^ (-(3 * Δ))) • F.A) x₀ (m₀ + d + 3) θ →
        ∀ (i : Fin N₁) (ς : Bool) (y : Vec d), ∀ k ≤ m₀ + d + 1, ∀ J : Fin k → Fin d,
          lqNorm (p₁ / 2) (fun x => ENNReal.ofReal ((G i).form (coordDeriv ((G i).L β e E K) J
            ((listCut F β e E K N₁ G ρ χ θ b u₁ u₂ x).load (some (i, ς))) y))) V.law ≤
              ENNReal.ofReal ((2 * K * F.U) ^ C) := by
  obtain ⟨p₁, hp₁, hmom⟩ := term_moments hPM d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  refine ⟨p₁, hp₁, fun ρ χ hρ hχ => ?_⟩
  obtain ⟨p₂, -, hFB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨CF, -, hFB⟩ := hFB ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨CP, hCP, hPP⟩ := hPP d 𝔟 E₀ β e c E (m₀ + d + 1) hd hE₀ hβ hc hE (by omega)
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 h1 N₁
    c E hc hE
  obtain ⟨C, hC, hmom⟩ := hmom ρ χ hρ hχ (m₀ + d + 1) A hA
  set τ : ℝ := d + (d + A) * ((m₀ + d + 3 : ℕ) : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  refine ⟨CP + 2 * τ + 1 + C, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ T₀ G hml hT1 hTM hD hL b u₁ u₂ hb hu x₀ θ hθ i ς
  have hF := hml.level
  have hU := hF.one_le
  have h2K : 1 ≤ 2 * K := by linarith
  obtain ⟨hS1, hS2, -⟩ := hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv F hF
  obtain ⟨-, hsq, -, -⟩ := first_radius (by omega : 1 ≤ d) hU h2 hS1 hS2
  have hR1 := (Real.one_le_sqrt.2 hU).trans hsq
  set R := F.radius β e E K * F.U ^ (-(3 * Δ)) with hR
  have hG := fun (l : ℕ) (hl : l ≤ N₁) => hgeo n S V K hn hK hml.cellEnv F G hF hL l hl
  obtain ⟨hR0, hS0, -, g1, g2, g3, g5, g6, g7, -⟩ := hG i i.2.le
  have hZ := hL.level i i.2.le
  have hZU : (G i).U ≤ F.U := (hL.U_le i.2.le).trans
    ((Real.rpow_le_rpow_of_exponent_le hU (by linarith : 1 - η ≤ 1)).trans_eq (Real.rpow_one _))
  obtain ⟨hJm, hFm, -⟩ := hFB n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu
  obtain ⟨t, l, l', hl, hl', ht, -, hload⟩ := load_some F β e E K N₁ G ρ χ θ b u₁ u₂ i ς
  have hLp : ∀ l ≤ N₁, ((G l).L β e E K).PosDef := fun l hl =>
    (Level.posDef_A (hL.level l hl)).smul (hG l hl).2.1
  have hφs := contDiff_termPhi hFR (by omega : 1 ≤ d) hρ hχ (hLp l hl) (hLp l' hl') b u₁ u₂
  have hσs := contDiff_termSigma hFR (by omega : 1 ≤ d) F hρ hχ (hLp l hl) (hLp l' hl') (G i).Km
    b u₁ u₂
  have hφm := measurable_termPhi hFR (by omega : 1 ≤ d) hρ hχ ((G l).L β e E K)
    ((G l').L β e E K) hu
  have hσm := measurable_termSigma hFR (by omega : 1 ≤ d) F hρ hχ ((G l).L β e E K)
    ((G l').L β e E K) (G i).Km hJm hFm
  have hbase := hmom n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu ((G l).L β e E K)
    ((G l').L β e E K) (G i).Km ((G i).L β e E K) (G i).A⁻¹ (hLp l hl) (hLp l' hl')
    (hG l hl).2.2.2.2.2.2.1 (hG l' hl').2.2.2.2.2.2.1 hZ.isMeanMatrix.skew g6
    ((le_add_of_nonneg_right (opNorm_nonneg _)).trans g5) g7 hσs
  set φ := termPhi χ ((G l).L β e E K) ((G l').L β e E K) b u₁ u₂ with hφd
  set σ := termSigma F ρ χ ((G l).L β e E K) ((G l').L β e E K) (G i).Km b u₁ u₂ with hσd
  have hgs : ∀ x, ContDiff ℝ ∞ (termLoad (φ x) θ (σ x) (G i).Km) := fun x =>
    contDiff_load _ (hφs x) (hσs x) hθ.contDiff
  have hB0 : 0 < 2 * K * F.U := by positivity
  set D := √((2 * K * F.U) ^ C) with hDd
  have hD2 : D ^ 2 = (2 * K * F.U) ^ C := Real.sq_sqrt (by positivity)
  have hD20 : 0 ≤ D ^ 2 := sq_nonneg _
  intro y k hk J
  have hmain := (hPP n S V K hn hK hml.cellEnv (G i) hZ (p₁ / 2) F.U D ((2 * K) ^ τ) R R
    ((G i).radius β e E K) θ φ σ (by linarith) hZU (Real.sqrt_pos.2 (by positivity))
    (by positivity) hR0 hR0 le_rfl hθ.contDiff hφm hσm hφs hσs
    (fun y ν hν k hk J => by
      obtain ⟨q1, q2⟩ := hbase y ν hν k hk J
      refine ⟨q1.trans (ENNReal.ofReal_le_ofReal ?_), q2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · rw [← hD2]; exact le_mul_of_one_le_left hD20 hU
      · rw [← hD2]
        exact le_mul_of_one_le_left hD20 ((one_le_div (by linarith [hZ.one_le])).2 hZU))
    (fun y k hk J => cutoff_bounds (by omega) hK hA hR0 (Level.posDef_A hF) hθ g1 g2 g3 y hk J)
    y).1 k hk J
  rw [hD2] at hmain
  refine (le_of_eq (congrArg (fun X => lqNorm (p₁ / 2) X V.law) (funext fun x => ?_))).trans
    (hmain.trans (moment_numerics hK hU hZ.one_le hR1 hCP hτ0))
  rw [hload x, form_coordDeriv_sign _ _ _ ht (hgs x)]
  rfl

end TrialLoad

end HDHC
