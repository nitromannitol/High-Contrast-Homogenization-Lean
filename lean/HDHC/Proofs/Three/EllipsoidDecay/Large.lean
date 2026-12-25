module

public import HDHC.Statements.Compact.StationaryOscillation
public import HDHC.Statements.Three.MassTestVariance
public import HDHC.Proofs.Walk.IterationLimit
public import HDHC.Proofs.Walk.MassVariance
public import HDHC.Proofs.Three.EllipsoidDecay.Oscillation
public import HDHC.Proofs.Three.EllipsoidDecay.Choice
public import HDHC.Proofs.Three.EllipsoidDecay.Data

/-!
# The first time for large `U`

Helpers for `EllipsoidDecay.Stmt` (Proposition `th:first`, the case `U ≥ (2K)^C`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.EllDecay

open W9

/-- DEC for the levels with `U ≥ (2K)^{C_s}`. -/
theorem exists_large (hosc : StationaryOscillation.Stmt) (hvar : MassTestVariance.Stmt)
    (hfd : FirstDecay.Stmt) (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ)
    (c E M : ℝ) (hstd : IsStandard d 𝔟 E₀ β e m₀ c E M) (s : WalkConst) (κ a : ℝ) (hκ0 : 0 < κ)
    (ha0 : 0 < a) (ha1 : a < min 1 (((d : ℝ) - 2) / 2)) :
    ∃ (Cs C₀ δ₁ : ℝ) (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ → (2 * K) ^ Cs ≤ F.U → ∀ T₀ : ℝ,
      F.U * F.radius β e E K ^ 2 * F.U ^ κ ≤ T₀ →
      T₀ ≤ 2 * (F.U * F.radius β e E K ^ 2 * F.U ^ κ) →
        HasDecay (F.walkEnv V m κ₀) K F.U T₀ a C₀ δ₁ cw := by
  have hd : 3 ≤ d := hstd.three_le
  have hd1 : 1 ≤ d := by omega
  have hβ := hstd.shape.half_lt
  have he4 := hstd.shape.quarter_le
  have he2 := hstd.shape.le_half
  have he0 : 0 ≤ e := by linarith
  have hE0 : 0 ≤ E := (hstd.threshold.nonneg e c).trans hstd.radius
  obtain ⟨τ, N, σ, hτ0, hN0, hboot, haN, hσ0, hσ1, hstep⟩ := exists_exponents d hd a ha0 ha1
  have hσN1 : σ N < 1 := hboot.lt_one
  have hσN0 : 0 < σ N := ha0.trans haN
  obtain ⟨κg, hκg, hgap⟩ := exists_level_gap hfd d hd s
  obtain ⟨cit, hlim⟩ := IterationLimit.proof d s hd1
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * (E + κg) + 2 * (β + e) + κ + 2 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨δ, hδ0, hδτ, hbδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ τ ∧ b * δ ≤ κ / 16 := by
    refine ⟨min (τ / 2) (κ / (16 * b)),
      lt_min (by linarith) (div_pos hκ0 (by linarith)), ?_, ?_⟩
    · have := min_le_left (τ / 2) (κ / (16 * b))
      linarith
    · have h1 := min_le_right (τ / 2) (κ / (16 * b))
      rw [le_div_iff₀ (by linarith)] at h1
      linarith
  obtain ⟨P, hP1, hP, hPκ, hPb⟩ : ∃ P : ℝ, 1 ≤ P ∧ 2 * κg + 8 ≤ P ∧ 0 < P ∧
      3 / 2 ≤ (P - b) * δ := by
    have h2δ : 0 ≤ 2 / δ := div_nonneg zero_le_two hδ0.le
    refine ⟨b + 2 / δ + 2 * κg + 8, by linarith, by linarith, by linarith, ?_⟩
    have h1 : 2 / δ * δ = 2 := div_mul_cancel₀ _ hδ0.ne'
    have h3 := mul_le_mul_of_nonneg_right
      (show 2 / δ ≤ b + 2 / δ + 2 * κg + 8 - b by linarith) hδ0.le
    linarith
  obtain ⟨δ', hδ'0, hPδ⟩ : ∃ δ' : ℝ, 0 < δ' ∧ P * δ' ≤ κ / 16 := by
    refine ⟨κ / (16 * P), div_pos hκ0 (by linarith), le_of_eq ?_⟩
    field_simp
  obtain ⟨cv, hMV⟩ := MassVariance.proof d s (κg + 4) hd1 δ hδ0
  have haff := AffineEnvironment.proof
  obtain ⟨ca, cq, haff⟩ := haff d s hd1
  obtain ⟨Mo, hMo5, hMo8⟩ : ∃ Mo : ℝ, 5 ≤ Mo ∧ cq 2 + ca + 8 ≤ Mo :=
    ⟨max 5 (cq 2 + ca + 8), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨cso, hcso0, hosc⟩ := hosc d 𝔟 E₀ β e m₀ hd hstd.compare hstd.threshold hstd.shape
    hstd.two_le hstd.compact c E hstd.one_le_class hstd.radius s 0 0 Mo δ le_rfl
    (by linarith) hδ0
  have hstdP : IsStandard d 𝔟 E₀ β e m₀ c E P := { hstd with one_le_range := hP1 }
  obtain ⟨cT, -, hTV⟩ := hvar d 𝔟 E₀ β e m₀ c E P hstdP s δ' hδ'0
  obtain ⟨cm, hcm0, hOS⟩ := spread_le_of_oscBound d s ca (cq 2) hd1
  obtain ⟨C, hCo, hCs, hCl⟩ : ∃ C : ℝ, cso + cm + ca + (8 + 4 * d) + b * δ + 2 ≤ C ∧
      cT + P * δ' + 16 * ballConst d ≤ C ∧ cv + κg * d + b * δ + 16 * ballConst d ≤ C :=
    ⟨max (cso + cm + ca + (8 + 4 * d) + b * δ + 2) (max (cT + P * δ' + 16 * ballConst d)
      (cv + κg * d + b * δ + 16 * ballConst d)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨C₁, hC₁⟩ := exists_boot_threshold N σ hN0 hσN0 hσN1 C κ hκ0
  obtain ⟨cw, c₄, hlim⟩ := hlim N σ hboot b hb1
  obtain ⟨C₀, h2C, hcit, hc4⟩ : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ cit ≤ C₀ ∧ c₄ ≤ C₀ :=
    ⟨max 2 (max cit c₄), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨max C₁ (κg + d), C₀, σ N / (16 - σ N), cw, div_pos hσN0 (by linarith),
    (div_le_one (by linarith)).2 (by linarith), ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hm hUC T₀ hT hT'
  have hK1 : 1 ≤ K := hK.le
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hF := hm.level
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  obtain ⟨hRβ, -, -⟩ := hstd.threshold.one_level β e c E hstd.shape hstd.one_le_class
    hstd.radius n S V K hn hK hm.cellEnv F hF
  obtain ⟨R, hR⟩ : ∃ R, F.radius β e E K = R := ⟨_, rfl⟩
  rw [hR] at hRβ hT hT'
  have hR1 : 1 ≤ R := (Real.one_le_rpow hU (by linarith)).trans hRβ
  have hR0 : 0 < R := by linarith
  have hUR : F.U ≤ R ^ 2 := by
    have h1 : F.U ^ (1 / 2 : ℝ) ≤ R :=
      (Real.rpow_le_rpow_of_exponent_le hU hβ.le).trans hRβ
    have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hU0.le _) h1 2
    rwa [← Real.rpow_mul_natCast hU0.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one] at h2
  have hlow := fun v => (hgap 𝔟 c n S V K F m κ₀ hK hm v).1
  have hup := fun v => (hgap 𝔟 c n S V K F m κ₀ hK hm v).2
  have hRup : R ≤ (2 * K) ^ (E + κg) * F.U ^ (β + e) :=
    hR ▸ radius_le_of_gap hF hd1 hK hκg hlow he0 (by linarith)
  have hTb : T₀ ≤ (2 * K) ^ b * F.U ^ b :=
    time_le hb hK hU hR0.le hRup hT' (by linarith) (by linarith) hκ0.le
  have hUT : F.U ≤ T₀ := by
    refine le_trans ?_ hT
    have h1 : 1 ≤ F.U ^ κ := Real.one_le_rpow hU hκ0.le
    exact (le_mul_of_one_le_right hU0.le (one_le_pow₀ hR1)).trans
      (le_mul_of_one_le_right (mul_nonneg hU0.le (sq_nonneg _)) h1)
  have hT1 : 1 ≤ T₀ := hU.trans hUT
  have hUg : (2 * K) ^ (κg + d) ≤ F.U :=
    (Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_right _ _)).trans hUC
  have hsm := hC₁ K F.U hK ((Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)).trans hUC)
  have key : ∀ side : Bool, ∀ p, ∃ u, IsDecayVoltage (F.sideEnv V m κ₀ side) K F.U T₀ a C₀
      (σ N / (16 - σ N)) cw p u := by
    intro side p
    have hWlaw : (F.sideEnv V m κ₀ side).law = V.law := by cases side <;> rfl
    have hWm : (F.sideEnv V m κ₀ side).mass = m := by cases side <;> rfl
    have hE : (F.sideEnv V m κ₀ side).IsEnvironment s K F.U := by
      cases side
      · exact hm.environment
      · exact (EnvironmentTranspose.proof d n s S _ K F.U hm.environment).1
    have hadm : (F.sideEnv V m κ₀ side).HasAdmissibleMass s F.U := by
      cases side
      · exact hm.admissible
      · exact (EnvironmentTranspose.proof d n s S _ K F.U hm.environment).2 hm.admissible
    have hmem : F.sideEnv V m κ₀ side ∈
        ({F.walkEnv V m κ₀, (F.walkEnv V m κ₀).transpose} : Set (WalkEnv d n S)) := by
      cases side
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hTVs := fun t h1 h2 r lo hi h3 h4 =>
      hTV n S V K hn hK F m κ₀ hm t h1 h2 r lo hi h3 h4 side p
    generalize F.sideEnv V m κ₀ side = W at hWlaw hWm hE hadm hmem hTVs ⊢
    have haffT := fun t (ht : 1 ≤ t) => haff n S W K F.U hK1 hU hE p t ht
    have hen := EnergyIdentity.proof d s hd1 n S W K F.U hK1 hU hE p T₀ hT1
    have hf : MassiveFacts W p K F.U ca (cq 2) :=
      { meas := fun t ht => (haffT t ht).1
        stat := fun t ht => (haffT t ht).2.1
        diff := fun t ht => (haffT t ht).2.2.1
        bdd := fun t ht => (haffT t ht).2.2.2.1
        slope := fun t ht => (haffT t ht).2.2.2.2.2.2.2.1
        moment := fun t ht => (haffT t ht).2.2.2.2.2.2.2.2 2 one_le_two
        equation := fun t ht =>
          (EnergyIdentity.proof d s hd1 n S W K F.U hK1 hU hE p t ht).2.2.2.2.2.2 }
    have hOB : OscBound W K F.U R F.A cso δ Mo := by
      intro t hUt hRt v f q 𝓔 hv hf' hvs hfs heq hD hbig r hRr hrM z hz
      rw [hWm] at heq hbig ⊢
      have h := hosc n S V K hn hK F F m κ₀ t hm hF (show IsChainBelow V 𝔟.compare c 0 F F
        from rfl) hUt (by rw [neg_zero, Real.rpow_zero, one_mul, hR]; exact hRt) W hmem v f q 𝓔
        hv hf' (hWlaw ▸ hvs) (hWlaw ▸ hfs) (hWlaw ▸ heq) hD (hWlaw ▸ hbig) r (hR.symm ▸ hRr)
        hrM z hz
      rw [← hWlaw] at h
      exact h.2
    have hUT2 : F.U * R ^ 2 ≤ T₀ :=
      (le_mul_of_one_le_right (mul_nonneg hU0.le (sq_nonneg _))
        (Real.one_le_rpow hU hκ0.le)).trans hT
    obtain ⟨π, O, Ξ, η, hI⟩ := exists_iterationData hF W p (K := K) (R := R) (T₀ := T₀) (κ := κ)
      (κg := κg) (τ := τ) (δ := δ) (δ' := δ') (b := b) (P := P)
      (cO := cso + cm + ca + (8 + 4 * d)) (cv := cv) (cT := cT) (C := C) (N := N) (σ := σ)
      hd hK hR1 hUR hκ0.le hκg hlow hup hUg hT hT' hTb hσ0 hσ1 hstep hδ0.le hδτ hbδ hP hPb
      hPδ hCo hCs hCl
      (hOS n S W K F.U hK1 hU hE p hf R F.A cso δ Mo hcso0 hδ0 hMo5 hMo8 hOB T₀ hT1 hUT hUT2)
      hen.2.1
      (fun t r lo hi h1 h2 h3 => (hMV n S W K F.U hK1 hU hE p t r lo hi h1 h2 h3).2.2)
      (fun t h1 h2 r lo hi h3 h4 => by
        have h := hTVs t (hR.symm ▸ h1)
          (by unfold Level.timeBound; exact h2) r lo hi
          (by unfold Level.timeBound; exact h3) h4
        rw [hWlaw]
        unfold Level.timeBound Level.visitVolume at h
        rw [hR] at h
        exact h)
      hsm
    obtain ⟨u, hu, -⟩ := hlim n S W K F.U hK1 hU hE hadm p T₀ hUT
      (by rw [Real.mul_rpow h2K0.le hU0.le]; exact hTb) π O Ξ η hI
    exact ⟨u, decayVoltage_of_limit W hu hK hU h2C hcit hc4 haN⟩
  rintro W' (rfl | rfl) p
  · exact key false p
  · exact key true p

end HDHC.EllDecay
