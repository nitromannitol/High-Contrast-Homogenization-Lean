module

public import HDHC.Proofs.Closing.Means
public import HDHC.Proofs.Compact.ChainMoments
public import HDHC.Proofs.Exterior.TrialMeasurable
public import HDHC.Proofs.Three.WideStripSlope.TermPrice

/-!
# The data of the terms of the chain

Helper of `WideStripSlope.Stmt`. For the difference `(I - P_{L'}) P_L` the pair of the first slope
is `±(φ(z) ∇ξ(z) · x, face(φ K ∇ξ + σ ∇ξ))`. The data `φ`, `σ` have the second moments of
`DifferenceCost.Stmt` and polynomial higher moments.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H8

open TrialLoad

variable {d n m : ℕ}

theorem minCut_termPot {S : Type*} (F : Level d n S) (ρ χ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (Lm : Fin (m + 1) → Mat d)
    (Km : Fin m → Bool → Mat d) (x : Sample d S) (k : Option (Fin m × Bool)) :
    (minCut F ρ χ θ b u₁ u₂ Lm Km x).termPot k =
      meanDiff χ (chainTerm Lm Km k).inner (chainTerm Lm Km k).outer
        (potential b.1 (u₁ x + u₂ x)) := rfl

theorem minCut_termField {S : Type*} (F : Level d n S) (ρ χ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (Lm : Fin (m + 1) → Mat d)
    (Km : Fin m → Bool → Mat d) (x : Sample d S) (k : Option (Fin m × Bool)) :
    (minCut F ρ χ θ b u₁ u₂ Lm Km x).termField k =
      cutField χ (chainTerm Lm Km k).inner (chainTerm Lm Km k).outer (chainTerm Lm Km k).skew θ
        (potential b.1 (u₁ x + u₂ x)) (minGrad b u₁ u₂ x) (minFlux F ρ b u₁ u₂ x) := rfl

theorem termVolt_minCut {S : Type*} (F : Level d n S) (ρ χ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (Lm : Fin (m + 1) → Mat d)
    (Km : Fin m → Bool → Mat d) (x : Sample d S) (k : Option (Fin m × Bool)) (z : Fin d → ℤ) :
    termVolt (minCut F ρ χ θ b u₁ u₂ Lm Km x) k z = fun a =>
      (chainTerm Lm Km k).sign * (minCut F ρ χ θ b u₁ u₂ Lm Km x).termPot k (intVec z) *
        cellFlatVolt (vecGrad θ (intVec z)) a := rfl

theorem termCurr_minCut {S : Type*} (F : Level d n S) (ρ χ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (Lm : Fin (m + 1) → Mat d)
    (Km : Fin m → Bool → Mat d) (x : Sample d S) (k : Option (Fin m × Bool)) (z : Fin d → ℤ) :
    termCurr (minCut F ρ χ θ b u₁ u₂ Lm Km x) k z = fun a =>
      (chainTerm Lm Km k).sign *
        faceFlux ((minCut F ρ χ θ b u₁ u₂ Lm Km x).termField k) z a := rfl

theorem cellFlatVolt_smul' (s : ℝ) (v : Vec d) (a : Terminal d n) :
    cellFlatVolt (s • v) a = s * cellFlatVolt v a :=
  smul_dotProduct s v a.point

/-- **The data of one term.** -/
theorem term_data (d : ℕ) (β : ℝ) (m₀ : ℕ) (hd : 3 ≤ d) (hβ : IsShape β (1 / 2))
    (hm₀ : 2 ≤ m₀) : ∃ C₂₀ : ℝ, 0 ≤ C₂₀ ∧
    ∀ (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ), 2000 ≤ 𝔟.compare → IsThreshold d 𝔟 E₀ →
    CompactBound d 𝔟 E₀ β (1 / 2) m₀ → ∀ (N : ℕ) (c E : ℝ), 1 ≤ N → 1 ≤ c → E₀ (1 / 2) c ≤ E →
    ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ → ∀ δ : ℝ, 0 < δ → 2 * C₂₀ / N ≤ δ / 4 →
    ∀ A : ℝ, 0 ≤ A → ∃ CD Cm p : ℝ, 0 ≤ CD ∧ 0 ≤ Cm ∧ 1 < p ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      ∀ G : ℕ → Level d n S, IsLevelList 𝔟 V c N F G →
      (∀ j ≤ N, IsLevelData β E K A F.U (G j)) →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ ξ : Vec d → ℝ, ∀ (i : Fin N) (ς : Bool),
      ∃ (t X : ℝ) (φ : Sample d S → Vec d → ℝ) (σ : Sample d S → Vec d → Mat d),
        t ^ 2 = 1 ∧ (∀ y, Measurable fun x => φ x y) ∧
        (∀ y i' j, Measurable fun x => σ x y i' j) ∧ (∀ x, ContDiff ℝ ∞ (φ x)) ∧
        (∀ x i' j, ContDiff ℝ ∞ fun y => σ x y i' j) ∧
        (∀ x z, termVolt (listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x) (some (i, ς)) z =
          t • cellFlatVolt (termLoad (φ x) ξ (σ x) (G i).Km (intVec z)).1) ∧
        (∀ x z, termCurr (listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x) (some (i, ς)) z =
          t • fun a => faceFlux (fun y => (termLoad (φ x) ξ (σ x) (G i).Km y).2) z a) ∧
        0 < X ∧ X ≤ (2 * K) ^ CD * F.U ^ (δ / 2) ∧
        MomentBound V (G i) φ σ (m₀ + d + 1) 1 F.U
          (√X * (G i).radius β (1 / 2) E K) ((G i).radius β (1 / 2) E K) ∧
        MomentBound V (G i) φ σ (m₀ + d + 1) p F.U (√((2 * K * F.U) ^ Cm))
          ((G i).radius β (1 / 2) E K) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₂₀, hC₂₀, hDC⟩ := DifferenceCost.proof d β (1 / 2) m₀ hd hβ hm₀
  refine ⟨C₂₀, hC₂₀, ?_⟩
  intro 𝔟 E₀ h𝔟 hE₀ hCB N c E hN hc hE ρ χ hρ hχ δ hδ hNC A hA
  obtain ⟨CD, hCD, hDC⟩ := hDC 𝔟 E₀ h𝔟 hE₀ hCB N c E hN hc hE ρ χ hρ hχ (δ / 4) (by positivity)
  obtain ⟨s, C₀, δ₁, MT, cw, hδ₁, -, hmass⟩ := exists_mass_decay d 𝔟 c hd hc
  obtain ⟨p₁, hp₁, hTM⟩ := term_moments PotentialMoments.proof d 𝔟 s c (1 / 4) C₀ δ₁ MT cw hd hc
    (by norm_num) hδ₁
  obtain ⟨Cm, hCm, hTM⟩ := hTM ρ χ hρ hχ (m₀ + d + 1) A hA
  refine ⟨CD, Cm, p₁ / 2, hCD, hCm, by linarith, ?_⟩
  intro n S _ _ V K hn hK hV F hF G hG hGl b u₁ u₂ hb hu ξ i ς
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hB0 : 0 < 2 * K * F.U := mul_pos h2K0 hU0
  obtain ⟨m, κ₀, T₀, hml, hT01, hT0M, hdecay⟩ := hmass n S V K hn hK hV F hF
  obtain ⟨t, a, a', ha, ha', ht, hterm, -⟩ := load_some F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ i ς
  have hiN : (i : ℕ) ≤ N := i.2.le
  have hWd : IsLevelData β E K A F.U (G i) := hGl i hiN
  have hWlev : IsLevel V c (G i) := hG.level i hiN
  have hWU : (G i).U ≤ F.U := U_le_of_list hG hiN
  have hW0 : 0 < (G i).U := by linarith [hWlev.one_le]
  have hSz0 : 0 < (G i).radius β (1 / 2) E K := by linarith [hWd.one_le_radius]
  have hLap := (hGl a ha).posDef
  have hLap' := (hGl a' ha').posDef
  have hv : ∀ y, Measurable fun x => (u₁ x + u₂ x) y := TrialLoad.measurable_minimizer_volt hu
  have hu₁ : ∀ y, Measurable fun x => u₁ x y :=
    fun y => WalkEnv.IsSolution.measurable_volt' hu.forward y
  have hu₂ : ∀ y, Measurable fun x => u₂ x y :=
    fun y => WalkEnv.IsSolution.measurable_volt' hu.adjoint y
  have hFm : Measurable fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2 :=
    PairFields.measurable_gradField_param (Ω := Sample d S) b.1 (v := fun x => u₁ x + u₂ x) hv
  have hHm : ∀ z a, Measurable fun x => pairCurrent F (u₁ x) (u₂ x) x z a := fun z a =>
    PotentialMoments.measurable_pairCurrent F hF.measurable_net hu₁ hu₂ z a
  have hJ0 : Measurable fun p : Sample d S × Vec d =>
      fluxField ρ b.2 (pairCurrent F (u₁ p.1) (u₂ p.1) p.1) p.2 :=
    X5.measurable_fluxField_joint hρ b.2 (H := fun x => pairCurrent F (u₁ x) (u₂ x) x) hHm
  have hJm : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y := by
    intro y
    have e : (fun x => minFlux F ρ b u₁ u₂ x y) =
        (fun p : Sample d S × Vec d => fluxField ρ b.2 (pairCurrent F (u₁ p.1) (u₂ p.1) p.1) p.2)
          ∘ fun x => (x, y) := rfl
    rw [e]
    exact hJ0.comp measurable_prodMk_right
  obtain ⟨φ, hφ⟩ : ∃ φ : Sample d S → Vec d → ℝ, φ = fun x => termPhi χ
    ((G a).L β (1 / 2) E K) ((G a').L β (1 / 2) E K) b u₁ u₂ x := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Sample d S → Vec d → Mat d, σ = fun x => termSigma F ρ χ
    ((G a).L β (1 / 2) E K) ((G a').L β (1 / 2) E K) (G i).Km b u₁ u₂ x := ⟨_, rfl⟩
  have hφm : ∀ y, Measurable fun x => φ x y := by
    intro y
    rw [hφ]
    exact measurable_termPhi FieldRegularity.proof hd1 hρ hχ _ _ hu y
  have hσm : ∀ y i' j, Measurable fun x => σ x y i' j := by
    intro y i' j
    rw [hσ]
    exact measurable_termSigma FieldRegularity.proof hd1 F hρ hχ _ _ _ hJm hFm y i' j
  have hφs : ∀ x, ContDiff ℝ ∞ (φ x) := by
    intro x
    rw [hφ]
    exact contDiff_termPhi FieldRegularity.proof hd1 hρ hχ hLap hLap' b u₁ u₂ x
  have hσs : ∀ x i' j, ContDiff ℝ ∞ fun y => σ x y i' j := by
    intro x i' j
    rw [hσ]
    exact contDiff_termSigma FieldRegularity.proof hd1 F hρ hχ hLap hLap' _ b u₁ u₂ x i' j
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 * K) ^ CD * F.U ^ (δ / 4) * F.U ^ (2 * C₂₀ / N) := ⟨_, rfl⟩
  have hX0 : 0 < X := hX ▸ mul_pos (mul_pos (Real.rpow_pos_of_pos h2K0 _)
    (Real.rpow_pos_of_pos hU0 _)) (Real.rpow_pos_of_pos hU0 _)
  have hXle : X ≤ (2 * K) ^ CD * F.U ^ (δ / 2) := by
    rw [hX, mul_assoc, ← Real.rpow_add hU0]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU (by linarith))
      (Real.rpow_nonneg h2K0.le _)
  have htp : ∀ x, (listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x).termPot (some (i, ς)) = φ x := by
    intro x
    have e : listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x =
        minCut F ρ χ ξ b u₁ u₂ (fun i : Fin (N + 1) => (G i).L β (1 / 2) E K)
          (fun (i : Fin N) _ => (G i).Km) x := rfl
    rw [e, minCut_termPot, hterm, hφ]
    rfl
  have hsec : MomentBound V (G i) φ σ (m₀ + d + 1) 1 F.U
      (√X * (G i).radius β (1 / 2) E K) ((G i).radius β (1 / 2) E K) := by
    have hrefl : IsReduction V 𝔟.compare F F := by
      refine isReduction_refl (by linarith) hU ?_
      filter_upwards [hF.isNetwork] with x hx z using hx z
    have hDCx := hDC n S V K hn hK hV F G hF hG.level hG.start hG.step (hG.last.symm ▸ hrefl)
      b u₁ u₂ ξ hb hu
    intro y ν hν k hk j
    obtain ⟨h1, h2⟩ := (hDCx y ν hν).1 i ς k (by omega) j
    simp only [meanNormSq, minCut_termPot, hterm] at h1 h2
    have e : ∀ Q : ℝ, lossFactor K F.U CD (δ / 4) *
        ENNReal.ofReal (F.U ^ (2 * C₂₀ / N) * F.U * Q) =
          ENNReal.ofReal (X * (F.U * Q)) := by
      intro Q
      rw [lossFactor, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2K0.le _)
        (Real.rpow_nonneg hU0.le _)), hX]
      congr 1
      ring
    have hD2 : (√X * (G i).radius β (1 / 2) E K) ^ 2 =
        X * (G i).radius β (1 / 2) E K ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hX0.le]
    constructor
    · rw [TrialLoad.lqNorm_one, hφ]
      refine h1.trans ((e _).trans_le (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
      rw [hD2]
      ring
    · rw [TrialLoad.lqNorm_one, hσ]
      have e1 : F.U ^ (2 * C₂₀ / N) * F.U / (G i).U * (G i).radius β (1 / 2) E K ^ 2 =
          F.U ^ (2 * C₂₀ / N) * F.U * ((G i).radius β (1 / 2) E K ^ 2 / (G i).U) := by
        ring
      refine h2.trans ?_
      rw [e1]
      refine (e _).trans_le (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [hD2]
      ring
  have hhigh : MomentBound V (G i) φ σ (m₀ + d + 1) (p₁ / 2) F.U (√((2 * K * F.U) ^ Cm))
      ((G i).radius β (1 / 2) E K) := by
    intro y ν hν k hk j
    have hΛ : opNorm ((G i).L β (1 / 2) E K) ≤ (2 * K * F.U) ^ A := by
      have h := hWd.norm_length
      have h0 := CompactK5.opNorm_nonneg' ((G i).L β (1 / 2) E K)⁻¹
      linarith
    have hsm := fun x i' j => contDiff_termSigma FieldRegularity.proof hd1 F hρ hχ hLap hLap'
      (G i).Km b u₁ u₂ x i' j
    obtain ⟨h1, h2⟩ := hTM n S V K hn hK F m κ₀ T₀ hml hT01 hT0M hdecay b u₁ u₂ hb hu
      ((G a).L β (1 / 2) E K) ((G a').L β (1 / 2) E K) (G i).Km ((G i).L β (1 / 2) E K)
      (G i).A⁻¹ hLap hLap' (hGl a ha).norm_length (hGl a' ha').norm_length hWd.skew
      hWd.norm_skew hΛ hWd.norm_inv hsm y ν hν k hk j
    have hUW : 1 ≤ F.U / (G i).U := (one_le_div hW0).2 hWU
    have hD2 : √((2 * K * F.U) ^ Cm) ^ 2 = (2 * K * F.U) ^ Cm :=
      Real.sq_sqrt (Real.rpow_nonneg hB0.le _)
    constructor
    · rw [hφ]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hD2]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hB0.le _) hU
    · rw [hσ]
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hD2]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hB0.le _) hUW
  refine ⟨t, X, φ, σ, ?_, hφm, hσm, hφs, hσs, ?_, ?_, hX0, hXle, hsec, hhigh⟩
  · rcases ht with h | h <;> rw [h] <;> norm_num
  · intro x z
    have e : listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x =
        minCut F ρ χ ξ b u₁ u₂ (fun i : Fin (N + 1) => (G i).L β (1 / 2) E K)
          (fun (i : Fin N) _ => (G i).Km) x := rfl
    have h := htp x
    rw [e] at h ⊢
    rw [termVolt_minCut, h, hterm]
    funext a₀
    rw [Pi.smul_apply, smul_eq_mul]
    change t * φ x (intVec z) * cellFlatVolt (vecGrad ξ (intVec z)) a₀ =
      t * cellFlatVolt (φ x (intVec z) • vecGrad ξ (intVec z)) a₀
    rw [cellFlatVolt_smul', mul_assoc]
  · intro x z
    have e : listCut F β (1 / 2) E K N G ρ χ ξ b u₁ u₂ x =
        minCut F ρ χ ξ b u₁ u₂ (fun i : Fin (N + 1) => (G i).L β (1 / 2) E K)
          (fun (i : Fin N) _ => (G i).Km) x := rfl
    rw [e, termCurr_minCut, minCut_termField, hterm, hφ, hσ]
    rfl

end HDHC.H8
