module

public import HDHC.Proofs.Exterior.StripSlope.First
public import HDHC.Proofs.Exterior.StripSlope.None
public import HDHC.Proofs.Exterior.StripSlope.Second

/-!
# The first slope of a strip, for normalized loads

Helper of `StripSlope.Stmt`. The first slope is the signed sum of the term `I - P_{Z_0}` and of the
differences of consecutive means of the two lists. Each of these `1 + 2 (N₁ + i₀)` terms is priced
separately; `i₀` is at most logarithmic in `U`, so their number is absorbed by the loss.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d n : ℕ} {S : Type}

/-- The lengths of the second list: `stripMean j = (2^{j - N₁} S_W) A_W` for `j ≥ N₁`. -/
theorem stripMean_of_le {E K : ℝ} {N₁ m j₀ : ℕ} {G : ℕ → Level d n S} (j : Fin (m + 1))
    (hj : (j : ℕ) = N₁ + j₀) :
    stripMean E K N₁ G j =
      (2 ^ j₀ * (G N₁).radius Exterior.bet (1 / 4) E K) • (G N₁).A := by
  unfold stripMean
  split_ifs with h
  · have h0 : j₀ = 0 := by omega
    have h1 : (j : ℕ) = N₁ := by omega
    rw [h1, h0, pow_zero, one_mul]
    rfl
  · have h0 : (j : ℕ) - N₁ = j₀ := by omega
    rw [h0]

/-- The number of terms is at most `(2K)^{a + ε} U^ε`. -/
theorem card_terms_le {K U Cl σ ε S_W S_F : ℝ} {N₁ i₀ : ℕ} (hK : 1 < K) (hU : 1 ≤ U)
    (hCl : 0 ≤ Cl) (hσ1 : σ ≤ 1) (hε : 0 < ε) (hSW : 1 ≤ S_W) (hSF : S_F ≤ (2 * K * U) ^ Cl)
    (hlast : 2 ^ i₀ * S_W ≤ 2 * (S_F * U ^ σ)) :
    (Fintype.card (Option (Fin (N₁ + i₀) × Bool)) : ℝ) ≤
      (2 * K) ^ (2 * N₁ + 1 + 2 * (Cl + 2) / (ε * Real.log 2) + ε) * U ^ ε := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hU0 : 0 < U := by linarith
  have h2KU : 1 ≤ 2 * K * U := one_le_mul_of_one_le_of_one_le h2K hU
  have h2KU0 : 0 < 2 * K * U := by linarith
  have h2le : (2 : ℝ) ≤ 2 * K * U := by
    have := one_le_mul_of_one_le_of_one_le hK.le hU
    linarith
  have h1 : (2 : ℝ) ^ i₀ ≤ (2 * K * U) ^ (Cl + 2) := by
    have hs : U ^ σ ≤ 2 * K * U := by
      refine le_trans ?_ (le_mul_of_one_le_left hU0.le h2K)
      nth_rw 2 [← Real.rpow_one U]
      exact Real.rpow_le_rpow_of_exponent_le hU hσ1
    have h3 : (2 : ℝ) ^ i₀ ≤ 2 * (S_F * U ^ σ) :=
      (le_mul_of_one_le_right (by positivity) hSW).trans hlast
    refine h3.trans ?_
    rw [Real.rpow_add h2KU0, Real.rpow_two, sq]
    calc 2 * (S_F * U ^ σ) ≤ (2 * K * U) * ((2 * K * U) ^ Cl * (2 * K * U)) := by
          refine mul_le_mul h2le ?_ ?_ h2KU0.le
          · exact (mul_le_mul_of_nonneg_right hSF (Real.rpow_nonneg hU0.le _)).trans
              (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg h2KU0.le _))
          · by_contra hneg
            have h4 : (0 : ℝ) < 2 ^ i₀ := by positivity
            linarith [not_le.1 hneg]
      _ = _ := by ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : (i₀ : ℝ) * Real.log 2 ≤ (Cl + 2) * ((2 * K * U) ^ ε / ε) := by
    have h5 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_rpow h2KU0] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div h2KU0.le hε) (by linarith))
  set P : ℝ := (2 * K * U) ^ ε with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow h2KU hε.le
  set A : ℝ := 2 * N₁ + 1 + 2 * (Cl + 2) / (ε * Real.log 2) with hA
  have hq : 0 ≤ 2 * (Cl + 2) / (ε * Real.log 2) := by positivity
  have hA0 : 0 ≤ A := by positivity
  have h6 : (i₀ : ℝ) ≤ (Cl + 2) / (ε * Real.log 2) * P := by
    have e : (Cl + 2) / (ε * Real.log 2) * P = (Cl + 2) * (P / ε) / Real.log 2 := by
      field_simp
    rw [e, le_div_iff₀ hlog2]
    exact h4
  have h7 : (Fintype.card (Option (Fin (N₁ + i₀) × Bool)) : ℝ) ≤ A * P := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    have h8 : (2 * N₁ + 1 : ℝ) ≤ (2 * N₁ + 1) * P := le_mul_of_one_le_right (by positivity) hP1
    have e : A * P = (2 * N₁ + 1) * P + 2 * ((Cl + 2) / (ε * Real.log 2) * P) := by
      rw [hA]; ring
    rw [e]
    linarith
  have h9 : A ≤ (2 * K) ^ A := by
    have h10 : A ≤ (2 : ℝ) ^ A := by
      have h11 : Real.log A ≤ A * Real.log 2 := by
        have h12 : (1 : ℝ) ≤ A := by
          have : (0 : ℝ) ≤ 2 * N₁ := by positivity
          linarith
        have h13 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith
        have h14 : Real.log A ≤ A / 2 := by
          have h15 := Real.log_le_sub_one_of_pos (show 0 < A / 2 by linarith)
          rw [Real.log_div (by linarith) two_ne_zero] at h15
          have := Real.log_two_lt_d9
          linarith
        have h16 := mul_le_mul_of_nonneg_left h13 hA0
        linarith
      rw [Real.rpow_def_of_pos two_pos, mul_comm]
      rcases hA0.lt_or_eq with h | h
      · exact (Real.log_le_iff_le_exp h).1 h11
      · rw [← h]; positivity
    exact h10.trans (Real.rpow_le_rpow zero_le_two (by linarith) hA0)
  refine h7.trans ?_
  rw [hP, Real.mul_rpow h2K0.le hU0.le, Real.rpow_add h2K0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 (by positivity))
    (by positivity)

/-- `StripSlope.Stmt` for the loads with `𝒢_U(b) = 1`. -/
theorem exists_normalized_cost (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ m : ℕ)
    (𝒩 : LevelClass d) (hd : 4 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀)
    (hVar : HasVarianceBound d 𝔟 E₀ 𝒩 m) (ρ χ : Vec d → ℝ) (hρ : IsBump ρ) (hχ : IsBump χ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N₁ : ℕ) (c E : ℝ), N₀ ≤ N₁ → 1 ≤ c → E₀ (1 / 4) c ≤ E →
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (Cw : ℝ) (M : ℕ → ℝ) (δ : ℝ), C₁ ≤ Cw → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F → 𝒩 n S V K F →
      (2 * K) ^ C ≤ F.U → ∀ (G : ℕ → Level d n S) (i₀ : ℕ), IsStripChain 𝔟 V c E K N₁ F G i₀ →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ), 1 ≤ L →
      IsStrip z₀ L ((2 * K) ^ Cw * F.U ^ (1 - Exterior.eta / 8)) M ξ →
      HasTrialCost V F z₀ L
        (fun x z a => (stripCut F ρ χ ξ b u₁ u₂ E K N₁ G i₀ x).slopeVolt z a)
        (fun x z a => (stripCut F ρ χ ξ b u₁ u₂ E K N₁ G i₀ x).slopeCurrent z a)
        (lossFactor K F.U C δ * ENNReal.ofReal
          ((2 * K) ^ Cw * F.U ^ (1 - Exterior.eta / 8) * (L : ℝ) ^ (d - 1))) := by
  have hd3 : 3 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have hsh : IsShape Exterior.bet (1 / 4) := by
    constructor <;> norm_num [Exterior.bet, Exterior.eps]
  have hη : (0 : ℝ) < Exterior.eta := by norm_num [Exterior.eta]
  obtain ⟨C₂₀, hC₂₀, hfirst⟩ := exists_first_cost d 𝔟 E₀ m₀ hd3 h𝔟 hE₀ hm₀ hCB
  refine ⟨⌈4 * C₂₀ / Exterior.eta⌉₊ + 1, Nat.le_add_left _ _, fun N₁ c E hN hc hE => ?_⟩
  have hN1 : 1 ≤ N₁ := le_trans (Nat.le_add_left _ _) hN
  have hNC : 4 * C₂₀ ≤ Exterior.eta * N₁ := by
    have h1 : 4 * C₂₀ / Exterior.eta ≤ N₁ :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hN)
    rw [div_le_iff₀ hη] at h1
    linarith
  obtain ⟨Cl, hCl, hlev⟩ := exists_level_data d 𝔟 E₀ Exterior.bet hd3 hE₀ hsh c E hc hE
  obtain ⟨G₁, hG₁, hfirst⟩ := hfirst N₁ c E hN1 hNC hc hE Cl hCl
  obtain ⟨G₂, hG₂, hsecond⟩ := exists_second_cost d 𝔟 E₀ m₀ m 𝒩 hd h𝔟 hE₀ hm₀ hCB hVar c E hc
    hE Cl hCl
  refine ⟨max G₁ G₂ + Cl + 2, by positivity, fun Cw M δ hCw hδ => ?_⟩
  have hCw₁ : G₁ + Cl + 2 ≤ Cw := le_trans (by linarith [le_max_left G₁ G₂]) hCw
  have hCw₂ : G₂ + Cl + 2 ≤ Cw := le_trans (by linarith [le_max_right G₁ G₂]) hCw
  obtain ⟨s, C₀, δ₁, MT, cw, hδ₁, -, hmass⟩ := exists_mass_decay d 𝔟 c hd3 hc
  set κ : ℝ := 𝔟.compare ^ (N₁ + 1) with hκ
  have hcomp : 1 ≤ 𝔟.compare := le_trans (by norm_num) h𝔟
  have hκ0 : 0 ≤ κ := pow_nonneg (le_trans zero_le_one hcomp) _
  have hδ2 : 0 < δ / 2 := by positivity
  obtain ⟨Cn, hCn, hnone⟩ := exists_none_cost d 𝔟 E₀ Exterior.bet (1 / 4) m₀ hd3 h𝔟 hE₀ hsh rfl
    hm₀ hCB ρ χ hρ hχ N₁ hN1 c E hc hE (δ / 2) hδ2 M
  obtain ⟨Cf, hCf, hfirst⟩ := hfirst s C₀ δ₁ MT cw hδ₁ ρ χ hρ hχ M κ (δ / 2) hκ0 hδ2
  obtain ⟨Cs, hCs, hsecond⟩ := hsecond s C₀ δ₁ MT cw hδ₁ ρ χ hρ hχ M κ (δ / 2) hκ0 hδ2
  set CB : ℝ := max Cn (max Cf Cs) with hCB'
  set A : ℝ := 2 * N₁ + 1 + 2 * (Cl + 2) / (δ / 4 * Real.log 2) + δ / 4 with hA
  have hA0 : 0 ≤ A := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hCB0 : 0 ≤ CB := le_trans hCn (le_max_left _ _)
  have hCsB : Cs ≤ CB := (le_max_right _ _).trans (le_max_right _ _)
  have hCfB : Cf ≤ CB := (le_max_left _ _).trans (le_max_right _ _)
  have hCnB : Cn ≤ CB := le_max_left _ _
  refine ⟨CB + 2 * A, by positivity, ?_⟩
  intro n S _ _ V K hn hK hV F hF h𝒩 hUC G i₀ hchain b u₁ u₂ hb hu z₀ L ξ hL hξ
  set w : ℝ := (2 * K) ^ Cw * F.U ^ (1 - Exterior.eta / 8) with hw
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hUC' : (2 * K) ^ Cs ≤ F.U :=
    (Real.rpow_le_rpow_of_exponent_le h2K (by linarith)).trans hUC
  obtain ⟨c₁, e, -, -, hcell⟩ := HDHC.X6.exists_cellData 𝔟 hd3 hc
  -- the levels of the first list
  have hGN : (G N₁).U = F.U ^ (1 - Exterior.eta) := hchain.top
  have hGU : ∀ i ≤ N₁, (G i).U ≤ F.U ^ (1 - Exterior.eta) := fun i hi =>
    (U_le_of_list (fun j hj => (hchain.step j hj).1) hi).trans hGN.le
  have hηU : F.U ^ (1 - Exterior.eta) ≤ F.U := by
    nth_rw 2 [← Real.rpow_one F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hGd : ∀ i ≤ N₁, IsLevelData Exterior.bet E K Cl F.U (G i) := fun i hi =>
    hlev n S V K hn hK hV F.U (G i) (hchain.level i hi) ((hGU i hi).trans hηU)
  have hFd := hlev n S V K hn hK hV F.U F hF le_rfl
  obtain ⟨mF, κF, T₀, hmF, hT1, hTM, hdec⟩ := hmass n S V K hn hK hV F hF
  have hmG : ∀ i ≤ N₁, ∃ (mi : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V (G i) mi κ₀ := by
    intro i hi
    obtain ⟨mi, κ₀, -, h, -⟩ := hmass n S V K hn hK hV (G i) (hchain.level i hi)
    exact ⟨mi, κ₀, h⟩
  have hnet : ∀ (W : Level d n S), IsLevel V c W → ∀ᵐ x ∂V.law, ∀ z,
      IsNetwork (W.field x z) ∧ IsIrreducible (W.field x z) := by
    intro W hW
    filter_upwards [(hcell n S V K hn hK hV W hW).1] with x hx z
    exact ⟨(hx z).2.isNetwork, (hx z).2.isIrreducible⟩
  have htr : ∀ i ≤ N₁, ∀ᵐ x ∂V.law, ∀ z, ∀ f k : Terminal d n → ℝ, IsZeroTotal k →
      unitPrice F.U (F.field x z) f k ≤ κ * unitPrice (G i).U ((G i).field x z) f k := by
    intro i hi
    have h := price_le_of_list (le_trans zero_le_one hcomp) hF hchain.level
      (fun j hj => (hchain.step j hj).1) hchain.reduction i hi
    filter_upwards [h, hnet (G i) (hchain.level i hi)] with x hx hx' z f k hk
    refine (hx z f k hk).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hcomp (by omega)) ?_)
    exact HDHC.unitPrice_nonneg (hx' z).1 (hx' z).2 _ _ hk
  obtain ⟨hw1, hUw, -, -, -⟩ := width_facts hK hU (hchain.level N₁ le_rfl).one_le
    (hGU N₁ le_rfl) hG₁ hCl hCw₁ hw (hGd N₁ le_rfl).norm_length
  -- one term
  set B : ℝ≥0∞ := lossFactor K F.U CB (δ / 2) *
    ENNReal.ofReal (w * (L : ℝ) ^ (d - 1)) with hB
  have hmono : ∀ {C' : ℝ}, C' ≤ CB → ∀ {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ},
      HasTrialCost V F z₀ L f h (lossFactor K F.U C' (δ / 2) *
        ENNReal.ofReal (w * (L : ℝ) ^ (d - 1))) → HasTrialCost V F z₀ L f h B := by
    intro C' hC' f h hf
    refine hf.mono (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K hC') (by positivity))
  set X := stripCut F ρ χ ξ b u₁ u₂ E K N₁ G i₀ with hX
  have hterm : ∀ k : Option (Fin (N₁ + i₀) × Bool), HasTrialCost V F z₀ L
      (fun x z a => (X x).termPot k (intVec z) * cellFlatVolt (vecGrad ξ (intVec z)) a)
      (fun x z a => faceFlux ((X x).termField k) z a) B := by
    intro k
    rcases k with _ | ⟨i, ς⟩
    · have h := hnone n S V K hn hK hV F hF G hchain.level hchain.start hchain.step
        hchain.reduction b u₁ u₂ hb hu z₀ L ξ w hw1 hUw hξ
      have h0 : stripMean E K N₁ G (0 : Fin (N₁ + i₀ + 1)) =
          (G 0).L Exterior.bet (1 / 4) E K := by
        simp [stripMean]
      have hf : ∀ x, (X x).termField none = fun y => skewPotential χ
          ((G 0).L Exterior.bet (1 / 4) E K)
          (fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)) y *ᵥ vecGrad ξ y := by
        intro x
        funext y
        change meanDiff χ none (stripMean E K N₁ G (0 : Fin (N₁ + i₀ + 1))) (X x).Φ y •
              ((0 : Mat d) *ᵥ vecGrad ξ y) +
            skewPotential χ (stripMean E K N₁ G (0 : Fin (N₁ + i₀ + 1)))
              (driftField χ none 0 (X x).F (X x).J) y *ᵥ vecGrad ξ y = _
        rw [zero_mulVec, smul_zero, zero_add, driftField_first, h0]
        rfl
      have hp : ∀ x, (X x).termPot none = meanDiff χ none
          ((G 0).L Exterior.bet (1 / 4) E K) (potential b.1 (u₁ x + u₂ x)) := by
        intro x
        change meanDiff χ none (stripMean E K N₁ G (0 : Fin (N₁ + i₀ + 1)))
          (potential b.1 (u₁ x + u₂ x)) = _
        rw [h0]
      simp only [hf, hp]
      exact hmono hCnB h
    · -- the two matrices of the difference
      set L₁ : Mat d := stripMean E K N₁ G (i.castSucc : Fin (N₁ + i₀ + 1)) with hL₁
      set L₂ : Mat d := stripMean E K N₁ G (i.succ : Fin (N₁ + i₀ + 1)) with hL₂
      obtain ⟨Lin, Lout, hin, hout, hcase⟩ : ∃ Lin Lout : Mat d,
          (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G)
            (some (i, ς))).inner = some Lin ∧
          (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G)
            (some (i, ς))).outer = Lout ∧
          ((Lin = L₁ ∧ Lout = L₂) ∨ (Lin = L₂ ∧ Lout = L₁)) := by
        cases ς
        · exact ⟨L₂, L₁, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨L₁, L₂, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      have hskew : (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G)
          (some (i, ς))).skew = (G (min (i : ℕ) N₁)).Km := by
        cases ς <;> rfl
      have hp : ∀ x, (X x).termPot (some (i, ς)) =
          TrialLoad.termPhi χ Lin Lout b u₁ u₂ x := by
        intro x
        change meanDiff χ (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G)
          (some (i, ς))).inner (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G)
          (some (i, ς))).outer (potential b.1 (u₁ x + u₂ x)) = _
        rw [hin, hout]
        rfl
      have hf : ∀ x, (X x).termField (some (i, ς)) = fun y =>
          TrialLoad.termPhi χ Lin Lout b u₁ u₂ x y •
              ((G (min (i : ℕ) N₁)).Km *ᵥ vecGrad ξ y) +
            TrialLoad.termSigma F ρ χ Lin Lout (G (min (i : ℕ) N₁)).Km b u₁ u₂ x y *ᵥ
              vecGrad ξ y := by
        intro x
        funext y
        change cutField χ (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G)
            (some (i, ς))).inner (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G)
            (some (i, ς))).outer (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G)
            (some (i, ς))).skew ξ (X x).Φ (X x).F (X x).J y = _
        rw [hin, hout, hskew]
        rfl
      simp only [hf, hp]
      rcases lt_or_ge (i : ℕ) N₁ with hi | hi
      · have e1 : L₁ = (G i).L Exterior.bet (1 / 4) E K := by
          rw [hL₁]
          unfold stripMean
          rw [ite_eq_left (by simpa using hi.le)]
          rfl
        have e2 : L₂ = (G (i + 1)).L Exterior.bet (1 / 4) E K := by
          rw [hL₂]
          unfold stripMean
          rw [ite_eq_left (by simpa using hi)]
          rfl
        rw [e1, e2] at hcase
        have h := hfirst n S V K hn hK hV F G hF hchain.level hchain.start hchain.step
          hchain.reduction hGU hGd mF κF T₀ hmF hT1 hTM hdec hmG htr b u₁ u₂ hb hu z₀ L ξ Cw w hL
          hCw₁ hw hξ i hi Lin Lout hcase
        rw [min_eq_left hi.le]
        exact hmono hCfB h
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
        set SW := (G N₁).radius Exterior.bet (1 / 4) E K with hSW
        have hSW1 : 1 ≤ SW := (hGd N₁ le_rfl).one_le_radius
        set r : ℝ := 2 ^ j * SW with hr
        have e1 : L₁ = r • (G N₁).A := by
          rw [hL₁]
          exact stripMean_of_le _ (by simpa using hj)
        have e2 : L₂ = (2 * r) • (G N₁).A := by
          have h : L₂ = (2 ^ (j + 1) * SW) • (G N₁).A := by
            rw [hL₂]
            exact stripMean_of_le _ (by simp [hj, add_assoc])
          rw [h, hr, pow_succ', mul_assoc]
        rw [e1, e2] at hcase
        have hSr : SW ≤ r := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
        have hrS : r ≤ F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2) := by
          have h1 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i₀ := by
            refine pow_le_pow_right₀ one_le_two ?_
            have := i.isLt
            omega
          have h2 := (mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ SW)).trans
            hchain.last_le
          have e : (2 : ℝ) ^ (j + 1) * SW = 2 * r := by
            rw [hr, pow_succ', mul_assoc]
          rw [e] at h2
          linarith
        have h := hsecond n S V K hn hK hV F (G N₁) hF (hchain.level N₁ le_rfl) hchain.reduction
          hGN h𝒩 hUC' (hGd N₁ le_rfl) hFd mF κF T₀ hmF hT1 hTM hdec (hmG N₁ le_rfl)
          (htr N₁ le_rfl) b u₁ u₂ hb hu z₀ L ξ Cw w hL hCw₂ hw hξ r hSr hrS Lin Lout hcase
        rw [min_eq_right hi]
        exact hmono hCsB h
  -- the sum of the terms
  have hsign : ∀ k : Option (Fin (N₁ + i₀) × Bool),
      (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G) k).sign = 1 ∨
        (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G) k).sign = -1 := by
    rintro (_ | ⟨i, _ | _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hsum := HasTrialCost.sum (hnet F hF) fun k => (hterm k).sign (hsign k)
  have hf : (fun x z a => (X x).slopeVolt z a) = fun x z a =>
      ∑ k, (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G) k).sign *
        ((X x).termPot k (intVec z) * cellFlatVolt (vecGrad ξ (intVec z)) a) := by
    funext x z a
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]
    rfl
  have hh : (fun x z a => (X x).slopeCurrent z a) = fun x z a =>
      ∑ k, (chainTerm (stripMean E K N₁ G (m := N₁ + i₀)) (stripSkew N₁ G) k).sign *
        faceFlux ((X x).termField k) z a := rfl
  rw [hf, hh]
  refine hsum.mono ?_
  have hcard := card_terms_le (N₁ := N₁) (i₀ := i₀) (ε := δ / 4) (σ := Exterior.sig / 2) hK hU
    hCl (by norm_num [Exterior.sig]) (by positivity) (hGd N₁ le_rfl).one_le_radius
    hFd.radius_le hchain.last_le
  rw [← hA] at hcard
  have hcard' : (Fintype.card (Option (Fin (N₁ + i₀) × Bool)) : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * K) ^ A * F.U ^ (δ / 4)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard
  refine (mul_le_mul_left (pow_le_pow_left' hcard' 2) _).trans_eq ?_
  rw [hB, ← mul_assoc]
  congr 1
  rw [lossFactor, lossFactor, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e1 : ((2 * K) ^ A) ^ 2 = (2 * K) ^ (2 * A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]
    congr 1
    push_cast
    ring
  have e2 : (F.U ^ (δ / 4)) ^ 2 = F.U ^ (δ / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    congr 1
    push_cast
    ring
  have e3 : F.U ^ δ = F.U ^ (δ / 2) * F.U ^ (δ / 2) := by
    rw [← Real.rpow_add hU0, add_halves]
  rw [mul_pow, e1, e2, e3, Real.rpow_add h2K0]
  ring

end HDHC.X7.Slope
