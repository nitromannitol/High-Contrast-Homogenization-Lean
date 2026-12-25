module

public import HDHC.Proofs.Closing.Costs
public import HDHC.Proofs.Exterior.StripSlope.Diff
public import HDHC.Proofs.Exterior.StripSlope.LongLoads
public import HDHC.Proofs.Exterior.TrialPrices

/-!
# The differences of the second list

Helper of `StripSlope.Stmt`. The means over `r A_W B(0,1)` and `2r A_W B(0,1)` with `S_W ≤ r ≤ S_U
U^{s₀/2}`: `DifferenceCostLong` (C20b) turns the means of the pair of `exists_long_loads` into the
means of the difference, and `exists_diff_cost` gives the cost.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d : ℕ}

theorem exists_second_cost (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ m : ℕ)
    (𝒩 : LevelClass d) (hd : 4 ≤ d) (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀)
    (hm₀ : 2 ≤ m₀) (hCB : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀)
    (hVar : HasVarianceBound d 𝔟 E₀ 𝒩 m) (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ (1 / 4) c ≤ E)
    (Cl : ℝ) (hCl : 0 ≤ Cl) : ∃ Gw : ℝ, 0 ≤ Gw ∧ ∀ (s : WalkConst) (C₀ δ₁ MT : ℝ)
      (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ → ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ →
    ∀ (M : ℕ → ℝ) (κ δ : ℝ), 0 ≤ κ → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
      IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - Exterior.eta) → 𝒩 n S V K F →
      (2 * K) ^ C ≤ F.U → IsLevelData Exterior.bet E K Cl F.U W →
      IsLevelData Exterior.bet E K Cl F.U F →
      ∀ (mF : Sample d S → Contact d n → ℝ) (κF T₀ : ℝ), IsMassLevel 𝔟 s K c V F mF κF → 1 ≤ T₀ →
      T₀ ≤ (2 * K * F.U) ^ MT → HasDecay (F.walkEnv V mF κF) K F.U T₀ (1 / 4) C₀ δ₁ cw →
      (∃ (mW : Sample d S → Contact d n → ℝ) (κW : ℝ), IsMassLevel 𝔟 s K c V W mW κW) →
      (∀ᵐ x ∂V.law, ∀ z, ∀ f k : Terminal d n → ℝ, IsZeroTotal k →
        unitPrice F.U (F.field x z) f k ≤ κ * unitPrice W.U (W.field x z) f k) →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ) (Cw w : ℝ), 1 ≤ L → Gw + Cl + 2 ≤ Cw →
      w = (2 * K) ^ Cw * F.U ^ (1 - Exterior.eta / 8) → IsStrip z₀ L w M ξ →
      ∀ r : ℝ, W.radius Exterior.bet (1 / 4) E K ≤ r →
      r ≤ F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2) →
      ∀ Lin Lout : Mat d,
        (Lin = r • W.A ∧ Lout = (2 * r) • W.A) ∨ (Lin = (2 * r) • W.A ∧ Lout = r • W.A) →
        HasTrialCost V F z₀ L (diffVolt χ ξ Lin Lout b u₁ u₂)
          (diffCurr F ρ χ ξ Lin Lout W.Km b u₁ u₂)
          (lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1))) := by
  have hd3 : 3 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  obtain ⟨b₀, hb₀, hlong⟩ := exists_long_loads d 𝔟 E₀ m₀ m 𝒩 hd h𝔟 hE₀ hm₀ hCB hVar c E hc hE
    Cl hCl
  obtain ⟨Gw, hGw, hdiff⟩ := exists_diff_cost d 𝔟 E₀ m₀ hd3 h𝔟 hE₀ hm₀ hCB c E hc hE Cl hCl
  refine ⟨Gw, hGw, fun s C₀ δ₁ MT cw hδ₁ ρ χ hρ hχ M κ δ hκ hδ => ?_⟩
  set h₀ : ℕ := max m (m₀ + d + 2) with hh₀
  set m₁ : ℕ := h₀ - d - 2 with hm₁
  have hmax : m₀ + d + 2 ≤ h₀ := le_max_right _ _
  have horder : m₁ + d + 2 = h₀ := by omega
  obtain ⟨CL, hCL, hDL⟩ := DifferenceCostLong.proof d 𝔟 m₁ c hd3 hc ρ χ hρ hχ
  obtain ⟨CD, hCD, hlong⟩ := hlong ρ hρ (δ / 3) (by positivity)
  set a : ℝ := CL + CD + b₀ with ha
  have ha0 : 0 ≤ a := by
    have : 0 ≤ CD := le_trans zero_le_one hCD
    positivity
  obtain ⟨CT, hCT, hdiff⟩ := hdiff s C₀ δ₁ MT cw hδ₁ ρ χ hρ hχ M (Cl + 2 + Cl) a κ δ
    (by positivity) ha0 hκ hδ
  refine ⟨max CT CD, le_trans hCT (le_max_left _ _), ?_⟩
  intro n S _ _ V K hn hK hV F W hF hW hred htop h𝒩 hUK hWd hFd mF κF T₀ hmF hT1 hTM hdec hmW
    htr b u₁ u₂ hb hu z₀ L ξ Cw w hL hCw hw hξ r hSr hr Lin Lout hcase
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  have h2KU0 : 0 < 2 * K * F.U := by linarith
  have hWU := hW.one_le
  have hWU0 : 0 < W.U := by linarith
  have hZU : W.U ≤ F.U := by
    rw [htop]
    nth_rw 2 [← Real.rpow_one F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.eta])
  have hUD : (2 * K) ^ CD ≤ F.U :=
    (Real.rpow_le_rpow_of_exponent_le h2K (le_max_right _ _)).trans hUK
  obtain ⟨mW, κW, hmW⟩ := hmW
  obtain ⟨hw1, -, hw2, -, -⟩ := width_facts hK hU hWU htop.le hGw hCl hCw hw hWd.norm_length
  have hw0 : 0 < w := by linarith
  have hSW1 := hWd.one_le_radius
  have hr1 : 1 ≤ r := hSW1.trans hSr
  have hr0 : 0 < r := by linarith
  obtain ⟨D₀, hD₀, hnum, hmeans⟩ := hlong n S V K hn hK hV F W hF hW hred htop h𝒩 hUD hWd hFd
    b u₁ u₂ hb hu w r hw0 hw2 hSr hr
  -- the hypothesis of C20b
  set D : ℝ := √((2 * K) ^ CD * F.U ^ (δ / 3) * D₀ ^ 2) with hDdef
  have hDpos : 0 < (2 * K) ^ CD * F.U ^ (δ / 3) * D₀ ^ 2 := by positivity
  have hD : 0 < D := Real.sqrt_pos.2 hDpos
  have hD2 : D ^ 2 = (2 * K) ^ CD * F.U ^ (δ / 3) * D₀ ^ 2 := Real.sq_sqrt hDpos.le
  have hrad : HasRadiusGE (r • W.A) 1 := by
    have h1 := HasRadiusGE.smul_of_one_le hWd.hasRadius
      ((one_le_div (lt_of_lt_of_le one_pos hSW1)).2 hSr)
    rwa [Level.L, smul_smul, div_mul_cancel₀ _ (lt_of_lt_of_le one_pos hSW1).ne'] at h1
  have hscale : ∀ (l t X : ℝ), r ≤ l → 0 ≤ t → 0 ≤ X →
      ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (t * (X / l ^ 2)) ≤ ENNReal.ofReal (t * X) := by
    intro l t X hrl ht hX
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hl0 : 0 < l := lt_of_lt_of_le hr0 hrl
    have h1 : r ^ 2 / l ^ 2 ≤ 1 :=
      (div_le_one (pow_pos hl0 2)).2 (pow_le_pow_left₀ hr0.le hrl 2)
    have e : r ^ 2 * (t * (X / l ^ 2)) = t * X * (r ^ 2 / l ^ 2) := by ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg ht hX) h1
  have h20 := hDL n S V K hn hK hV F W hF hW hZU b u₁ u₂ hb hu ξ r D hr0 hrad hD (by
    intro r' hr' χ' hχ' y
    have hrr : r ≤ r' ∧ r' ≤ 2 * r := by
      rcases hr' with rfl | hr'
      · exact ⟨le_rfl, by linarith⟩
      · rw [Set.mem_singleton_iff] at hr'
        rw [hr']
        exact ⟨by linarith, le_rfl⟩
    rw [horder] at hχ'
    have h := hmeans r' hrr.1 hrr.2 χ' hχ' y
    have ht : 0 ≤ (2 * K) ^ CD * F.U ^ (δ / 3) := by positivity
    have e1 : F.U * D ^ 2 = (2 * K) ^ CD * F.U ^ (δ / 3) * (F.U * D₀ ^ 2) := by
      rw [hD2]; ring
    have e2 : F.U / W.U * D ^ 2 = (2 * K) ^ CD * F.U ^ (δ / 3) * (F.U / W.U * D₀ ^ 2) := by
      rw [hD2]; ring
    rw [e1, e2]
    exact ⟨(mul_le_mul_right h.1 _).trans (hscale r' _ _ hrr.1 ht (by positivity)),
      (mul_le_mul_right h.2 _).trans (hscale r' _ _ hrr.1 ht (by positivity))⟩)
  -- the matrices
  have h2r : 2 * r ≤ (2 * K * F.U) ^ (Cl + 2) := by
    have hs : F.U ^ (Exterior.sig / 2) ≤ 2 * K * F.U := by
      refine le_trans ?_ (le_mul_of_one_le_left hU0.le h2K)
      nth_rw 2 [← Real.rpow_one F.U]
      exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.sig])
    have h2 : (2 : ℝ) ≤ 2 * K * F.U := by
      have := one_le_mul_of_one_le_of_one_le hK.le hU
      linarith
    rw [Real.rpow_add h2KU0, Real.rpow_two, sq]
    calc 2 * r ≤ 2 * (F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2)) :=
          mul_le_mul_of_nonneg_left hr zero_le_two
      _ ≤ (2 * K * F.U) * ((2 * K * F.U) ^ Cl * (2 * K * F.U)) :=
          mul_le_mul h2 (mul_le_mul hFd.radius_le hs (by positivity) (by positivity))
            (mul_nonneg (le_trans (le_trans zero_le_one hFd.one_le_radius) le_rfl)
              (by positivity)) (by positivity)
      _ = _ := by ring
  have hsc1 := hWd.scaled r (Cl + 2) hr1 (by positivity) (le_trans (by linarith) h2r)
  have hsc2 := hWd.scaled (2 * r) (Cl + 2) (by linarith) (by positivity) h2r
  have hLin : Lin.PosDef ∧ opNorm Lin + opNorm Lin⁻¹ ≤ (2 * K * F.U) ^ (Cl + 2 + Cl) := by
    rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact hsc1
    · exact hsc2
  have hLout : Lout.PosDef ∧ opNorm Lout + opNorm Lout⁻¹ ≤ (2 * K * F.U) ^ (Cl + 2 + Cl) := by
    rcases hcase with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    · exact hsc2
    · exact hsc1
  have hnr : opNorm (r • W.A) ≤ (2 * K * F.U) ^ (Cl + 2 + Cl) :=
    le_trans (le_add_of_nonneg_right (CompactK5.opNorm_nonneg' _)) hsc1.2
  set D₁ : ℝ := √((2 * K) ^ CL * D ^ 2) with hD₁def
  have hD₁pos : 0 < (2 * K) ^ CL * D ^ 2 := by positivity
  have hD₁ : 0 < D₁ := Real.sqrt_pos.2 hD₁pos
  have hD₁2 : D₁ ^ 2 = (2 * K) ^ CL * D ^ 2 := Real.sq_sqrt hD₁pos.le
  have hX : F.U / W.U * (D₁ ^ 2 * opNorm W.M / w ^ 2) ≤ (2 * K) ^ a * F.U ^ (δ / 3) := by
    have e : F.U / W.U * (D₁ ^ 2 * opNorm W.M / w ^ 2) =
        (2 * K) ^ CL * (2 * K) ^ CD * F.U ^ (δ / 3) *
          (F.U / W.U * (D₀ ^ 2 * opNorm W.M / w ^ 2)) := by
      rw [hD₁2, hD2]; ring
    rw [e, ha, Real.rpow_add h2K0, Real.rpow_add h2K0]
    refine (mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq ?_
    ring
  have hbound := hdiff n S V K hn hK hV F W hF hZU mF mW κF κW T₀ hmF hmW hT1 hTM hdec htr
    b u₁ u₂ hb hu z₀ L ξ Cw w r D₁ hL hCw hw htop.le hξ hWd hSr hD₁ hX Lin Lout hLin.1
    hLout.1 hLin.2 hLout.2 hnr (by
      intro y ν hν k hk j
      obtain ⟨Lm, hLm⟩ : ∃ Lm : Fin 2 → Mat d, Lm = ![r • W.A, (2 * r) • W.A] := ⟨_, rfl⟩
      obtain ⟨Km, hKm⟩ : ∃ Km : Fin 1 → Bool → Mat d, Km = fun _ _ => W.Km := ⟨_, rfl⟩
      obtain ⟨ς, hς1, hς2⟩ : ∃ ς : Bool, (chainTerm Lm Km (some (0, ς))).inner = some Lin ∧
          (chainTerm Lm Km (some (0, ς))).outer = Lout := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨true, by rw [h1, hLm]; rfl, by rw [h2, hLm]; rfl⟩
        · exact ⟨false, by rw [h1, hLm]; rfl, by rw [h2, hLm]; rfl⟩
      have hskew : (chainTerm Lm Km (some (0, ς))).skew = W.Km := by
        rw [hKm]
        cases ς <;> rfl
      have h := h20 y ν ς hν k (by omega) j
      rw [← hLm, ← hKm] at h
      have hpot : ∀ x : Sample d S, (minCut F ρ χ ξ b u₁ u₂ Lm Km x).termPot (some (0, ς)) =
          TrialLoad.termPhi χ Lin Lout b u₁ u₂ x := by
        intro x
        change meanDiff χ (chainTerm Lm Km (some (0, ς))).inner
          (chainTerm Lm Km (some (0, ς))).outer (potential b.1 (u₁ x + u₂ x)) = _
        rw [hς1, hς2]
        rfl
      have hsig : ∀ x : Sample d S, skewPotential χ (chainTerm Lm Km (some (0, ς))).outer
          (driftField χ (chainTerm Lm Km (some (0, ς))).inner
            (chainTerm Lm Km (some (0, ς))).skew (minCut F ρ χ ξ b u₁ u₂ Lm Km x).F
            (minCut F ρ χ ξ b u₁ u₂ Lm Km x).J) =
          TrialLoad.termSigma F ρ χ Lin Lout W.Km b u₁ u₂ x := by
        intro x
        rw [hς1, hς2, hskew]
        rfl
      simp only [hpot, hsig] at h
      have hge : ∀ t : ℝ, 0 ≤ t → (2 * K) ^ CL * (t * D ^ 2) = t * D₁ ^ 2 := fun t _ => by
        rw [hD₁2]; ring
      rw [hge F.U hU0.le, hge (F.U / W.U) (by positivity)] at h
      exact h)
  obtain ⟨y, h', hcorr, hcost⟩ := hbound
  refine ⟨y, h', hcorr, hcost.mono (mul_le_mul_left ?_ _)⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _)) (by positivity))

end HDHC.X7.Slope
