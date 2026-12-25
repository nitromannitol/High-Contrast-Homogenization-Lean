module

public import HDHC.Proofs.Closing.Means
public import HDHC.Proofs.Exterior.StripSlope.Diff

/-!
# The differences of the first list

Helper of `StripSlope.Stmt`. For `i < N₁` the second moments of the potential and of the skew
potential of `P_{Z_{i+1}} - P_{Z_i}` are those of `DifferenceCost` (C20a), with `D = U^{C₂₀/N₁} S_Z`
up to the loss, and `(U / Z) D² ‖M_Z‖ / w²` is at most the loss since `Z ≤ U^{1-η₉}`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X7.Slope

variable {d : ℕ}

theorem exists_first_cost (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (m₀ : ℕ) (hd : 3 ≤ d)
    (h𝔟 : 2000 ≤ 𝔟.compare) (hE₀ : IsThreshold d 𝔟 E₀) (hm₀ : 2 ≤ m₀)
    (hCB : CompactBound d 𝔟 E₀ Exterior.bet (1 / 4) m₀) : ∃ C₂₀ : ℝ, 0 ≤ C₂₀ ∧
    ∀ (N₁ : ℕ) (c E : ℝ), 1 ≤ N₁ → 4 * C₂₀ ≤ Exterior.eta * N₁ → 1 ≤ c → E₀ (1 / 4) c ≤ E →
    ∀ Cl : ℝ, 0 ≤ Cl → ∃ Gw : ℝ, 0 ≤ Gw ∧ ∀ (s : WalkConst) (C₀ δ₁ MT : ℝ)
      (cw : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < δ₁ → ∀ ρ χ : Vec d → ℝ, IsBump ρ → IsBump χ →
    ∀ (M : ℕ → ℝ) (κ δ : ℝ), 0 ≤ κ → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ (F : Level d n S) (G : ℕ → Level d n S), IsLevel V c F →
      (∀ i ≤ N₁, IsLevel V c (G i)) → (G 0).U = 1 →
      (∀ i < N₁, IsReduction V 𝔟.compare (G i) (G (i + 1)) ∧
        (G (i + 1)).U ≤ F.U ^ (1 / (N₁ : ℝ)) * (G i).U) →
      IsReduction V 𝔟.compare (G N₁) F → (∀ i ≤ N₁, (G i).U ≤ F.U ^ (1 - Exterior.eta)) →
      (∀ i ≤ N₁, IsLevelData Exterior.bet E K Cl F.U (G i)) →
      ∀ (mF : Sample d S → Contact d n → ℝ) (κF T₀ : ℝ), IsMassLevel 𝔟 s K c V F mF κF → 1 ≤ T₀ →
      T₀ ≤ (2 * K * F.U) ^ MT → HasDecay (F.walkEnv V mF κF) K F.U T₀ (1 / 4) C₀ δ₁ cw →
      (∀ i ≤ N₁, ∃ (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
        IsMassLevel 𝔟 s K c V (G i) m κ₀) →
      (∀ i ≤ N₁, ∀ᵐ x ∂V.law, ∀ z, ∀ f k : Terminal d n → ℝ, IsZeroTotal k →
        unitPrice F.U (F.field x z) f k ≤ κ * unitPrice (G i).U ((G i).field x z) f k) →
      ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∀ (z₀ : Fin d → ℤ) (L : ℕ) (ξ : Vec d → ℝ) (Cw w : ℝ), 1 ≤ L → Gw + Cl + 2 ≤ Cw →
      w = (2 * K) ^ Cw * F.U ^ (1 - Exterior.eta / 8) → IsStrip z₀ L w M ξ →
      ∀ i < N₁, ∀ Lin Lout : Mat d,
        (Lin = (G i).L Exterior.bet (1 / 4) E K ∧
            Lout = (G (i + 1)).L Exterior.bet (1 / 4) E K) ∨
          (Lin = (G (i + 1)).L Exterior.bet (1 / 4) E K ∧
            Lout = (G i).L Exterior.bet (1 / 4) E K) →
        HasTrialCost V F z₀ L (diffVolt χ ξ Lin Lout b u₁ u₂)
          (diffCurr F ρ χ ξ Lin Lout (G i).Km b u₁ u₂)
          (lossFactor K F.U C δ * ENNReal.ofReal (w * (L : ℝ) ^ (d - 1))) := by
  have hd1 : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  have hβ : IsShape Exterior.bet (1 / 4) := by
    refine ⟨?_, ?_, le_rfl, by norm_num⟩ <;> norm_num [Exterior.bet, Exterior.eps]
  obtain ⟨C₂₀, hC₂₀, hDC⟩ := DifferenceCost.proof d Exterior.bet (1 / 4) m₀ hd hβ hm₀
  refine ⟨C₂₀, hC₂₀, fun N₁ c E hN hNC hc hE Cl hCl => ?_⟩
  obtain ⟨Gw, hGw, hdiff⟩ := exists_diff_cost d 𝔟 E₀ m₀ hd h𝔟 hE₀ hm₀ hCB c E hc hE Cl hCl
  have hE0 : 0 ≤ E := (hE₀.nonneg (1 / 4) c).trans hE
  refine ⟨Gw, hGw, fun s C₀ δ₁ MT cw hδ₁ ρ χ hρ hχ M κ δ hκ hδ => ?_⟩
  obtain ⟨CD, hCD, hDC⟩ := hDC 𝔟 E₀ h𝔟 hE₀ hCB N₁ c E hN hc hE ρ χ hρ hχ (δ / 3)
    (by positivity)
  set a : ℝ := CD + 2 * E + Cl with ha
  have ha0 : 0 ≤ a := by positivity
  obtain ⟨C, hC, hdiff⟩ := hdiff s C₀ δ₁ MT cw hδ₁ ρ χ hρ hχ M (Cl + Cl) a κ δ
    (add_nonneg hCl hCl) ha0 hκ hδ
  refine ⟨C, hC, ?_⟩
  intro n S _ _ V K hn hK hV F G hF hlevel hstart hstep hlast hGU hGd mF κF T₀ hmF hT1 hTM hdec
    hmG htr b u₁ u₂ hb hu z₀ L ξ Cw w hL hCw hw hξ i hi Lin Lout hcase
  have := hV.isProbabilityMeasure
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K hU
  set Z := G i with hZdef
  have hZ := hlevel i hi.le
  have hZd := hGd i hi.le
  have hZd' := hGd (i + 1) hi
  have hZ1 := hZ.one_le
  have hZ0 : 0 < Z.U := by linarith
  have hZU : Z.U ≤ F.U := (hGU i hi.le).trans <| by
    nth_rw 2 [← Real.rpow_one F.U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.eta])
  obtain ⟨mZ, κZ, hmZ⟩ := hmG i hi.le
  obtain ⟨hw1, -, hw2, -, -⟩ := width_facts hK hU hZ1 (hGU i hi.le) hGw hCl hCw hw
    hZd.norm_length
  have hw0 : 0 < w := by linarith
  set r : ℝ := Z.radius Exterior.bet (1 / 4) E K with hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hZd.one_le_radius
  set e₁ : ℝ := 2 * C₂₀ / N₁ with he₁
  set D : ℝ := √((2 * K) ^ CD * F.U ^ (δ / 3) * F.U ^ e₁ * r ^ 2) with hD
  have hDpos : 0 < (2 * K) ^ CD * F.U ^ (δ / 3) * F.U ^ e₁ * r ^ 2 := by positivity
  have hD0 : 0 < D := Real.sqrt_pos.2 hDpos
  have hD2 : D ^ 2 = (2 * K) ^ CD * F.U ^ (δ / 3) * F.U ^ e₁ * r ^ 2 := Real.sq_sqrt hDpos.le
  -- the number `(U / Z) D² ‖M_Z‖ / w²`
  have hX : F.U / Z.U * (D ^ 2 * opNorm Z.M / w ^ 2) ≤ (2 * K) ^ a * F.U ^ (δ / 3) := by
    have hsq : √(opNorm Z.M) ≤ (2 * K) ^ Cl * √Z.U := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hZd.norm_le.trans ?_⟩
      rw [mul_pow, Real.sq_sqrt hZ0.le]
      refine mul_le_mul_of_nonneg_right ?_ hZ0.le
      exact le_self_pow₀ (Real.one_le_rpow h2K hCl) two_ne_zero
    have h1 : r ^ 2 * opNorm Z.M ≤
        (2 * K) ^ (2 * E) * (2 * K) ^ Cl * (Z.U ^ (2 * Exterior.bet + 1 / 2) * √Z.U) := by
      rw [hr, hZd.radius_sq]
      refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
      ring
    have h2 : Z.U ^ (2 * Exterior.bet + 1 / 2) * √Z.U = Z.U ^ (2 * Exterior.bet) * Z.U := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hZ0, ← Real.rpow_add_one hZ0.ne']
      congr 1
      ring
    have h3 : F.U / Z.U * (D ^ 2 * opNorm Z.M / w ^ 2) =
        (2 * K) ^ CD * F.U ^ (δ / 3) * (r ^ 2 * opNorm Z.M / Z.U) *
          (F.U ^ e₁ * F.U / w ^ 2) := by
      rw [hD2]
      field_simp
    have h4 : r ^ 2 * opNorm Z.M / Z.U ≤
        (2 * K) ^ (2 * E) * (2 * K) ^ Cl * Z.U ^ (2 * Exterior.bet) := by
      rw [div_le_iff₀ hZ0, mul_assoc _ (Z.U ^ (2 * Exterior.bet)), ← h2]
      exact h1
    have h5 : Z.U ^ (2 * Exterior.bet) * (F.U ^ e₁ * F.U / w ^ 2) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (by positivity)]
      have h6 : Z.U ^ (2 * Exterior.bet) ≤ F.U ^ ((1 - Exterior.eta) * (2 * Exterior.bet)) := by
        rw [Real.rpow_mul hU0.le]
        exact Real.rpow_le_rpow hZ0.le (hGU i hi.le)
          (by norm_num [Exterior.bet, Exterior.eps])
      have h7 : e₁ ≤ Exterior.eta / 2 := by
        rw [he₁, div_le_iff₀ (by exact_mod_cast hN)]
        linarith
      have h8 : (1 - Exterior.eta) * (2 * Exterior.bet) + (e₁ + 1) ≤ 2 - Exterior.eta / 4 := by
        have h9 : (1 - Exterior.eta) * (2 * Exterior.bet) ≤ 1 - 3 * Exterior.eta / 4 := by
          norm_num [Exterior.eta, Exterior.bet, Exterior.eps]
        linarith
      refine le_trans ?_ hw2
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hU h8)
      rw [Real.rpow_add hU0, Real.rpow_add_one hU0.ne']
      exact mul_le_mul_of_nonneg_right h6 (by positivity)
    rw [h3]
    have h10 : (2 * K) ^ a = (2 * K) ^ CD * ((2 * K) ^ (2 * E) * (2 * K) ^ Cl) := by
      rw [ha, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0, add_assoc]
    calc (2 * K) ^ CD * F.U ^ (δ / 3) * (r ^ 2 * opNorm Z.M / Z.U) * (F.U ^ e₁ * F.U / w ^ 2)
        ≤ (2 * K) ^ CD * F.U ^ (δ / 3) *
            ((2 * K) ^ (2 * E) * (2 * K) ^ Cl * Z.U ^ (2 * Exterior.bet)) *
              (F.U ^ e₁ * F.U / w ^ 2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity))
            (by positivity)
      _ = (2 * K) ^ a * F.U ^ (δ / 3) *
            (Z.U ^ (2 * Exterior.bet) * (F.U ^ e₁ * F.U / w ^ 2)) := by
          rw [h10]; ring
      _ ≤ (2 * K) ^ a * F.U ^ (δ / 3) * 1 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := mul_one _
  -- the two matrices
  have hsc : ∀ {W : Level d n S}, IsLevelData Exterior.bet E K Cl F.U W →
      (W.L Exterior.bet (1 / 4) E K).PosDef ∧
        opNorm (W.L Exterior.bet (1 / 4) E K) + opNorm (W.L Exterior.bet (1 / 4) E K)⁻¹ ≤
          (2 * K * F.U) ^ (Cl + Cl) := fun {W} h =>
    h.scaled _ Cl h.one_le_radius hCl h.radius_le
  have hnn : ∀ A : Mat d, 0 ≤ opNorm A := fun A => CompactK5.opNorm_nonneg' A
  have hZsc := hsc hZd
  have hZsc' := hsc hZd'
  have hLin : Lin.PosDef ∧ opNorm Lin + opNorm Lin⁻¹ ≤ (2 * K * F.U) ^ (Cl + Cl) := by
    rcases hcase with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · exact hZsc
    · exact hZsc'
  have hLout : Lout.PosDef ∧ opNorm Lout + opNorm Lout⁻¹ ≤ (2 * K * F.U) ^ (Cl + Cl) := by
    rcases hcase with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    · exact hZsc'
    · exact hZsc
  have hnr : opNorm (r • Z.A) ≤ (2 * K * F.U) ^ (Cl + Cl) :=
    le_trans (le_add_of_nonneg_right (hnn _)) hZsc.2
  refine hdiff n S V K hn hK hV F Z hF hZU mF mZ κF κZ T₀ hmF hmZ hT1 hTM hdec (htr i hi.le)
    b u₁ u₂ hb hu z₀ L ξ Cw w r D hL hCw hw (hGU i hi.le) hξ hZd le_rfl hD0 hX Lin Lout hLin.1
    hLout.1 hLin.2 hLout.2 hnr ?_
  intro y ν hν k hk j
  -- C20a
  have h := hDC n S V K hn hK hV F G hF hlevel hstart hstep hlast b u₁ u₂ ξ hb hu
  obtain ⟨Lm, hLm⟩ : ∃ Lm : Fin (N₁ + 1) → Mat d, Lm = fun l : Fin (N₁ + 1) =>
    (G l).L Exterior.bet (1 / 4) E K := ⟨_, rfl⟩
  obtain ⟨Km, hKm⟩ : ∃ Km : Fin N₁ → Bool → Mat d, Km = fun (l : Fin N₁) (_ : Bool) =>
    (G l).Km := ⟨_, rfl⟩
  rw [← hLm, ← hKm] at h
  obtain ⟨ς, hς1, hς2⟩ : ∃ ς : Bool, (chainTerm Lm Km (some (⟨i, hi⟩, ς))).inner = some Lin ∧
      (chainTerm Lm Km (some (⟨i, hi⟩, ς))).outer = Lout := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨true, by rw [h1, hLm]; rfl, by rw [h2, hLm]; rfl⟩
    · exact ⟨false, by rw [h1, hLm]; rfl, by rw [h2, hLm]; rfl⟩
  have hskew : (chainTerm Lm Km (some (⟨i, hi⟩, ς))).skew = Z.Km := by
    rw [hKm]
    cases ς <;> rfl
  have h' := ((h y ν hν).1) ⟨i, hi⟩ ς k (by omega) j
  have hmat : Lm (⟨i, hi⟩ : Fin N₁).castSucc = r • Z.A := by
    rw [hLm]
    rfl
  have hpot : ∀ x : Sample d S, (minCut F ρ χ ξ b u₁ u₂ Lm Km x).termPot (some (⟨i, hi⟩, ς)) =
      TrialLoad.termPhi χ Lin Lout b u₁ u₂ x := by
    intro x
    change meanDiff χ (chainTerm Lm Km (some (⟨i, hi⟩, ς))).inner
      (chainTerm Lm Km (some (⟨i, hi⟩, ς))).outer (potential b.1 (u₁ x + u₂ x)) = _
    rw [hς1, hς2]
    rfl
  have hsig : ∀ x : Sample d S, skewPotential χ (chainTerm Lm Km (some (⟨i, hi⟩, ς))).outer
      (driftField χ (chainTerm Lm Km (some (⟨i, hi⟩, ς))).inner
        (chainTerm Lm Km (some (⟨i, hi⟩, ς))).skew (minCut F ρ χ ξ b u₁ u₂ Lm Km x).F
        (minCut F ρ χ ξ b u₁ u₂ Lm Km x).J) =
      TrialLoad.termSigma F ρ χ Lin Lout Z.Km b u₁ u₂ x := by
    intro x
    rw [hς1, hς2, hskew]
    rfl
  have hR : F.U * D ^ 2 = (2 * K) ^ CD * F.U ^ (δ / 3) * (F.U ^ e₁ * F.U * r ^ 2) := by
    rw [hD2]; ring
  have hR' : F.U / Z.U * D ^ 2 =
      (2 * K) ^ CD * F.U ^ (δ / 3) * (F.U ^ e₁ * F.U / Z.U * r ^ 2) := by
    rw [hD2]; ring
  have hloss : ∀ t : ℝ, lossFactor K F.U CD (δ / 3) * ENNReal.ofReal t =
      ENNReal.ofReal ((2 * K) ^ CD * F.U ^ (δ / 3) * t) := fun t => by
    rw [lossFactor, ← ENNReal.ofReal_mul (by positivity)]
  simp only [hloss, hpot, hsig, hmat] at h'
  rw [hR, hR']
  exact h'

end HDHC.X7.Slope
