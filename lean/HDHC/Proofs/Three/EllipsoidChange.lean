module

public import HDHC.Proofs.Three.EllipsoidChange.Constants
public import HDHC.Proofs.Three.EllipsoidChange.Pair
public import HDHC.Proofs.Three.EllipsoidChange.Sources
public import HDHC.Proofs.Three.LongRecord.Records
public import HDHC.Proofs.ThreeStart.CubeMeans
public import HDHC.Statements.Three.CorrectedObservation
public import HDHC.Statements.Three.EllipsoidChange
public import HDHC.Statements.Three.SlopeCorrection
public import HDHC.Statements.Three.SmoothedVoltage

/-!
# The change of a test when the networks change on ellipsoids: assembly

The order of the constants: the constant `c` of `TransferPair`; the loss `δ' = δ / (2 c + 4)` of the
three estimates with an event; their enlargements `G₁`, `G_a`, `G_b`; the enlargement `G`; the
exponent `w₀` and the region `M₂`; the region `M₃`, which contains `D⁺`; the constants of the
events; `C`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.EllChange

variable {d n : ℕ}

/-- The estimate for two samples, with sums in `[0, ∞]`. The four sets `Da`, `Db`, `N`, `D'` are the
enlargements of `D`; the numbers of the three estimates are bounded by `q`. -/
theorem change_le (hd : 1 ≤ d) {c₁ c₀ : ℝ} (hmain : PairBound d c₁ c₀)
    {U κ₀ t q : ℝ} {k : ℕ} {A₁ A₂ : (Fin d → ℤ) → CellMap d n} {H₁ H₂ : (Fin d → ℤ) → ℝ}
    {m₁ m₂ : Contact d n → ℝ} {K : Mat d} (p : Vec d) (ht : 1 ≤ t)
    (hA₁ : IsNetworkField U c₁ κ₀ A₁ H₁) (hA₂ : IsNetworkField U c₁ κ₀ A₂ H₂)
    (hm₁ : IsSpeedMass c₁ k A₁ H₁ m₁) (hm₂ : IsSpeedMass c₁ k A₂ H₂ m₂) (hK : IsSkewMat K)
    (hq : 1 ≤ q) {D Da Db D' : Set (Fin d → ℤ)} {N B₀ : Finset (Fin d → ℤ)}
    (hD : ContainsChanges D A₁ A₂ m₁ m₂) (hDN : D ⊆ N) (hDa : Da ⊆ N) (hDb : Db ⊆ N)
    (hND : ((N.biUnion (latticeBox 3) : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆ D')
    (hfin : D'.Finite) (hH : ∀ z ∈ D', H₁ z ≤ q ∧ H₂ z ≤ q)
    {χ₀ : Vec d → ℝ} {L : Mat d} (hχ : IsCellCut D N (q / √U) (ellipsoidCut χ₀ L D))
    {Y₁ Y₂ : CorrectedData d n}
    (h0₁ : ∀ z, IsZeroTotal (Y₁.k z)) (h0₂ : ∀ z, IsZeroTotal (Y₂.k z))
    (hB₁ : ∀ z ∉ B₀, Y₁.l z = 0 ∧ Y₁.k z = 0 ∧ ∀ a, Y₁.g (z, a) = 0)
    (hB₂ : ∀ z ∉ B₀, Y₂.l z = 0 ∧ Y₂.k z = 0 ∧ ∀ a, Y₂.g (z, a) = 0)
    (hY : ∀ z ∉ N, Y₁.l z = Y₂.l z ∧ Y₁.k z = Y₂.k z ∧ ∀ a, Y₁.g (z, a) = Y₂.g (z, a))
    {p₀ : (Fin d → ℤ) → ℝ≥0∞} (hp₀ : ∀ z, p₀ z ≠ ∞)
    (hprice : ∑' z : (N : Set (Fin d → ℤ)), ENNReal.ofReal (Y₂.price U t A₂ m₂ z) ≤
      ENNReal.ofReal q * ∑' z : D', p₀ z)
    (hSu : ∀ (v f : Contact d n → ℝ) (l k : (Fin d → ℤ) → Terminal d n → ℝ) (p : Vec d) (P : ℝ),
      SolvesLoaded U A₂ m₂ v f l k Set.univ → 0 ≤ P →
      ∑' z : Da, ENNReal.ofReal (sourceEnergy U t A₂ m₂ v f l k p z) ≤ ENNReal.ofReal P →
      IsCutSmoothing K p t (q * P) (ellipsoidCut χ₀ L D) (kernelMean χ₀ L (cellStep v)) m₁ v)
    (hSw : ∀ (v f : Contact d n → ℝ) (l k : (Fin d → ℤ) → Terminal d n → ℝ) (p : Vec d) (P : ℝ),
      SolvesLoaded U (fun z => (A₁ z)ᵀ) m₁ v f l k Set.univ → 0 ≤ P →
      ∑' z : Da, ENNReal.ofReal (sourceEnergy U t (fun z => (A₁ z)ᵀ) m₁ v f l k p z) ≤
        ENNReal.ofReal P →
      IsCutSmoothing K p t (q * P) (ellipsoidCut χ₀ L D) (kernelMean χ₀ L (cellStep v)) m₂ v)
    (hCu : ∀ (v f : Contact d n → ℝ) (l k : (Fin d → ℤ) → Terminal d n → ℝ) (p : Vec d) (P : ℝ),
      SolvesLoaded U A₂ m₂ v f l k Set.univ → 0 ≤ P →
      ∑' z : Db, ENNReal.ofReal (sourceEnergy U t A₂ m₂ v f l k p z) ≤ ENNReal.ofReal P →
      let a := cutSlope (ellipsoidCut χ₀ L D) (kernelMean χ₀ L (cellStep v)) v
      ∃ (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ),
        IsSlopeCorrection U t (q * P) (fun z => (A₁ z)ᵀ) m₁ a (fun z => -(K *ᵥ a z)) Db y h)
    (hCw : ∀ (v f : Contact d n → ℝ) (l k : (Fin d → ℤ) → Terminal d n → ℝ) (p : Vec d) (P : ℝ),
      SolvesLoaded U (fun z => (A₁ z)ᵀ) m₁ v f l k Set.univ → 0 ≤ P →
      ∑' z : Db, ENNReal.ofReal (sourceEnergy U t (fun z => (A₁ z)ᵀ) m₁ v f l k p z) ≤
        ENNReal.ofReal P →
      let a := cutSlope (ellipsoidCut χ₀ L D) (kernelMean χ₀ L (cellStep v)) v
      ∃ (y : Contact d n → ℝ) (h : (Fin d → ℤ) → Terminal d n → ℝ),
        IsSlopeCorrection U t (q * P) A₂ m₂ a (fun z => K *ᵥ a z) Db y h) :
    ENNReal.ofReal (((∑ z ∈ B₀,
        Y₂.term U A₂ m₂ (affineVolt κ₀ t A₂ m₂ p) (affineCorr κ₀ t A₂ m₂ p) z) -
      ∑ z ∈ B₀, Y₁.term U A₁ m₁ (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p) z) ^ 2) ≤
      ENNReal.ofReal ((21 * c₀ * q ^ (c₀ + 2)) ^ 2) *
        (∑' z : D', (ENNReal.ofReal (Y₁.cost κ₀ U t A₁ m₁ z) + p₀ z)) *
        ∑' z : D', ENNReal.ofReal (localEnergy κ₀ t A₂ m₂ p z + t⁻¹ * vecNormSq p) := by
  have ht0 : 0 < t := by linarith
  have hti : 0 ≤ t⁻¹ := (inv_pos.2 ht0).le
  have hq0 : 0 ≤ q := by linarith
  have m0₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (hm₁.area_le x)
  have m0₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (hm₂.area_le x)
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : (Fin d → ℤ) → ℝ≥0∞, g₁ = fun z =>
    ENNReal.ofReal (Y₁.cost κ₀ U t A₁ m₁ z) + p₀ z := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : (Fin d → ℤ) → ℝ≥0∞, g₂ = fun z =>
    ENNReal.ofReal (localEnergy κ₀ t A₂ m₂ p z + t⁻¹ * vecNormSq p) := ⟨_, rfl⟩
  have f₁ : ∑' z : D', g₁ z ≠ ∞ := tsum_ne_top hfin fun z => by
    rw [hg₁]; exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hp₀ z⟩
  have f₂ : ∑' z : D', g₂ z ≠ ∞ := tsum_ne_top hfin fun z => by
    rw [hg₂]; exact ENNReal.ofReal_ne_top
  have n₁ : ∀ z, 0 ≤ Y₁.cost κ₀ U t A₁ m₁ z := fun z =>
    add_nonneg (add_nonneg ((hA₁.regular z).isNetwork.energy_nonneg _) (mul_nonneg hti
      (faceSum_nonneg (fun x => mul_nonneg (m0₁ x) (sq_nonneg _)) z)))
      (price_nonneg hA₁ m0₁ ht0 h0₁ z).2
  have n₂ : ∀ z, 0 ≤ localEnergy κ₀ t A₂ m₂ p z := fun z =>
    add_nonneg ((hA₂.regular z).isNetwork.energy_nonneg _) (mul_nonneg hti
      (faceSum_nonneg (fun x => mul_nonneg (m0₂ x) (sq_nonneg _)) z))
  have hN' : (N : Set (Fin d → ℤ)) ⊆ D' := (Finset.coe_subset.2 (self_mem_box N)).trans hND
  obtain ⟨R₁, hR₁⟩ : ∃ R₁, R₁ = (∑' z : D', g₁ z).toReal := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂, R₂ = (∑' z : D', g₂ z).toReal := ⟨_, rfl⟩
  have r₁ : 0 ≤ R₁ := hR₁ ▸ ENNReal.toReal_nonneg
  have r₂ : 0 ≤ R₂ := hR₂ ▸ ENNReal.toReal_nonneg
  have o₁ : ENNReal.ofReal R₁ = ∑' z : D', g₁ z := hR₁ ▸ ENNReal.ofReal_toReal f₁
  have o₂ : ENNReal.ofReal R₂ = ∑' z : D', g₂ z := hR₂ ▸ ENNReal.ofReal_toReal f₂
  -- the source energies
  have su : ∀ B : Set (Fin d → ℤ), B ⊆ N → ∑' z : B, ENNReal.ofReal (sourceEnergy U t A₂ m₂
      (affineVolt κ₀ t A₂ m₂ p) (fun y => -(t⁻¹ * affineCorr κ₀ t A₂ m₂ p y)) 0 0 p z) ≤
        ENNReal.ofReal (2 * R₂) := by
    intro B hB
    rw [ENNReal.ofReal_mul two_pos.le, o₂, ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun z : B => ?_).trans
      (ENNReal.tsum_mono_subtype (fun z => ENNReal.ofReal 2 * g₂ z) (hB.trans hN'))
    rw [hg₂]
    dsimp only
    rw [← ENNReal.ofReal_mul two_pos.le]
    exact ENNReal.ofReal_le_ofReal (sourceEnergy_affineVolt_le hd ht hA₂ p z)
  have sw : ∀ B : Set (Fin d → ℤ), B ⊆ N → ∑' z : B, ENNReal.ofReal (sourceEnergy U t
      (fun z => (A₁ z)ᵀ) m₁ (Y₁.adjoint κ₀ U t A₁ m₁)
      (fun y => Y₁.g y - t⁻¹ * Y₁.adjoint κ₀ U t A₁ m₁ y) Y₁.l Y₁.k 0 z) ≤
        ENNReal.ofReal (3 * R₁) := by
    intro B hB
    rw [ENNReal.ofReal_mul three_pos.le, o₁, ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun z : B => ?_).trans
      (ENNReal.tsum_mono_subtype (fun z => ENNReal.ofReal 3 * g₁ z) (hB.trans hN'))
    refine (ENNReal.ofReal_le_ofReal (sourceEnergy_adjoint_le hA₁ m0₁ ht0 h0₁ z)).trans ?_
    rw [ENNReal.ofReal_mul three_pos.le, hg₁]
    exact mul_le_mul_right le_self_add _
  have lu := solvesLoaded_affineVolt hd ht hA₂ hm₂ p
  have lw := solvesLoaded_adjoint hd ht0 hA₁ hm₁.area_le h0₁ hB₁
  obtain ⟨y, h, hyh⟩ := hCu _ _ _ _ p _ lu (by positivity) (su Db hDb)
  obtain ⟨y', h', hyh'⟩ := hCw _ _ _ _ 0 _ lw (by positivity) (sw Db hDb)
  have hP₂ : ∑ z ∈ N, Y₂.price U t A₂ m₂ z ≤ q * R₁ := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => (price_nonneg hA₂ m0₂ ht0 h0₂ z).2,
      ← Finset.tsum_subtype', ENNReal.ofReal_mul hq0, o₁]
    refine hprice.trans (mul_le_mul_right (ENNReal.tsum_le_tsum fun z => ?_) _)
    rw [hg₁]
    exact le_add_self
  have hfinal := hmain n U κ₀ t q R₁ R₂ k A₁ A₂ H₁ H₂ m₁ m₂ K p ht hA₁ hA₂ hm₁ hm₂ hK hq r₁ r₂ D N
    B₀ hD hDN (fun z hz => hH z (hND hz)) _ hχ Y₁ Y₂ h0₁ h0₂ hB₁ hB₂ hY y y' _ _ h h'
    (hSu _ _ _ _ p _ lu (by positivity) (su Da hDa))
    (hSw _ _ _ _ 0 _ lw (by positivity) (sw Da hDa))
    (IsSlopeCorrection.mono hyh le_rfl hDb) (IsSlopeCorrection.mono hyh' le_rfl hDb)
    (hR₂ ▸ sum_le_toReal hND n₂ (fun z => by
      rw [hg₂]; exact ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (mul_nonneg hti (vecNormSq_nonneg p)))) f₂)
    (hR₁ ▸ sum_le_toReal hND n₁ (fun z => by rw [hg₁]; exact le_self_add) f₁) hP₂
  refine (ENNReal.ofReal_le_ofReal hfinal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul r₁, o₁, o₂, hg₁, hg₂]
  exact (mul_assoc _ _ _).symm

end HDHC.EllChange

namespace HDHC

open EllChange

/-- AC17 from its four parts, the identity AC17f, and theorems on the walk. -/
theorem EllipsoidChange_of (hCO : CorrectedObservation.Stmt) (hSV : SmoothedVoltage.Stmt)
    (hSC : SlopeCorrection.Stmt) (hTP : TransferPair.Stmt) (hId : ChangeIdentity.Stmt) :
    EllipsoidChange.Stmt := by
  classical
  intro d 𝔟 E₀ β e m₀ hd hb hth hsh hm₀ hcb s c E M M' δ hc hE hM hM' hδ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨χ₀, hχ₀⟩ := exists_isBump d
  obtain ⟨c₀, hc₀, hmain⟩ := exists_pairBound hId hTP hd1 (le_max_right s.c 1)
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = δ / (2 * c₀ + 4) := ⟨_, rfl⟩
  have hδ0 : 0 < δ' := by rw [hδ']; positivity
  have hδle : δ' ≤ δ := by rw [hδ']; exact div_le_self hδ.le (by linarith)
  obtain ⟨G₁, hG₁, H₁⟩ := hCO d 𝔟 E₀ β e m₀ hd hb hth hsh hm₀ hcb s c E M M' δ' hc hE hM hM' hδ0
  obtain ⟨Ga, hGa, Ha⟩ := hSV d 𝔟 E₀ β e m₀ hd hb hth hsh hm₀ hcb χ₀ hχ₀ s c E M M' δ' hc hE hM
    hM' hδ0
  obtain ⟨Gb, hGb, Hb⟩ := hSC d 𝔟 E₀ β e m₀ hd hb hth hsh hm₀ hcb χ₀ hχ₀ s c E M M' δ' hc hE hM
    hM' hδ0
  obtain ⟨qL, hqL, HL⟩ := H4.exists_opNorm_L_le hth hsh hc hE
  obtain ⟨Cg, hCg, Hg⟩ := lintegral_localEnergy_le d s hd1
  obtain ⟨G₂, hG₂⟩ : ∃ G₂, G₂ = G₁ + Ga + Gb := ⟨_, rfl⟩
  have hG₂0 : 0 ≤ G₂ := by rw [hG₂]; positivity
  obtain ⟨G, hG⟩ : ∃ G, G = G₁ + G₂ + (3 * (d : ℝ) + 2) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨G, hG0, fun w₀ M₂ hw₀ hM₂ => ?_⟩
  obtain ⟨M₃, hM₃⟩ : ∃ M₃, M₃ = M₂ + (M' + (G + qL) + 2) := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁, H₁⟩ := H₁ w₀ M₃ hw₀ (by rw [hM₃]; positivity)
  obtain ⟨Ca, hCa, Ha⟩ := Ha w₀ hw₀
  obtain ⟨Cb, hCb, Hb⟩ := Hb w₀ hw₀
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + Ca + Cb := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by rw [hC₀]; positivity
  refine ⟨C₀ * (2 * c₀ + 4) + 441 * c₀ ^ 2 + Cg + 2, by positivity, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = C₀ * (2 * c₀ + 4) + 441 * c₀ ^ 2 + Cg + 2 := ⟨_, rfl⟩
  rw [← hC]
  have hCC : C₀ + 2 ≤ C := by
    rw [hC]
    nlinarith [mul_nonneg hC₀0 (by linarith : 0 ≤ 2 * c₀ + 3), sq_nonneg c₀]
  intro n S _ _ V K hn hK F m κ₀ hF r T t ht ht' side o B ho z₀ hsupp p W
  have hU : 1 ≤ F.U := hF.level.one_le
  have hK2 : 2 ≤ 2 * K := by linarith
  have hK1 : 1 ≤ 2 * K := by linarith
  have hK0 : 0 < 2 * K := by linarith
  obtain ⟨hT2', hT1⟩ := H4.two_le_timeBound hK hU hM
  have hT2 : 2 ≤ T := hT2'.trans hT1
  have hT0 : 0 < T := by linarith
  have hT1' : 1 ≤ T := by linarith
  obtain ⟨hLp, hLr, hUr⟩ := levelL_facts hd1 hth hsh hc hE hn hK hF.cellEnv hF.level
  have hUt : F.U ≤ t := hUr.trans ht
  have ht1 : 1 ≤ t := hU.trans hUt
  obtain ⟨q, hq⟩ : ∃ q, q = (2 * K) ^ C₀ * T ^ δ' := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := hq ▸ one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK1 hC₀0)
    (Real.one_le_rpow hT1' hδ0.le)
  have q₁ : (2 * K) ^ C₁ * T ^ δ' ≤ q := hq ▸ loss_le hK1 hT0.le (by rw [hC₀]; linarith)
  have qa : (2 * K) ^ Ca * T ^ δ' ≤ q := hq ▸ loss_le hK1 hT0.le (by rw [hC₀]; linarith)
  have qb : (2 * K) ^ Cb * T ^ δ' ≤ q := hq ▸ loss_le hK1 hT0.le (by rw [hC₀]; linarith)
  have q₂ : 2 * q ≤ (2 * K) ^ C * T ^ δ := by
    rw [hq]
    calc 2 * ((2 * K) ^ C₀ * T ^ δ') ≤ (2 * K) ^ (2 : ℝ) * ((2 * K) ^ C₀ * T ^ δ') := by
          gcongr
          rw [Real.rpow_two]
          nlinarith
      _ = (2 * K) ^ (C₀ + 2) * T ^ δ' := by rw [Real.rpow_add hK0]; ring
      _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK1 hCC)
          (Real.rpow_le_rpow_of_exponent_le hT1' hδle) (by positivity) (by positivity)
  obtain ⟨L, hL⟩ : ∃ L, L = F.L β e E K := ⟨_, rfl⟩
  rw [← hL] at hLp hLr
  -- the environment
  obtain ⟨w1, w2, w3, w4⟩ := sideEnv_facts F V m κ₀ side
  have hW := LongRecord.isEnvironment_sideEnv hF.environment side
  obtain ⟨full, hfull0, hfullm, hfull⟩ := LongRecord.exists_measurable_full (WalkW7.ae_good hW)
  obtain ⟨g₁, Y, p₀, B₀, hg₁, hYm, hg₁c, hp₀, hY, hloc⟩ :=
    H₁ n S V K hn hK F m κ₀ hF t ht ht' side o B ho z₀ hsupp
  obtain ⟨ga, hga, hgac, Ha⟩ := Ha n S V K hn hK F m κ₀ hF t ht ht' z₀
  obtain ⟨gb, hgb, hgbc, Hb⟩ := Hb n S V K hn hK F m κ₀ hF t ht ht' z₀
  have hp₀' : ∀ z, p₀ z ≠ ∞ := fun z => ((ENNReal.le_tsum z).trans_lt (hp₀.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))).ne
  have hball : ∀ {a b : ℝ}, a ≤ b → latticeBall z₀ (T ^ a) ⊆ latticeBall z₀ (T ^ b) := fun h z hz =>
    le_trans (show (latticeSize (z - z₀) : ℝ) ≤ _ from hz) (Real.rpow_le_rpow_of_exponent_le hT1' h)
  refine ⟨g₁ ∩ ga ∩ gb ∩ full, fun z x => ENNReal.ofReal ((Y x).cost κ₀ F.U t (W.field x) (m x) z) +
      p₀ z, fun z x => ENNReal.ofReal (localEnergy κ₀ t (W.field x) (m x) p z + t⁻¹ * vecNormSq p),
    ((hg₁.inter hga).inter hgb).inter hfullm, fun z => (hYm z).ennreal_ofReal.add_const _,
    fun z => ?_, ?_, fun x hx => ⟨?_, fun z hz => ?_⟩, fun z => ?_, ?_⟩
  · have h := (W8.isMeasurableEnv hW).localEnergy p t z
    rw [w2, w3] at h
    exact (h.add_const _).ennreal_ofReal
  · exact measure_compl_le hK2 hT0 hC₁ hCa hCb (hC₀ ▸ hCC) hg₁c hgac hgbc
      (by rw [← w1]; exact hfull0)
  · -- the sum of `G₁`
    rw [ENNReal.tsum_add]
    refine (add_le_add (hY x hx.1.1.1).2.2.2.2.1 hp₀).trans ?_
    rw [← two_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [lossFactor, lossFactor, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left q₁ two_pos.le).trans q₂)
  · -- the masses
    refine ((hY x hx.1.1.1).2.2.2.2.2 z (hball (by rw [hM₃]; linarith) hz)).1.trans ?_
    exact q₁.trans ((le_mul_of_one_le_left (by linarith) one_le_two).trans q₂)
  · -- the mean of `G₂`
    have h := Hg n S W K F.U t hK.le hU hUt hW p z
    rw [w1, w2, w3] at h
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine Real.rpow_le_rpow_of_exponent_le hK1 ?_
    have h1 : 0 ≤ C₀ * (2 * c₀ + 4) := by positivity
    rw [hC]
    linarith [sq_nonneg c₀]
  · -- two samples
    intro x₁ hx₁ x₂ hx₂ D hD hch
    obtain ⟨⟨⟨x₁₁, x₁a⟩, x₁b⟩, x₁f⟩ := hx₁
    obtain ⟨⟨⟨x₂₁, x₂a⟩, x₂b⟩, x₂f⟩ := hx₂
    intro D'
    obtain ⟨hcut, Ha⟩ := Ha D hD
    replace Hb := Hb D hD
    rw [← hL] at hcut Ha Hb hY hloc
    have hD' : D' = enlargeCells ((2 * K) ^ G • L) D := by rw [hL]
    rw [hD']
    obtain ⟨N, hNc, hDN, hbox, hpr, hfin, hreg⟩ := enlargements hLp hLr hK2
      ((le_mul_of_one_le_right hK0.le hU).trans hT1) hG₁ hG₂0 hG (by linarith) hqL
      (hL ▸ (HL n S V K hn hK hF.cellEnv F hF.level).trans
        (Real.rpow_le_rpow (by linarith) hT1 hqL))
      (show M' + (G + qL) + 2 ≤ M₃ by rw [hM₃]; linarith) hD
    have hsub : ∀ {a}, a ≤ G₂ → enlargeCells ((2 * K) ^ a • L) D ⊆ N := fun h => by
      rw [hNc]
      exact enlargeCells_mono L D (Real.rpow_nonneg hK0.le _)
        (Real.rpow_le_rpow_of_exponent_le hK1 h)
    obtain ⟨a₁, a₂, a₃, a₄, -, a₆⟩ := hY x₁ x₁₁
    obtain ⟨b₁, b₂, b₃, b₄, -, b₆⟩ := hY x₂ x₂₁
    obtain ⟨n₁, s₁⟩ := hfull x₁ x₁f
    obtain ⟨n₂, s₂⟩ := hfull x₂ x₂f
    rw [w3] at n₁ n₂
    rw [w2] at s₁ s₂
    have hsU : 0 < √F.U := Real.sqrt_pos.2 (by linarith)
    have hTδ : 1 ≤ T ^ δ' := Real.one_le_rpow hT1' hδ0.le
    have hlip : (2 * K) ^ Ca / √F.U ≤ q / √F.U := by
      gcongr
      exact (le_mul_of_one_le_right (Real.rpow_nonneg hK0.le _) hTδ).trans qa
    have hprice : ∑' z : (N : Set (Fin d → ℤ)),
        ENNReal.ofReal ((Y x₂).price F.U t (W.field x₂) (m x₂) z) ≤
        ENNReal.ofReal q * ∑' z : enlargeCells ((2 * K) ^ G • L) D, p₀ z := by
      refine (b₄ _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal q₁) ?_)
      exact ENNReal.tsum_mono_subtype p₀ hpr
    have key := change_le hd1 hmain (U := F.U) (κ₀ := κ₀) (t := t) (q := q) (k := s.k)
      (A₁ := W.field x₁) (A₂ := W.field x₂) (H₁ := W.weights x₁) (H₂ := W.weights x₂)
      (m₁ := m x₁) (m₂ := m x₂) (K := F.sideSkew side) p ht1 n₁ n₂ s₁ s₂
      (isSkewMat_sideSkew F side hF.level.isMeanMatrix.skew) hq1
      (containsChanges_side F V m κ₀ side hch) hDN (hsub (a := Ga) (by rw [hG₂]; linarith))
      (hsub (a := Gb) (by rw [hG₂]; linarith)) hbox hfin
      (fun z hz => ⟨by rw [w4]; exact (a₆ z (hreg hz)).2.trans q₁,
        by rw [w4]; exact (b₆ z (hreg hz)).2.trans q₁⟩)
      (χ₀ := χ₀) (L := L)
      (IsCellCut.mono hcut (hsub (by rw [hG₂]; linarith)) hlip) a₁ b₁ a₂ b₂
      (fun z hz => hloc x₁ x₁₁ x₂ x₂₁ D hch z fun h => hz (hsub (by rw [hG₂]; linarith) h)) hp₀'
      hprice
      (fun v f l k p P hv hP hs => IsCutSmoothing.mono (Ha x₂ x₂a x₁ x₁a side v f l k p P hv hP hs)
        (mul_le_mul_of_nonneg_right qa hP))
      (fun v f l k p P hv hP hs => by
        have h := Ha x₁ x₁a x₂ x₂a (!side) v f l k p P
        dsimp only at h
        rw [sideEnv_not_field, sideSkew_not] at h
        exact IsCutSmoothing.mono (IsCutSmoothing.neg (h hv hP hs))
          (mul_le_mul_of_nonneg_right qa hP))
      (fun v f l k p P hv hP hs => by
        obtain ⟨y, h, H⟩ := Hb x₂ x₂b x₁ x₁b side v f l k p P hv hP hs
        exact ⟨y, h, IsSlopeCorrection.mono H (mul_le_mul_of_nonneg_right qb hP) subset_rfl⟩)
      (fun v f l k p P hv hP hs => by
        have h := Hb x₁ x₁b x₂ x₂b (!side) v f l k p P
        dsimp only at h
        rw [sideEnv_not_field, sideEnv_not_field, sideSkew_not] at h
        obtain ⟨y, h, H⟩ := h hv hP hs
        simp only [transpose_transpose, neg_mulVec, neg_neg] at H
        exact ⟨y, h, IsSlopeCorrection.mono H (mul_le_mul_of_nonneg_right qb hP) subset_rfl⟩)
    rw [a₃ p, b₃ p, (sideEnv_volt F V m κ₀ side p t x₁).1, (sideEnv_volt F V m κ₀ side p t x₁).2,
      (sideEnv_volt F V m κ₀ side p t x₂).1, (sideEnv_volt F V m κ₀ side p t x₂).2]
    refine key.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _)
    rw [hq, hδ']
    refine (EllChange.main_count hK2 hT1' hc₀).trans (loss_le hK1 hT0.le ?_)
    rw [hC]
    linarith

end HDHC
