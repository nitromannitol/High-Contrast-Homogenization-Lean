module

public import HDHC.Proofs.Compact.TrialCost
public import HDHC.Proofs.Exterior.StripLocal.Cells
public import HDHC.Proofs.Exterior.StripLocal.Linear

/-!
# Rules for costs, and the reduction to normalized loads

Helper of `WideStripSlope.Stmt`, `WideStripLocal.Stmt` and `WideBandPrice.Stmt`. Sums, multiples and
almost sure changes of pairs with a cost; all terms of a strip vanish for constant solutions, so a
bound for the loads with `𝒢_U(b) = 1` gives the bound for every load with the factor `𝒢_U(b)`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.X6 (exists_cellData isMinimizer_smul)
open HDHC.X7 (centeredPrice_sum_le centeredPrice_smul centeredPrice_zero centeredPrice_nonneg scaled
  minCut_smul potential_const zero_load)

namespace HDHC.H8

variable {d n m : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {F : Level d n S}
  {z₀ : Fin d → ℤ} {L : ℕ}

/-- Almost every cell map of the level is an irreducible network. -/
def HasNetworks (V : CellEnv d S) (F : Level d n S) : Prop :=
  ∀ᵐ x ∂V.law, ∀ z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z)

theorem hasNetworks_of_level [StandardBorelSpace S] (𝔟 : CompactBase) (hd : 3 ≤ d) {c K : ℝ}
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) (hF : IsLevel V c F) :
    HasNetworks V F := by
  obtain ⟨c₁, _, -, -, hcell⟩ := exists_cellData 𝔟 hd hc
  obtain ⟨hreg, -⟩ := hcell n S V K hn hK hV F hF
  filter_upwards [hreg] with x hx z
  exact ⟨(hx z).2.isNetwork, (hx z).2.isIrreducible⟩

/-! ## Rules for costs -/

theorem hasCost_zero [NeZero d] (B : ℝ≥0∞) : HasCost V F z₀ L 0 0 B := by
  refine ⟨0, measurable_const, by simp, .of_forall fun x => ?_⟩
  simp [centeredPrice_zero]

theorem hasCost_congr {f f' h h' : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B : ℝ≥0∞}
    (hc : HasCost V F z₀ L f h B)
    (he : ∀ᵐ x ∂V.law, ∀ z ∈ cubeCells z₀ L, f' x z = f x z ∧ h' x z = h x z) :
    HasCost V F z₀ L f' h' B := by
  obtain ⟨g, hg, hB, hle⟩ := hc
  refine ⟨g, hg, hB, ?_⟩
  filter_upwards [hle, he] with x h1 h2
  refine le_of_eq_of_le (Finset.sum_congr rfl fun z hz => ?_) h1
  rw [(h2 z hz).1, (h2 z hz).2]

theorem hasCost_sum [NeZero d] (hn : HasNetworks V F) {ι : Type*} (s : Finset ι)
    {f h : ι → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B : ι → ℝ≥0∞}
    (hc : ∀ i ∈ s, HasCost V F z₀ L (f i) (h i) (B i)) :
    HasCost V F z₀ L (fun x z => ∑ i ∈ s, f i x z) (fun x z => ∑ i ∈ s, h i x z)
      (s.card * ∑ i ∈ s, B i) := by
  classical
  have hc' : ∀ i, ∃ g : Sample d S → ℝ≥0∞, i ∈ s → Measurable g ∧ ∫⁻ x, g x ∂V.law ≤ B i ∧
      ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L,
        ENNReal.ofReal (centeredPrice F.U (F.field x z) (f i x z) (h i x z)) ≤ g x := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨g, hg⟩ := hc i hi
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose g hg using hc'
  have hgm : ∀ i ∈ s, Measurable (g i) := fun i hi => (hg i hi).1
  refine ⟨fun x => (s.card : ℝ≥0∞) * ∑ i ∈ s, g i x,
    (Finset.measurable_fun_sum s hgm).const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul _ (Finset.measurable_fun_sum s hgm), lintegral_finsetSum s hgm]
    exact mul_le_mul_right (Finset.sum_le_sum fun i hi => (hg i hi).2.1) _
  · have hall : ∀ᵐ x ∂V.law, ∀ i ∈ s, ∑ z ∈ cubeCells z₀ L,
        ENNReal.ofReal (centeredPrice F.U (F.field x z) (f i x z) (h i x z)) ≤ g i x :=
      (ae_ball_iff s.countable_toSet).2 fun i hi => (hg i hi).2.2
    filter_upwards [hn, hall] with x hx h2
    have h1 : ∀ z, ENNReal.ofReal (centeredPrice F.U (F.field x z) (∑ i ∈ s, f i x z)
          (∑ i ∈ s, h i x z)) ≤ (s.card : ℝ≥0∞) *
        ∑ i ∈ s, ENNReal.ofReal (centeredPrice F.U (F.field x z) (f i x z) (h i x z)) := by
      intro z
      have h0 : ∀ i ∈ s, 0 ≤ centeredPrice F.U (F.field x z) (f i x z) (h i x z) := fun i _ =>
        centeredPrice_nonneg (hx z).1 (hx z).2 _ _ _
      refine (ENNReal.ofReal_le_ofReal (centeredPrice_sum_le (hx z).1 (hx z).2 F.U s
        (fun i => f i x z) fun i => h i x z)).trans_eq ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg h0]
    refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    exact mul_le_mul_right (Finset.sum_le_sum h2) _

theorem hasCost_smul [NeZero d] (hn : HasNetworks V F)
    {f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} {B : ℝ≥0∞}
    (hc : HasCost V F z₀ L f h B) (t : ℝ) :
    HasCost V F z₀ L (fun x z => t • f x z) (fun x z => t • h x z)
      (ENNReal.ofReal (t ^ 2) * B) := by
  obtain ⟨g, hg, hB, hle⟩ := hc
  refine ⟨fun x => ENNReal.ofReal (t ^ 2) * g x, hg.const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul _ hg]
    exact mul_le_mul_right hB _
  · filter_upwards [hn, hle] with x hx h1
    have e : ∀ z, ENNReal.ofReal (centeredPrice F.U (F.field x z) (t • f x z) (t • h x z)) =
        ENNReal.ofReal (t ^ 2) *
          ENNReal.ofReal (centeredPrice F.U (F.field x z) (f x z) (h x z)) := by
      intro z
      rw [centeredPrice_smul (hx z).1 (hx z).2, ENNReal.ofReal_mul (sq_nonneg _)]
    simp only [e, ← Finset.mul_sum]
    exact mul_le_mul_right h1 _

/-! ## Constant solutions -/

theorem kernelMean_const_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {χ : Vec d → ℝ} (hχ : IsBump χ) {Lm : Mat d} (hL : Lm.PosDef) (v : E) :
    kernelMean χ Lm (fun _ => v) = fun _ => v := by
  funext x
  rw [kernelMean_eq_integral_comp χ hL.det_pos, integral_smul_const, hχ.integral, one_smul]

/-- The data of C10 for a zero load and constant solutions. -/
structure IsZeroData (X : CutData d n m) : Prop where
  bump : IsBump X.χ
  posDef : ∀ i, (X.L i).PosDef
  a_eq : X.a = 0
  c_eq : X.c = 0
  H_eq : X.H = 0
  v_eq : ∃ κ : ℝ, X.v = fun _ => κ

theorem zeroData_vanish (hd : 1 ≤ d) {X : CutData d n m} (hX : IsZeroData X) (z : Fin d → ℤ)
    (a : Terminal d n) :
    X.stripVolt z a = 0 ∧ X.stripCurrent z a = 0 ∧ X.slopeVolt z a = 0 ∧
      X.slopeCurrent z a = 0 := by
  obtain ⟨κ, hv⟩ := hX.v_eq
  have hχ := hX.bump
  have hΦ : X.Φ = fun _ => κ := by
    funext y
    unfold CutData.Φ
    rw [hX.a_eq, hv]
    exact potential_const hd κ y
  have hF : X.F = fun _ => 0 := by
    funext y
    unfold CutData.F
    rw [hΦ]
    funext i
    simp [vecGrad]
  have hflux : ∀ (z : Fin d → ℤ) (x : Vec d), cellFlux X.ρ X.c (X.H z) z x = 0 := by
    intro z x
    rw [hX.c_eq, hX.H_eq]
    simp [cellFlux, flatCurrent, vecDot]
  have hJ : X.J = fun _ => 0 := by
    funext x
    unfold CutData.J fluxField
    simp only [hflux, tsum_zero]
  have hmp : X.meanPot = fun _ => κ := by
    unfold CutData.meanPot
    rw [hΦ, kernelMean_const_fun hχ (hX.posDef _)]
  have hmf : X.meanFlux = fun _ => 0 := by
    unfold CutData.meanFlux
    rw [hJ, kernelMean_const_fun hχ (hX.posDef _)]
  have houter : ∀ k : Option (Fin m × Bool), (chainTerm X.L X.K k).outer.PosDef ∧
      ∀ N, (chainTerm X.L X.K k).inner = some N → N.PosDef := by
    intro k
    rcases k with _ | ⟨i, _ | _⟩
    · exact ⟨hX.posDef _, fun N h => by simp [chainTerm] at h⟩
    · refine ⟨hX.posDef i.castSucc, fun N h => ?_⟩
      simp only [chainTerm, Option.some.injEq] at h
      exact h ▸ hX.posDef _
    · refine ⟨hX.posDef i.succ, fun N h => ?_⟩
      simp only [chainTerm, Option.some.injEq] at h
      exact h ▸ hX.posDef _
  have hopt : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (o : Option (Mat d)), (∀ N, o = some N → N.PosDef) → ∀ v : E,
      optMean X.χ o (fun _ => v) = fun _ => v := by
    intro E _ _ _ o ho v
    cases o with
    | none => rfl
    | some N => exact kernelMean_const_fun hχ (ho N rfl) v
  have htp : ∀ k, X.termPot k = fun _ => 0 := by
    intro k
    funext x
    change meanDiff X.χ _ _ X.Φ x = 0
    rw [hΦ]
    unfold meanDiff
    rw [hopt _ (houter k).2, kernelMean_const_fun hχ (houter k).1, sub_self]
  have htf : ∀ k, X.termField k = fun _ => 0 := by
    intro k
    funext x
    change cutField X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).outer
      (chainTerm X.L X.K k).skew X.θ X.Φ X.F X.J x = 0
    have hD : driftField X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).skew X.F X.J =
        fun _ => 0 := by
      unfold driftField
      have h : (fun x => X.J x - (chainTerm X.L X.K k).skew *ᵥ X.F x) = fun _ => (0 : Vec d) := by
        funext y
        rw [hJ, hF]
        simp
      rw [h, hopt _ (houter k).2]
    have hsk : skewPotential X.χ (chainTerm X.L X.K k).outer (fun _ => 0) x = 0 := by
      ext i j
      simp [skewPotential]
    have hmd : meanDiff X.χ (chainTerm X.L X.K k).inner (chainTerm X.L X.K k).outer X.Φ x = 0 :=
      congrFun (htp k) x
    simp only [cutField, hD, hsk, hmd, zero_smul, zero_mulVec, add_zero]
  have hface : ∀ (z : Fin d → ℤ) (a : Terminal d n),
      faceFlux (fun _ => (0 : Vec d)) z a = 0 := by
    intro z a
    simp [faceFlux, vecDot]
  have hslopeV : X.slopeVolt z a = 0 := by
    unfold CutData.slopeVolt
    exact Finset.sum_eq_zero fun k _ => by rw [htp]; simp
  have hslopeC : X.slopeCurrent z a = 0 := by
    unfold CutData.slopeCurrent
    exact Finset.sum_eq_zero fun k _ => by rw [htf, hface, mul_zero]
  have hshift : X.shift z a = 0 := by
    have h : X.shift z a = transferCurrent (fun _ _ => (0 : ℝ)) z a := by
      unfold CutData.shift
      congr 1
      funext z w
      simp [hflux, vecDot]
    rw [h]
    simp [transferCurrent]
  refine ⟨?_, ?_, hslopeV, hslopeC⟩
  · unfold CutData.stripVolt
    rw [hv, hX.a_eq, hmp]
    simp [vecDot]
  · unfold CutData.stripCurrent
    have h1 : (fun y => X.θ y • X.meanFlux y) = fun _ => (0 : Vec d) := by
      funext y
      rw [hmf]
      exact smul_zero _
    have h2 : ∑ k, (chainTerm X.L X.K k).sign * faceFlux (X.termField k) z a = 0 := hslopeC
    rw [h1, hX.H_eq, h2, hshift, hface]
    simp

/-! ## The reduction to normalized loads -/

/-- A bound for the loads with `𝒢_U(b) = 1` gives the bound for every load with the factor
`𝒢_U(b)`, for any pair that is linear in the data and vanishes for constant solutions. -/
theorem normalize [StandardBorelSpace S] {𝔟 : CompactBase} (hd : 3 ≤ d) {c : ℝ} (hc : 1 ≤ c)
    {K : ℝ} (hn : 1 ≤ n)
    (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) (hF : IsLevel V c F) (hnet : HasNetworks V F)
    {ρ χ θ : Vec d → ℝ} (hχ : IsBump χ) {Lm : Fin (m + 1) → Mat d} (hL : ∀ i, (Lm i).PosDef)
    {Km : Fin m → Bool → Mat d}
    (vf cur : CutData d n m → (Fin d → ℤ) → Terminal d n → ℝ)
    (hvs : ∀ X t z a, vf (scaled X t) z a = t * vf X z a)
    (hcs : ∀ X t z a, cur (scaled X t) z a = t * cur X z a)
    (hvz : ∀ X, IsZeroData X → ∀ z a, vf X z a = 0)
    (hcz : ∀ X, IsZeroData X → ∀ z a, cur X z a = 0) {B : ℝ≥0∞}
    (H1 : ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
      ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        IsCubeCorrection V z₀ L y h ∧
        HasCost V F z₀ L (fun x z a => vf (minCut F ρ χ θ b u₁ u₂ Lm Km x) z a + cellVolt (y x) z a)
          (fun x z a => cur (minCut F ρ χ θ b u₁ u₂ Lm Km x) z a + h x z a) B)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (hu : IsMinimizer V F b u₁ u₂) :
    ∃ (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
      IsCubeCorrection V z₀ L y h ∧
      HasCost V F z₀ L (fun x z a => vf (minCut F ρ χ θ b u₁ u₂ Lm Km x) z a + cellVolt (y x) z a)
        (fun x z a => cur (minCut F ρ χ θ b u₁ u₂ Lm Km x) z a + h x z a)
        (ENNReal.ofReal (F.form b) * B) := by
  have : NeZero d := ⟨by omega⟩
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have hsq : 0 < √F.U := Real.sqrt_pos.2 hU0
  have hf : 0 ≤ F.form b := div_nonneg (Level.meanForm_nonneg hF b) (Real.sqrt_nonneg _)
  rcases hf.eq_or_lt with h0 | h0
  · have hb : b = 0 := eq_zero_of_meanForm hF.isMeanMatrix.posDef <| by
      have h1 := h0.symm
      rw [Level.form, div_eq_zero_iff] at h1
      exact h1.resolve_right hsq.ne'
    subst hb
    refine ⟨0, 0, ⟨fun _ => measurable_const, fun _ _ => measurable_const,
      .of_forall fun _ => IsCorrection.zero _⟩, ?_⟩
    refine hasCost_congr (hasCost_zero _) ?_
    filter_upwards [zero_load hd hc hn hK hV hF hu] with x hx z _
    obtain ⟨⟨κ, hκ⟩, hH⟩ := hx
    have hX : IsZeroData (minCut F ρ χ θ 0 u₁ u₂ Lm Km x) :=
      ⟨hχ, hL, rfl, rfl, hH, κ, hκ⟩
    constructor
    · funext a
      rw [hvz _ hX]
      simp [cellVolt]
    · funext a
      rw [hcz _ hX]
      simp
  · set t : ℝ := √(F.form b) with ht
    have ht0 : 0 < t := Real.sqrt_pos.2 h0
    have ht2 : t ^ 2 = F.form b := Real.sq_sqrt hf
    have hform : F.form (t⁻¹ • b) = 1 := by
      have h1 : F.form (t⁻¹ • b) = t⁻¹ ^ 2 * F.form b := by
        rw [Level.form, Level.form, Prod.smul_fst, Prod.smul_snd, meanForm_smul, mul_div_assoc]
      rw [h1, ← ht2, inv_pow, inv_mul_cancel₀ (pow_pos ht0 2).ne']
    obtain ⟨y, h, hcor, hcost⟩ := H1 (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) hform
      (isMinimizer_smul hu _)
    refine ⟨fun x => t • y x, fun x => t • h x, ⟨fun y' => (hcor.measurable_volt y').const_smul t,
      fun z a => (hcor.measurable_current z a).const_smul t, ?_⟩, ?_⟩
    · filter_upwards [hcor.isCorrection] with x hx using hx.smul t
    have h2 := hasCost_smul hnet hcost t
    rw [ht2] at h2
    refine hasCost_congr h2 (.of_forall fun x z _ => ?_)
    have e := minCut_smul F ρ χ θ b u₁ u₂ Lm Km t⁻¹ x
    have hv : ∀ a, vf (minCut F ρ χ θ b u₁ u₂ Lm Km x) z a =
        t * vf (minCut F ρ χ θ (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) Lm Km x) z a := by
      intro a
      rw [e, hvs, mul_inv_cancel_left₀ ht0.ne']
    have hc' : ∀ a, cur (minCut F ρ χ θ b u₁ u₂ Lm Km x) z a =
        t * cur (minCut F ρ χ θ (t⁻¹ • b) (t⁻¹ • u₁) (t⁻¹ • u₂) Lm Km x) z a := by
      intro a
      rw [e, hcs, mul_inv_cancel_left₀ ht0.ne']
    constructor
    · funext a
      rw [hv a, Pi.smul_apply, smul_eq_mul, mul_add]
      rfl
    · funext a
      rw [hc' a, Pi.smul_apply, smul_eq_mul, mul_add]
      rfl

end HDHC.H8
