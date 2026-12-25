module

public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Three.CorrectedObservation.Unit
public import HDHC.Statements.Three.CorrectedObservation

/-!
# The corrected test and its price

`CorrectedObservation.proof` proves `CorrectedObservation.Stmt`:

The patch corrections and their bound are C3a (`LowerLevelLoads`); the good event is that of C3b
(`GoodPatches`) and of the moments of the masses (`LossMoments`), intersected with a set of full
measure. For a mass test the data are `(0, 0, r)`. For a unit test they are the flat data of the
test plus the corrections of the patches that meet the support of the load, see
`CorrectedObservation/Unit.lean`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-- **AC17, steps 0 and 1.** -/
theorem CorrectedObservation.proof : CorrectedObservation.Stmt := by
  intro d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hCB s c E M M' δ hc hE hM hM' hδ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨G, prof, r₀, hG, hlow⟩ :=
    LowerLevelLoads.proof d 𝔟 E₀ β e m₀ hd h𝔟 hE₀ hs hm hCB c E hc hE
  obtain ⟨CA, hCA, hbounds⟩ := CompactK12.exists_level_bounds LevelDecay.proof d 𝔟 c hd hc
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨G + 3 + d, by positivity, fun w₀ M₂ hw₀ hM₂ => ?_⟩
  obtain ⟨Cg, hCg, hgood⟩ := H9.exists_good d 𝔟 E₀ β e hd hE₀ hs s c E G (prof s 0 0 0) (r₀ s)
    (M' + CA + d + 5) (max M₂ M') (δ / 2) w₀ hc hE hG (by positivity)
    (lt_max_of_lt_left hM₂) (by positivity) hw₀
  have hp := H9.priceExp_nonneg (d := d) hd1 hG (m₀ + d + 1)
  have hv := H9.volExp_nonneg d
  set C : ℝ := H9.priceExp d G (m₀ + d + 1) + Cg + H9.volExp d + 2 + Cg with hC
  have hC0 : 0 ≤ C := by positivity
  have hCgC : Cg ≤ C := by linarith
  refine ⟨C, hC0, fun n S _ _ V K hn hK F m κ₀ hF => ?_⟩
  intro r T t htl htu side o B htest z₀ hsupp W Γ
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hU := hF.level.one_le
  -- the radius and the times
  obtain ⟨hr1, hr0, hWpos, -, hWrad⟩ := CompactK12.posDef_and_radius hd1 hE₀ hs hc hE hn hK
    hF.cellEnv hF.level (r := r) le_rfl
  change 1 ≤ r at hr1
  have hbase : F.U ≤ 2 * K * F.U := le_mul_of_one_le_left (by linarith) h2K
  have hUT : F.U ≤ T := by
    refine hbase.trans ?_
    have h := Real.rpow_le_rpow_of_exponent_le (hU.trans hbase) hM
    rwa [Real.rpow_one] at h
  have hT : 1 ≤ T := hU.trans hUT
  have ht1 : 1 ≤ t :=
    (one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hr1)).trans htl
  have ht : 0 < t := by linarith
  -- the environment of the orientation
  have henv := CompactK12.isEnvironment_side hF side
  have hWm : W8.IsMeasurableEnv W := W8.isMeasurableEnv henv
  have hWκ : W.rateBound = κ₀ := by
    change (F.sideEnv V m κ₀ side).rateBound = κ₀
    cases side <;> rfl
  have hWmass : W.mass = m := by
    change (F.sideEnv V m κ₀ side).mass = m
    cases side <;> rfl
  have hWf : ∀ x z, W.field x z = if side then (F.field x z)ᵀ else F.field x z := by
    intro x z
    change (F.sideEnv V m κ₀ side).field x z = _
    cases side <;> rfl
  -- the families of C3a
  obtain ⟨Y, hY, hlow'⟩ := hlow n S V K hn hK hF.cellEnv F hF.level
  have htime : (2 * K) ^ (-(0 : ℝ)) * (F.U * F.radius β e E K ^ 2) ≤ t := by
    rw [neg_zero, Real.rpow_zero, one_mul]
    exact htl
  obtain ⟨Z, hZ, -, hbound⟩ := hlow' s 0 0 0 F m κ₀ t le_rfl le_rfl hF rfl htime ht
  obtain ⟨good₀, hgm₀, hgμ₀, hgx₀⟩ := hgood n S V K hn hK F m κ₀ hF Z T z₀ hUT hZ
  -- the almost sure properties
  have hnet : ∀ side' : Bool, ∀ᵐ x ∂V.law, IsNetworkField F.U s.c κ₀
      ((F.sideEnv V m κ₀ side').field x) (fun z => V.weight (x z)) := by
    intro side'
    have h := (CompactK12.isEnvironment_side hF side').isNetworkField
    rw [CompactK12.sideEnv_law] at h
    cases side' <;> exact h
  have hspeed : ∀ᵐ x ∂V.law, IsSpeedMass s.c s.k (W.field x) (fun z => V.weight (x z)) (m x) := by
    have h := henv.isSpeedMass
    rw [CompactK12.sideEnv_law] at h
    change ∀ᵐ x ∂V.law, IsSpeedMass s.c s.k ((F.sideEnv V m κ₀ side).field x) _ _
    cases side <;> exact h
  obtain ⟨full, hfull0, hfullm, hfull⟩ := H9.exists_full
    ((hnet false).and ((hnet true).and (hspeed.and (hY.isCorrection.and hbound))))
  set good : Set (Sample d S) := good₀ ∩ full with hgooddef
  have hgm : MeasurableSet good := hgm₀.inter hfullm
  have hgμ : V.law goodᶜ ≤ ENNReal.ofReal ((2 * K) ^ Cg * T ^ (-w₀)) := by
    rw [hgooddef, Set.compl_inter]
    refine (measure_union_le _ _).trans ?_
    rw [hfull0, add_zero]
    exact hgμ₀
  have hsample : ∀ x ∈ good,
      H9.IsGoodSample s F V m κ₀ t W (r • F.A) ((2 * K) ^ G) (m₀ + d + 1) Y Z x := by
    intro x hx
    obtain ⟨hn0, hn1, hsp, hcor, hbd⟩ := hfull x hx.2
    have hnW : IsNetworkField F.U s.c κ₀ (W.field x) (fun z => V.weight (x z)) := by
      change IsNetworkField F.U s.c κ₀ ((F.sideEnv V m κ₀ side).field x) _
      cases side
      · exact hn0
      · exact hn1
    refine ⟨⟨_, hn0, hn1⟩, hsp.area_le, fun p y => ?_, hcor, fun b hb k => (hbd b hb).2 k⟩
    obtain ⟨cres, hres⟩ := (AffineResolvent.proof d hd1).1 0
    have h1 := ((hres n s.k F.U κ₀ s.c s.c (W.field x) _ (m x) hnW hsp t ht1).2 p y).1
    have h2 := (GlobalNetwork.proof d n hd1 (W.field x)
      fun z => (hnW.regular z).isNetwork).2.2.1
    have ev : W.volt p t x = affineVolt κ₀ t (W.field x) (m x) p := by
      rw [← hWκ, ← hWmass]
      rfl
    have ec : W.corr p t x = affineCorr κ₀ t (W.field x) (m x) p := by
      funext z
      change W.volt p t x z - vecDot p z.point =
        affineVolt κ₀ t (W.field x) (m x) p z - vecDot p z.point
      rw [ev]
    rw [ev, ec, ← h2]
    exact h1
  have hmass : ∀ x ∈ good, ∀ z ∈ latticeBall z₀ (T ^ max M₂ M'),
      faceSum z (m x) ≤ (2 * K) ^ Cg * T ^ (δ / 2) ∧
        V.weight (x z) ≤ (2 * K) ^ Cg * T ^ (δ / 2) :=
    fun x hx => (hgx₀ x hx.1).1
  have hball : ∀ M₄ ≤ max M₂ M', latticeBall z₀ (T ^ M₄) ⊆ latticeBall z₀ (T ^ max M₂ M') :=
    fun M₄ h z hz =>
      le_trans (α := ℝ) hz (Real.rpow_le_rpow_of_exponent_le hT h)
  have hmass₂ : ∀ x ∈ good, ∀ z ∈ latticeBall z₀ (T ^ M₂),
      faceSum z (m x) ≤ (2 * K) ^ Cg * T ^ (δ / 2) ∧
        V.weight (x z) ≤ (2 * K) ^ Cg * T ^ (δ / 2) :=
    fun x hx z hz => hmass x hx z (hball M₂ (le_max_left _ _) hz)
  have hδ₁ : 0 ≤ δ / 2 := by linarith
  have hδ₂ : δ / 2 + δ / 2 ≤ δ := (add_halves δ).le
  change H9.Conclusion V F m κ₀ t W o B Γ K T C δ w₀ M₂ z₀
  cases htest with
  | mass a lo hi side_le support =>
    have hv0 : ∀ z ∉ Finset.Icc lo hi, a z = 0 := support
    have hsum : ∑' z, ENNReal.ofReal (t * a z ^ 2) =
        ENNReal.ofReal (t * ∑ z ∈ Finset.Icc lo hi, a z ^ 2) := by
      rw [tsum_eq_sum (s := Finset.Icc lo hi) fun z hz => by simp [hv0 z hz], Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg ht.le (sq_nonneg _)]
    refine H9.conclude (cs := s.c) hd1 hWm hWκ hWmass ht hK hT hCgC hCg le_rfl
      (by linarith) hδ₁ hδ₂ good hgm hgμ (fun _ => ⟨0, 0, fun y => a y.1⟩)
      (fun _ _ => measurable_const) (fun _ _ => measurable_const) (fun _ => measurable_const)
      (fun z => ENNReal.ofReal (t * a z ^ 2)) (Finset.Icc lo hi) ?_ (fun x hx => ?_)
      (fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩)
    · rw [hsum]
      exact le_mul_of_one_le_left' (H9.one_le_lossFactor h2K hT le_rfl hδ₁)
    have hg := hsample x hx
    refine ⟨hg.side_network (hWf x), hg.area,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun z hz _ => hv0 z hz⟩, fun z => by simp [IsZeroTotal],
      fun p => ?_, fun Q => ?_, hmass₂ x hx⟩
    · have hterm : ∀ z, (⟨0, 0, fun y => a y.1⟩ : CorrectedData d n).term F.U (W.field x) (m x)
          (W.volt p t x) (W.corr p t x) z =
          a z * faceSum z fun y => m x y * W.corr p t x y := by
        intro z
        simp only [CorrectedData.term, Pi.zero_apply, dotProduct_zero, zero_dotProduct, mul_zero,
          add_zero, zero_add, faceSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [WalkEnv.observe, hWmass]
      simp only [Observation.value, hterm]
      exact tsum_eq_sum fun z hz => by rw [hv0 z hz, zero_mul]
    have hprice : ∀ z, ENNReal.ofReal
          ((⟨0, 0, fun y => a y.1⟩ : CorrectedData d n).price F.U t (W.field x) (m x) z) ≤
        lossFactor K T Cg (δ / 2) * ENNReal.ofReal (t * a z ^ 2) := by
      intro z
      have e : (⟨0, 0, fun y => a y.1⟩ : CorrectedData d n).price F.U t (W.field x) (m x) z =
          (t * a z ^ 2) * faceSum z (m x) := by
        have h0 := H9.unitPrice_zero_zero' F.U (W.field x z)
        have h1 : (faceSum z fun y => m x y * a y.1 ^ 2) = a z ^ 2 * faceSum z (m x) := by
          unfold faceSum
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        change unitPrice F.U (W.field x z) 0 0 + t * faceSum z (fun y => m x y * a y.1 ^ 2) = _
        rw [h0, h1, zero_add, mul_assoc]
      rw [e]
      by_cases hz : a z = 0
      · simp [hz]
      have hzb : z ∈ latticeBall z₀ (T ^ M') := by_contra fun h => hz (hsupp z h)
      have h1 := (hmass x hx z (hball M' (le_max_right _ _) hzb)).1
      rw [ENNReal.ofReal_mul (mul_nonneg ht.le (sq_nonneg _)), mul_comm]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _
    have hQ : Q ⊆ enlargeCells Γ Q := by
      intro z hz
      refine ⟨0, fun i => by simp, Set.mem_iUnion₂.2 ⟨z, hz, 0, ?_, ?_⟩⟩
      · simp [vecNormSq, vecDot]
      · rw [mulVec_zero]
    refine (ENNReal.tsum_le_tsum fun z : Q => hprice z).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (ENNReal.tsum_mono_subtype (fun z => ENNReal.ofReal (t * a z ^ 2)) hQ) _
  | unit l χ x₀ b le_length length_le kernel form_le =>
    obtain ⟨-, -, hLpos, -, hLrad⟩ := CompactK12.posDef_and_radius hd1 hE₀ hs hc hE hn hK
      hF.cellEnv hF.level (r := l) le_length
    exact H9.unit_conclusion (s := s) (F := F) (V := V) (m := m) (side := side) (S₀ := r)
      (l := l) (CA := CA) (M' := M') (δ₁ := δ / 2) (Y := Y) (Z := Z) hd1 hWm hWκ hWmass hWf
      ht hU hG hK hUT hr0 le_length length_le hLpos hLrad hWpos hWrad hCA (by linarith)
      (hbounds n S V K hn hK hF.cellEnv F hF.level).2.1 hCg (by linarith) hCgC hδ₁ hδ₂ hY good
      hgm hgμ hsample hmass₂ (fun x hx k hk => (hgx₀ x hx.1).2 k hk) kernel x₀ form_le hsupp

end HDHC
