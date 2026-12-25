module

public import HDHC.Proofs.Exterior.ThinNumbers
public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Statements.Exterior.BlockCount
public import HDHC.Statements.Exterior.BlockProjection
public import HDHC.Statements.Exterior.BlockRedraw
public import HDHC.Statements.Exterior.CutExists
public import HDHC.Statements.Exterior.CutRegularity
public import HDHC.Statements.Exterior.DatumObservation
public import HDHC.Statements.Exterior.GoodPhase
public import HDHC.Statements.Exterior.PathRecord
public import HDHC.Statements.Exterior.SlabChange
public import HDHC.Statements.Exterior.SlabCosts
public import HDHC.Statements.Exterior.SlabLaw
public import HDHC.Statements.Exterior.ThinCrude
public import HDHC.Statements.Exterior.ThinVariance

/-!
# Assembly: Proposition 9.1
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

/-! ## The inequality for `P_*` in `[0, ∞]` -/

theorem ennreal_sqrt_le {X : ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x) (h : X ≤ ENNReal.ofReal x) :
    X ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal √x := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
  exact ENNReal.rpow_le_rpow h (by norm_num)

/-- `projection_number` with the inputs as they come from E48, E49 and E50. -/
theorem projection_ennreal {P B Y R G A₁ A₂ B₁ B₂ L : ℝ≥0∞} {k U : ℝ} (hk : 1 ≤ k) (hU : 1 ≤ U)
    (hP : P < ∞) (h1 : P ≤ B ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) + P ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ))
    (h2 : B ≤ 2 * L * (A₁ ^ (1 / 2 : ℝ) * B₁ ^ (1 / 2 : ℝ) + A₂ ^ (1 / 2 : ℝ) * B₂ ^ (1 / 2 : ℝ)) +
      G)
    (hL : L ≤ ENNReal.ofReal k) (hY : Y ≤ ENNReal.ofReal (k * U ^ (8 * Exterior.alp)))
    (hA₁ : A₁ ≤ ENNReal.ofReal (k * U ^ (8 * Exterior.alp)))
    (hB₁ : B₁ ≤ ENNReal.ofReal (k * U ^ (5 * Exterior.alp)) *
      (ENNReal.ofReal (U ^ (-(1 / 50) : ℝ)) * P +
        ENNReal.ofReal (U ^ (-(1 / 10) + 7 * Exterior.alp))))
    (hA₂ : A₂ ≤ ENNReal.ofReal (k * U ^ (-(1 / 10) + 8 * Exterior.alp)))
    (hB₂ : B₂ ≤ ENNReal.ofReal (k * U ^ (12 * Exterior.alp)))
    (hR : R ≤ ENNReal.ofReal (k * U ^ (-(1 / 10) + 8 * Exterior.alp)))
    (hG : G ≤ ENNReal.ofReal (k * U ^ (-(1 / 10) + 8 * Exterior.alp))) :
    P ≤ ENNReal.ofReal (144 * k ^ 6 * U ^ (-(1 / 160) : ℝ)) := by
  have hk0 : 0 < k := by linarith
  have hU0 : 0 < U := by linarith
  set p := P.toReal with hp
  have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
  have hPp : P = ENNReal.ofReal p := (ENNReal.ofReal_toReal hP.ne).symm
  have hB₁' : B₁ ≤ ENNReal.ofReal (k * U ^ (5 * Exterior.alp) *
      (U ^ (-(1 / 50) : ℝ) * p + U ^ (-(1 / 10) + 7 * Exterior.alp))) := by
    refine hB₁.trans (le_of_eq ?_)
    rw [hPp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hB : B ≤ ENNReal.ofReal (2 * k * (√(k * U ^ (8 * Exterior.alp)) *
            √(k * U ^ (5 * Exterior.alp) *
              (U ^ (-(1 / 50) : ℝ) * p + U ^ (-(1 / 10) + 7 * Exterior.alp))) +
          √(k * U ^ (-(1 / 10) + 8 * Exterior.alp)) * √(k * U ^ (12 * Exterior.alp))) +
          k * U ^ (-(1 / 10) + 8 * Exterior.alp)) := by
    refine h2.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
    gcongr
    · exact ennreal_sqrt_le (by positivity) hA₁
    · exact ennreal_sqrt_le (by positivity) hB₁'
    · exact ennreal_sqrt_le (by positivity) hA₂
    · exact ennreal_sqrt_le (by positivity) hB₂
  have h3 : ENNReal.ofReal p ≤ ENNReal.ofReal (√(2 * k * (√(k * U ^ (8 * Exterior.alp)) *
            √(k * U ^ (5 * Exterior.alp) *
              (U ^ (-(1 / 50) : ℝ) * p + U ^ (-(1 / 10) + 7 * Exterior.alp))) +
          √(k * U ^ (-(1 / 10) + 8 * Exterior.alp)) * √(k * U ^ (12 * Exterior.alp))) +
          k * U ^ (-(1 / 10) + 8 * Exterior.alp)) * √(k * U ^ (8 * Exterior.alp)) +
        √p * √(k * U ^ (-(1 / 10) + 8 * Exterior.alp))) := by
    rw [← hPp]
    refine h1.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    gcongr
    · exact ennreal_sqrt_le (by positivity) hB
    · exact ennreal_sqrt_le (by positivity) hY
    · exact ennreal_sqrt_le hp0 hPp.le
    · exact ennreal_sqrt_le (by positivity) hR
  rw [hPp]
  exact ENNReal.ofReal_le_ofReal
    (projection_number hk hU hp0 ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3))

/-! ## Constants -/

theorem loss_mul_le {K U A k δ y z : ℝ} (hU : 1 ≤ U) (hA : (2 * K) ^ A ≤ k) (hk : 0 ≤ k)
    (h : δ + y ≤ z) :
    lossFactor K U A δ * ENNReal.ofReal (U ^ y) ≤ ENNReal.ofReal (k * U ^ z) := by
  have hU0 : 0 < U := by linarith
  rw [lossFactor, ← ENNReal.ofReal_mul' (by positivity), mul_assoc, ← Real.rpow_add hU0]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul hA ?_ (by positivity) hk)
  exact Real.rpow_le_rpow_of_exponent_le hU h

theorem power_mul_le {K U A k y z : ℝ} (hU : 1 ≤ U) (hA : (2 * K) ^ A ≤ k) (hk : 0 ≤ k)
    (h : y ≤ z) : ENNReal.ofReal ((2 * K) ^ A * U ^ y) ≤ ENNReal.ofReal (k * U ^ z) := by
  have hU0 : 0 < U := by linarith
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le hU h) (by positivity) hk)

/-- A constant is a power of `2K`. -/
theorem const_le_power {K A : ℝ} (hK : 1 < K) (hA : 0 ≤ A) : A ≤ (2 * K) ^ (2 * A) := by
  have h1 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) two_pos
    norm_num at this ⊢
    linarith
  have h2 : A ≤ Real.log 2 * (2 * A) := by nlinarith
  calc A ≤ Real.exp (Real.log 2 * (2 * A)) := by
        linarith [Real.add_one_le_exp (Real.log 2 * (2 * A))]
    _ = 2 ^ (2 * A) := (Real.rpow_def_of_pos two_pos _).symm
    _ ≤ (2 * K) ^ (2 * A) := Real.rpow_le_rpow two_pos.le (by linarith) (by linarith)

/-- The square of a sum of two functions, integrated. -/
theorem lintegral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g h : Ω → ℝ}
    (hf : AEMeasurable f μ) (hh : ∀ x, |h x| ≤ |f x| + |g x|) :
    ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ ≤
      2 * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ + 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
  rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
    ← lintegral_add_left' ((hf.pow_const 2).ennreal_ofReal.const_mul 2)]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : h x ^ 2 ≤ (|f x| + |g x|) ^ 2 := by
    rw [← sq_abs (h x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh x) 2
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

/-! ## Facts on a cut -/

section Cut

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}

theorem ThinData.one_le_maxWeight (x : Sample 4 S) : 1 ≤ D.maxWeight x := le_max_left _ _

/-- A smaller power of the maximal weight gives a weaker property. -/
theorem IsGoodCut.mono {k : ℕ} {w w' B δ : ℝ} {C : ThinCut D} (h : IsGoodCut k w' B δ C)
    (hw : w ≤ w') : IsGoodCut k w B δ C := by
  have h1 : ∀ x, D.maxWeight x ^ w ≤ D.maxWeight x ^ w' := fun x =>
    ENNReal.rpow_le_rpow_of_exponent_le (ThinData.one_le_maxWeight x) hw
  obtain ⟨⟨s, hs, hs1, hs2⟩, ⟨r, hr, hr1, hr2⟩, hv⟩ := h
  exact ⟨⟨s, hs, hs1, (lintegral_mono fun x => by gcongr ?_ * _; exact h1 x).trans hs2⟩,
    ⟨r, hr, hr1, (lintegral_mono fun x => by gcongr ?_ * _; exact h1 x).trans hr2⟩, hv⟩

variable (C : ThinCut D)

theorem ThinCut.measurable_restrict : Measurable C.restrict :=
  Measurable.of_eval fun z => measurable_pi_apply z.1

/-- A finite supremum of measurable functions. -/
theorem measurable_finset_sup {ι Ω : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) : Measurable fun x => s.sup fun i => f i x := by
  have h : (fun x => s.sup fun i => f i x) = s.sup f := by
    ext x
    rw [Finset.sup_apply]
  rw [h]
  exact Finset.sup_induction (p := Measurable) measurable_const (fun _ h1 _ h2 => h1.sup h2)
    fun i _ => hf i

theorem ThinCut.measurable_localWeight (hw : Measurable D.V.weight) (k : ℕ) (z : Fin 4 → ℤ) :
    Measurable fun X => C.localWeight k X z := by
  refine measurable_const.max (measurable_finset_sup _ fun z' => ?_)
  refine Measurable.ennreal_ofReal ?_
  by_cases h : z' ∈ D.gaps C.lam C.r₀
  · simp only [ThinCut.weights, h, dite_true]
    exact measurable_const
  · simp only [ThinCut.weights, h, dite_false]
    exact hw.comp (measurable_pi_apply _)

/-- The weight near a cell depends on the slab of the cell only. -/
theorem ThinCut.localWeight_congr {k : ℕ} (hk : k ≤ C.r₀)
    (hs : ∀ z z' : D.CutIndex C.lam C.r₀, latticeSize (z.1 - z'.1) ≤ C.r₀ → C.slab z = C.slab z')
    (z : D.CutIndex C.lam C.r₀) {X X' : C.Input} (h : ∀ z', C.slab z' = C.slab z → X z' = X' z') :
    C.localWeight k X z.1 = C.localWeight k X' z.1 := by
  unfold ThinCut.localWeight
  congr 1
  refine Finset.sup_congr rfl fun z' hz' => ?_
  by_cases hg : z' ∈ D.gaps C.lam C.r₀
  · simp only [ThinCut.weights, hg, dite_true]
  · simp only [ThinCut.weights, hg, dite_false]
    rw [h ⟨z', hg⟩ (hs ⟨z', hg⟩ z ?_)]
    refine le_trans (Finset.sup_le fun i _ => ?_) hk
    have h1 := (Finset.mem_Icc.1 hz').1 i
    have h2 := (Finset.mem_Icc.1 hz').2 i
    simp only [Pi.sub_apply] at h1 h2 ⊢
    omega

theorem ThinCut.finite_near (z' : D.CutIndex C.lam C.r₀) : {z | C.near z z'}.Finite := by
  refine Set.Finite.of_finite_image (f := Subtype.val) ((latticeBox 2 z'.1).finite_toSet.subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨z, hz, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩) <;>
  · have := abs_lt.1 (hz i)
    push_cast at this ⊢
    omega

theorem ThinCut.measurable_clipped (h : Measurable C.value) : Measurable C.clipped :=
  measurable_const.max (measurable_const.min h)

/-- The number of slabs. -/
theorem card_slabs_le (hU : 1 ≤ D.F.U) :
    (Fintype.card (Set.Icc (-(D.planes : ℤ) - 1) D.planes) : ℝ) ≤ 8 * D.F.U ^ 20 := by
  have h1 : Fintype.card (Set.Icc (-(D.planes : ℤ) - 1) D.planes) = 2 * D.planes + 2 := by
    rw [Fintype.card_ofFinset, Int.card_Icc]
    omega
  have h2 : (D.planes : ℝ) < D.F.U ^ 20 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : 1 ≤ D.F.U ^ 20 := one_le_pow₀ hU
  rw [h1]
  push_cast
  linarith

end Cut

/-! ## The bound for large levels -/

/-- Proposition 9.1 for `U ≥ (2K)^{C₀}`, at a good phase. -/
theorem thin_large (hproj : BlockProjection.Stmt) (hredraw : BlockRedraw.Stmt)
    (hcount : BlockCount.Stmt) (hcut : CutExists.Stmt) (hslab : SlabLaw.Stmt)
    (hreg : CutRegularity.Stmt) (hobs : DatumObservation.Stmt) (hphase : GoodPhase.Stmt)
    (hpath : PathRecord.Stmt) (hchange : SlabChange.Stmt) (hcosts : SlabCosts.Stmt)
    (q : ThinConst) (hq : q.IsValid) : ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → (2 * D.K) ^ C₀ ≤ D.F.U →
        evariance D.observed D.V.law ≤
          ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-(1 / 200) : ℝ)) := by
  -- the constants
  obtain ⟨c, k', hc, hcut⟩ := hcut q hq
  obtain ⟨k₀, w₀, hw₀, hpath⟩ := hpath q hq c k' hc
  obtain ⟨k₁, A₁, hA₁, hchange⟩ := hchange q hq c k' hc
  set k := max k₀ k₁ with hk
  set w := max w₀ A₁ with hw
  have hw0 : 0 ≤ w := hw₀.trans (le_max_left _ _)
  obtain ⟨R₀, w₁, hw₁, hcosts⟩ := hcosts q hq c k' k w hc hw0
  set w' := max w w₁ with hw'
  set r₀ := max 2 (max R₀ k) with hr₀
  have hr2 : 2 ≤ r₀ := le_max_left _ _
  have hrR : R₀ ≤ r₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hrk : k ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hα : 0 < Exterior.alp := by norm_num [Exterior.alp]
  obtain ⟨R₁, hphase⟩ := hphase q hq c k' hc r₀ k w' hr2 hrk (hw0.trans (le_max_left _ _))
  obtain ⟨B, hB, hphase⟩ := hphase R₁ le_rfl Exterior.alp hα
  obtain ⟨A₂, hA₂, hpath⟩ := hpath r₀ R₁ k w B Exterior.alp hr2 (le_max_left _ _)
    (le_max_left _ _) hB hα
  obtain ⟨A₃, hA₃, hcosts⟩ := hcosts r₀ R₁ w' B Exterior.alp hr2 hrR (le_max_right _ _) hB hα
  obtain ⟨A₄, hA₄, hobs⟩ := hobs q hq
  set M := 2 * A₁ + A₂ + B + A₃ + A₄ + 4 with hM
  refine ⟨M, 29 + 6 * M, by positivity, by positivity, ?_⟩
  intro n S _ _ D hD hlarge
  -- the numbers
  have hK := hD.one_lt
  have hL := hD.level.massLevel.level
  have hU : 1 ≤ D.F.U := hL.one_le
  have hU0 : 0 < D.F.U := by linarith
  have h2K : 1 ≤ 2 * D.K := by linarith
  have h2K0 : 0 < 2 * D.K := by linarith
  have hpow : ∀ {x y : ℝ}, x ≤ y → (2 * D.K) ^ x ≤ (2 * D.K) ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  set κ := (2 * D.K) ^ M with hκ
  have hκ1 : 1 ≤ κ := Real.one_le_rpow h2K (by positivity)
  have hκ0 : 0 ≤ κ := by linarith
  have hB' : (2 * D.K) ^ B ≤ κ := hpow (by linarith)
  have hA₂' : (2 * D.K) ^ A₂ ≤ κ := hpow (by linarith)
  have hA₃' : (2 * D.K) ^ A₃ ≤ κ := hpow (by linarith)
  -- the cut
  have hV := hD.level.massLevel.cellEnv
  have hprob := hV.isProbabilityMeasure
  obtain ⟨lam, hl0, hl1, hlam⟩ := hphase n S D hD (hB'.trans hlarge)
  obtain ⟨C, hC1, hC2, hC3, hCut⟩ := hcut r₀ R₁ hr2 n S D hD lam
  have hgood : IsGoodCut k w' B Exterior.alp C := hlam C hC1 hC2 hC3 hCut
  have hgood' : IsGoodCut k w B Exterior.alp C := hgood.mono (le_max_left _ _)
  obtain ⟨hnear, hlaw⟩ := hslab q hq n S D hD C (hC2 ▸ hr2)
  obtain ⟨hvm, hv2, hcm, hem⟩ := hreg q hq c k' hc n S D hD C hCut
  obtain ⟨good, hgood1, hgood2⟩ :=
    hchange k w (le_max_right _ _) (le_max_right _ _) n S D hD C hCut
  obtain ⟨hbm, h0m, hb0, h0c⟩ := hobs n S D hD ((hpow (by linarith)).trans hlarge)
  obtain ⟨Ξ, _, _, ν, P, Y, hν, hstop, hYm, hball, hY2, hYF, hquery⟩ :=
    hpath n S D hD (hA₂'.trans hlarge) C hC2 hC3 hCut hgood'
  have hcosts := hcosts n S D hD (hA₃'.trans hlarge) C hC2 hC3 hCut hgood (hC1 ▸ hl0)
    (hC1 ▸ hl1)
  have hrestr := C.measurable_restrict
  have hlawP : IsProbabilityMeasure C.law :=
    (Measure.isProbabilityMeasure_map_iff hrestr.aemeasurable).2 hprob
  -- the bounded function
  have hT0 : 0 ≤ D.F.U ^ (3 * Exterior.alp) := by positivity
  have hGm : Measurable C.clipped := C.measurable_clipped hvm
  have hGb : ∀ X, |C.clipped X| ≤ D.F.U ^ (3 * Exterior.alp) := fun X =>
    Exterior.abs_clip_le hT0 _
  have hG2 : MemLp C.clipped 2 C.law :=
    MemLp.of_bound hGm.aestronglyMeasurable _ (Filter.Eventually.of_forall hGb)
  -- its distance from `F'`
  have hfour : ∀ {A : ℝ}, A + 2 ≤ M → 4 * (2 * D.K) ^ A ≤ κ := fun {A} hA => by
    calc 4 * (2 * D.K) ^ A ≤ (2 * D.K) ^ (2 : ℝ) * (2 * D.K) ^ A := by
          gcongr
          rw [Real.rpow_two]
          nlinarith
      _ = (2 * D.K) ^ (2 + A) := (Real.rpow_add h2K0 _ _).symm
      _ ≤ κ := hpow (by linarith)
  have hv := hgood.value
  have hGF : ∫⁻ X, ENNReal.ofReal ((C.clipped X - C.value X) ^ 2) ∂C.law ≤
      ENNReal.ofReal ((2 * D.K) ^ (B + A₄ + 2) *
        D.F.U ^ (-(1 / 10) + 4 * Exterior.alp)) := by
    rw [ThinCut.law, lintegral_map (f := fun X => ENNReal.ofReal ((C.clipped X - C.value X) ^ 2))
      ((hGm.sub hvm).pow_const 2).ennreal_ofReal hrestr]
    refine (lintegral_sq_le (f := fun x => D.value x - C.value (C.restrict x))
      (g := fun x => D.value x - Exterior.clip (D.F.U ^ (3 * Exterior.alp)) (D.value x))
      (h0m.aemeasurable.sub (hvm.comp hrestr).aemeasurable) fun x => ?_).trans ?_
    · rw [abs_sub_comm (C.clipped _)]
      exact Exterior.abs_sub_clip_le hT0 _ _
    · have h1 : (2 * D.K) ^ B ≤ (2 * D.K) ^ (B + A₄) := hpow (by linarith)
      have h2 : (2 * D.K) ^ A₄ ≤ (2 * D.K) ^ (B + A₄) := hpow (by linarith)
      have h0 : 0 ≤ (2 * D.K) ^ (B + A₄) := by positivity
      have h3 := hv.trans (loss_mul_le hU h1 h0
        (z := -(1 / 10) + 4 * Exterior.alp) (by linarith))
      have h4 := h0c.trans (power_mul_le hU h2 h0
        (z := -(1 / 10) + 4 * Exterior.alp) (by linarith))
      calc _ ≤ 2 * ENNReal.ofReal ((2 * D.K) ^ (B + A₄) *
              D.F.U ^ (-(1 / 10) + 4 * Exterior.alp)) +
            2 * ENNReal.ofReal ((2 * D.K) ^ (B + A₄) *
              D.F.U ^ (-(1 / 10) + 4 * Exterior.alp)) := by gcongr
        _ = ENNReal.ofReal (4 * ((2 * D.K) ^ (B + A₄) *
              D.F.U ^ (-(1 / 10) + 4 * Exterior.alp))) := by
            rw [← add_mul, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
            norm_num
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← mul_assoc]
            gcongr
            rw [Real.rpow_add h2K0 (B + A₄) 2, Real.rpow_two, mul_comm]
            gcongr
            nlinarith
  have hGY : ∫⁻ X, ENNReal.ofReal ((C.clipped X - ∫ ξ, Y (P.record ξ X) ∂ν) ^ 2) ∂C.law ≤
      ENNReal.ofReal (κ * D.F.U ^ (-(1 / 10) + 8 * Exterior.alp)) := by
    refine (lintegral_sq_le (f := fun X => C.clipped X - C.value X)
      (g := fun X => C.value X - ∫ ξ, Y (P.record ξ X) ∂ν) (hGm.sub hvm).aemeasurable
      fun X => abs_sub_le _ _ _).trans ?_
    have h0 : 0 ≤ (2 * D.K) ^ (B + A₄ + 2 + A₂) := by positivity
    have h1 := hGF.trans (power_mul_le hU (hpow (by linarith)) h0
      (z := -(1 / 10) + 8 * Exterior.alp) (by linarith))
    have h2 := hYF.trans (power_mul_le hU (hpow (by linarith)) h0
      (z := -(1 / 10) + 8 * Exterior.alp) (by linarith))
    calc _ ≤ 2 * ENNReal.ofReal ((2 * D.K) ^ (B + A₄ + 2 + A₂) *
            D.F.U ^ (-(1 / 10) + 8 * Exterior.alp)) +
          2 * ENNReal.ofReal ((2 * D.K) ^ (B + A₄ + 2 + A₂) *
            D.F.U ^ (-(1 / 10) + 8 * Exterior.alp)) := by gcongr
      _ = ENNReal.ofReal (4 * ((2 * D.K) ^ (B + A₄ + 2 + A₂) *
            D.F.U ^ (-(1 / 10) + 8 * Exterior.alp))) := by
          rw [← add_mul, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
          norm_num
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_assoc]
          gcongr
          exact hfour (by linarith)
  -- the mark
  have hYL : MemLp (fun p => Y (P.recordMap p)) 2 (ν.prod C.law) := by
    have h1 : Measurable fun p => Y (P.recordMap p) :=
      hYm.comp (RecordLocality.proof _ Ξ _ P).1
    refine (memLp_two_iff_integrable_sq h1.aestronglyMeasurable).2
      ⟨(h1.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => sq_nonneg _)]
    refine hY2.trans_lt ?_
    rw [lossFactor]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hYb : ∫⁻ p, ENNReal.ofReal (Y (P.recordMap p) ^ 2) ∂ν.prod C.law ≤
      ENNReal.ofReal (κ * D.F.U ^ (8 * Exterior.alp)) :=
    hY2.trans (loss_mul_le hU hA₂' hκ0 (by linarith))
  -- the bound of the projections, for every set of slabs
  have hP : ∀ D₀ : Finset (Set.Icc (-(D.planes : ℤ) - 1) D.planes),
      blockSum (S := fun _ => S) C.slab C.law D₀ C.clipped ≤
        ENNReal.ofReal (144 * κ ^ 6 * D.F.U ^ (-(1 / 160) : ℝ)) := by
    intro D₀
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcosts C.clipped hGm hGb D₀
    have h1 := hproj (D.CutIndex C.lam C.r₀) _ Ξ (fun _ => S) C.near C.slab ν C.law hlaw P hstop
      C.clipped hGm hG2 Y hYm hYL D₀
    have h2 := hredraw (D.CutIndex C.lam C.r₀) _ Ξ Bool (fun _ => S) C.near C.slab ν C.law hlaw
      C.finite_near P hstop C.clipped C.value hGm hG2 hvm hv2
      (fun z X => C.localWeight k X z.1 ^ w) (fun z X => C.costPart k w X z.1)
      (fun z X => C.energyPart k w X z.1)
      ((2 * D.K) ^ A₂ * D.F.U ^ (-(1 / 2) : ℝ)).toNNReal (A₁ * √D.F.U).toNNReal C.part good
      (fun z => (C.measurable_localWeight hV.measurable_weight k z.1).pow_const w)
      (fun z => measurable_const.mul
        (((C.measurable_localWeight hV.measurable_weight k z.1).pow_const w).mul
          (Finset.measurable_fun_sum _ fun z' _ => (hcm z').ennreal_ofReal)))
      (fun z => measurable_const.mul
        (((C.measurable_localWeight hV.measurable_weight k z.1).pow_const w).mul
          (Finset.measurable_fun_sum _ fun z' _ => (hem k z').ennreal_ofReal)))
      (fun z X X' h => by
        rw [C.localWeight_congr (hC2 ▸ hrk) hnear z h])
      hquery
      (by
        filter_upwards [hball] with p hp z z' hz' _ hzz
        have h3 := hp z z' hz' hzz
        by_cases h4 : z.1 ∈ D.nearCells
        · exact ⟨true, h4⟩
        · exact ⟨false, h3, h4⟩)
      hgood1 (fun X hX X' hX' _ s _ hs => hgood2 X hX X' hX' s hs) D₀
    rw [Fintype.sum_bool, mul_assoc 2] at h2
    refine projection_ennreal hκ1 hU (blockSum_lt_top _ _ _ hGb) h1 h2 ?_ hYb
      (hc1.trans (loss_mul_le hU hA₃' hκ0 (by linarith))) (hc3.trans ?_)
      (hc2.trans (loss_mul_le hU hA₃' hκ0 (by linarith)))
      (hc4.trans (loss_mul_le hU hA₃' hκ0 (by linarith))) hGY
      (hGF.trans (power_mul_le hU (hpow (by linarith)) hκ0 (by linarith)))
    · change ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : √D.F.U * D.F.U ^ (-(1 / 2) : ℝ) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hU0]
        norm_num
      calc A₁ * √D.F.U * ((2 * D.K) ^ A₂ * D.F.U ^ (-(1 / 2) : ℝ))
          = A₁ * (2 * D.K) ^ A₂ * (√D.F.U * D.F.U ^ (-(1 / 2) : ℝ)) := by ring
        _ = A₁ * (2 * D.K) ^ A₂ := by rw [h3, mul_one]
        _ ≤ (2 * D.K) ^ (2 * A₁) * (2 * D.K) ^ A₂ := by
            gcongr
            exact const_le_power hK hA₁
        _ = (2 * D.K) ^ (2 * A₁ + A₂) := (Real.rpow_add h2K0 _ _).symm
        _ ≤ κ := hpow (by linarith)
    · refine mul_le_mul_left ?_ _
      rw [lossFactor]
      exact power_mul_le hU hA₃' hκ0 (by linarith)
  -- the variance of the bounded function
  set Z := κ ^ 6 * D.F.U ^ (-(1 / 200) : ℝ) with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hvar : evariance C.clipped C.law ≤ ENNReal.ofReal (57600000 * Z) := by
    refine (hcount _ _ (fun _ => S) C.near C.slab C.law hlaw C.clipped hGm hG2 _ hP).trans ?_
    have h1 := log_slabs_le hU (card_slabs_le hU)
    rw [← ENNReal.ofReal_mul' (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ 400000 * D.F.U ^ (1 / 1000 : ℝ) *
          (144 * κ ^ 6 * D.F.U ^ (-(1 / 160) : ℝ)) := by gcongr
      _ = 57600000 * (κ ^ 6 * (D.F.U ^ (1 / 1000 : ℝ) * D.F.U ^ (-(1 / 160) : ℝ))) := by ring
      _ ≤ 57600000 * Z := by
          rw [← Real.rpow_add hU0, hZ]
          gcongr
          norm_num
  -- the original observation
  have hκ6 : κ ≤ κ ^ 6 := le_self_pow₀ hκ1 (by norm_num)
  have hκ60 : 0 ≤ κ ^ 6 := by positivity
  have e1 := hb0.trans (power_mul_le hU ((hpow (by linarith) : _ ≤ κ).trans hκ6) hκ60
    (z := -(1 / 200)) (by norm_num))
  have e2 := hv.trans (loss_mul_le hU (hB'.trans hκ6) hκ60
    (z := -(1 / 200)) (by norm_num [Exterior.alp]))
  have e3 := hGF.trans (power_mul_le hU ((hpow (by linarith) : _ ≤ κ).trans hκ6) hκ60
    (z := -(1 / 200)) (by norm_num [Exterior.alp]))
  set a := ∫ X, C.clipped X ∂C.law with ha
  have e4 : ∫⁻ X, ENNReal.ofReal ((C.clipped X - a) ^ 2) ∂C.law ≤
      ENNReal.ofReal (57600000 * Z) := by
    refine le_of_eq_of_le ?_ hvar
    rw [evariance_eq_lintegral_ofReal]
  have f3 : ∫⁻ X, ENNReal.ofReal ((C.value X - a) ^ 2) ∂C.law ≤
      2 * ENNReal.ofReal Z + 2 * ENNReal.ofReal (57600000 * Z) := by
    refine (lintegral_sq_le (f := fun X => C.clipped X - C.value X)
      (g := fun X => C.clipped X - a) (hGm.sub hvm).aemeasurable fun X => ?_).trans
      (add_le_add (mul_le_mul_right e3 2) (mul_le_mul_right e4 2))
    rw [abs_sub_comm (C.clipped X) (C.value X)]
    exact abs_sub_le _ _ _
  rw [ThinCut.law, lintegral_map (((hvm.sub_const a).pow_const 2).ennreal_ofReal) hrestr] at f3
  have f2 : ∫⁻ x, ENNReal.ofReal ((D.value x - a) ^ 2) ∂D.V.law ≤ 2 * ENNReal.ofReal Z +
      2 * (2 * ENNReal.ofReal Z + 2 * ENNReal.ofReal (57600000 * Z)) :=
    (lintegral_sq_le (f := fun x => D.value x - C.value (C.restrict x))
      (g := fun x => C.value (C.restrict x) - a)
      (h0m.aemeasurable.sub (hvm.comp hrestr).aemeasurable) fun x => abs_sub_le _ _ _).trans
      (add_le_add (mul_le_mul_right e2 2) (mul_le_mul_right f3 2))
  have f1 : ∫⁻ x, ENNReal.ofReal ((D.observed x - a) ^ 2) ∂D.V.law ≤ 2 * ENNReal.ofReal Z +
      2 * (2 * ENNReal.ofReal Z +
        2 * (2 * ENNReal.ofReal Z + 2 * ENNReal.ofReal (57600000 * Z))) :=
    (lintegral_sq_le (f := fun x => D.observed x - D.value x) (g := fun x => D.value x - a)
      (hbm.aemeasurable.sub h0m.aemeasurable) fun x => abs_sub_le _ _ _).trans
      (add_le_add (mul_le_mul_right e1 2) (mul_le_mul_right f2 2))
  refine (evariance_le_lintegral_sub_sq hbm a).trans (f1.trans ?_)
  have hsum : 2 * ENNReal.ofReal Z + 2 * (2 * ENNReal.ofReal Z +
      2 * (2 * ENNReal.ofReal Z + 2 * ENNReal.ofReal (57600000 * Z))) =
      ENNReal.ofReal (460800014 * Z) := by
    rw [← ENNReal.ofReal_ofNat 2]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsum, hZ, ← mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc 460800014 * κ ^ 6 ≤ (2 * D.K) ^ (29 : ℝ) * κ ^ 6 := by
        gcongr
        calc (460800014 : ℝ) ≤ 2 ^ (29 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow two_pos.le (by linarith) (by norm_num)
    _ = (2 * D.K) ^ (29 + 6 * M) := by
        rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul h2K0.le, ← Real.rpow_add h2K0]
        congr 1
        push_cast
        ring

/-- Proposition 9.1 in the notation of Sections 10 and 11. -/
theorem thin_setting (hcrude : ThinCrude.Stmt) (hproj : BlockProjection.Stmt)
    (hredraw : BlockRedraw.Stmt) (hcount : BlockCount.Stmt) (hcut : CutExists.Stmt)
    (hslab : SlabLaw.Stmt) (hreg : CutRegularity.Stmt) (hobs : DatumObservation.Stmt)
    (hphase : GoodPhase.Stmt) (hpath : PathRecord.Stmt) (hchange : SlabChange.Stmt)
    (hcosts : SlabCosts.Stmt) (q : ThinConst) (hq : q.IsValid) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → evariance D.observed D.V.law ≤
        ENNReal.ofReal ((2 * D.K) ^ C * D.F.U ^ (-(1 / 200) : ℝ)) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, h1⟩ := thin_large hproj hredraw hcount hcut hslab hreg hobs hphase hpath
    hchange hcosts q hq
  obtain ⟨C₂, hC₂, h2⟩ := hcrude q hq C₀ hC₀
  refine ⟨C₁ + C₂ + C₀, by positivity, fun n S _ _ D hD => ?_⟩
  have hK := hD.one_lt
  have hU : 1 ≤ D.F.U := hD.level.massLevel.level.one_le
  have h2K : 1 ≤ 2 * D.K := by linarith
  have h2K0 : 0 < 2 * D.K := by linarith
  have hpow : ∀ {x y : ℝ}, x ≤ y → (2 * D.K) ^ x ≤ (2 * D.K) ^ y := fun h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  rcases le_total ((2 * D.K) ^ C₀) D.F.U with h | h
  · refine (h1 n S D hD h).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith
  · refine (h2 n S D hD h).trans (ENNReal.ofReal_le_ofReal ?_)
    have hU0 : 0 < D.F.U := by linarith
    have h3 : D.F.U ^ (1 / 200 : ℝ) ≤ (2 * D.K) ^ C₀ := by
      refine le_trans ?_ h
      calc D.F.U ^ (1 / 200 : ℝ) ≤ D.F.U ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hU (by norm_num)
        _ = D.F.U := Real.rpow_one _
    have h4 : D.F.U ^ (1 / 200 : ℝ) * D.F.U ^ (-(1 / 200) : ℝ) = 1 := by
      rw [← Real.rpow_add hU0]
      norm_num
    calc (2 * D.K) ^ C₂ = (2 * D.K) ^ C₂ *
          (D.F.U ^ (1 / 200 : ℝ) * D.F.U ^ (-(1 / 200) : ℝ)) := by rw [h4, mul_one]
      _ ≤ (2 * D.K) ^ C₂ * ((2 * D.K) ^ C₀ * D.F.U ^ (-(1 / 200) : ℝ)) := by gcongr
      _ = (2 * D.K) ^ (C₂ + C₀) * D.F.U ^ (-(1 / 200) : ℝ) := by
          rw [Real.rpow_add h2K0]
          ring
      _ ≤ _ := by
          gcongr
          linarith

/-! ## The eigenvectors and the orientation -/

/-- An orthonormal basis of eigenvectors with the largest eigenvalue first. -/
theorem exists_eigenbasis {M : Mat 4} (hM : M.IsHermitian) : ∃ (e : Fin 4 → Vec 4) (ev : Fin 4 → ℝ),
    (∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) ∧ (∀ i, M *ᵥ e i = ev i • e i) ∧
    ∀ i, ev i ≤ ev 0 := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hM.eigenvalues
  let σ := Equiv.swap 0 i₀
  refine ⟨fun i => (hM.eigenvectorBasis (σ i)).ofLp, fun i => hM.eigenvalues (σ i), fun i j => ?_,
    fun i => hM.mulVec_eigenvectorBasis _, fun i => ?_⟩
  · have h1 := orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal (σ i) (σ j)
    simp only [σ.injective.eq_iff] at h1
    rw [← h1, vecDot, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  · simpa [σ] using hi₀ (σ i)

/-- **Proposition 9.1** from the statements of Sections 10 and 11. -/
theorem thinVariance_of (hcrude : ThinCrude.Stmt) (hproj : BlockProjection.Stmt)
    (hredraw : BlockRedraw.Stmt) (hcount : BlockCount.Stmt) (hcut : CutExists.Stmt)
    (hslab : SlabLaw.Stmt) (hreg : CutRegularity.Stmt) (hobs : DatumObservation.Stmt)
    (hphase : GoodPhase.Stmt) (hpath : PathRecord.Stmt) (hchange : SlabChange.Stmt)
    (hcosts : SlabCosts.Stmt) : ThinVariance.Stmt := by
  intro 𝔟 E₀ m₀ h𝔟 hE₀ hm₀ hcomp γ a₀ b c₄ hγ hγ1 hscales hc₄ c c₁ E s hc hc₁ hE
  obtain ⟨C, hC, h⟩ := thin_setting hcrude hproj hredraw hcount hcut hslab hreg hobs hphase hpath
    hchange hcosts ⟨𝔟, E₀, m₀, γ, a₀, b, c₄, c, c₁, E, s⟩
    ⟨h𝔟, hE₀, hm₀, hcomp, hγ, hγ1, hscales, hc₄, hc, hc₁, hE⟩
  refine ⟨C, hC, ?_⟩
  intro n S _ _ V K hn hK F W G m κ₀ hF hW hred hWU hthin hnorm l χ y t hχ hl hl' ht ht' σ hσ b₁
    hb₁ p hp
  have hU := hF.massLevel.level.one_le
  have hMh : F.M.IsHermitian :=
    (hF.massLevel.level.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (by linarith))).isHermitian
  obtain ⟨e, ev, he1, he2, he3⟩ := exists_eigenbasis hMh
  have key : ∀ side : Bool, W.sideForm side b₁ ≤ 1 →
      evariance ((F.sideEnv V m κ₀ side).observe F.U p t
        (testFlux (sampleWeight χ (l • W.A) y) b₁)) V.law ≤
          ENNReal.ofReal ((2 * K) ^ C * F.U ^ (-(1 / 200) : ℝ)) := fun side hside =>
    h n S ⟨V, K, F, W, G, m, κ₀, l, χ, y, t, side, b₁, p, e, ev⟩
      ⟨hn, hK, hF, hW, hred, hWU, hthin, hnorm, hχ, hl, hl', ht, ht', hside, hp, he1, he2, he3⟩
  rcases hσ with rfl | hσ
  · intro 𝓦
    have h1 : 𝓦 = F.sideEnv V m κ₀ false := ite_eq_left rfl
    rw [h1]
    exact key false (by simpa [Level.sideForm] using hb₁)
  · obtain rfl : σ = -1 := hσ
    intro 𝓦
    have h1 : 𝓦 = F.sideEnv V m κ₀ true := ite_eq_right (by norm_num)
    rw [h1]
    exact key true (by simpa [Level.sideForm] using hb₁)

end HDHC
