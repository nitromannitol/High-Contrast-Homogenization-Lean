module

public import HDHC.Proofs.Compact.GoodPatches
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Three.CorrectedObservation.Cost
public import HDHC.Proofs.Three.CorrectedObservation.Price

/-!
# The good event of a corrected test, and the conclusion from its properties

Helpers for `CorrectedObservation.Stmt`. `exists_good` is step 0: the events of C3b and of the
moments of the masses. `conclude` sets the data to zero off the good event and derives the bound of
the costs from the bound of the prices.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H9

variable {d n : ℕ}

/-! ## Losses -/

theorem lossFactor_le {K T c c' δ δ' : ℝ} (hK : 1 ≤ 2 * K) (hT : 1 ≤ T) (hc : c ≤ c')
    (hδ : δ ≤ δ') : lossFactor K T c δ ≤ lossFactor K T c' δ' :=
  ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK hc)
    (Real.rpow_le_rpow_of_exponent_le hT hδ) (Real.rpow_nonneg (zero_le_one.trans hT) _)
    (Real.rpow_nonneg (zero_le_one.trans hK) _))

theorem one_le_lossFactor {K T c δ : ℝ} (hK : 1 ≤ 2 * K) (hT : 1 ≤ T) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) : 1 ≤ lossFactor K T c δ :=
  ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hK hc)
    (Real.one_le_rpow hT hδ))

theorem lossFactor_mul {K T c c' δ δ' : ℝ} (hK : 0 < 2 * K) (hT : 0 < T) :
    lossFactor K T c δ * lossFactor K T c' δ' = lossFactor K T (c + c') (δ + δ') := by
  unfold lossFactor
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hT.le _)),
    Real.rpow_add hK, Real.rpow_add hT]
  congr 1
  ring

theorem ofReal_rpow_eq_lossFactor (K T c : ℝ) :
    ENNReal.ofReal ((2 * K) ^ c) = lossFactor K T c 0 := by
  rw [lossFactor, Real.rpow_zero, mul_one]

/-! ## The good event -/

/-- A measurable set of full measure on which an almost sure property holds. -/
theorem exists_full {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂μ, p x) : ∃ s : Set α, μ sᶜ = 0 ∧ MeasurableSet s ∧ ∀ x ∈ s, p x := by
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  exact ⟨tᶜ, by rwa [compl_compl], htm.compl, fun x hx => by_contra fun hc => hx (ht hc)⟩

/-- The bound of the mass of a face by the weights near it. -/
theorem faceSum_le_of_weights {cs : ℝ} {k : ℕ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hm : IsSpeedMass cs k A H m) {z : Fin d → ℤ}
    {h : ℝ} (h1 : 1 ≤ h) (hw : WeightBound H k z h) : faceSum z m ≤ max cs 1 * h ^ max cs 1 := by
  refine (hm.mass_le z h hw).trans ?_
  exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _))
    (Real.rpow_nonneg (zero_le_one.trans h1) _) (zero_le_one.trans (le_max_right _ _))

/-- **Step 0.** The patches near the ball of radius `(2KT)^{M_g}` have bounded variables, and the
masses and the weights in the box of radius `T^{M₃}` are bounded, outside an event of small
probability. -/
theorem exists_good (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (hd : 3 ≤ d)
    (hE₀ : IsThreshold d 𝔟 E₀) (hs : IsShape β e) (s : WalkConst) (c E G : ℝ)
    (prof : ℝ → ℝ → ℝ) (r₀ : ℕ) (Mg M₃ δ w₀ : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) (hG : 0 ≤ G)
    (hMg : 0 < Mg) (hM₃ : 0 < M₃) (hδ : 0 < δ) (hw₀ : 0 < w₀) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
      1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      ∀ (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞) (T : ℝ) (z₀ : Fin d → ℤ), F.U ≤ T →
      IsTameFamily V.law prof K F.U Z →
      ∃ good : Set (Sample d S), MeasurableSet good ∧
        V.law goodᶜ ≤ ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀)) ∧
        ∀ x ∈ good,
          (∀ z ∈ latticeBall z₀ (T ^ M₃), faceSum z (m x) ≤ (2 * K) ^ C * T ^ δ ∧
            V.weight (x z) ≤ (2 * K) ^ C * T ^ δ) ∧
          ∀ k, (patch (F.L β e E K) k ∩
              ellipsoid (intVec z₀) ((2 * K * T) ^ Mg • 1)).Nonempty →
            Z k x ≤ lossFactor K T C δ := by
  obtain ⟨Cg, hCg, hgp⟩ := GoodPatches.proof d 𝔟 E₀ β e hd hE₀ hs c E G prof Mg δ 1 w₀ r₀ hc hE
    hG hMg hδ one_pos hw₀
  set a : ℝ := max s.c 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  set b : ℝ := d * (2 * s.k + 5 + M₃) with hb
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hk0 : (0 : ℝ) ≤ s.k := Nat.cast_nonneg _
  have hb1 : 1 ≤ b := one_le_mul_of_one_le_of_one_le hd0 (by linarith)
  obtain ⟨cL, qL, hL⟩ := LossMoments.proof d s a b 2 (max w₀ 1) δ (by omega) ha1 hb1
    one_lt_two (le_max_right _ _) hδ
  set C : ℝ := max Cg 0 + max cL 0 + a + 1 with hC
  have hC0 : 0 ≤ C := by
    have := le_max_right Cg 0
    have := le_max_right cL 0
    linarith
  refine ⟨C, hC0, fun n S _ _ V K hn hK F m κ₀ hF Z T z₀ hUT hZ => ?_⟩
  have hU := hF.level.one_le
  have hT : 1 ≤ T := hU.trans hUT
  have hT0 : 0 < T := by linarith
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K2 : (2 : ℝ) ≤ 2 * K := by linarith
  have hP : IsProbabilityMeasure V.law := hF.cellEnv.isProbabilityMeasure
  have hZT : IsTameFamily V.law prof K T Z :=
    ⟨hZ.measurable, hZ.one_le, fun k q δ' hq hδ' => (hZ.tame k q δ' hq hδ').trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hUT hδ'.le) (Real.rpow_nonneg h2K0.le _))) _)⟩
  have h1 := hgp n S V K hn hK hF.cellEnv F hF.level Z T (intVec z₀) hUT hZT
  set bad₁ : Set (Sample d S) := {x | ∃ k, (patch (F.L β e E K) k ∩
      ellipsoid (intVec z₀) ((2 * K * T) ^ Mg • 1)).Nonempty ∧
    (lossFactor K T Cg δ < Z k x ∨ ∃ z' ∈ patchCells (F.L β e E K) ((2 * K) ^ G) k,
      ∃ z ∈ latticeBox r₀ z', lossFactor K T Cg δ < ENNReal.ofReal (V.weight (x z)) ^ (1 : ℝ))}
    with hbad₁
  -- the box
  set R : ℕ := ⌈T ^ M₃⌉₊ + s.k with hR
  set A : Finset (Fin d → ℤ) := Finset.Icc (fun i => z₀ i - R) fun i => z₀ i + R with hA
  have hAc : (A.card : ℝ) ≤ (2 * K * T) ^ b := by
    have e1 : A = latticeBox R z₀ := rfl
    rw [e1, CompactK5.card_latticeBox]
    have h2 : (1 : ℝ) ≤ T ^ M₃ := Real.one_le_rpow hT hM₃.le
    have h3 : (R : ℝ) ≤ T ^ M₃ + 1 + s.k := by
      rw [hR, Nat.cast_add]
      linarith [Nat.ceil_lt_add_one (zero_le_one.trans h2)]
    have h4 : (2 * R + 1 : ℝ) ≤ (2 * K * T) ^ (2 * s.k + 5 + M₃) := by
      have h5 : (2 * R + 1 : ℝ) ≤ (2 * s.k + 5) * T ^ M₃ := by
        nlinarith only [h2, h3, hk0]
      have h6 : (2 * s.k + 5 : ℝ) ≤ (2 * K) ^ (2 * (s.k : ℝ) + 5) :=
        CompactK2.le_two_mul_rpow hK.le (by linarith)
      have h7 : T ^ M₃ ≤ T ^ (2 * (s.k : ℝ) + 5 + M₃) :=
        Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      have h8 : (2 * K) ^ (2 * (s.k : ℝ) + 5) ≤ (2 * K) ^ (2 * (s.k : ℝ) + 5 + M₃) :=
        Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
      rw [Real.mul_rpow h2K0.le hT0.le]
      exact h5.trans (mul_le_mul (h6.trans h8) h7 (by positivity) (by positivity))
    rw [hb, mul_comm (d : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
    push_cast
    exact pow_le_pow_left₀ (by positivity) h4 d
  have h2 := (hL n S (F.walkEnv V m κ₀) K F.U hK.le hU hF.environment T A hT hAc).2.1
  set bad₂ : Set (Sample d S) := {x | ENNReal.ofReal (T ^ δ) <
    A.sup fun z => ENNReal.ofReal (V.weight (x z)) ^ a} with hbad₂
  change V.law bad₂ ≤ ENNReal.ofReal ((2 * K) ^ cL * T ^ (-max w₀ 1)) at h2
  have hspeed : ∀ᵐ x ∂V.law, IsSpeedMass s.c s.k (F.field x) (fun z => V.weight (x z)) (m x) :=
    hF.environment.isSpeedMass
  have hwt : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z) := hF.cellEnv.one_le_weight
  obtain ⟨full, hfull0, hfullm, hfull⟩ := exists_full (hspeed.and hwt)
  refine ⟨full \ (toMeasurable V.law bad₁ ∪ toMeasurable V.law bad₂),
    hfullm.diff ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _)),
    ?_, fun x hx => ?_⟩
  · have h3 : (full \ (toMeasurable V.law bad₁ ∪ toMeasurable V.law bad₂))ᶜ ⊆
        fullᶜ ∪ (toMeasurable V.law bad₁ ∪ toMeasurable V.law bad₂) := by
      intro x hx
      rw [Set.mem_compl_iff, Set.mem_sdiff, not_and_or, not_not] at hx
      exact hx
    refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
    rw [hfull0, zero_add]
    refine (measure_union_le _ _).trans ?_
    rw [measure_toMeasurable, measure_toMeasurable]
    refine (add_le_add h1 h2).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (2 * K) ^ cL * T ^ (-max w₀ 1) ≤ (2 * K) ^ max cL 0 * T ^ (-w₀) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg (le_max_left _ _)))
        (Real.rpow_nonneg hT0.le _) (Real.rpow_nonneg h2K0.le _)
    have h5 : (2 * K) ^ Cg * T ^ (-w₀) ≤ (2 * K) ^ max Cg 0 * T ^ (-w₀) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K (le_max_left _ _))
        (Real.rpow_nonneg hT0.le _)
    refine (add_le_add h5 h4).trans ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT0.le _)
    have h6 : 1 ≤ (2 * K) ^ max Cg 0 := Real.one_le_rpow h2K (le_max_right _ _)
    have h7 : 1 ≤ (2 * K) ^ max cL 0 := Real.one_le_rpow h2K (le_max_right _ _)
    have h8 : (2 * K) ^ max Cg 0 + (2 * K) ^ max cL 0 ≤
        (2 * K) ^ (max Cg 0 + max cL 0 + 1) := by
      rw [Real.rpow_add h2K0, Real.rpow_add h2K0, Real.rpow_one]
      have h9 := mul_le_mul h6 h7 zero_le_one (by positivity)
      nlinarith only [h6, h7, h2K2, h9,
        mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 h7)]
    exact h8.trans (Real.rpow_le_rpow_of_exponent_le h2K (by linarith))
  · obtain ⟨⟨hxs, hxw⟩, hxb⟩ := And.intro (hfull x hx.1) hx.2
    rw [Set.mem_union, not_or] at hxb
    have hx1 : x ∉ bad₁ := fun h => hxb.1 (subset_toMeasurable _ _ h)
    have hx2 : x ∉ bad₂ := fun h => hxb.2 (subset_toMeasurable _ _ h)
    refine ⟨fun z hz => ?_, fun k hk => ?_⟩
    · have hbox : ∀ z' ∈ latticeBox s.k z, V.weight (x z') ≤ T ^ δ := by
        intro z' hz'
        have hz'A : z' ∈ A := by
          have h3 : ∀ i, ((z - z₀) i).natAbs ≤ ⌈T ^ M₃⌉₊ := by
            intro i
            have h4 : ((z - z₀) i).natAbs ≤ latticeSize (z - z₀) :=
              Finset.le_sup (f := fun i => ((z - z₀) i).natAbs) (Finset.mem_univ i)
            have h5 : (latticeSize (z - z₀) : ℝ) ≤ T ^ M₃ := hz
            exact h4.trans (Nat.cast_le.1 (h5.trans (Nat.le_ceil _)))
          rw [latticeBox, Finset.mem_Icc] at hz'
          rw [hA, Finset.mem_Icc]
          refine ⟨fun i => ?_, fun i => ?_⟩
          all_goals
            have h6 := h3 i
            have h7 := hz'.1 i
            have h8 := hz'.2 i
            simp only [Pi.sub_apply] at h6 h7 h8 ⊢
            omega
        have h3 : ENNReal.ofReal (V.weight (x z')) ^ a ≤ ENNReal.ofReal (T ^ δ) :=
          (Finset.le_sup (f := fun z => ENNReal.ofReal (V.weight (x z)) ^ a) hz'A).trans
            (not_lt.1 hx2)
        have h4 := hxw z'
        rw [ENNReal.ofReal_rpow_of_pos (by linarith),
          ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT0.le _)] at h3
        exact (Real.self_le_rpow_of_one_le h4 ha1).trans h3
      have hzz : z ∈ latticeBox s.k z := by
        rw [latticeBox, Finset.mem_Icc]
        exact ⟨fun i => by simp, fun i => by simp⟩
      -- the mass with the weights `T^{δ/a}`
      have ha0 : 0 < a := by linarith
      have hh : WeightBound (fun z => V.weight (x z)) s.k z ((T ^ δ) ^ a⁻¹) := by
        intro z' hz'
        have h3 : ENNReal.ofReal (V.weight (x z')) ^ a ≤ ENNReal.ofReal (T ^ δ) := by
          have hz'A : z' ∈ A := by
            have h3 : ∀ i, ((z - z₀) i).natAbs ≤ ⌈T ^ M₃⌉₊ := by
              intro i
              have h4 : ((z - z₀) i).natAbs ≤ latticeSize (z - z₀) :=
                Finset.le_sup (f := fun i => ((z - z₀) i).natAbs) (Finset.mem_univ i)
              have h5 : (latticeSize (z - z₀) : ℝ) ≤ T ^ M₃ := hz
              exact h4.trans (Nat.cast_le.1 (h5.trans (Nat.le_ceil _)))
            rw [latticeBox, Finset.mem_Icc] at hz'
            rw [hA, Finset.mem_Icc]
            refine ⟨fun i => ?_, fun i => ?_⟩
            all_goals
              have h6 := h3 i
              have h7 := hz'.1 i
              have h8 := hz'.2 i
              simp only [Pi.sub_apply] at h6 h7 h8 ⊢
              omega
          exact (Finset.le_sup (f := fun z => ENNReal.ofReal (V.weight (x z)) ^ a) hz'A).trans
            (not_lt.1 hx2)
        have h4 := hxw z'
        rw [ENNReal.ofReal_rpow_of_pos (by linarith),
          ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hT0.le _)] at h3
        exact (Real.le_rpow_inv_iff_of_pos (by linarith) (Real.rpow_nonneg hT0.le _) ha0).2 h3
      have hTa : 1 ≤ (T ^ δ) ^ a⁻¹ :=
        Real.one_le_rpow (Real.one_le_rpow hT hδ.le) (inv_nonneg.2 ha0.le)
      have hmass := faceSum_le_of_weights hxs hTa hh
      rw [← ha, Real.rpow_inv_rpow (Real.rpow_nonneg hT0.le _) ha0.ne'] at hmass
      have haC : a ≤ (2 * K) ^ C := by
        refine (CompactK2.le_two_mul_rpow hK.le (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le h2K ?_)
        have := le_max_right Cg 0
        have := le_max_right cL 0
        linarith
      refine ⟨hmass.trans (mul_le_mul_of_nonneg_right haC (Real.rpow_nonneg hT0.le _)), ?_⟩
      refine (hbox z hzz).trans (le_mul_of_one_le_left (Real.rpow_nonneg hT0.le _) ?_)
      exact Real.one_le_rpow h2K hC0
    · have h3 : Z k x ≤ lossFactor K T Cg δ :=
        not_lt.1 fun h => hx1 ⟨k, hk, Or.inl h⟩
      refine h3.trans (lossFactor_le h2K hT ?_ le_rfl)
      have := le_max_left Cg 0
      have := le_max_right cL 0
      linarith

/-! ## The conclusion -/

variable {S : Type} [MeasurableSpace S]

/-- The conclusion of `CorrectedObservation.Stmt` for one sample space and one test. -/
def Conclusion (V : CellEnv d S) (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ t : ℝ)
    (W : WalkEnv d n S) (o : Observation d) (B : ℝ) (Γ : Mat d) (K T C δ w₀ M₂ : ℝ)
    (z₀ : Fin d → ℤ) : Prop :=
    ∃ (good : Set (Sample d S)) (Y : Sample d S → CorrectedData d n)
      (p₀ : (Fin d → ℤ) → ℝ≥0∞) (B₀ : Finset (Fin d → ℤ)),
      MeasurableSet good ∧
      (∀ z, Measurable fun x => (Y x).cost κ₀ F.U t (W.field x) (m x) z) ∧
      V.law goodᶜ ≤ ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀)) ∧
      ∑' z, p₀ z ≤ lossFactor K T C δ * ENNReal.ofReal B ∧
      (∀ x ∈ good,
        (∀ z, IsZeroTotal ((Y x).k z)) ∧
        (∀ z ∉ B₀, (Y x).l z = 0 ∧ (Y x).k z = 0 ∧ ∀ a, (Y x).g (z, a) = 0) ∧
        (∀ p, W.observe F.U p t o x =
          ∑ z ∈ B₀, (Y x).term F.U (W.field x) (m x) (W.volt p t x) (W.corr p t x) z) ∧
        (∀ Q : Set (Fin d → ℤ),
          ∑' z : Q, ENNReal.ofReal ((Y x).price F.U t (W.field x) (m x) z) ≤
            lossFactor K T C δ * ∑' z : enlargeCells Γ Q, p₀ z) ∧
        ∑' z, ENNReal.ofReal ((Y x).cost κ₀ F.U t (W.field x) (m x) z) ≤
          lossFactor K T C δ * ENNReal.ofReal B ∧
        ∀ z ∈ latticeBall z₀ (T ^ M₂), faceSum z (m x) ≤ (2 * K) ^ C * T ^ δ ∧
          V.weight (x z) ≤ (2 * K) ^ C * T ^ δ) ∧
      ∀ x₁ ∈ good, ∀ x₂ ∈ good, ∀ D : Set (Fin d → ℤ),
        ContainsChanges D (F.field x₁) (F.field x₂) (m x₁) (m x₂) → ∀ z ∉ enlargeCells Γ D,
          (Y x₁).l z = (Y x₂).l z ∧ (Y x₁).k z = (Y x₂).k z ∧
          ∀ a, (Y x₁).g (z, a) = (Y x₂).g (z, a)

/-- The data of a corrected test with the properties on a good event, and the bounds of the prices,
give the conclusion of `CorrectedObservation`. -/
theorem conclude (hd : 1 ≤ d) {V : CellEnv d S} {F : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {κ₀ t : ℝ} {W : WalkEnv d n S} (hW : W8.IsMeasurableEnv W)
    (hWκ : W.rateBound = κ₀) (hWm : W.mass = m) (ht : 0 < t) {o : Observation d} {B : ℝ}
    {Γ : Mat d} {K T C C₀ C₁ C₂ δ δ₁ w₀ M₂ cs : ℝ} {z₀ : Fin d → ℤ} (hK : 1 < K) (hT : 1 ≤ T)
    (hC₀ : C₀ ≤ C) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC : C₁ + C₂ + 2 ≤ C) (hδ₁ : 0 ≤ δ₁)
    (hδ : δ₁ + δ₁ ≤ δ) (good : Set (Sample d S)) (hgm : MeasurableSet good)
    (hgood : V.law goodᶜ ≤ ENNReal.ofReal ((2 * K) ^ C₀ * T ^ (-w₀)))
    (Y : Sample d S → CorrectedData d n)
    (hl : ∀ z a, Measurable fun x => (Y x).l z a) (hk : ∀ z a, Measurable fun x => (Y x).k z a)
    (hg : ∀ y, Measurable fun x => (Y x).g y) (p₀ : (Fin d → ℤ) → ℝ≥0∞)
    (B₀ : Finset (Fin d → ℤ))
    (hp₀ : ∑' z, p₀ z ≤ lossFactor K T C₂ δ₁ * ENNReal.ofReal B)
    (hx : ∀ x ∈ good,
      (∃ H : (Fin d → ℤ) → ℝ, IsNetworkField F.U cs κ₀ (W.field x) H ∧
        IsNetworkField F.U cs κ₀ (fun z => (W.field x z)ᵀ) H) ∧
      (∀ y, contactArea d n ≤ m x y) ∧ VanishOff B₀ (Y x) ∧ (∀ z, IsZeroTotal ((Y x).k z)) ∧
      (∀ p, W.observe F.U p t o x =
        ∑ z ∈ B₀, (Y x).term F.U (W.field x) (m x) (W.volt p t x) (W.corr p t x) z) ∧
      (∀ Q : Set (Fin d → ℤ),
        ∑' z : Q, ENNReal.ofReal ((Y x).price F.U t (W.field x) (m x) z) ≤
          lossFactor K T C₁ δ₁ * ∑' z : enlargeCells Γ Q, p₀ z) ∧
      ∀ z ∈ latticeBall z₀ (T ^ M₂), faceSum z (m x) ≤ (2 * K) ^ C₀ * T ^ δ₁ ∧
        V.weight (x z) ≤ (2 * K) ^ C₀ * T ^ δ₁)
    (hloc : ∀ x₁ ∈ good, ∀ x₂ ∈ good, ∀ D : Set (Fin d → ℤ),
      ContainsChanges D (F.field x₁) (F.field x₂) (m x₁) (m x₂) → ∀ z ∉ enlargeCells Γ D,
        (Y x₁).l z = (Y x₂).l z ∧ (Y x₁).k z = (Y x₂).k z ∧
        ∀ a, (Y x₁).g (z, a) = (Y x₂).g (z, a)) :
    Conclusion V F m κ₀ t W o B Γ K T C δ w₀ M₂ z₀:= by
  classical
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have hT0 : 0 < T := by linarith
  set Y' : Sample d S → CorrectedData d n :=
    fun x => if x ∈ good then Y x else ⟨0, 0, 0⟩ with hY'
  have e : ∀ x ∈ good, Y' x = Y x := fun x hx => ite_eq_left hx
  have eoff : ∀ x ∉ good, Y' x = ⟨0, 0, 0⟩ := fun x hx => ite_eq_right hx
  have hl' : ∀ z a, Measurable fun x => (Y' x).l z a := by
    intro z a
    have h : (fun x => (Y' x).l z a) = fun x => if x ∈ good then (Y x).l z a else 0 := by
      funext x
      simp only [hY']
      split_ifs <;> rfl
    rw [h]
    exact Measurable.ite hgm (hl z a) measurable_const
  have hk' : ∀ z a, Measurable fun x => (Y' x).k z a := by
    intro z a
    have h : (fun x => (Y' x).k z a) = fun x => if x ∈ good then (Y x).k z a else 0 := by
      funext x
      simp only [hY']
      split_ifs <;> rfl
    rw [h]
    exact Measurable.ite hgm (hk z a) measurable_const
  have hg' : ∀ y, Measurable fun x => (Y' x).g y := by
    intro y
    have h : (fun x => (Y' x).g y) = fun x => if x ∈ good then (Y x).g y else 0 := by
      funext x
      simp only [hY']
      split_ifs <;> rfl
    rw [h]
    exact Measurable.ite hgm (hg y) measurable_const
  refine ⟨good, Y', p₀, B₀, hgm, fun z => ?_, ?_, ?_, fun x hxg => ?_, ?_⟩
  · have h := measurable_cost hW F.U t hl' hk' hg' hgm (fun x hxg z => ?_) (fun x hxg z => ?_) z
    · rwa [hWκ, hWm] at h
    · obtain ⟨⟨H, hA, -⟩, -, -, hz, -⟩ := hx x hxg
      exact ⟨(hA.regular z).isNetwork, (hA.regular z).isIrreducible, e x hxg ▸ hz z⟩
    · rw [eoff x hxg]
      exact ⟨rfl, rfl⟩
  · exact hgood.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le h2K hC₀) (Real.rpow_nonneg hT0.le _)))
  · exact hp₀.trans (mul_le_mul_left
      (lossFactor_le h2K hT (by linarith) (by linarith)) _)
  · obtain ⟨⟨H, hA, hAT⟩, harea, hvan, hzero, hrep, hprice, hmass⟩ := hx x hxg
    rw [e x hxg]
    refine ⟨hzero, fun z hz => ⟨hvan.l z hz, hvan.k z hz, hvan.g z hz⟩, hrep, fun Q => ?_, ?_,
      fun z hz => ?_⟩
    · exact (hprice Q).trans (mul_le_mul_left
        (lossFactor_le h2K hT (by linarith) (by linarith)) _)
    · refine (tsum_cost_le hd hA hAT harea ht hvan hzero).trans ?_
      have h1 : ∑' z, ENNReal.ofReal ((Y x).price F.U t (W.field x) (m x) z) ≤
          lossFactor K T C₁ δ₁ * (lossFactor K T C₂ δ₁ * ENNReal.ofReal B) := by
        have h := hprice Set.univ
        rw [tsum_univ fun z => ENNReal.ofReal ((Y x).price F.U t (W.field x) (m x) z)] at h
        exact h.trans (mul_le_mul' le_rfl
          ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective p₀).trans hp₀))
      have h3 : (3 : ℝ≥0∞) ≤ lossFactor K T 2 0 := by
        rw [← ofReal_rpow_eq_lossFactor, ← ENNReal.ofReal_ofNat 3, Real.rpow_two]
        exact ENNReal.ofReal_le_ofReal (by nlinarith only [hK])
      refine (mul_le_mul' h3 h1).trans ?_
      rw [← mul_assoc (lossFactor K T C₁ δ₁), lossFactor_mul h2K0 hT0, ← mul_assoc,
        lossFactor_mul h2K0 hT0]
      exact mul_le_mul_left (lossFactor_le h2K hT (by linarith) (by linarith)) _
    · have h1 : (2 * K) ^ C₀ * T ^ δ₁ ≤ (2 * K) ^ C * T ^ δ :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le h2K hC₀)
          (Real.rpow_le_rpow_of_exponent_le hT (by linarith)) (Real.rpow_nonneg hT0.le _)
          (Real.rpow_nonneg h2K0.le _)
      exact ⟨(hmass z hz).1.trans h1, (hmass z hz).2.trans h1⟩
  · intro x₁ h₁ x₂ h₂ D hD z hz
    rw [e x₁ h₁, e x₂ h₂]
    exact hloc x₁ h₁ x₂ h₂ D hD z hz

end HDHC.H9
