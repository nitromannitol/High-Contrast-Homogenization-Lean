module

public import HDHC.Proofs.Three.LongRecord.Constants
public import HDHC.Proofs.Three.LongRecord.Discard
public import HDHC.Proofs.Three.LongRecord.Inputs
public import HDHC.Proofs.Three.LongRecord.Records
public import HDHC.Proofs.Walk.Closing

/-!
# Projection on the record of a long walk: the assembly

The assembly from `EllipsoidChange`, `TripExit`, `TripRegion`, `TripVolume` and `TestMoments`; the
statements on the walk are theorems. The loss of the parts is `δ₁ = δ / (2 d + 8)`: the main term
has the power `T^((2 d + 6) δ₁)`. The power `w₀` of the exceptional probabilities is chosen after
the constants of the moments of the test and of the mass.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal NNReal

namespace HDHC.LongRecord

variable {d n : ℕ}

/-- The cells that meet an ellipsoid are finitely many. -/
theorem finite_cellsMeeting (L : Mat d) : (cellsMeeting (ellipsoid 0 L)).Finite := by
  have h0 : ({0} : Set (Fin d → ℤ)) ⊆ latticeBall 0 0 := by
    rintro _ rfl
    simp [latticeBall, latticeSize]
  have h1 : cellsMeeting (ellipsoid 0 L) = enlargeCells L ({0} : Set (Fin d → ℤ)) := by
    have : intVec (0 : Fin d → ℤ) = 0 := by funext i; simp [intVec]
    simp [enlargeCells, this]
  rw [h1]
  obtain ⟨k, hk⟩ := exists_nat_ge (0 + opNorm L + 1 / 2)
  refine (Set.finite_Icc (fun _ : Fin d => -(k : ℤ)) fun _ => (k : ℤ)).subset fun z hz => ?_
  have h2 := enlarge_subset le_rfl h0 hz
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> have h3 := (h2 i).trans hk
  · simp only [Pi.zero_apply, Int.cast_zero, sub_zero, abs_le] at h3
    exact_mod_cast h3.1
  · simp only [Pi.zero_apply, Int.cast_zero, sub_zero, abs_le] at h3
    exact_mod_cast h3.2

/-- The sum over the terminals of a box. -/
theorem sum_box (lo hi : Fin d → ℤ) [Fintype {y : Contact d n // y.1 ∈ Set.Icc lo hi}]
    (g : Contact d n → ℝ≥0∞) : ∑ b : {y : Contact d n // y.1 ∈ Set.Icc lo hi}, g b =
      ∑ z ∈ Finset.Icc lo hi, ∑ a : FacePlace d n, g (z, a) := by
  classical
  have h : ∀ y : Contact d n, y ∈ Finset.Icc lo hi ×ˢ (Finset.univ : Finset (FacePlace d n)) ↔
      y.1 ∈ Set.Icc lo hi := fun y => by simp [Finset.mem_product]
  rw [← Finset.sum_product' (Finset.Icc lo hi) Finset.univ fun z a => g (z, a)]
  exact (Finset.sum_subtype _ h g).symm

/-- The probability of the exceptional paths, on the records. -/
theorem lintegral_bad_path {S Ξ : Type} [MeasurableSpace S] [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {Q : Measure (Sample d S)} [IsProbabilityMeasure Q]
    {m : Sample d S → Contact d n → ℝ} {t₀ t : ℝ}
    (W' : Sample d S → KilledWalk (Fin d → ℤ) (Contact d n)) (ht : ∀ x, (W' x).time = t)
    {W : Sample d S → KilledWalk (Fin d → ℤ) (Contact d n)}
    (hW : ∀ x, W x = { W' x with time := t₀ }) (hadm : ∀ᵐ x ∂Q, (W x).IsAdmissible)
    {nbhd : Contact d n → Finset (Fin d → ℤ)} {y : Contact d n}
    {P : Procedure Ξ fun _ : Fin d → ℤ => S}
    {path : Record Ξ (fun _ : Fin d → ℤ => S) → List (List (WalkStep (Fin d → ℤ) (Contact d n)))}
    (hrec : RecordsWalk ν W nbhd (tripLaw (t₀ / t)) y P path)
    {mb : Record Ξ (fun _ : Fin d → ℤ => S) → ℝ≥0∞} (hmb : Measurable mb)
    (hmb' : ∀ᵐ x ∂Q, ∀ᵐ ξ ∂ν, mb (P.record ξ x) = ENNReal.ofReal (m x y))
    {A : Set (List (List (WalkStep (Fin d → ℤ) (Contact d n))))}
    (hA : MeasurableSet (path ⁻¹' A)) :
    ∫⁻ p, (path ⁻¹' A)ᶜ.indicator mb (P.recordMap p) ∂(ν.prod Q) =
      ∫⁻ x, ENNReal.ofReal (m x y) * (W' x).tripExpect t₀ y (Aᶜ.indicator 1) ∂Q := by
  have hmap : Measurable P.recordMap := (RecordLocality.proof _ Ξ _ P).1
  rw [lintegral_prod_symm' (fun p => (path ⁻¹' A)ᶜ.indicator mb (P.recordMap p))
    ((hmb.indicator hA.compl).comp hmap)]
  refine lintegral_congr_ae ?_
  filter_upwards [hadm, hmb'] with x hx hxm
  have h1 : ∀ᵐ ξ ∂ν, (path ⁻¹' A)ᶜ.indicator mb (P.recordMap (ξ, x)) =
      ENNReal.ofReal (m x y) * Aᶜ.indicator 1 (path (P.record ξ x)) := by
    filter_upwards [hxm] with ξ hξ
    change (path ⁻¹' A)ᶜ.indicator mb (P.record ξ x) = _
    by_cases h : path (P.record ξ x) ∈ A
    · rw [Set.indicator_of_notMem (show P.record ξ x ∉ (path ⁻¹' A)ᶜ from fun hc => hc h),
        Set.indicator_of_notMem (show path (P.record ξ x) ∉ Aᶜ from fun hc => hc h), mul_zero]
    · rw [Set.indicator_of_mem (show P.record ξ x ∈ (path ⁻¹' A)ᶜ from h),
        Set.indicator_of_mem (show path (P.record ξ x) ∈ Aᶜ from h), hξ, Pi.one_apply, mul_one]
  rw [lintegral_congr_ae h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_path ν W t₀ t W' hW ht nbhd y P path hrec x hx (hmap.comp measurable_prodMk_right)]

/-- The powers in the exceptional term. -/
theorem discard_count {b T C C₂ C₃ : ℝ} (hb : 2 ≤ b) (hT : b ≤ T) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) {w₀ : ℝ} (hw : w₀ = 4 * (2 * C₃ + 4 * C₂) + 1) :
    12 * ((b * T) ^ C₃ + 1) * ((T ^ (w₀ / 4))⁻¹ + (T ^ (w₀ / 4)) ^ 3 * (b ^ C * T ^ (-w₀))) *
      (b * T) ^ (2 * C₂) ≤ 48 * b ^ C := by
  have hT0 : 0 < T := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : (T ^ (w₀ / 4))⁻¹ = T ^ (-(w₀ / 4)) := (Real.rpow_neg hT0.le _).symm
  have h2 : (T ^ (w₀ / 4)) ^ 3 * T ^ (-w₀) = T ^ (-(w₀ / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0]
    congr 1; push_cast; ring
  have h3 : 1 ≤ b ^ C := Real.one_le_rpow (by linarith) hC
  have hbT : 1 ≤ b * T := by nlinarith
  have h4 : 1 ≤ (b * T) ^ C₃ := Real.one_le_rpow hbT hC₃
  have h5 : b * T ≤ T ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have h6 : (b * T) ^ C₃ * (b * T) ^ (2 * C₂) ≤ T ^ (w₀ / 4) := by
    rw [← Real.rpow_add (by positivity)]
    refine (Real.rpow_le_rpow (by positivity) h5 (by positivity)).trans ?_
    rw [← Real.rpow_mul hT0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hw]; linarith)
  have h7 : T ^ (-(w₀ / 4)) * T ^ (w₀ / 4) = 1 := by
    rw [← Real.rpow_add hT0, neg_add_cancel, Real.rpow_zero]
  have hp : 0 < T ^ (-(w₀ / 4)) := Real.rpow_pos_of_pos hT0 _
  calc _ = 12 * ((b * T) ^ C₃ + 1) * (T ^ (-(w₀ / 4)) * (1 + b ^ C)) * (b * T) ^ (2 * C₂) := by
        rw [h1, show (T ^ (w₀ / 4)) ^ 3 * (b ^ C * T ^ (-w₀)) =
          b ^ C * ((T ^ (w₀ / 4)) ^ 3 * T ^ (-w₀)) by ring, h2]
        ring
    _ ≤ 12 * (2 * (b * T) ^ C₃) * (T ^ (-(w₀ / 4)) * (2 * b ^ C)) * (b * T) ^ (2 * C₂) := by
        gcongr <;> linarith
    _ = 48 * b ^ C * (T ^ (-(w₀ / 4)) * ((b * T) ^ C₃ * (b * T) ^ (2 * C₂))) := by ring
    _ ≤ 48 * b ^ C * (T ^ (-(w₀ / 4)) * T ^ (w₀ / 4)) := by gcongr
    _ = _ := by rw [h7, mul_one]

/-- The powers in the main term, together with the exceptional term. -/
theorem main_count {b T C δ δ₁ H : ℝ} (hb : 2 ≤ b) (hT : b ≤ T) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hδ₁ : δ₁ = δ / (2 * d + 8)) (hH : 1 ≤ H) :
    2 * (b ^ C * T ^ δ₁) * (b ^ C * T ^ ((d + 2) * δ₁) * H) ^ 2 * (b ^ C * T ^ δ₁) * b ^ C +
      2 * (48 * b ^ C) ≤ b ^ (5 * C + 7) * T ^ δ * H ^ 2 := by
  have hT0 : 0 < T := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : 1 ≤ b ^ C := Real.one_le_rpow (by linarith) hC
  have h2 : (b ^ C) ^ 5 = b ^ (5 * C) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; congr 1; push_cast; ring
  have h3 : T ^ δ₁ * T ^ δ₁ * (T ^ ((d + 2) * δ₁)) ^ 2 ≤ T ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, ← Real.rpow_add hT0, ← Real.rpow_add hT0]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [show δ₁ + δ₁ + ((d : ℝ) + 2) * δ₁ * ((2 : ℕ) : ℝ) = (2 * d + 6) * δ₁ by push_cast; ring,
      hδ₁, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : 1 ≤ T ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have h5 : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have h6 : (128 : ℝ) ≤ b ^ (7 : ℝ) := by
    rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc (128 : ℝ) = 2 ^ 7 := by norm_num
      _ ≤ b ^ 7 := by gcongr
  have h7 : b ^ C ≤ (b ^ C) ^ 5 := le_self_pow₀ h1 (by norm_num)
  have h8 : 1 ≤ T ^ δ * H ^ 2 := one_le_mul_of_one_le_of_one_le h4 h5
  have h9 : 0 < (b ^ C) ^ 5 := by positivity
  calc _ = 2 * (b ^ C) ^ 5 * (T ^ δ₁ * T ^ δ₁ * (T ^ ((d + 2) * δ₁)) ^ 2) * H ^ 2 +
        96 * b ^ C := by ring
    _ ≤ 2 * (b ^ C) ^ 5 * T ^ δ * H ^ 2 + 96 * ((b ^ C) ^ 5 * (T ^ δ * H ^ 2)) := by
        gcongr
        exact h7.trans (le_mul_of_one_le_right h9.le h8)
    _ = 98 * ((b ^ C) ^ 5 * (T ^ δ * H ^ 2)) := by ring
    _ ≤ b ^ (7 : ℝ) * ((b ^ C) ^ 5 * (T ^ δ * H ^ 2)) := by gcongr; linarith
    _ = _ := by rw [Real.rpow_add hb0, h2]; ring

/-- The two terms with one constant. -/
theorem ofReal_count {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (B D : ℝ≥0∞) :
    2 * ENNReal.ofReal x * ENNReal.ofReal y ^ 2 * (ENNReal.ofReal x * B) * (ENNReal.ofReal a * D) +
      2 * (ENNReal.ofReal (48 * a) * (D * B)) =
    ENNReal.ofReal (2 * x * y ^ 2 * x * a + 2 * (48 * a)) * (D * B) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 2 * x * y ^ 2 * x) (by positivity),
    ENNReal.ofReal_mul (p := 2 * x * y ^ 2) (by positivity),
    ENNReal.ofReal_mul (p := 2 * x) (by positivity), ENNReal.ofReal_mul (p := 2) (q := x) (by simp),
    ENNReal.ofReal_mul (p := 2) (q := 48 * a) (by simp), ENNReal.ofReal_pow hy,
    ENNReal.ofReal_ofNat]
  ring

/-- From the eighth moment to the two hypotheses on the observation. -/
theorem moment_eight {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : Measurable f) {a X : ℝ≥0}
    (h : lqNorm 8 (fun x => ENNReal.ofReal |f x|) Q ≤ a * (X : ℝ≥0∞) ^ (1 / 2 : ℝ)) :
    ∫⁻ x, ENNReal.ofReal |f x| ^ 8 ∂Q ≤ ((a ^ 2 * X : ℝ≥0) : ℝ≥0∞) ^ 4 ∧ MemLp f 2 Q := by
  have h1 : ∫⁻ x, ENNReal.ofReal |f x| ^ 8 ∂Q ≤ ((a ^ 2 * X : ℝ≥0) : ℝ≥0∞) ^ 4 := by
    have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 8 by norm_num)
    unfold lqNorm at h2
    rw [← ENNReal.rpow_mul, show (1 / 8 * 8 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 2 * 8 : ℝ) = 4 by norm_num] at h2
    simp only [ENNReal.rpow_ofNat] at h2
    refine h2.trans (le_of_eq ?_)
    push_cast
    ring
  refine ⟨h1, ?_⟩
  have h3 : MemLp f 8 Q := by
    refine memLp_iff.2 ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hf.aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_top_of_le_ne_top ?_ (le_trans
      (le_of_eq ?_) h1))
    · exact ENNReal.pow_ne_top ENNReal.coe_ne_top
    · refine lintegral_congr fun x => ?_
      rw [Real.enorm_eq_ofReal_abs]
      norm_num
  exact h3.mono_exponent (by norm_num)

end HDHC.LongRecord

namespace HDHC

open LongRecord

/-- AC18c from its predecessors. -/
theorem LongRecordProjection_of (hEC : EllipsoidChange.Stmt) (hTE : TripExit.Stmt)
    (hTR : TripRegion.Stmt) (hTV : TripVolume.Stmt) (hTM : TestMoments.Stmt) :
    LongRecordProjection.Stmt := by
  classical
  intro d 𝔟 E₀ β e m₀ hd hb hE₀ hsh hm₀ hcb s c E M M' δ R hc hE hM hM' hδ hkR hR
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = δ / (2 * d + 8) := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; positivity
  obtain ⟨G, C₂, hC₂, H⟩ := constants_in_order hEC hTR hTV hTE hTM d 𝔟 E₀ β e m₀ hd hb hE₀ hsh hm₀
    hcb s c E M M' δ₁ R hc hE hM hM' hδ₁0
  obtain ⟨C₃, hC₃, HM⟩ := exists_mass_moment d s M' (by linarith)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w₀ = 4 * (2 * C₃ + 4 * C₂) + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC, H⟩ := H w₀ (by rw [hw₀]; positivity)
  refine ⟨5 * C + 7, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hF r T t₀ t ht htT side side' o B ho lo hi hbox hsupp p W
    Ξ _ ν _ P path hrec
  -- sizes
  have hU : 1 ≤ F.U := hF.level.one_le
  have hb2 : 2 ≤ 2 * K := by linarith
  have hbT : 2 * K ≤ T := by
    have h1 : 2 * K ≤ 2 * K * F.U := le_mul_of_one_le_right (by linarith) hU
    have h2 : 2 * K * F.U ≤ T := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2 * K * F.U by linarith) hM
    exact h1.trans h2
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨hr1, hH1⟩ := one_le_visitVolume hd1 hE₀ hsh hc hE hn hK hF.cellEnv hF.level ht
  have ht₀ : 1 ≤ t₀ := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hr1)
  have ht1 : 1 ≤ t := ht₀.trans ht
  -- the environments
  have hEnv := isEnvironment_sideEnv hF.environment side
  have hEnv' := isEnvironment_sideEnv hF.environment side'
  have hprob : IsProbabilityMeasure V.law := hF.environment.isProbabilityMeasure
  have hlaw : (F.sideEnv V m κ₀ side').law = V.law := by cases side' <;> rfl
  have hmass : (F.sideEnv V m κ₀ side').mass = m := by cases side' <;> rfl
  have hlawW : W.law = V.law := by cases side <;> rfl
  have hadm : ∀ᵐ x ∂V.law, ((F.sideEnv V m κ₀ side').walk t₀ x).IsAdmissible := by
    have := ae_isAdmissible hd1 hEnv' (show 0 < t₀ by linarith)
    rwa [hlaw] at this
  have hm0 : ∀ᵐ x ∂V.law, ∀ y, 0 ≤ m x y := by
    filter_upwards [hF.environment.isSpeedMass] with x hx y
    exact WalkW7.mass_nonneg_of_speedMass hx y
  obtain ⟨f, hf⟩ : ∃ f, f = W.observe F.U p t o := ⟨_, rfl⟩
  have hfm : Measurable f := hf ▸ measurable_observe hEnv F.U p t o lo hi hsupp
  -- the data of the comparison
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin d → ℤ), (Q : Set (Fin d → ℤ)) =
      cellsMeeting (ellipsoid 0 ((2 * T ^ δ₁) • F.L β e E K)) :=
    ⟨(finite_cellsMeeting _).toFinset, Set.Finite.coe_toFinset _⟩
  obtain ⟨h8, hex, g, G₁, G₂, hg, hG₁, hG₂, hgc, hg₁, hg₂, hcard, hsum, hch⟩ :=
    H n S V K hn hK F m κ₀ hF t ht htT side side' o B ho lo hi hbox hsupp p Q hQ
  -- the numbers
  have hen : W.slopeEnergy p t < ∞ := by
    obtain ⟨_, _, h⟩ := AffineEnvironment.proof d s hd1
    exact (h n S W K F.U hK.le hU hEnv p t ht1).2.2.2.2.2.2.1
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0, (X : ℝ≥0∞) = W.slopeEnergy p t * ENNReal.ofReal B :=
    ⟨_, ENNReal.coe_toNNReal (ENNReal.mul_ne_top hen.ne ENNReal.ofReal_ne_top)⟩
  have hnn : ∀ {x : ℝ}, 0 ≤ x → ∃ y : ℝ≥0, (y : ℝ) = x := fun {x} hx => ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨a, ha⟩ := hnn (show 0 ≤ (2 * K * T) ^ C₂ by positivity)
  obtain ⟨A, hA⟩ := hnn (show 0 ≤ (2 * K * T) ^ C₃ by positivity)
  obtain ⟨Λ, hΛ⟩ := hnn (show 0 ≤ T ^ (w₀ / 4) by positivity)
  obtain ⟨ε, hε⟩ := hnn (show 0 ≤ (2 * K) ^ C * T ^ (-w₀) by positivity)
  obtain ⟨Y, hY⟩ := hnn (show 0 ≤ 48 * (2 * K) ^ C by positivity)
  have hw₀0 : 0 ≤ w₀ := by rw [hw₀]; positivity
  have hΛ1 : 1 ≤ Λ := by
    rw [← NNReal.coe_le_coe, hΛ]; exact Real.one_le_rpow hT1 (by positivity)
  rw [← hf, ← ha, ENNReal.ofReal_coe_nnreal, ← hX] at h8
  rw [← hε, ENNReal.ofReal_coe_nnreal] at hgc hex
  obtain ⟨h8', hf2⟩ := moment_eight hfm h8
  -- the starting masses as functions of the records
  have hne : Nonempty (Sample d S) := nonempty_of_isProbabilityMeasure V.law
  obtain ⟨mb, hmb, hmb'⟩ := exists_mass_record hkR hF.environment.mass_local
    hF.environment.measurable_mass hadm hrec
  -- the projection inequality
  obtain ⟨κ, g', h1, h2, h3, h4, h5, h6⟩ := main_step V F m κ₀ s.k R t₀ t side'
    hF.environment.rangeDependent hF.environment.mass_local hF.environment.measurable_mass hm0
    hadm f hfm hf2 lo hi _ _ g G₁ G₂ _ _ _ _ hg hG₁ hG₂ hg₁ hg₂ hcard hsum (hf ▸ hch) Ξ ν P path
    hrec mb hmb hmb'
  have hg'c : V.law g'ᶜ ≤ ε := by
    refine le_trans ?_ hgc
    calc V.law g'ᶜ ≤ V.law (gᶜ ∪ g \ g') := measure_mono fun x hx => by
          by_cases h : x ∈ g
          · exact Or.inr ⟨h, hx⟩
          · exact Or.inl h
      _ ≤ V.law gᶜ + V.law (g \ g') := measure_union_le _ _
      _ = V.law gᶜ := by rw [h4, add_zero]
  -- the exceptional term
  have hfin : Finite {y : Contact d n // y.1 ∈ Set.Icc lo hi} := by
    refine Set.Finite.to_subtype (s := {y : Contact d n | y.1 ∈ Set.Icc lo hi}) ?_
    refine ((Finset.Icc lo hi ×ˢ (Finset.univ : Finset (FacePlace d n))).finite_toSet).subset ?_
    intro y hy
    simpa [Finset.mem_product] using hy
  let _ := Fintype.ofFinite {y : Contact d n // y.1 ∈ Set.Icc lo hi}
  have hpath : ∀ (y : Contact d n) (A : Set (List (List (WalkStep (Fin d → ℤ) (Contact d n))))),
      MeasurableSet (path y ⁻¹' A) := by
    intro y A
    have : path y ⁻¹' A = ⋃ L ∈ A, path y ⁻¹' {L} := by ext; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable A) fun L _ => (hrec y).measurable_path L
  have hmap : ∀ y, Measurable (P y).recordMap := fun y => (RecordLocality.proof _ Ξ _ (P y)).1
  have hbad := discard_le (μ := ν.prod V.law) (Q := V.law)
    (κ := fun b : {y : Contact d n // y.1 ∈ Set.Icc lo hi} => κ b.1)
    (w := fun b => (P b.1).recordMap) (x := Prod.snd) measurePreserving_snd (fun b => hmap b.1)
    (fun b => h5 b.1) (m := fun b => mb b.1)
    (T := fun b => path b.1 ⁻¹' {L | WalkPath.IsGoodTrips Prod.fst (tripNumber T δ₁ t t₀) Q b.1 L})
    (good := g') (F := f)
    (M := fun x => ∑ z ∈ Finset.Icc lo hi, ENNReal.ofReal (faceSum z (m x)))
    (fun b => hmb b.1) (fun b => hpath b.1 _) h3 hfm
    (Finset.measurable_sum _ fun z _ =>
      (WalkW7.measurable_faceSum_mass hF.environment z).ennreal_ofReal)
    (A := A) (ε := ε) (σ := a ^ 2 * X) (Λ := Λ) ?_ ?_ hg'c ?_ h8' hΛ1
  · -- the sum of the two terms
    have hcount : 12 * (A + 1) * (Λ⁻¹ + Λ ^ 3 * ε) * (a ^ 2 * X) ≤ Y * X := by
      rw [← mul_assoc]
      gcongr
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [hA, hΛ, hε, ha, hY]
      have h7 : ((2 * K * T) ^ C₂) ^ 2 = (2 * K * T) ^ (2 * C₂) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
      rw [h7]
      exact discard_count hb2 hbT hC hC₂ hC₃ hw₀
    have hbad' := hbad.trans (ENNReal.coe_le_coe.2 hcount)
    rw [tsum_fintype] at h6
    rw [← hf]
    refine h6.trans ((add_le_add_right (mul_le_mul_right hbad' 2) _).trans ?_)
    have hY' : (Y : ℝ≥0∞) = ENNReal.ofReal (48 * (2 * K) ^ C) := by
      rw [← hY, ENNReal.ofReal_coe_nnreal]
    have hBH : ENNReal.ofReal (B * F.visitVolume r t ^ 2) =
        ENNReal.ofReal B * ENNReal.ofReal (F.visitVolume r t ^ 2) :=
      ENNReal.ofReal_mul' (sq_nonneg _)
    have hH0 : 0 ≤ F.visitVolume r t := zero_le_one.trans hH1
    have hfinal := ENNReal.ofReal_le_ofReal (main_count (d := d) hb2 hbT hC hδ hδ₁ hH1)
    rw [ENNReal.coe_mul, hX, hY', hBH]
    unfold lossFactor
    refine (le_of_eq (ofReal_count (by positivity) (by positivity) (by positivity) _ _)).trans ?_
    refine (mul_le_mul_left hfinal _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  · -- the total mass
    have h7 : ∀ᵐ q ∂ν.prod V.law, ∀ y, mb y ((P y).recordMap q) = ENNReal.ofReal (m q.2 y) := by
      refine ae_all_iff.2 fun y => ?_
      have hms : MeasurableSet {q : Ξ × Sample d S |
          mb y ((P y).recordMap q) = ENNReal.ofReal (m q.2 y)} :=
        measurableSet_eq_fun ((hmb y).comp (hmap y))
          ((hF.environment.measurable_mass y).comp measurable_snd).ennreal_ofReal
      rw [Measure.ae_prod_iff_ae_ae hms, Measure.ae_ae_comm hms]
      exact hmb' y
    have h8 : ∀ᵐ q ∂ν.prod V.law, ∀ y, 0 ≤ m q.2 y :=
      Measure.quasiMeasurePreserving_snd.ae hm0
    filter_upwards [h7, h8] with q h7 h8
    refine le_of_eq ?_
    calc _ = ∑ b : {y : Contact d n // y.1 ∈ Set.Icc lo hi}, ENNReal.ofReal (m q.2 b.1) :=
          Finset.sum_congr rfl fun b _ => h7 b.1
      _ = _ := by
          rw [sum_box lo hi fun y => ENNReal.ofReal (m q.2 y)]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun a _ => h8 _]
  · -- its second moment
    refine (HM n S _ K F.U T hF.environment hK.le hT1 lo hi hbox).trans ?_
    rw [← hA, ENNReal.ofReal_coe_nnreal]
  · -- the exceptional paths
    refine le_trans (le_of_eq ?_) hex
    rw [← sum_box lo hi fun y => ∫⁻ x, ENNReal.ofReal (m x y) *
      ((F.sideEnv V m κ₀ side').walk t x).tripExpect t₀ y
        ({L | ¬ WalkPath.IsGoodTrips Prod.fst (tripNumber T δ₁ t t₀) Q y L}.indicator 1) ∂V.law]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact lintegral_bad_path ((F.sideEnv V m κ₀ side').walk t) (fun _ => rfl) (fun _ => rfl) hadm
      (hrec b.1) (hmb b.1) (hmb' b.1) (hpath b.1 _)

end HDHC
