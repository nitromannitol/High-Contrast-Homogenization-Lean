module

public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Three.Tests
public import HDHC.Statements.Three.EllipsoidChange
public import HDHC.Statements.Three.TestMoments
public import HDHC.Statements.Three.TripExit
public import HDHC.Statements.Three.TripRegion
public import HDHC.Statements.Three.TripVolume

/-!
# The order of the constants in the projection on long records

The region of the changes is fixed before the enlargement `Γ` of AC17, and the region on which the
good event controls the masses after it.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace HDHC.LongRecord

variable {d n : ℕ} {S : Type*}

theorem abs_mulVec_le (L : Mat d) (w : Vec d) (hw : vecNormSq w < 1) (i : Fin d) :
    |(L *ᵥ w) i| ≤ opNorm L := by
  have h1 := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) L).le_opNorm (WithLp.toLp 2 w)
  have h2 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_one.mpr
    have : vecNormSq w = ∑ i, ‖w i‖ ^ 2 := by
      simp [vecNormSq, vecDot, pow_two]
    simpa [this] using hw.le
  have h3 : |(L *ᵥ w) i| ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) L (WithLp.toLp 2 w)‖ := by
    have := EuclideanSpace.norm_eq (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) L (WithLp.toLp 2 w))
    have h4 := PiLp.norm_apply_le
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) L (WithLp.toLp 2 w)) i
    simpa using h4
  calc _ ≤ _ := h3
    _ ≤ opNorm L * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := h1
    _ ≤ opNorm L * 1 := by gcongr; exact norm_nonneg _
    _ = opNorm L := mul_one _

theorem mem_latticeBall {z₀ z : Fin d → ℤ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    z ∈ latticeBall z₀ ρ ↔ ∀ i, |(z i : ℝ) - z₀ i| ≤ ρ := by
  have key : ∀ i, (((z - z₀) i).natAbs : ℝ) = |(z i : ℝ) - z₀ i| := by
    intro i
    rw [Nat.cast_natAbs]; push_cast [Pi.sub_apply]; rfl
  simp only [latticeBall, Set.mem_ofPred_eq, latticeSize]
  constructor
  · intro h i
    rw [← key i]
    refine le_trans ?_ h
    exact_mod_cast Finset.le_sup (f := fun i => ((z - z₀) i).natAbs) (Finset.mem_univ i)
  · intro h
    have : (Finset.univ.sup fun i => ((z - z₀) i).natAbs) ≤ ⌊ρ⌋₊ := by
      apply Finset.sup_le
      intro i _
      apply Nat.le_floor
      rw [key i]; exact h i
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hρ)

theorem enlarge_subset {L : Mat d} {D : Set (Fin d → ℤ)} {z₀ : Fin d → ℤ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hD : D ⊆ latticeBall z₀ ρ) {z : Fin d → ℤ} (hz : z ∈ enlargeCells L D) :
    ∀ i, |(z i : ℝ) - z₀ i| ≤ ρ + opNorm L + 1 / 2 := by
  obtain ⟨y, hy, hm⟩ := hz
  simp only [Set.mem_iUnion, exists_prop] at hm
  obtain ⟨z', hz', w, hw, he⟩ := hm
  intro i
  have h1 := (mem_latticeBall hρ).1 (hD hz') i
  have h2 := abs_mulVec_le L w hw i
  have h3 : |y i| ≤ 1 / 2 := hy i
  have h4 := congrFun he i
  simp only [Pi.add_apply, intVec] at h4
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The order of the constants: `ρ`, `M₀`, `G`, `C₁`, `M₂`, then `C₂` (moments), then `w₀`, then
`C`. All hypotheses of clause (b) of `RecordProjection`, for the paths, are consequences. -/
theorem constants_in_order (hEC : EllipsoidChange.Stmt) (hTR : TripRegion.Stmt)
    (hTV : TripVolume.Stmt) (hTE : TripExit.Stmt) (hTM : TestMoments.Stmt) :
    ∀ (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ), 3 ≤ d → 2000 ≤ 𝔟.compare →
    IsThreshold d 𝔟 E₀ → IsShape β e → 2 ≤ m₀ → CompactBound d 𝔟 E₀ β e m₀ →
    ∀ (s : WalkConst) (c E M M' δ : ℝ) (R : ℕ), 1 ≤ c → E₀ e c ≤ E → 1 ≤ M → 1 ≤ M' → 0 < δ →
    ∃ (G C₂ : ℝ), 0 ≤ C₂ ∧ ∀ w₀ : ℝ, 0 < w₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → ∀ (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ),
      IsMassLevel 𝔟 s K c V F m κ₀ →
      let r := F.radius β e E K
      let T := (2 * K * F.U) ^ M
      let t₀ := F.U * r ^ 2
      ∀ t : ℝ, t₀ ≤ t → t ≤ T → ∀ (side side' : Bool) (o : Observation d) (B : ℝ),
        F.IsTest side (m₀ + d + 2) r T t o B →
        ∀ lo hi : Fin d → ℤ, (∀ i, (hi i : ℝ) - lo i + 1 ≤ T ^ M') →
        o.SupportedIn (Set.Icc lo hi) → ∀ (p : Vec d) (Q : Finset (Fin d → ℤ)),
        (Q : Set (Fin d → ℤ)) = cellsMeeting (ellipsoid 0 ((2 * T ^ δ) • F.L β e E K)) →
        let W := F.sideEnv V m κ₀ side
        let good := WalkPath.IsGoodTrips Prod.fst (tripNumber T δ t t₀) Q
        let D : Contact d n → List (List (WalkStep (Fin d → ℤ) (Contact d n))) →
          Set (Fin d → ℤ) := fun y L => latticeNbhd (R + s.k + 1)
            (WalkPath.visited Prod.fst y L.flatten)
        let near := fun y L => enlargeCells ((2 * K) ^ G • F.L β e E K) (D y L)
        let N := (2 * K) ^ C * T ^ ((d + 2) * δ) * F.visitVolume r t
        lqNorm 8 (fun x => ENNReal.ofReal |W.observe F.U p t o x|) V.law ≤
          ENNReal.ofReal ((2 * K * T) ^ C₂) * (W.slopeEnergy p t * ENNReal.ofReal B) ^ (1 / 2 : ℝ) ∧
        ∑ z ∈ Finset.Icc lo hi, ∑ a : FacePlace d n, ∫⁻ x, ENNReal.ofReal (m x (z, a)) *
            ((F.sideEnv V m κ₀ side').walk t x).tripExpect t₀ (z, a)
              ({L | ¬ good (z, a) L}.indicator 1)
            ∂V.law ≤ ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀)) ∧
        ∃ (g : Set (Sample d S)) (G₁ G₂ : (Fin d → ℤ) → Sample d S → ℝ≥0∞),
          MeasurableSet g ∧ (∀ z, Measurable (G₁ z)) ∧ (∀ z, Measurable (G₂ z)) ∧
          V.law gᶜ ≤ ENNReal.ofReal ((2 * K) ^ C * T ^ (-w₀)) ∧
          (∀ x ∈ g, ∑' z, G₁ z x ≤ lossFactor K T C δ * ENNReal.ofReal B) ∧
          (∀ z, ∫⁻ x, G₂ z x ∂V.law ≤ ENNReal.ofReal ((2 * K) ^ C) * W.slopeEnergy p t) ∧
          (∀ (y : Contact d n) L, good y L → (near y L).Finite ∧ ((near y L).ncard : ℝ) ≤ N) ∧
          (∀ᵐ x ∂V.law, x ∈ g → ∀ z : Fin d → ℤ,
            ∑' y : {y : Contact d n // y.1 ∈ Set.Icc lo hi}, ENNReal.ofReal (m x y) *
              ((F.sideEnv V m κ₀ side').walk t x).tripExpect t₀ y
                ({L | good y L ∧ z ∈ near y L}.indicator 1) ≤ ENNReal.ofReal N) ∧
          ∀ x₁ ∈ g, ∀ x₂ ∈ g, ∀ (y : Contact d n) L, y.1 ∈ Set.Icc lo hi → good y L →
            ContainsChanges (D y L) (F.field x₁) (F.field x₂) (m x₁) (m x₂) →
            ENNReal.ofReal ((W.observe F.U p t o x₂ - W.observe F.U p t o x₁) ^ 2) ≤
              lossFactor K T C δ * (∑' z : near y L, G₁ z x₁) * ∑' z : near y L, G₂ z x₂ := by
  intro d 𝔟 E₀ β e m₀ hd hb hE₀ hsh hm₀ hcb s c E M M' δ R hc hE hM hM' hδ
  obtain ⟨M₀, hM₀, HTR⟩ := hTR d 𝔟 E₀ β e c E M M' δ (R + s.k + 1) hd hb hE₀ hsh hc hE hM hM' hδ
  obtain ⟨G, hG, HEC⟩ := hEC d 𝔟 E₀ β e m₀ hd hb hE₀ hsh hm₀ hcb s c E M M₀ δ hc hE hM
    (hM'.trans hM₀) hδ
  obtain ⟨C₁, hC₁, HTV⟩ := hTV d 𝔟 E₀ β e s c E M δ G (R + s.k + 1) hd hb hE₀ hsh hc hE hM hδ hG
  obtain ⟨CL, hCL, HL⟩ := hE₀.two_levels e c 0 hsh.quarter_le hsh.le_half hc
  obtain ⟨C₂, hC₂, HTM⟩ := hTM d 𝔟 E₀ β e (m₀ + d + 2) s c E M 8 hd hb hE₀ hsh hc hE hM
    (by norm_num)
  have hE0 : 0 ≤ E := (hE₀.nonneg e c).trans hE
  have hβ := hsh.half_lt
  let M₂ : ℝ := M₀ + (G + (CL + E) + (β + 1 / 2)) + 1 + 2 * C₁ + 2
  refine ⟨G, C₂, hC₂, fun w₀ hw₀ => ?_⟩
  obtain ⟨C₃, hC₃, HTE⟩ := hTE d 𝔟 E₀ β e m₀ hd hb hE₀ hsh hm₀ hcb s c E M M' δ w₀ hc hE hM
    hM' hδ hw₀
  have hM₂ : 0 < M₂ := by simp only [M₂]; linarith
  obtain ⟨C₄, hC₄, HEC⟩ := HEC w₀ M₂ hw₀ hM₂
  refine ⟨C₁ + C₃ + C₄, by positivity, ?_⟩
  intro n S _ _ V K hn hK F m κ₀ hF r T t₀ t ht ht' side side' o B ho lo hi
    hbox hsupp p Q hQ W good D near N
  have hU : 1 ≤ F.U := hF.level.one_le
  have ha : 1 < 2 * K := by linarith
  have ha0 : 0 < 2 * K := by linarith
  have haU : 2 * K ≤ 2 * K * F.U := le_mul_of_one_le_right ha0.le hU
  have hUU : F.U ≤ 2 * K * F.U := by nlinarith
  have hT1 : 2 * K * F.U ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hM
  have hT2 : 2 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hTT : ∀ {a b : ℝ}, a ≤ b → T ^ a ≤ T ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le (by linarith) h
  have hpos : ∀ a : ℝ, 0 < T ^ a := fun a => Real.rpow_pos_of_pos hT0 a
  have hK1 : ∀ {a b : ℝ}, a ≤ b → (2 * K) ^ a ≤ (2 * K) ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le ha.le h
  have hKT : ∀ {a : ℝ}, 0 ≤ a → (2 * K) ^ a ≤ T ^ a := fun h =>
    Real.rpow_le_rpow ha0.le (haU.trans hT1) h
  have hB0 : Set.Icc lo hi ⊆ latticeBall lo (T ^ M') := by
    intro z hz
    rw [mem_latticeBall (hpos _).le]
    intro i
    have h1 : (lo i : ℝ) ≤ z i := by exact_mod_cast hz.1 i
    have h2 : (z i : ℝ) ≤ hi i := by exact_mod_cast hz.2 i
    have h3 := hbox i
    rw [abs_le]; constructor <;> linarith [hpos M']
  have hB1 : Set.Icc lo hi ⊆ latticeBall lo (T ^ M₀) := fun z hz =>
    le_trans (show (latticeSize (z - lo) : ℝ) ≤ _ from hB0 hz) (hTT hM₀)
  -- the radius of the enlarged region
  have hL : opNorm (F.L β e E K) ≤ T ^ ((CL + E) + (β + 1 / 2)) := by
    have h := (HL β E hsh hE n S V K hn hK hF.cellEnv F F hF.level rfl).2.2.2.2.2
    refine h.trans ?_
    rw [Real.rpow_add hT0]
    exact mul_le_mul (hKT (by positivity)) (Real.rpow_le_rpow (by linarith) (hUU.trans hT1)
      (by linarith)) (Real.rpow_nonneg (by linarith) _) (hpos _).le
  have hL' : opNorm ((2 * K) ^ G • F.L β e E K) ≤ T ^ (G + (CL + E) + (β + 1 / 2)) := by
    have : opNorm ((2 * K) ^ G • F.L β e E K) = (2 * K) ^ G * opNorm (F.L β e E K) := by
      unfold opNorm
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [this, add_assoc, Real.rpow_add hT0]
    exact mul_le_mul (hKT hG) hL (norm_nonneg _) (hpos _).le
  have hregion : ∀ (y : Contact d n) L, y.1 ∈ Set.Icc lo hi → good y L →
      D y L ⊆ latticeBall lo (T ^ M₀) := fun y L hy hg =>
    HTR n S V K hn hK hF.cellEnv F hF.level t ht ht' Q hQ lo y L (hB0 hy) hg
  have hnear : ∀ (y : Contact d n) L, y.1 ∈ Set.Icc lo hi → good y L → ∀ z ∈ near y L,
      latticeBall z ((2 * K * T) ^ C₁) ⊆ latticeBall lo (T ^ M₂) := by
    intro y L hy hg z hz z' hz'
    rw [mem_latticeBall (hpos _).le]
    intro i
    have h1 := enlarge_subset (hpos _).le (hregion y L hy hg) hz i
    have h2 := (mem_latticeBall (by positivity)).1 hz' i
    have h3 : (2 * K * T) ^ C₁ ≤ T ^ (2 * C₁) := by
      rw [show 2 * C₁ = C₁ + C₁ by ring, Real.rpow_add hT0, Real.mul_rpow ha0.le hT0.le]
      exact mul_le_mul_of_nonneg_right (hKT hC₁) (hpos _).le
    let e₁ := M₀ + (G + (CL + E) + (β + 1 / 2)) + 1 + 2 * C₁
    have h4 : T ^ M₂ = T ^ e₁ * T ^ (2 : ℝ) := by rw [← Real.rpow_add hT0]
    have h5 : (4 : ℝ) ≤ T ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
    have h6 : T ^ M₀ ≤ T ^ e₁ := hTT (by simp only [e₁]; linarith)
    have h7 : T ^ (G + (CL + E) + (β + 1 / 2)) ≤ T ^ e₁ := hTT (by simp only [e₁]; linarith)
    have h8 : T ^ (2 * C₁) ≤ T ^ e₁ := hTT (by simp only [e₁]; linarith)
    have h9 : 1 / 2 ≤ T ^ e₁ := by
      have := Real.one_le_rpow (show 1 ≤ T by linarith) (show 0 ≤ e₁ by simp only [e₁]; linarith)
      linarith
    have h10 := hpos e₁
    have : |(z' i : ℝ) - lo i| ≤ |(z' i : ℝ) - z i| + |(z i : ℝ) - lo i| := abs_sub_le _ _ _
    have h11 := mul_le_mul_of_nonneg_left h5 h10.le
    rw [h4]
    linarith
  have hv : 0 ≤ F.visitVolume r t := by
    have hr : 0 < r := by
      have := (hE₀.one_level β e c E hsh hc hE n S V K hn hK hF.cellEnv F hF.level).1
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) this
    have hdet : 0 ≤ F.A.det := (psdSqrt_posSemidef F.M).det_nonneg
    have h0 : 0 ≤ t₀ := mul_nonneg (by linarith) (sq_nonneg r)
    have : 0 ≤ t := h0.trans ht
    unfold Level.visitVolume
    have : 0 ≤ t / (F.U * r ^ 2) := div_nonneg this h0
    positivity
  have hloss : lossFactor K T C₄ δ ≤ lossFactor K T (C₁ + C₃ + C₄) δ :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK1 (by linarith)) (hpos _).le)
  have hNN : (2 * K) ^ C₁ * T ^ ((d + 1) * δ) * F.visitVolume r t ≤ N := by
    refine mul_le_mul_of_nonneg_right ?_ hv
    exact mul_le_mul (hK1 (by linarith)) (hTT (by nlinarith)) (hpos _).le (by positivity)
  have hNh : (2 * K) ^ C₁ * T ^ ((d + 1) * δ) * F.visitVolume r t * ((2 * K) ^ C₄ * T ^ δ) ≤ N := by
    have e1 : (2 * K) ^ C₁ * T ^ ((d + 1) * δ) * F.visitVolume r t * ((2 * K) ^ C₄ * T ^ δ) =
        (2 * K) ^ (C₁ + C₄) * T ^ ((d + 2) * δ) * F.visitVolume r t := by
      rw [Real.rpow_add ha0, show ((d : ℝ) + 2) * δ = (d + 1) * δ + δ by ring, Real.rpow_add hT0]
      ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK1 (by linarith)) (hpos _).le) hv
  have hsupp' : o.SupportedIn (latticeBall lo (T ^ M₀)) := by
    cases o with
    | mass a => exact fun z hz => hsupp z fun h => hz (hB1 h)
    | flux a c => exact fun z hz => hsupp z fun h => hz (hB1 h)
  obtain ⟨g, G₁, G₂, hg, hG₁, hG₂, hgc, hgs, hG₂', hchange⟩ :=
    HEC n S V K hn hK F m κ₀ hF t ht ht' side o B ho lo hsupp' p
  obtain ⟨hTV1, hTV2⟩ := HTV n S V K hn hK F m κ₀ hF t ht ht' Q hQ
  refine ⟨HTM n S V K hn hK F m κ₀ hF t ht ht' side o B ho p, ?_, g, G₁, G₂, hg, hG₁, hG₂, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact (HTE n S V K hn hK F m κ₀ hF t ht ht' side' Q hQ lo hi hbox).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK1 (by linarith)) (hpos _).le))
  · exact hgc.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hK1 (by linarith)) (hpos _).le))
  · exact fun x hx => (hgs x hx).1.trans (mul_le_mul_left hloss _)
  · exact fun z => (hG₂' z).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hK1 (by linarith))) _)
  · exact fun y L hyL => ⟨(hTV1 y L hyL).1, (hTV1 y L hyL).2.trans hNN⟩
  · filter_upwards [hTV2 side'] with x hx hxg z
    by_cases hz : ∃ (y : Contact d n) (L : _), y.1 ∈ Set.Icc lo hi ∧ good y L ∧ z ∈ near y L
    · obtain ⟨y, L, hy, hgy, hzy⟩ := hz
      have h1 := hx z ((2 * K) ^ C₄ * T ^ δ) fun z' hz' =>
        (hgs x hxg).2 z' (hnear y L hy hgy z hzy hz')
      refine le_trans ?_ (h1.trans (ENNReal.ofReal_le_ofReal hNh))
      exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        fun y : Contact d n => ENNReal.ofReal (m x y) *
          ((F.sideEnv V m κ₀ side').walk t x).tripExpect t₀ y
            ({L | good y L ∧ z ∈ near y L}.indicator 1)
    · push Not at hz
      have : ∀ y : {y : Contact d n // y.1 ∈ Set.Icc lo hi},
          {L | good y L ∧ z ∈ near y L} = ∅ := fun y =>
        Set.eq_empty_of_forall_notMem fun L hL => hz y L y.2 hL.1 hL.2
      simp [this, KilledWalk.tripExpect]
  · intro x₁ h₁ x₂ h₂ y L hy hgy hch
    refine (hchange x₁ h₁ x₂ h₂ (D y L) (hregion y L hy hgy) hch).trans ?_
    exact mul_le_mul_left (mul_le_mul_left hloss _) _


end HDHC.LongRecord
