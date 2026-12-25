module

public import HDHC.Defs.ThreeStart.Fields
public import HDHC.Proofs.Walk.StationaryCancellation
public import HDHC.Proofs.Walk.StationaryParts
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Compact.FieldIdentities.Potential
public import HDHC.Proofs.Compact.FieldRegularity.Flux
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The two continuous fields of the minimizing pair of a walk environment: identities

Node C4, parts 1 and 2, for a general `WalkEnv` with mean matrices `T`, `K` and a minimizing pair
`u₁`, `u₂`. No decay and no mass is used. `FieldIdentities.Stmt` is the special case of a level.

Main results: `WalkEnv.fieldIdentities`, `WalkEnv.measurable_pairFlux`,
`WalkEnv.measurable_pairGrad`; `WalkEnv.pairCurrent` is the current `H` of `X_U`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- The current `H = √U 𝖠 u_+ - √U 𝖠^T u_-` of the pair `X_U`. -/
noncomputable def WalkEnv.pairCurrent (E : WalkEnv d n S) (U : ℝ)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
  fun x z => E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z

namespace PairFields

open FieldInterp FieldFlux

/-! ## The stationary pair -/

/-- The cancellation identities of stationary pairs, from the proofs of the walk part. -/
theorem stationaryCancellation : StationaryCancellation.Stmt :=
  StationaryCancellation.proof_of (StationaryParts.proof_of GlobalNetwork.proof)

/-- What is used of a pair: the two solutions, the law and the means. -/
structure PairData (d n : ℕ) (S : Type*) [MeasurableSpace S] where
  law : Measure (Sample d S)
  volt : Sample d S → Contact d n → ℝ
  cur : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ

/-- The properties of the pair `X_U` of the load `b`: it is measurable, stationary, square
integrable, its current is a current field and its mean slope and mean current are `b`. -/
structure PairData.IsGood (X : PairData d n S) (b : BlockVec d) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure X.law
  stationary : ∀ a, X.law.map (shiftSample a) = X.law
  measurable_volt : ∀ y, Measurable fun x => X.volt x y
  measurable_cur : ∀ z a, Measurable fun x => X.cur x z a
  volt_diff : HasStationaryDiff X.law X.volt
  cur_stationary : IsStationaryCurrent X.law X.cur
  volt_sq : ∀ a c, MemLp (fun x => cellVolt (X.volt x) 0 a - cellVolt (X.volt x) 0 c) 2 X.law
  cur_sq : ∀ a, MemLp (fun x => X.cur x 0 a) 2 X.law
  isCurrentField : ∀ᵐ x ∂X.law, IsCurrentField (X.cur x)
  slope : ∫ x, cellSlope (cellVolt (X.volt x) 0) ∂X.law = b.1
  moment : ∫ x, cellMoment (X.cur x 0) ∂X.law = b.2

theorem isGood_of_isMinPair (hd : 1 ≤ d) {s : WalkConst}
    {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {E : WalkEnv d n S} {K U : ℝ}
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) {T Km : Mat d}
    (hM : E.IsMeanMatrix U T Km) {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (hu : E.IsMinPair U T Km b u₁ u₂) :
    (PairData.mk E.law (u₁ + u₂) (E.pairCurrent U u₁ u₂)).IsGood b := by
  have hP := hE.isProbabilityMeasure
  have h1 := hu.forward
  have h2 : IsStationaryPair E.law (splitSlope T Km b.1 b.2 (-1)) u₂
      (E.transpose.physCurrent U u₂) := hu.adjoint
  have hsl : ∀ (p : Vec d) (u : Sample d S → Contact d n → ℝ)
      (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ), IsStationaryPair E.law p u h →
      ∫ x, cellSlope (cellVolt (u x) 0) ∂E.law = p := fun p u h hh =>
    ((stationaryCancellation d s hd n S E K U hK hU hE).1 p p u u h h hh hh).1
  have hint : ∀ (u : Sample d S → Contact d n → ℝ),
      (∀ a c, MemLp (fun x => cellVolt (u x) 0 a - cellVolt (u x) 0 c) 2 E.law) →
      Integrable (fun x => cellSlope (cellVolt (u x) 0)) E.law := by
    intro u h
    refine Integrable.of_eval fun i => ?_
    have h0 : ∀ x, cellSlope (cellVolt (u x) 0) i = ∑ a : Terminal d n,
        contactArea d n * a.normal i * (cellVolt (u x) 0 a -
          cellVolt (u x) 0 ⟨i, true, fun _ => ⟨0, by positivity⟩⟩) := by
      intro x
      have hz : ∑ a : Terminal d n, contactArea d n * a.normal i = 0 := by
        have := congrFun (cellMoment_flatCurrent (n := n) (d := d) 0) i
        have hz := isZeroTotal_flatCurrent (n := n) (Pi.single i (1 : ℝ))
        refine (Finset.sum_congr rfl fun a _ => ?_).trans hz
        simp [flatCurrent, vecDot, Pi.single_apply]
      simp only [cellSlope, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul,
        sub_zero]
    simp_rw [h0]
    exact integrable_finsetSum _ fun a _ => ((h a _).integrable one_le_two).const_mul _
  have hcur : ∀ (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
      (∀ a, MemLp (fun x => h x 0 a) 2 E.law) →
      Integrable (fun x => cellMoment (h x 0)) E.law := by
    intro h hh
    refine Integrable.of_eval fun i => ?_
    exact integrable_finsetSum _ fun a _ => ((hh a).integrable one_le_two).const_mul _
  refine
    { isProbabilityMeasure := hP
      stationary := hE.stationary
      measurable_volt := fun y => (h1.measurable_volt y).add (h2.measurable_volt y)
      measurable_cur := fun z a => (h1.measurable_current z a).sub (h2.measurable_current z a)
      volt_diff := ?_
      cur_stationary := ?_
      volt_sq := ?_
      cur_sq := fun a => (h1.current_sq a).sub (h2.current_sq a)
      isCurrentField := ?_
      slope := ?_
      moment := ?_ }
  · intro a
    filter_upwards [h1.volt_diff a, h2.volt_diff a] with x e1 e2 y y'
    simp only [Pi.add_apply]
    linear_combination e1 y y' + e2 y y'
  · intro a
    filter_upwards [h1.current_stationary a, h2.current_stationary a] with x e1 e2 z c
    simp only [WalkEnv.pairCurrent, Pi.sub_apply, e1, e2]
  · intro a c
    refine ((h1.volt_sq a c).add (h2.volt_sq a c)).ae_eq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, cellVolt]
    ring
  · filter_upwards [h1.isCurrentField, h2.isCurrentField] with x e1 e2
    refine ⟨fun z => ?_, fun y => ?_⟩
    · change ∑ a, (E.physCurrent U u₁ x z a - E.transpose.physCurrent U u₂ x z a) = 0
      rw [Finset.sum_sub_distrib, e1.1 z, e2.1 z, sub_zero]
    · have h : ∀ F G : (Fin d → ℤ) → Terminal d n → ℝ,
          glueSum (fun z => F z - G z) y = glueSum F y - glueSum G y := by
        intro F G
        have hs : ∀ F : (Fin d → ℤ) → Terminal d n → ℝ, glueSum F y =
            ∑ z ∈ contactCells y, ∑ a, if glue z a = y then F z a else 0 := by
          intro F
          refine tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => ?_
          rw [ite_eq_right]
          exact fun h => hz (AdjointObservation.mem_contactCells_of_glue h)
        rw [hs, hs, hs, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      change glueSum (fun z => E.physCurrent U u₁ x z - E.transpose.physCurrent U u₂ x z) y = 0
      rw [h, e1.2 y, e2.2 y, sub_zero]
  · change ∫ x, cellSlope (cellVolt (u₁ x + u₂ x) 0) ∂E.law = b.1
    have e : ∀ x, cellSlope (cellVolt (u₁ x + u₂ x) 0) =
        cellSlope (cellVolt (u₁ x) 0) + cellSlope (cellVolt (u₂ x) 0) := by
      intro x
      funext i
      simp only [cellSlope, cellVolt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp_rw [e]
    rw [integral_add (hint u₁ h1.volt_sq) (hint u₂ h2.volt_sq), hsl _ _ _ h1, hsl _ _ _ h2]
    funext i
    simp only [splitSlope, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_smul, neg_smul,
      Pi.neg_apply]
    ring
  · change ∫ x, cellMoment (E.physCurrent U u₁ x 0 - E.transpose.physCurrent U u₂ x 0) ∂E.law =
      b.2
    have e : ∀ h h' : Terminal d n → ℝ, cellMoment (h - h') = cellMoment h - cellMoment h' := by
      intro h h'
      funext i
      simp only [cellMoment, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp_rw [e]
    rw [integral_sub (hcur _ h1.current_sq) (hcur _ h2.current_sq), hM.current _ _ hu.forward,
      hM.current_transpose _ _ hu.adjoint]
    have hT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T
      (isUnit_iff_ne_zero.2 hM.posDef.det_pos.ne')
    set w := T⁻¹ *ᵥ (b.2 - Km *ᵥ b.1) with hw
    have hTw : T *ᵥ w = b.2 - Km *ᵥ b.1 := by
      rw [hw, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
    have e1 : splitSlope T Km b.1 b.2 1 = (1 / 2 : ℝ) • (b.1 + w) := by
      rw [splitSlope, ← hw, one_smul]
    have e2 : splitSlope T Km b.1 b.2 (-1) = (1 / 2 : ℝ) • (b.1 - w) := by
      rw [splitSlope, ← hw, neg_one_smul, ← sub_eq_add_neg]
    rw [e1, e2]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.add_mulVec,
      Matrix.sub_mulVec, hTw]
    module

/-! ## The means over the unit cell -/

variable {X : PairData d n S} {b : BlockVec d}

/-- Stationarity of the law, for integrals. -/
theorem integral_shift {Q : Measure (Sample d S)} (hQ : ∀ a, Q.map (shiftSample a) = Q)
    (a : Fin d → ℤ) {f : Sample d S → ℝ} (hf : AEStronglyMeasurable f Q) :
    ∫ x, f (shiftSample a x) ∂Q = ∫ x, f x ∂Q := by
  have hm : Measurable (shiftSample a : Sample d S → Sample d S) :=
    Measurable.of_eval fun z => measurable_pi_apply (z + a)
  have h := integral_map (μ := Q) hm.aemeasurable (f := f) (by rw [hQ a]; exact hf)
  rw [hQ a] at h
  exact h.symm

theorem integrable_shift {Q : Measure (Sample d S)} (hQ : ∀ a, Q.map (shiftSample a) = Q)
    (a : Fin d → ℤ) {f : Sample d S → ℝ} (hf : Integrable f Q) :
    Integrable (fun x => f (shiftSample a x)) Q := by
  have hm : Measurable (shiftSample a : Sample d S → Sample d S) :=
    Measurable.of_eval fun z => measurable_pi_apply (z + a)
  exact (MeasurePreserving.mk hm (hQ a)).integrable_comp_of_integrable hf

/-- The increments of `φ` in a lattice direction are integrable with mean zero. -/
theorem integral_corrector_shift (hX : X.IsGood b) (i : Fin d) (y : Contact d n) :
    Integrable (fun x => corrector b.1 (X.volt x) (shiftContact (Pi.single i 1) y) -
        corrector b.1 (X.volt x) y) X.law ∧
      ∫ x, (corrector b.1 (X.volt x) (shiftContact (Pi.single i 1) y) -
        corrector b.1 (X.volt x) y) ∂X.law = 0 := by
  have _ := hX.isProbabilityMeasure
  set e : Fin d → ℤ := Pi.single i 1 with he
  set φ := fun x => corrector b.1 (X.volt x) with hφ
  -- differences within one cell
  have hw0 : ∀ a c : Terminal d n,
      Integrable (fun x => φ x (glue 0 a) - φ x (glue 0 c)) X.law := by
    intro a c
    have h := ((hX.volt_sq a c).integrable one_le_two).sub
      (integrable_const (vecDot b.1 (glue 0 a).point - vecDot b.1 (glue 0 c).point))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hφ, corrector, cellVolt]
    ring
  have hshift : ∀ (w : Fin d → ℤ) (y y' : Contact d n), ∀ᵐ x ∂X.law,
      φ (shiftSample w x) y - φ (shiftSample w x) y' =
        φ x (shiftContact w y) - φ x (shiftContact w y') := by
    intro w y y'
    filter_upwards [hX.volt_diff w] with x hx
    have h := hx y y'
    have hp : ∀ z : Contact d n, vecDot b.1 (shiftContact w z).point =
        vecDot b.1 z.point + vecDot b.1 (intVec w) := by
      intro z
      simp only [point_shiftContact, vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [hφ, corrector, hp]
    linear_combination h
  have hφm : ∀ y y' : Contact d n,
      AEStronglyMeasurable (fun x => φ x y - φ x y') X.law := fun y y' =>
    (((hX.measurable_volt y).sub_const _).sub
      ((hX.measurable_volt y').sub_const _)).aestronglyMeasurable
  have hwz : ∀ (w : Fin d → ℤ) (a c : Terminal d n),
      Integrable (fun x => φ x (glue w a) - φ x (glue w c)) X.law ∧
        ∫ x, (φ x (glue w a) - φ x (glue w c)) ∂X.law =
          ∫ x, (φ x (glue 0 a) - φ x (glue 0 c)) ∂X.law := by
    intro w a c
    have h1 : (fun x => φ x (glue w a) - φ x (glue w c)) =ᵐ[X.law]
        fun x => φ (shiftSample w x) (glue 0 a) - φ (shiftSample w x) (glue 0 c) := by
      filter_upwards [hshift w (glue 0 a) (glue 0 c)] with x hx
      rw [hx, ← glue_add, ← glue_add, zero_add]
    have h2 := integrable_shift hX.stationary w (hw0 a c)
    refine ⟨h2.congr h1.symm, ?_⟩
    rw [integral_congr_ae h1, integral_shift hX.stationary w (hw0 a c).aestronglyMeasurable
      (f := fun x => φ x (glue 0 a) - φ x (glue 0 c))]
  have hsh : ∀ (w : Fin d → ℤ) (a : Terminal d n),
      shiftContact e (glue w a) = glue (w + e) a := fun w a => (glue_add w e a).symm
  -- the increment at every terminal has the same mean
  have hsq : ∀ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      shiftContact e (glue 0 ⟨i, false, s⟩) = glue 0 (⟨i, true, s⟩ : Terminal d n) := by
    intro s
    simp [glue, shiftContact, he]
  have hinc : ∀ (w : Fin d → ℤ) (a : Terminal d n) (s : {j : Fin d // j ≠ i} → Fin (3 ^ n)),
      Integrable (fun x => φ x (shiftContact e (glue w a)) - φ x (glue w a)) X.law ∧
        ∫ x, (φ x (shiftContact e (glue w a)) - φ x (glue w a)) ∂X.law =
          ∫ x, (φ x (glue 0 ⟨i, true, s⟩) - φ x (glue 0 ⟨i, false, s⟩)) ∂X.law := by
    intro w a s
    set c : Terminal d n := ⟨i, false, s⟩ with hc
    have hbase : Integrable (fun x => φ x (shiftContact e (glue w c)) - φ x (glue w c)) X.law ∧
        ∫ x, (φ x (shiftContact e (glue w c)) - φ x (glue w c)) ∂X.law =
          ∫ x, (φ x (glue 0 ⟨i, true, s⟩) - φ x (glue 0 c)) ∂X.law := by
      have h1 : (fun x => φ x (shiftContact e (glue w c)) - φ x (glue w c)) =ᵐ[X.law]
          fun x => φ (shiftSample w x) (glue 0 ⟨i, true, s⟩) -
            φ (shiftSample w x) (glue 0 c) := by
        filter_upwards [hshift w (glue 0 ⟨i, true, s⟩) (glue 0 c)] with x hx
        rw [hx]
        simp only [← glue_add, zero_add]
        have : glue (w + e) c = glue w (⟨i, true, s⟩ : Terminal d n) := by
          simp [glue, hc, he]
          rfl
        rw [this]
      have h2 := integrable_shift hX.stationary w (hw0 ⟨i, true, s⟩ c)
      refine ⟨h2.congr h1.symm, ?_⟩
      rw [integral_congr_ae h1, integral_shift hX.stationary w
        (hw0 ⟨i, true, s⟩ c).aestronglyMeasurable
        (f := fun x => φ x (glue 0 ⟨i, true, s⟩) - φ x (glue 0 c))]
    have h3 := hwz (w + e) a c
    have h4 := hwz w a c
    have e1 : (fun x => φ x (shiftContact e (glue w a)) - φ x (glue w a)) = fun x =>
        (φ x (shiftContact e (glue w c)) - φ x (glue w c)) +
          ((φ x (glue (w + e) a) - φ x (glue (w + e) c)) -
            (φ x (glue w a) - φ x (glue w c))) := by
      funext x
      rw [hsh, hsh]
      ring
    have h5 : Integrable (fun x => (φ x (glue (w + e) a) - φ x (glue (w + e) c)) -
        (φ x (glue w a) - φ x (glue w c))) X.law := h3.1.sub h4.1
    rw [e1]
    refine ⟨hbase.1.add h5, ?_⟩
    rw [integral_add hbase.1 h5, integral_sub h3.1 h4.1, h3.2, h4.2, sub_self, add_zero, hbase.2]
  -- and this mean is the mean slope
  have hs0 : {j : Fin d // j ≠ i} → Fin (3 ^ n) := fun _ => ⟨0, by positivity⟩
  have hmean : ∫ x, (φ x (glue 0 ⟨i, true, hs0⟩) - φ x (glue 0 ⟨i, false, hs0⟩)) ∂X.law = 0 := by
    set κ := ∫ x, (φ x (glue 0 ⟨i, true, hs0⟩) - φ x (glue 0 ⟨i, false, hs0⟩)) ∂X.law with hκ
    have hfl : ∀ a : Terminal d n, contactArea d n * a.normal i =
        flatCurrent (Pi.single i (1 : ℝ)) a := by
      intro a
      simp [flatCurrent, vecDot, Pi.single_apply]
    have hzero : ∑ a : Terminal d n, contactArea d n * a.normal i = 0 := by
      simp_rw [hfl]
      exact isZeroTotal_flatCurrent _
    have hlin : ∑ a : Terminal d n, contactArea d n * a.normal i * vecDot b.1 a.point = b.1 i := by
      have h : ∀ j, ∑ a : Terminal d n, a.point j * flatCurrent (Pi.single i (1 : ℝ)) a =
          (Pi.single i (1 : ℝ) : Vec d) j := fun j =>
        congrFun (cellMoment_flatCurrent (n := n) (Pi.single i (1 : ℝ))) j
      simp_rw [hfl, vecDot, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h' : ∀ j, ∑ a : Terminal d n, flatCurrent (Pi.single i (1 : ℝ)) a * (b.1 j * a.point j) =
          b.1 j * (Pi.single i (1 : ℝ) : Vec d) j := by
        intro j
        rw [← h j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp [h', Pi.single_apply]
    -- the slope of `φ` is `κ` for every sample up to within-cell differences
    have hsl : ∀ x, cellSlope (cellVolt (X.volt x) 0) i - b.1 i =
        ∑ a : Terminal d n, contactArea d n * a.normal i * φ x (glue 0 a) := by
      intro x
      have h1 : ∀ a : Terminal d n, φ x (glue 0 a) =
          cellVolt (X.volt x) 0 a - vecDot b.1 a.point := by
        intro a
        have : (glue (0 : Fin d → ℤ) a).point = a.point := by
          rw [glue_point]
          funext j
          simp [intVec]
        simp only [hφ, corrector, cellVolt, this]
      simp only [h1, mul_sub, Finset.sum_sub_distrib, hlin, cellSlope]
    set c0 : Terminal d n := ⟨i, false, hs0⟩ with hc0
    have hpair : ∀ x, ∑ a : Terminal d n, contactArea d n * a.normal i * φ x (glue 0 a) =
        ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n *
          (φ x (glue 0 ⟨i, true, s⟩) - φ x (glue 0 ⟨i, false, s⟩)) := by
      intro x
      rw [← (Terminal.equivSigma d n).symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single i]
      · rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have e : ∀ q : Bool, (Terminal.equivSigma d n).symm ⟨i, (q, s)⟩ = ⟨i, q, s⟩ :=
          fun _ => rfl
        simp only [e, Terminal.normal, Terminal.sign, Pi.single_eq_same, ↓reduceIte,
          Bool.false_eq_true]
        ring
      · intro j _ hj
        refine Finset.sum_eq_zero fun y _ => ?_
        have : ((Terminal.equivSigma d n).symm ⟨j, y⟩).normal i = 0 := by
          change (Pi.single j _ : Vec d) i = 0
          exact Pi.single_eq_of_ne (Ne.symm hj) _
        rw [this, mul_zero, zero_mul]
      · simp
    have hint : ∀ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
        Integrable (fun x => φ x (glue 0 ⟨i, true, s⟩) - φ x (glue 0 ⟨i, false, s⟩)) X.law ∧
          ∫ x, (φ x (glue 0 ⟨i, true, s⟩) - φ x (glue 0 ⟨i, false, s⟩)) ∂X.law = κ := by
      intro s
      refine ⟨hw0 _ _, ?_⟩
      have h := (hinc 0 ⟨i, false, s⟩ hs0).2
      rwa [hsq s] at h
    have hsum : ∫ x, (cellSlope (cellVolt (X.volt x) 0) i - b.1 i) ∂X.law = κ := by
      simp_rw [hsl, hpair]
      rw [integral_finsetSum _ fun s _ => (hint s).1.const_mul _]
      simp_rw [integral_const_mul, (hint _).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq, nsmul_eq_mul,
        ← mul_assoc]
      have : ((3 ^ n) ^ (d - 1) : ℕ) * contactArea d n = 1 := by
        rw [contactArea, mesh, inv_pow]
        push_cast
        field_simp
      rw [this, one_mul]
    have hsi : Integrable (fun x => cellSlope (cellVolt (X.volt x) 0) i) X.law := by
      have h : Integrable (fun x => (∑ a : Terminal d n,
          contactArea d n * a.normal i * (φ x (glue 0 a) - φ x (glue 0 c0))) + b.1 i) X.law :=
        (integrable_finsetSum _ fun a _ => (hw0 a c0).const_mul _).add (integrable_const _)
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero,
        ← hsl]
      ring
    have hsi' : Integrable (fun x => cellSlope (cellVolt (X.volt x) 0)) X.law := by
      refine Integrable.of_eval fun j => ?_
      have hz : ∑ a : Terminal d n, contactArea d n * a.normal j = 0 := by
        have : ∀ a : Terminal d n, contactArea d n * a.normal j =
            flatCurrent (Pi.single j (1 : ℝ)) a := fun a => by
          simp [flatCurrent, vecDot, Pi.single_apply]
        simp_rw [this]
        exact isZeroTotal_flatCurrent _
      have h : Integrable (fun x => ∑ a : Terminal d n, contactArea d n * a.normal j *
          (cellVolt (X.volt x) 0 a - cellVolt (X.volt x) 0 c0)) X.law :=
        integrable_finsetSum _ fun a _ =>
          ((hX.volt_sq a c0).integrable one_le_two).const_mul _
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero,
        cellSlope]
    have hmv : ∫ x, cellSlope (cellVolt (X.volt x) 0) i ∂X.law = b.1 i := by
      rw [← eval_integral (μ := X.law) (fun j => hsi'.eval j) i, hX.slope]
    rw [integral_sub hsi (integrable_const _), hmv, integral_const, probReal_univ, one_smul,
      sub_self] at hsum
    exact hsum.symm
  obtain ⟨w, j, s⟩ := y
  have hy : ((w, ⟨j, s⟩) : Contact d n) = glue w ⟨j, true, s⟩ := rfl
  rw [hy]
  have h := hinc w ⟨j, true, s⟩ hs0
  exact ⟨h.1, h.2.trans hmean⟩

/-- The corner values have integrable differences with mean zero. -/
theorem integral_cornerValue_sub (hX : X.IsGood b) (q q' : Fin d → ℤ) :
    Integrable (fun x => cornerValue (corrector b.1 (X.volt x)) q -
        cornerValue (corrector b.1 (X.volt x)) q') X.law ∧
      ∫ x, (cornerValue (corrector b.1 (X.volt x)) q -
        cornerValue (corrector b.1 (X.volt x)) q') ∂X.law = 0 := by
  set f := fun x => cornerValue (corrector b.1 (X.volt x)) with hf
  let P : (Fin d → ℤ) → Prop := fun v => ∀ q,
    Integrable (fun x => f x (q + v) - f x q) X.law ∧ ∫ x, (f x (q + v) - f x q) ∂X.law = 0
  have h0 : P 0 := fun q => by simp
  have hadd : ∀ v w, P v → P w → P (v + w) := by
    intro v w hv hw q
    have e : (fun x => f x (q + (v + w)) - f x q) = fun x =>
        (f x (q + v + w) - f x (q + v)) + (f x (q + v) - f x q) := by
      funext x
      rw [add_assoc]
      ring
    rw [e]
    refine ⟨(hw (q + v)).1.add (hv q).1, ?_⟩
    rw [integral_add (hw (q + v)).1 (hv q).1, (hw (q + v)).2, (hv q).2, add_zero]
  have hneg : ∀ v, P v → P (-v) := by
    intro v hv q
    have e : (fun x => f x (q + -v) - f x q) = fun x => -(f x (q + -v + v) - f x (q + -v)) := by
      funext x
      rw [neg_add_cancel_right]
      ring
    rw [e]
    refine ⟨(hv (q + -v)).1.neg, ?_⟩
    rw [integral_neg, (hv (q + -v)).2, neg_zero]
  have hsingle : ∀ i, P (Pi.single i 1) := by
    intro i q
    set e : Fin d → ℤ := Pi.single i 1 with he
    have h1 : ∀ x, f x (q + e) - f x q = (2 ^ d : ℝ)⁻¹ * ∑ z ∈ cornerCells q,
        ∑ a : Terminal d n, (2 * (d : ℝ))⁻¹ * (contactArea d n *
          (corrector b.1 (X.volt x) (shiftContact e (glue z a)) -
            corrector b.1 (X.volt x) (glue z a))) := by
      intro x
      simp only [hf, cornerValue, cornerCells_add, Finset.sum_map, Equiv.coe_toEmbedding,
        Equiv.coe_addRight, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [areaMean, cellVolt, glue_add, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h2 : ∀ (z : Fin d → ℤ) (a : Terminal d n),
        Integrable (fun x => (2 * (d : ℝ))⁻¹ * (contactArea d n *
          (corrector b.1 (X.volt x) (shiftContact e (glue z a)) -
            corrector b.1 (X.volt x) (glue z a)))) X.law := fun z a =>
      ((integral_corrector_shift hX i (glue z a)).1.const_mul _).const_mul _
    simp_rw [h1]
    refine ⟨(integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun a _ =>
      h2 z a).const_mul _, ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun z _ =>
      integrable_finsetSum _ fun a _ => h2 z a]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)
    rw [integral_finsetSum _ fun a _ => h2 z a]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_const_mul, integral_const_mul, he,
      (integral_corrector_shift hX i (glue z a)).2, mul_zero, mul_zero]
  let G : AddSubgroup (Fin d → ℤ) :=
    { carrier := {v | P v}
      zero_mem' := h0
      add_mem' := fun hv hw => hadd _ _ hv hw
      neg_mem' := fun hv => hneg _ hv }
  have htop : ∀ v, v ∈ G := by
    intro v
    rw [← Finset.univ_sum_single v]
    refine sum_mem fun i _ => ?_
    have e : (Pi.single i (v i) : Fin d → ℤ) = v i • Pi.single i 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e]
    exact zsmul_mem (show Pi.single i 1 ∈ G from hsingle i) _
  have h := htop (q - q') q'
  rwa [add_sub_cancel] at h

/-- The mean of `F` over the unit cell is zero. -/
theorem integral_grad_cell (hX : X.IsGood b) :
    ∫ x, (∫ y in closedCell d, gradField b.1 (X.volt x) y) ∂X.law = 0 := by
  have _ := hX.isProbabilityMeasure
  have hm : Measurable fun p : Sample d S × Vec d => gradField b.1 (X.volt p.1) p.2 :=
    measurable_gradField_param b.1 hX.measurable_volt
  set f := fun x => cornerValue (corrector b.1 (X.volt x)) with hf
  have hcell : IsCompact (closedCell d) := by
    have e : closedCell d = Set.univ.pi fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
      ext y; simp [closedCell, abs_le, forall_and, Pi.le_def]
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hae : ∀ᵐ y ∂volume.restrict (closedCell d), y ∈ openCell (0 : Fin d → ℤ) := by
    have h1 : ∀ᵐ y ∂volume.restrict (closedCell d),
        y ∈ openCell fun i => ⌊y i + 1 / 2⌋ := ae_restrict_of_ae ae_mem_openCell
    filter_upwards [h1, ae_restrict_mem hcell.measurableSet] with y h1 h2
    have e : (fun i => ⌊y i + 1 / 2⌋) = (0 : Fin d → ℤ) := by
      funext i
      have h3 := h1 i
      have h4 := abs_le.1 (h2 i)
      rw [abs_lt] at h3
      have h5 : (-1 : ℝ) < (⌊y i + 1 / 2⌋ : ℝ) := by linarith [h3.1, h3.2, h4.1]
      have h6 : (⌊y i + 1 / 2⌋ : ℝ) < 1 := by linarith [h3.1, h3.2, h4.2]
      have h7 : -1 < ⌊y i + 1 / 2⌋ := by exact_mod_cast h5
      have h8 : ⌊y i + 1 / 2⌋ < 1 := by exact_mod_cast h6
      simp only [Pi.zero_apply]
      omega
    rwa [e] at h1
  have hgrad : ∀ y ∈ openCell (0 : Fin d → ℤ), ∀ x j, gradField b.1 (X.volt x) y j =
      ∑ q ∈ corners 0, cellWeightDeriv 0 q j y * (f x q - f x 0) := by
    intro y hy x j
    have h := (cornerInterp_eventuallyEq (f x) hy).fderiv_eq (𝕜 := ℝ)
    simp only [gradField, potential_eq]
    rw [show cornerInterp (cornerValue (corrector b.1 (X.volt x))) = cornerInterp (f x) from rfl,
      h, fderiv_cellPoly_apply]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_cellWeightDeriv, zero_mul, sub_zero]
  have hB : ∀ (q : Fin d → ℤ) (j : Fin d), ∃ B : ℝ, ∀ y ∈ closedCell d,
      ‖cellWeightDeriv 0 q j y‖ ≤ B := fun q j =>
    hcell.exists_bound_of_continuousOn (continuous_cellWeightDeriv 0 q j).continuousOn
  choose B hB using hB
  have hint : ∀ j, Integrable (fun p : Sample d S × Vec d => gradField b.1 (X.volt p.1) p.2 j)
      (X.law.prod (volume.restrict (closedCell d))) := by
    intro j
    have : IsFiniteMeasure (volume.restrict (closedCell d)) :=
      isFiniteMeasure_restrict.2 hcell.measure_lt_top.ne
    have hD : Integrable (fun x => ∑ q ∈ corners (0 : Fin d → ℤ), B q j * ‖f x q - f x 0‖)
        X.law := integrable_finsetSum _ fun q _ =>
      ((integral_cornerValue_sub hX q 0).1.norm).const_mul _
    refine Integrable.mono' (hD.comp_fst _) (((measurable_pi_apply j).comp hm).aestronglyMeasurable)
      ?_
    have h2 : ∀ᵐ p ∂X.law.prod (volume.restrict (closedCell d)),
        p.2 ∈ openCell (0 : Fin d → ℤ) ∧ p.2 ∈ closedCell d :=
      Measure.quasiMeasurePreserving_snd.ae (hae.and (ae_restrict_mem hcell.measurableSet))
    filter_upwards [h2] with p hp
    rw [hgrad p.2 hp.1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB q j p.2 hp.2) (norm_nonneg _)
  have hint' : Integrable (Function.uncurry fun x y => gradField b.1 (X.volt x) y)
      (X.law.prod (volume.restrict (closedCell d))) := Integrable.of_eval fun j => hint j
  rw [integral_integral_swap hint']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with y hy
  have h1 : ∀ x, gradField b.1 (X.volt x) y = fun j =>
      ∑ q ∈ corners 0, cellWeightDeriv 0 q j y * (f x q - f x 0) := fun x =>
    funext fun j => hgrad y hy x j
  simp only [h1, Pi.zero_apply]
  funext j
  have hi : ∀ j, Integrable (fun x => ∑ q ∈ corners (0 : Fin d → ℤ),
      cellWeightDeriv 0 q j y * (f x q - f x 0)) X.law := fun j =>
    integrable_finsetSum _ fun q _ => (integral_cornerValue_sub hX q 0).1.const_mul _
  have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).integral_comp_comm
    (μ := X.law) (Integrable.of_eval (f := fun x j => ∑ q ∈ corners (0 : Fin d → ℤ),
      cellWeightDeriv 0 q j y * (f x q - f x 0)) hi)
  simp only [ContinuousLinearMap.proj_apply] at e
  rw [← e, integral_finsetSum _ fun q _ => (integral_cornerValue_sub hX q 0).1.const_mul _]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ (integral_cornerValue_sub hX q 0).2

/-- The integrals over the unit cell and its translates add up to the integral over `ℝ^d`. -/
theorem tsum_setIntegral_cell {f : Vec d → Vec d} (hf : Integrable f) :
    ∑' z : Fin d → ℤ, ∫ y in closedCell d, f (y - intVec z) = ∫ y, f y := by
  set P : (Fin d → ℤ) → Set (Vec d) := fun z => {y | ∀ i, ⌊y i + 1 / 2⌋ = z i} with hP
  have hPm : ∀ z, MeasurableSet (P z) := by
    intro z
    have e : P z = ⋂ i, (fun y : Vec d => ⌊y i + 1 / 2⌋) ⁻¹' {z i} := by
      ext y; simp [hP]
    rw [e]
    exact MeasurableSet.iInter fun i => (Int.measurable_floor.comp
      ((measurable_pi_apply i).add_const _)) (measurableSet_singleton _)
  have hdisj : Pairwise (Function.onFun Disjoint P) := by
    intro z w hzw
    refine Set.disjoint_left.2 fun y hy hw => hzw (funext fun i => ?_)
    rw [← hy i, ← hw i]
  have hunion : ⋃ z, P z = Set.univ :=
    Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨fun i => ⌊y i + 1 / 2⌋, fun _ => rfl⟩
  have h1 : ∫ y, f y = ∑' z, ∫ y in P z, f y := by
    rw [← setIntegral_univ, ← hunion]
    exact integral_iUnion hPm hdisj (hunion ▸ hf.integrableOn)
  have hP0 : (P 0 : Set (Vec d)) =ᵐ[volume] closedCell d := by
    have h : ∀ᵐ y : Vec d, y ∈ P 0 ↔ y ∈ closedCell d := by
      filter_upwards [ae_mem_openCell] with y hy
      constructor
      · intro h i
        have e : (fun i => ⌊y i + 1 / 2⌋) = (0 : Fin d → ℤ) := funext h
        rw [e] at hy
        simpa using (hy i).le
      · intro h i
        have h3 := abs_lt.1 (hy i)
        have h4 := abs_le.1 (h i)
        have h5 : (-1 : ℝ) < (⌊y i + 1 / 2⌋ : ℝ) := by linarith [h3.1, h3.2, h4.1]
        have h6 : (⌊y i + 1 / 2⌋ : ℝ) < 1 := by linarith [h3.1, h3.2, h4.2]
        have h7 : -1 < ⌊y i + 1 / 2⌋ := by exact_mod_cast h5
        have h8 : ⌊y i + 1 / 2⌋ < 1 := by exact_mod_cast h6
        simp only [Pi.zero_apply]
        omega
    exact h.mono fun y hy => propext hy
  have h2 : ∀ z : Fin d → ℤ, ∫ y in P z, f y = ∫ y in closedCell d, f (y + intVec z) := by
    intro z
    have hmp : MeasurePreserving (fun y : Vec d => y + intVec z) volume volume :=
      measurePreserving_add_right volume (intVec z)
    have he : MeasurableEmbedding fun y : Vec d => y + intVec z :=
      (Homeomorph.addRight (intVec z)).measurableEmbedding
    have hpre : (fun y : Vec d => y + intVec z) ⁻¹' P z = P 0 := by
      ext y
      simp only [hP, Set.mem_preimage, Set.mem_ofPred_eq, Pi.add_apply, intVec, Pi.zero_apply]
      refine forall_congr' fun i => ?_
      rw [show y i + (z i : ℝ) + 1 / 2 = y i + 1 / 2 + (z i : ℝ) by ring, Int.floor_add_intCast]
      omega
    rw [← hmp.setIntegral_preimage_emb he, hpre, setIntegral_congr_set hP0]
  rw [h1]
  simp_rw [h2]
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun z => setIntegral_congr_fun ?_ fun y _ => ?_
  · have e : closedCell d = Set.univ.pi fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
      ext y; simp [closedCell, abs_le, forall_and, Pi.le_def]
    rw [e]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  · simp only [Equiv.neg_apply]
    congr 1
    funext i
    simp [intVec, sub_eq_add_neg]

/-- The mean of `J` over the unit cell is zero. -/
theorem integral_flux_cell {ρ : Vec d → ℝ} (hρ : IsBump ρ) (hX : X.IsGood b) :
    ∫ x, (∫ y in closedCell d, fluxField ρ b.2 (X.cur x) y) ∂X.law = 0 := by
  have _ := hX.isProbabilityMeasure
  have hcell : IsCompact (closedCell d) := by
    have e : closedCell d = Set.univ.pi fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
      ext y; simp [closedCell, abs_le, forall_and, Pi.le_def]
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (closedCell d)) :=
    isFiniteMeasure_restrict.2 hcell.measure_lt_top.ne
  set s := latticeBox (d := d) (fluxRadius 1) 0 with hs
  have hr : ∀ y ∈ closedCell d, ∀ i : Fin d, |y i| ≤ (1 : ℝ) := fun y hy i =>
    (hy i).trans (by norm_num)
  have hsum : ∀ x, ∫ y in closedCell d, fluxField ρ b.2 (X.cur x) y =
      ∑ z ∈ s, ∫ y in closedCell d, cellFlux ρ b.2 (X.cur x z) z y := by
    intro x
    rw [← integral_finsetSum _ fun z _ =>
      ((contDiff_cellFlux hρ.contDiff b.2 (X.cur x z) z).continuous
        |>.continuousOn.integrableOn_compact
        hcell)]
    refine setIntegral_congr_fun hcell.measurableSet fun y hy => ?_
    exact fluxField_eq_sum hρ b.2 (X.cur x) (hr y hy)
  -- the field of one cell, as a function of its current
  have hseg : ∀ (a : Terminal d n) (z : Fin d → ℤ),
      Continuous fun y : Vec d => segMean ρ a.point (y - intVec z) := fun a z =>
    (continuous_segMean hρ.contDiff.continuous _).comp (continuous_id.sub continuous_const)
  have hcur : ∀ z a, Integrable (fun x => X.cur x z a - flatCurrent b.2 a) X.law := by
    intro z a
    have h0 : Integrable (fun x => X.cur x 0 a) X.law := (hX.cur_sq a).integrable one_le_two
    have h1 : (fun x => X.cur x z a) =ᵐ[X.law] fun x => X.cur (shiftSample z x) 0 a := by
      filter_upwards [hX.cur_stationary z] with x hx
      rw [hx, zero_add]
    exact ((integrable_shift hX.stationary z h0).congr h1.symm).sub (integrable_const _)
  have hF : ∀ z, Integrable (Function.uncurry fun (x : Sample d S) (y : Vec d) =>
      cellFlux ρ b.2 (X.cur x z) z y) (X.law.prod (volume.restrict (closedCell d))) := by
    intro z
    have e : (Function.uncurry fun (x : Sample d S) (y : Vec d) =>
        cellFlux ρ b.2 (X.cur x z) z y) = fun p => ∑ a : Terminal d n,
        ((X.cur p.1 z a - flatCurrent b.2 a) * segMean ρ a.point (p.2 - intVec z)) • a.point := by
      funext p
      exact cellFlux_eq ρ b.2 (X.cur p.1 z) z p.2
    rw [e]
    refine integrable_finsetSum _ fun a _ => Integrable.smul_const ?_ _
    exact (hcur z a).mul_prod ((hseg a z).continuousOn.integrableOn_compact hcell)
  have h0c : ∀ x, Integrable (cellFlux ρ b.2 (X.cur x 0) 0) := fun x =>
    (contDiff_cellFlux hρ.contDiff _ _ _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_cellFlux hρ _ _ _)
  have htr : ∀ (h : Terminal d n → ℝ) (z : Fin d → ℤ) (y : Vec d),
      cellFlux ρ b.2 h z y = cellFlux ρ b.2 h 0 (y - intVec z) := by
    intro h z y
    have e : intVec (0 : Fin d → ℤ) = (0 : Vec d) := by funext i; simp [intVec]
    rw [cellFlux_eq, cellFlux_eq, e, sub_zero]
  have hstat : ∀ z, ∫ x, (∫ y in closedCell d, cellFlux ρ b.2 (X.cur x z) z y) ∂X.law =
      ∫ x, (∫ y in closedCell d, cellFlux ρ b.2 (X.cur x 0) 0 (y - intVec z)) ∂X.law := by
    intro z
    have h1 : (fun x => ∫ y in closedCell d, cellFlux ρ b.2 (X.cur x z) z y) =ᵐ[X.law]
        fun x => (fun x' => ∫ y in closedCell d,
          cellFlux ρ b.2 (X.cur x' 0) 0 (y - intVec z)) (shiftSample z x) := by
      filter_upwards [hX.cur_stationary z] with x hx
      have e : X.cur (shiftSample z x) 0 = X.cur x z := funext fun a => by rw [hx, zero_add]
      simp only [e, ← htr]
    have h2 : Integrable (fun x => ∫ y in closedCell d,
        cellFlux ρ b.2 (X.cur x z) z y) X.law := (hF z).integral_prod_left
    have hm : Measurable fun p : Sample d S × Vec d =>
        cellFlux ρ b.2 (X.cur p.1 0) 0 (p.2 - intVec z) := by
      have e : (fun p : Sample d S × Vec d => cellFlux ρ b.2 (X.cur p.1 0) 0 (p.2 - intVec z)) =
          fun p => ∑ a : Terminal d n, ((X.cur p.1 0 a - flatCurrent b.2 a) *
            segMean ρ a.point (p.2 - intVec z - intVec (0 : Fin d → ℤ))) • a.point := by
        funext p; exact cellFlux_eq ρ b.2 _ 0 _
      rw [e]
      refine Finset.measurable_sum _ fun a _ => Measurable.smul_const ?_ _
      refine Measurable.mul ?_ ?_
      · exact ((hX.measurable_cur 0 a).comp measurable_fst).sub_const _
      · exact ((continuous_segMean hρ.contDiff.continuous _).comp
          ((continuous_id.sub continuous_const).sub continuous_const)).measurable.comp
          measurable_snd
    have hg : AEStronglyMeasurable (fun x' => ∫ y in closedCell d,
        cellFlux ρ b.2 (X.cur x' 0) 0 (y - intVec z)) X.law :=
      hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    rw [integral_congr_ae h1]
    have hmp : Measurable (shiftSample z : Sample d S → Sample d S) :=
      Measurable.of_eval fun w => measurable_pi_apply (w + z)
    have h := integral_map (μ := X.law) hmp.aemeasurable
      (f := fun x' => ∫ y in closedCell d, cellFlux ρ b.2 (X.cur x' 0) 0 (y - intVec z))
      (by rw [hX.stationary z]; exact hg)
    rw [hX.stationary z] at h
    exact h.symm
  have hbox : ∀ x, ∑ z ∈ s, ∫ y in closedCell d, cellFlux ρ b.2 (X.cur x 0) 0 (y - intVec z) =
      cellMoment (X.cur x 0) - b.2 → True := fun _ _ => trivial
  have hzero : ∀ᵐ x ∂X.law,
      ∑ z ∈ s, ∫ y in closedCell d, cellFlux ρ b.2 (X.cur x 0) 0 (y - intVec z) =
        cellMoment (X.cur x 0) - b.2 := by
    filter_upwards [hX.isCurrentField] with x hx
    rw [← integral_cellFlux hρ b.2 (hx.1 0) 0, ← tsum_setIntegral_cell (h0c x)]
    refine (tsum_eq_sum fun z hz => ?_).symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [← htr]
    have hz' : (0 : Fin d → ℤ) ∈ latticeBox (d := d) (fluxRadius 1) 0 := by
      simp [latticeBox, Pi.le_def]
    refine cellFlux_eq_zero_of_far hρ b.2 _ z fun y' hy' => ?_
    have key : ∃ i, 1 ≤ |y i - (intVec z + y') i| := by
      rw [hs, latticeBox, Finset.mem_Icc, not_and_or, Pi.le_def, Pi.le_def] at hz
      have h3 : fluxRadius 1 = 4 := by simp [fluxRadius]
      rcases hz with hz | hz
      · obtain ⟨i, hi⟩ := not_forall.1 hz
        refine ⟨i, le_trans ?_ (le_abs_self _)⟩
        have h2 : (z i : ℝ) ≤ -5 := by
          have : z i ≤ -5 := by
            simp only [Pi.zero_apply, h3] at hi; push_cast at hi; omega
          exact_mod_cast this
        have h4 := abs_le.1 (hy i)
        have h5 := abs_le.1 (hy' i)
        simp only [intVec, Pi.add_apply]; linarith [h4.1, h5.2]
      · obtain ⟨i, hi⟩ := not_forall.1 hz
        refine ⟨i, le_trans ?_ (neg_le_abs _)⟩
        have h2 : (5 : ℝ) ≤ z i := by
          have : (5 : ℤ) ≤ z i := by
            simp only [Pi.zero_apply, h3] at hi; push_cast at hi; omega
          exact_mod_cast this
        have h4 := abs_le.1 (hy i)
        have h5 := abs_le.1 (hy' i)
        simp only [intVec, Pi.add_apply]; linarith [h4.2, h5.1]
    obtain ⟨i, hi⟩ := key
    rw [eucDist, Real.le_sqrt zero_le_one (vecNormSq_nonneg _), one_pow]
    refine le_trans ?_ (sq_le_vecNormSq _ i)
    rw [Pi.sub_apply, ← sq_abs]
    exact one_le_pow₀ hi
  have hFz : ∀ z, Integrable (fun x => ∫ y in closedCell d,
      cellFlux ρ b.2 (X.cur x z) z y) X.law := fun z => (hF z).integral_prod_left
  have hF0 : ∀ z, Integrable (fun x => ∫ y in closedCell d,
      cellFlux ρ b.2 (X.cur x 0) 0 (y - intVec z)) X.law := by
    intro z
    have e : (Function.uncurry fun (x : Sample d S) (y : Vec d) =>
        cellFlux ρ b.2 (X.cur x 0) 0 (y - intVec z)) = fun p => ∑ a : Terminal d n,
        ((X.cur p.1 0 a - flatCurrent b.2 a) * segMean ρ a.point (p.2 - intVec z)) • a.point := by
      funext p
      simp only [Function.uncurry]
      rw [← htr]
      exact cellFlux_eq ρ b.2 _ z _
    have h : Integrable (Function.uncurry fun (x : Sample d S) (y : Vec d) =>
        cellFlux ρ b.2 (X.cur x 0) 0 (y - intVec z))
        (X.law.prod (volume.restrict (closedCell d))) := by
      rw [e]
      refine integrable_finsetSum _ fun a _ => Integrable.smul_const ?_ _
      exact (hcur 0 a).mul_prod ((hseg a z).continuousOn.integrableOn_compact hcell)
    exact h.integral_prod_left
  have hmom : Integrable (fun x => cellMoment (X.cur x 0)) X.law :=
    Integrable.of_eval fun i => integrable_finsetSum _ fun a _ =>
      ((hX.cur_sq a).integrable one_le_two).const_mul _
  simp_rw [hsum]
  rw [integral_finsetSum _ fun z _ => hFz z]
  simp_rw [hstat]
  rw [← integral_finsetSum _ fun z _ => hF0 z, integral_congr_ae hzero,
    integral_sub hmom (integrable_const _), hX.moment, integral_const, probReal_univ, one_smul,
    sub_self]

end PairFields

open PairFields FieldFlux

namespace WalkEnv

variable {S : Type} [MeasurableSpace S] [StandardBorelSpace S]

omit [StandardBorelSpace S] in
/-- The field `J` of the pair is measurable in the sample. -/
theorem measurable_pairFlux {E : WalkEnv d n S} {U : ℝ} {T Km : Mat d} {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : E.IsMinPair U T Km b u₁ u₂) {ρ : Vec d → ℝ}
    (hρ : IsBump ρ) (y : Vec d) :
    Measurable fun x => fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x) y := by
  have h : ∀ x, fluxField ρ b.2 (E.pairCurrent U u₁ u₂ x) y =
      ∑ z ∈ latticeBox (fluxRadius ‖y‖) 0, cellFlux ρ b.2 (E.pairCurrent U u₁ u₂ x z) z y :=
    fun x => fluxField_eq_sum hρ _ _ fun i => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y i
  simp_rw [h]
  refine Finset.measurable_sum _ fun z _ => ?_
  have e : (fun x => cellFlux ρ b.2 (E.pairCurrent U u₁ u₂ x z) z y) = fun x =>
      ∑ a : Terminal d n, ((E.pairCurrent U u₁ u₂ x z a - flatCurrent b.2 a) *
        segMean ρ a.point (y - intVec z)) • a.point := funext fun x => cellFlux_eq ρ _ _ _ _
  rw [e]
  refine Finset.measurable_sum _ fun a _ => Measurable.smul_const ?_ _
  exact (((hu.forward.measurable_current z a).sub
    (hu.adjoint.measurable_current z a)).sub_const _).mul_const _

omit [StandardBorelSpace S] in
/-- The field `F` of the pair is jointly measurable. -/
theorem measurable_pairGrad {E : WalkEnv d n S} {U : ℝ} {T Km : Mat d} {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : E.IsMinPair U T Km b u₁ u₂) :
    Measurable fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2 :=
  measurable_gradField_param b.1 (v := fun x => u₁ x + u₂ x)
    fun y => (hu.forward.measurable_volt y).add (hu.adjoint.measurable_volt y)

/-- **C4.1, C4.2** for a walk environment: stationarity of the two fields, the properties of the
fields `J_z`, `div J = 0` and the means over the unit cell. -/
theorem fieldIdentities (hd : 1 ≤ d) {s : WalkConst}
    {E : WalkEnv d n S} {K U : ℝ} (hK : 1 ≤ K) (hU : 1 ≤ U) (hE : E.IsEnvironment s K U)
    {T Km : Mat d} (hM : E.IsMeanMatrix U T Km) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ} (hu : E.IsMinPair U T Km b u₁ u₂) {ρ : Vec d → ℝ}
    (hρ : IsBump ρ) :
    let H := E.pairCurrent U u₁ u₂
    let cell : Set (Vec d) := closedCell d
    (∀ z, ∀ᵐ x ∂E.law, (∀ᵐ y ∂(volume : Measure (Vec d)),
        minGrad b u₁ u₂ (shiftSample z x) y = minGrad b u₁ u₂ x (y + intVec z)) ∧
      ∀ y, fluxField ρ b.2 (H (shiftSample z x)) y = fluxField ρ b.2 (H x) (y + intVec z)) ∧
    (∀ᵐ x ∂E.law, ∀ z, ContDiff ℝ ∞ (cellFlux ρ b.2 (H x z) z) ∧
      (∀ y, (∀ y' ∈ cell, 1 ≤ eucDist y (intVec z + y')) → cellFlux ρ b.2 (H x z) z y = 0) ∧
      ∫ y, cellFlux ρ b.2 (H x z) z y = cellMoment (H x z) - b.2 ∧
      ∀ θ : Vec d → ℝ, ContDiff ℝ ∞ θ →
        ∫ y, fderiv ℝ θ y (cellFlux ρ b.2 (H x z) z y) =
          ∑ i, (H x z i - flatCurrent b.2 i) * kernelMean ρ 1 θ (intVec z + i.point)) ∧
    (∀ᵐ x ∂E.law, ∀ θ : Vec d → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ y, fderiv ℝ θ y (fluxField ρ b.2 (H x) y) = 0) ∧
    ∫ x, (∫ y in cell, minGrad b u₁ u₂ x y) ∂E.law = 0 ∧
    ∫ x, (∫ y in cell, fluxField ρ b.2 (H x) y) ∂E.law = 0 := by
  intro H cell
  have hX := isGood_of_isMinPair hd hK hU hE hM hu
  refine ⟨fun z => ?_, ?_, ?_, integral_grad_cell hX, integral_flux_cell hρ hX⟩
  · filter_upwards [hX.volt_diff z, hX.cur_stationary z] with x hv hc
    constructor
    · refine Filter.Eventually.of_forall fun y => ?_
      have i0 : Fin d := ⟨0, hd⟩
      set y0 : Contact d n := (0, ⟨i0, fun _ => ⟨0, by positivity⟩⟩) with hy0
      refine gradField_shift hd b.1 z (v := u₁ x + u₂ x) (v' := u₁ (shiftSample z x) +
        u₂ (shiftSample z x))
        (κ := (u₁ (shiftSample z x) + u₂ (shiftSample z x)) y0 -
          (u₁ x + u₂ x) (shiftContact z y0)) (fun w => ?_) y
      have h := hv w y0
      change (u₁ (shiftSample z x) + u₂ (shiftSample z x)) w -
        (u₁ (shiftSample z x) + u₂ (shiftSample z x)) y0 =
        (u₁ x + u₂ x) (shiftContact z w) - (u₁ x + u₂ x) (shiftContact z y0) at h
      linear_combination h
    · intro y
      have e : ∀ w, H (shiftSample z x) w = H x (w + z) := fun w => funext fun a => hc w a
      have h : ∀ w, cellFlux ρ b.2 (H (shiftSample z x) w) w y =
          cellFlux ρ b.2 (H x (w + z)) (w + z) (y + intVec z) := by
        intro w
        have e' : y + intVec z - intVec (w + z) = y - intVec w := by
          funext i; simp only [Pi.sub_apply, Pi.add_apply, intVec, Int.cast_add]; ring
        rw [e, cellFlux_eq, cellFlux_eq, e']
      unfold fluxField
      simp_rw [h]
      exact (Equiv.addRight z).tsum_eq fun w => cellFlux ρ b.2 (H x w) w (y + intVec z)
  · filter_upwards [hX.isCurrentField] with x hx z
    refine ⟨contDiff_cellFlux hρ.contDiff _ _ _, fun y hy => cellFlux_eq_zero_of_far hρ _ _ _ hy,
      integral_cellFlux hρ _ (hx.1 z) z, fun θ hθ => ?_⟩
    rw [integral_fderiv_cellFlux' hρ (hθ.of_le (by exact_mod_cast le_top)) b.2 (hx.1 z)]
    simp only [testMean_eq_kernelMean hρ]
    rfl
  · filter_upwards [hX.isCurrentField] with x hx θ hθ hθs
    exact integral_fderiv_fluxField hρ b.2 hx (hθ.of_le (by exact_mod_cast le_top)) hθs

end WalkEnv

end HDHC
