module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.SanityLinear
public import HDHC.Defs.Three.Tests
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.StationaryCancellation
public import HDHC.Proofs.Walk.StationaryParts

/-!
# The second moment of cell samples is bounded by variances of observations of `u₊` and `u₋`

Used by `LowerLevelMeans`, `LowerLevelFields`, `SampleComponents`.

The pair `X_U` is the sum of the solutions `u₊ = u₁` (side `false`) and `u₋ = u₂` (side `true`,
transposed environment). The two components of `R_{l,Z}` in the direction `e_i` are the centered
values of `𝓕(u₊) - 𝓕(u₋)` for the loads `testLoad W side i κ`, which have the price one.

Main results:
* `CompactK12.sampleVariance_le_sum`: `R ≤ 2 Σ_side Σ_i Σ_κ Var 𝓕_{side,i,κ}(u_side)`;
* `CompactK12.sampleVariance_le_of_bound`: if these variances are at most `X side`, then
  `R ≤ 4 d (X false + X true)`;
* `CompactK12.meanEnergy_side_add`: `𝒟(u₊) + 𝒟(u₋) = 1/2` if `𝒢_U(b) = 1`;
* `CompactK12.sideForm_testLoad`: the price of each test load is one.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK12

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F W : Level d n S}

/-! ## The matrices of a level -/

theorem posDef_levelM (hF : IsLevel V c F) : F.M.PosDef :=
  hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (by linarith [hF.one_le]))

theorem levelA_mul_self (hF : IsLevel V c F) : F.A * F.A = F.M :=
  psdSqrt_mul_self (posDef_levelM hF).posSemidef

theorem posDef_levelA (hF : IsLevel V c F) : F.A.PosDef := by
  refine (psdSqrt_posSemidef F.M).posDef_iff_isUnit.2 ?_
  have h : IsUnit (F.A * F.A) := levelA_mul_self hF ▸ (posDef_levelM hF).isUnit
  exact isUnit_of_mul_isUnit_left h

omit [MeasurableSpace S] in
theorem transpose_levelA (F : Level d n S) : F.Aᵀ = F.A := psdSqrt_transpose F.M

omit [MeasurableSpace S] in
theorem transpose_levelA_inv (F : Level d n S) : (F.A⁻¹)ᵀ = F.A⁻¹ := by
  rw [transpose_nonsing_inv, transpose_levelA]

theorem transpose_posDef {T : Mat d} (h : T.PosDef) : Tᵀ = T := by
  simpa [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

/-! ## The test loads -/

/-- The sign `σ` of a side: `1` for `u₊`, `-1` for `u₋`. -/
def sideSign (side : Bool) : ℝ := if side then -1 else 1

theorem sideSign_mul_self (side : Bool) : sideSign side * sideSign side = 1 := by
  cases side <;> simp [sideSign]

/-- The two loads of price one in the direction `e_i`: `(0, A e_i)` and `√Z (A⁻¹e_i, K A⁻¹e_i)`. -/
noncomputable def fwdLoad (W : Level d n S) (i : Fin d) (κ : Bool) : BlockVec d :=
  cond κ (√W.U • (W.A⁻¹ *ᵥ Pi.single i 1), √W.U • (W.Km *ᵥ (W.A⁻¹ *ᵥ Pi.single i 1)))
    (0, W.A *ᵥ Pi.single i 1)

/-- The load of the observation on a side: `(a, c)` for `u₊` and `(a, -c)` for `u₋`. -/
noncomputable def testLoad (W : Level d n S) (side : Bool) (i : Fin d) (κ : Bool) : BlockVec d :=
  ((fwdLoad W i κ).1, sideSign side • (fwdLoad W i κ).2)

theorem single_dotProduct_single (i : Fin d) :
    (Pi.single i 1 : Vec d) ⬝ᵥ (Pi.single i 1) = 1 := by
  simp

theorem form_fwdLoad (hW : IsLevel V c W) (i : Fin d) (κ : Bool) : W.form (fwdLoad W i κ) = 1 := by
  have hU : 0 < W.U := by linarith [hW.one_le]
  have hs : 0 < √W.U := Real.sqrt_pos.2 hU
  have hT := hW.isMeanMatrix.posDef
  have hTdet : IsUnit W.T.det := isUnit_iff_ne_zero.2 hT.det_pos.ne'
  have hAdet : IsUnit W.A.det := isUnit_iff_ne_zero.2 (posDef_levelA hW).det_pos.ne'
  have hMA : √W.U • W.T = W.A * W.A := (levelA_mul_self hW).symm
  have hTinv : W.T⁻¹ = √W.U • (W.A⁻¹ * W.A⁻¹) := by
    have h1 : W.T = (√W.U)⁻¹ • (W.A * W.A) := by rw [← hMA, inv_smul_smul₀ hs.ne']
    refine inv_eq_right_inv ?_
    rw [h1, smul_mul_smul_comm, inv_mul_cancel₀ hs.ne', one_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc W.A W.A⁻¹, mul_nonsing_inv _ hAdet, Matrix.one_mul,
      mul_nonsing_inv _ hAdet]
  set e : Vec d := Pi.single i 1 with he
  have hee : e ⬝ᵥ e = 1 := single_dotProduct_single i
  unfold Level.form meanForm
  cases κ
  · have h1 : (W.A *ᵥ e) ⬝ᵥ (W.T⁻¹ *ᵥ (W.A *ᵥ e)) = √W.U := by
      rw [hTinv, smul_mulVec, dotProduct_smul, mulVec_mulVec, Matrix.mul_assoc,
        nonsing_inv_mul _ hAdet, Matrix.mul_one, dotProduct_mulVec, ← mulVec_transpose,
        transpose_levelA_inv, mulVec_mulVec, nonsing_inv_mul _ hAdet, one_mulVec, hee,
        smul_eq_mul, mul_one]
    simp only [fwdLoad, Bool.cond_false, mulVec_zero, sub_zero, zero_dotProduct, zero_add, ← he, h1,
      div_self hs.ne']
  · set w : Vec d := W.A⁻¹ *ᵥ e with hw
    have hTw : w ⬝ᵥ (W.T *ᵥ w) = (√W.U)⁻¹ := by
      have h1 : W.T = (√W.U)⁻¹ • (W.A * W.A) := by rw [← hMA, inv_smul_smul₀ hs.ne']
      have h2 : W.A *ᵥ w = e := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hAdet, one_mulVec]
      have h3 : w ⬝ᵥ (W.A *ᵥ (W.A *ᵥ w)) = e ⬝ᵥ e := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_levelA, h2]
      rw [h1, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, h3, hee, smul_eq_mul, mul_one]
    have h0 : √W.U • (W.Km *ᵥ w) - W.Km *ᵥ (√W.U • w) = 0 := by rw [mulVec_smul, sub_self]
    simp only [fwdLoad, Bool.cond_true, ← he, ← hw]
    rw [h0, zero_dotProduct, add_zero, smul_dotProduct, mulVec_smul, dotProduct_smul, hTw,
      smul_eq_mul, smul_eq_mul, mul_inv_cancel₀ hs.ne', mul_one, div_self hs.ne']

/-- The load of each observation has price one for its orientation. -/
theorem form_testLoad (hW : IsLevel V c W) (side : Bool) (i : Fin d) (κ : Bool) :
    W.form ((testLoad W side i κ).1, sideSign side • (testLoad W side i κ).2) = 1 := by
  simp only [testLoad, smul_smul, sideSign_mul_self, one_smul, Prod.mk.eta]
  exact form_fwdLoad hW i κ

theorem sideForm_testLoad (hW : IsLevel V c W) (side : Bool) (i : Fin d) (κ : Bool) :
    W.sideForm side (testLoad W side i κ) = 1 := by
  have h := form_testLoad hW side i κ
  cases side
  · simpa [Level.sideForm, sideSign] using h
  · simpa [Level.sideForm, sideSign] using h

/-! ## The two solutions -/

/-- The voltage `u₊` or `u₋`. -/
def sideVolt (u₁ u₂ : Sample d S → Contact d n → ℝ) (side : Bool) :
    Sample d S → Contact d n → ℝ := cond side u₂ u₁

/-- The slope of `u₊` or `u₋`. -/
noncomputable def sideSlope (F : Level d n S) (b : BlockVec d) (side : Bool) : Vec d :=
  splitSlope F.T F.Km b.1 b.2 (sideSign side)

variable {m : Sample d S → Contact d n → ℝ} {κ₀ : ℝ} {b : BlockVec d}
  {u₁ u₂ : Sample d S → Contact d n → ℝ}

theorem sideEnv_law (side : Bool) : (F.sideEnv V m κ₀ side).law = V.law := by
  cases side <;> rfl

theorem isSolution_side (hu : IsMinimizer V F b u₁ u₂) (side : Bool) :
    (F.sideEnv V m κ₀ side).IsSolution F.U (sideSlope F b side) (sideVolt u₁ u₂ side) := by
  cases side
  · exact hu.forward
  · exact hu.adjoint

/-- `𝒟(u₊) + 𝒟(u₋) = 1/2` for `𝒢_U(b) = 1`. -/
theorem meanEnergy_side_add (hF : IsLevel V c F) (hu : IsMinimizer V F b u₁ u₂)
    (hb : F.form b = 1) :
    (F.sideEnv V m κ₀ false).meanEnergy u₁ + (F.sideEnv V m κ₀ true).meanEnergy u₂ =
      ENNReal.ofReal (1 / 2) := by
  have hs : 0 < √F.U := Real.sqrt_pos.2 (by linarith [hF.one_le])
  have hM := hF.isMeanMatrix
  have h1 : ENNReal.ofReal
      (splitSlope F.T F.Km b.1 b.2 1 ⬝ᵥ (F.T *ᵥ splitSlope F.T F.Km b.1 b.2 1)) =
      ENNReal.ofReal √F.U * (F.sideEnv V m κ₀ false).meanEnergy u₁ :=
    hM.energy (F.bareEnv V) (Set.mem_insert _ _) _ _ hu.forward
  have h2 : ENNReal.ofReal
      (splitSlope F.T F.Km b.1 b.2 (-1) ⬝ᵥ (F.T *ᵥ splitSlope F.T F.Km b.1 b.2 (-1))) =
      ENNReal.ofReal √F.U * (F.sideEnv V m κ₀ true).meanEnergy u₂ :=
    hM.energy (F.bareEnv V).transpose (Set.mem_insert_of_mem _ rfl) _ _ hu.adjoint
  have hT : F.T * F.T⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.posDef.det_pos.ne')
  set r : Vec d := b.2 - F.Km *ᵥ b.1 with hr
  set t : Vec d := F.T⁻¹ *ᵥ r with ht
  have hTt : F.T *ᵥ t = r := by rw [ht, mulVec_mulVec, hT, one_mulVec]
  have htt : t ⬝ᵥ (F.T *ᵥ t) = r ⬝ᵥ (F.T⁻¹ *ᵥ r) := by rw [hTt, ← ht, dotProduct_comm]
  have e1 : splitSlope F.T F.Km b.1 b.2 1 = (1 / 2 : ℝ) • (b.1 + t) := by
    rw [splitSlope, ← hr, ← ht, one_smul]
  have e2 : splitSlope F.T F.Km b.1 b.2 (-1) = (1 / 2 : ℝ) • (b.1 - t) := by
    rw [splitSlope, ← hr, ← ht, neg_one_smul, ← sub_eq_add_neg]
  have halg : splitSlope F.T F.Km b.1 b.2 1 ⬝ᵥ (F.T *ᵥ splitSlope F.T F.Km b.1 b.2 1) +
      splitSlope F.T F.Km b.1 b.2 (-1) ⬝ᵥ (F.T *ᵥ splitSlope F.T F.Km b.1 b.2 (-1)) =
      meanForm F.T F.Km b.1 b.2 / 2 := by
    rw [e1, e2, meanForm, ← hr, ← htt]
    simp only [mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, smul_dotProduct,
      dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, smul_eq_mul]
    ring
  have hG : meanForm F.T F.Km b.1 b.2 = √F.U := by
    rw [Level.form, div_eq_one_iff_eq hs.ne'] at hb
    exact hb
  have hnn : ∀ x : Vec d, 0 ≤ x ⬝ᵥ (F.T *ᵥ x) := fun x => by
    simpa using hM.posDef.posSemidef.dotProduct_mulVec_nonneg x
  have key : ENNReal.ofReal √F.U * ((F.sideEnv V m κ₀ false).meanEnergy u₁ +
      (F.sideEnv V m κ₀ true).meanEnergy u₂) =
      ENNReal.ofReal √F.U * ENNReal.ofReal (1 / 2) := by
    rw [mul_add, ← h1, ← h2, ← ENNReal.ofReal_add (hnn _) (hnn _), halg, hG,
      ← ENNReal.ofReal_mul hs.le]
    congr 1
    ring
  exact (ENNReal.mul_right_inj (by simpa using hs) ENNReal.ofReal_ne_top).1 key

/-! ## Weights -/

theorem abs_sub_le_of_sampleWeight_ne_zero {χ : Vec d → ℝ} (hχ : tsupport χ ⊆ ellipsoid 0 1)
    {L : Mat d} {y : Vec d} {z : Fin d → ℤ} (h : sampleWeight χ L y z ≠ 0) (i : Fin d) :
    |y i - z i| ≤ ∑ j, |L i j| := by
  unfold sampleWeight at h
  have hdet : L.det ≠ 0 := fun h0 => h (by simp [h0])
  have hχ0 : χ (L⁻¹ *ᵥ (y - intVec z)) ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
  obtain ⟨w, hw, he⟩ := hχ (subset_tsupport χ hχ0)
  rw [zero_add, one_mulVec] at he
  have hLw : L *ᵥ w = y - intVec z := by
    rw [← he, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  have hw1 : ∀ j, |w j| ≤ 1 := fun j => by
    refine abs_le_one_iff_mul_self_le_one.2 (le_trans ?_ hw.le)
    exact Finset.single_le_sum (f := fun j => w j * w j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  calc |y i - z i| = |(L *ᵥ w) i| := by rw [hLw]; rfl
    _ = |∑ j, L i j * w j| := rfl
    _ ≤ ∑ j, |L i j * w j| := Finset.abs_sum_le_sum_abs (fun j => L i j * w j) Finset.univ
    _ ≤ ∑ j, |L i j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hw1 j)

/-- The kernel at a matrix lives on finitely many cells. -/
theorem exists_finset_sampleWeight {χ : Vec d → ℝ} (hχ : tsupport χ ⊆ ellipsoid 0 1)
    (L : Mat d) (y : Vec d) : ∃ Z : Finset (Fin d → ℤ), ∀ z ∉ Z, sampleWeight χ L y z = 0 := by
  refine ⟨Finset.Icc (fun i => ⌊y i - ∑ j, |L i j|⌋) (fun i => ⌈y i + ∑ j, |L i j|⌉),
    fun z hz => ?_⟩
  by_contra h
  refine hz (Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩)
  all_goals have := abs_le.1 (abs_sub_le_of_sampleWeight_ne_zero hχ h i)
  · exact Int.floor_le_iff.2 (by linarith [this.2])
  · exact Int.le_ceil_iff.2 (by linarith [this.1])

/-! ## The observation of a test load -/

/-- `𝓕(u)` for the load `b₁` with the weight `ψ`, as a function of the sample. -/
noncomputable def fluxSample (E : WalkEnv d n S) (U : ℝ) (ψ : (Fin d → ℤ) → ℝ) (b₁ : BlockVec d)
    (u : Sample d S → Contact d n → ℝ) (x : Sample d S) : ℝ :=
  Observation.fluxValue U (E.field x) (fun z => ψ z • b₁.1) (fun z => ψ z • b₁.2) (u x)

theorem dotProduct_cellFlatVolt_smul (w : Terminal d n → ℝ) (t : ℝ) (a : Vec d) :
    w ⬝ᵥ cellFlatVolt (t • a) = t * (a ⬝ᵥ cellMoment w) := by
  simp only [dotProduct, cellFlatVolt, vecDot, cellMoment, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem flatCurrent_smul_dotProduct (v : Terminal d n → ℝ) (t : ℝ) (q : Vec d) :
    flatCurrent (t • q) ⬝ᵥ v = t * (q ⬝ᵥ cellSlope v) := by
  simp only [dotProduct, flatCurrent, vecDot, cellSlope, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem fluxSample_eq_sum {E : WalkEnv d n S} {U : ℝ} (hU : 0 < U) {ψ : (Fin d → ℤ) → ℝ}
    {Z : Finset (Fin d → ℤ)} (hZ : ∀ z ∉ Z, ψ z = 0) (b₁ : BlockVec d)
    (u : Sample d S → Contact d n → ℝ) (x : Sample d S) :
    fluxSample E U ψ b₁ u x = (√U)⁻¹ * ∑ z ∈ Z, ψ z *
      (b₁.1 ⬝ᵥ cellMoment (E.physCurrent U u x z) +
        b₁.2 ⬝ᵥ cellSlope (cellVolt (u x) z)) := by
  have hs : √U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
  have hterm : ∀ z, (E.field x z *ᵥ cellVolt (u x) z) ⬝ᵥ cellFlatVolt (ψ z • b₁.1) +
      (√U)⁻¹ * (flatCurrent (ψ z • b₁.2) ⬝ᵥ cellVolt (u x) z) =
      (√U)⁻¹ * (ψ z * (b₁.1 ⬝ᵥ cellMoment (E.physCurrent U u x z) +
        b₁.2 ⬝ᵥ cellSlope (cellVolt (u x) z))) := by
    intro z
    have h1 : cellMoment (E.physCurrent U u x z) =
        √U • cellMoment (E.field x z *ᵥ cellVolt (u x) z) := by
      funext i
      simp only [cellMoment, WalkEnv.physCurrent, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [dotProduct_cellFlatVolt_smul, flatCurrent_smul_dotProduct, h1, dotProduct_smul,
      smul_eq_mul]
    field_simp
  unfold fluxSample Observation.fluxValue
  simp only [hterm]
  rw [Finset.mul_sum]
  refine tsum_eq_sum fun z hz => ?_
  rw [hZ z hz, zero_mul, mul_zero]

/-! ## Stationary means -/

section Means

variable {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ} {p : Vec d}
  {u : Sample d S → Contact d n → ℝ}

theorem measurePreserving_sampleShift (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) :
    MeasurePreserving (shiftSample a) E.law E.law :=
  ⟨Measurable.of_eval fun z => measurable_pi_apply (z + a), hE.stationary a⟩

theorem cellSlope_add_const (v : Terminal d n → ℝ) (t : ℝ) :
    cellSlope (fun a => v a + t) = cellSlope v := by
  have h0 : ∀ i : Fin d, ∑ a : Terminal d n, contactArea d n * a.normal i = 0 := fun i => by
    refine (Finset.sum_congr rfl fun a _ => ?_).trans
      (WalkW10.sum_flatCurrent (d := d) (n := n) (Pi.single i 1))
    simp [flatCurrent, vecDot, Pi.single_apply]
  funext i
  simp only [cellSlope, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0 i, zero_mul,
    add_zero]

theorem cellSlope_ae_shift (hu : E.IsSolution U p u) (z : Fin d → ℤ) :
    ∀ᵐ x ∂E.law, cellSlope (cellVolt (u x) z) =
      cellSlope (cellVolt (u (shiftSample z x)) 0) := by
  filter_upwards [hu.volt_diff z] with x hx
  rcases isEmpty_or_nonempty (Terminal d n) with hn | ⟨⟨a₀⟩⟩
  · exact congrArg cellSlope (funext fun a => hn.elim a)
  have e : cellVolt (u (shiftSample z x)) 0 = fun a => cellVolt (u x) z a +
      (cellVolt (u (shiftSample z x)) 0 a₀ - cellVolt (u x) z a₀) := by
    funext a
    have := hx (glue 0 a) (glue 0 a₀)
    rw [WalkW7.shiftContact_glue, WalkW7.shiftContact_glue, zero_add] at this
    simp only [cellVolt]
    linarith
  rw [e, cellSlope_add_const]

theorem cellCurrent_ae_shift (hu : E.IsSolution U p u) (z : Fin d → ℤ) :
    ∀ᵐ x ∂E.law, E.physCurrent U u x z = E.physCurrent U u (shiftSample z x) 0 := by
  filter_upwards [hu.current_stationary z] with x hx
  funext a
  rw [hx 0 a, zero_add]

theorem memLp_cellSlope_zero (hE : E.IsEnvironment s K U) (hu : E.IsSolution U p u) (i : Fin d) :
    MemLp (fun x => cellSlope (cellVolt (u x) 0) i) 2 E.law := by
  have := hE.isProbabilityMeasure
  rcases isEmpty_or_nonempty (Terminal d n) with hn | ⟨⟨a₀⟩⟩
  · have h0 : (fun x => cellSlope (cellVolt (u x) 0) i) = fun _ => 0 := by
      funext x
      simp only [cellSlope, Finset.univ_eq_empty, Finset.sum_empty]
    rw [h0]
    exact memLp_const 0
  have h0 : (fun x => cellSlope (cellVolt (u x) 0) i) = fun x => ∑ a : Terminal d n,
      contactArea d n * a.normal i * (cellVolt (u x) 0 a - cellVolt (u x) 0 a₀) := by
    funext x
    have := congrFun (cellSlope_add_const (cellVolt (u x) 0) (-cellVolt (u x) 0 a₀)) i
    rw [← this]
    simp only [cellSlope, sub_eq_add_neg]
  rw [h0]
  exact memLp_finsetSum _ fun a _ => (hu.volt_sq a a₀).const_mul _

theorem memLp_cellMoment_zero (hu : E.IsSolution U p u) (i : Fin d) :
    MemLp (fun x => cellMoment (E.physCurrent U u x 0) i) 2 E.law :=
  memLp_finsetSum _ fun a _ => (hu.current_sq a).const_mul _

theorem memLp_cellSlope (hE : E.IsEnvironment s K U) (hu : E.IsSolution U p u) (z : Fin d → ℤ)
    (i : Fin d) : MemLp (fun x => cellSlope (cellVolt (u x) z) i) 2 E.law := by
  refine ((memLp_cellSlope_zero hE hu i).comp_measurePreserving
    (measurePreserving_sampleShift hE z)).ae_eq ?_
  filter_upwards [cellSlope_ae_shift hu z] with x hx
  simp only [Function.comp_apply, hx]

theorem memLp_cellMoment (hE : E.IsEnvironment s K U) (hu : E.IsSolution U p u) (z : Fin d → ℤ)
    (i : Fin d) : MemLp (fun x => cellMoment (E.physCurrent U u x z) i) 2 E.law := by
  refine ((memLp_cellMoment_zero hu i).comp_measurePreserving
    (measurePreserving_sampleShift hE z)).ae_eq ?_
  filter_upwards [cellCurrent_ae_shift hu z] with x hx
  simp only [Function.comp_apply, hx]

theorem integral_cellMoment (hE : E.IsEnvironment s K U) (hu : E.IsSolution U p u)
    (z : Fin d → ℤ) (i : Fin d) :
    ∫ x, cellMoment (E.physCurrent U u x z) i ∂E.law =
      (∫ x, cellMoment (E.physCurrent U u x 0) ∂E.law) i := by
  have := hE.isProbabilityMeasure
  have h := measurePreserving_sampleShift hE z
  rw [eval_integral fun j => (memLp_cellMoment_zero hu j).integrable one_le_two]
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable
    (by rw [h.map_eq]; exact (memLp_cellMoment_zero hu i).aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [cellCurrent_ae_shift hu z] with x hx
  rw [hx]

theorem integral_cellSlope {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    {E : WalkEnv d n S} {u : Sample d S → Contact d n → ℝ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) (hu : E.IsSolution U p u) (z : Fin d → ℤ)
    (i : Fin d) : ∫ x, cellSlope (cellVolt (u x) z) i ∂E.law = p i := by
  have := hE.isProbabilityMeasure
  have h := measurePreserving_sampleShift hE z
  have h0 : ∫ x, cellSlope (cellVolt (u x) 0) ∂E.law = p :=
    ((StationaryCancellation.proof_of (StationaryParts.proof_of GlobalNetwork.proof) d s hd n S E
      K U hK hU hE).1 p p u u _ _ hu hu).1
  rw [← h0, eval_integral fun j => (memLp_cellSlope_zero hE hu j).integrable one_le_two]
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable
    (by rw [h.map_eq]; exact (memLp_cellSlope_zero hE hu i).aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [cellSlope_ae_shift hu z] with x hx
  rw [hx]

theorem memLp_fluxSample (hE : E.IsEnvironment s K U) (hU : 0 < U) (hu : E.IsSolution U p u)
    {ψ : (Fin d → ℤ) → ℝ} {Z : Finset (Fin d → ℤ)} (hZ : ∀ z ∉ Z, ψ z = 0) (b₁ : BlockVec d) :
    MemLp (fluxSample E U ψ b₁ u) 2 E.law := by
  have h1 : ∀ z, MemLp (fun x => b₁.1 ⬝ᵥ cellMoment (E.physCurrent U u x z)) 2 E.law := fun z =>
    memLp_finsetSum Finset.univ fun i _ => (memLp_cellMoment hE hu z i).const_mul (b₁.1 i)
  have h2 : ∀ z, MemLp (fun x => b₁.2 ⬝ᵥ cellSlope (cellVolt (u x) z)) 2 E.law := fun z =>
    memLp_finsetSum Finset.univ fun i _ => (memLp_cellSlope hE hu z i).const_mul (b₁.2 i)
  have h3 : MemLp (fun x => ∑ z ∈ Z, ψ z * (b₁.1 ⬝ᵥ cellMoment (E.physCurrent U u x z) +
      b₁.2 ⬝ᵥ cellSlope (cellVolt (u x) z))) 2 E.law :=
    memLp_finsetSum Z fun z _ => ((h1 z).add (h2 z)).const_mul (ψ z)
  have h4 : fluxSample E U ψ b₁ u = fun x => (√U)⁻¹ * ∑ z ∈ Z, ψ z *
      (b₁.1 ⬝ᵥ cellMoment (E.physCurrent U u x z) + b₁.2 ⬝ᵥ cellSlope (cellVolt (u x) z)) :=
    funext fun x => fluxSample_eq_sum hU hZ b₁ u x
  rw [h4]
  exact h3.const_mul _

theorem integral_fluxSample {S : Type} [MeasurableSpace S] [StandardBorelSpace S]
    {E : WalkEnv d n S} {u : Sample d S → Contact d n → ℝ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    (hU : 1 ≤ U) (hE : E.IsEnvironment s K U) (hu : E.IsSolution U p u)
    {ψ : (Fin d → ℤ) → ℝ} {Z : Finset (Fin d → ℤ)} (hZ : ∀ z ∉ Z, ψ z = 0) (b₁ : BlockVec d) :
    ∫ x, fluxSample E U ψ b₁ u x ∂E.law = (√U)⁻¹ * (∑ z ∈ Z, ψ z) *
      (b₁.1 ⬝ᵥ (∫ x, cellMoment (E.physCurrent U u x 0) ∂E.law) + b₁.2 ⬝ᵥ p) := by
  have := hE.isProbabilityMeasure
  have hU0 : 0 < U := by linarith
  have i1 : ∀ z i, Integrable (fun x => cellMoment (E.physCurrent U u x z) i) E.law :=
    fun z i => (memLp_cellMoment hE hu z i).integrable one_le_two
  have i2 : ∀ z i, Integrable (fun x => cellSlope (cellVolt (u x) z) i) E.law :=
    fun z i => (memLp_cellSlope hE hu z i).integrable one_le_two
  have j1 : ∀ z, Integrable (fun x => b₁.1 ⬝ᵥ cellMoment (E.physCurrent U u x z)) E.law :=
    fun z => integrable_finsetSum _ fun i _ => (i1 z i).const_mul _
  have j2 : ∀ z, Integrable (fun x => b₁.2 ⬝ᵥ cellSlope (cellVolt (u x) z)) E.law :=
    fun z => integrable_finsetSum _ fun i _ => (i2 z i).const_mul _
  have e1 : ∀ z, ∫ x, b₁.1 ⬝ᵥ cellMoment (E.physCurrent U u x z) ∂E.law =
      b₁.1 ⬝ᵥ (∫ x, cellMoment (E.physCurrent U u x 0) ∂E.law) := by
    intro z
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (i1 z i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul, integral_cellMoment hE hu z i]
  have e2 : ∀ z, ∫ x, b₁.2 ⬝ᵥ cellSlope (cellVolt (u x) z) ∂E.law = b₁.2 ⬝ᵥ p := by
    intro z
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (i2 z i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_const_mul, integral_cellSlope hd hK hU hE hu z i]
  have j3 : ∀ z, Integrable (fun x => ψ z * (b₁.1 ⬝ᵥ cellMoment (E.physCurrent U u x z) +
      b₁.2 ⬝ᵥ cellSlope (cellVolt (u x) z))) E.law := fun z => ((j1 z).add (j2 z)).const_mul _
  rw [integral_congr_ae (ae_of_all _ (fluxSample_eq_sum hU0 hZ b₁ u)), integral_const_mul,
    integral_finsetSum _ fun z _ => j3 z, mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
  rw [integral_const_mul, integral_add (j1 z) (j2 z), e1, e2]

end Means

/-! ## The split -/

/-- The second moment of `X - Y` about the difference of the means. -/
theorem lintegral_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) (a a' : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((X x - Y x - (a - a')) ^ 2) ∂μ ≤
      2 * (∫⁻ x, ENNReal.ofReal ((X x - a) ^ 2) ∂μ +
        ∫⁻ x, ENNReal.ofReal ((Y x - a') ^ 2) ∂μ) := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal ((X x - a) ^ 2)) μ :=
    ((hX.aemeasurable.sub_const a).pow_const 2).ennreal_ofReal
  have hm' : AEMeasurable (fun x => ENNReal.ofReal ((Y x - a') ^ 2)) μ :=
    ((hY.aemeasurable.sub_const a').pow_const 2).ennreal_ofReal
  rw [← lintegral_add_left' hm, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [sq_nonneg (X x - a + (Y x - a'))]

theorem meanNormSq_eq_sum {Ω : Type*} [MeasurableSpace Ω] {V : CellEnv d Ω}
    {X : Sample d Ω → Vec d} (hX : ∀ i, AEMeasurable (fun x => X x i) V.law) :
    meanNormSq V X = ∑ i, ∫⁻ x, ENNReal.ofReal (X x i ^ 2) ∂V.law := by
  unfold meanNormSq
  rw [← lintegral_finsetSum' _ fun i _ => ((hX i).pow_const 2).ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  simp only [vecNormSq, vecDot, sq]

section Split

variable {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S}
  {F W : Level d n S} {m : Sample d S → Contact d n → ℝ} {𝔟 : CompactBase} {s : WalkConst}
  {K c c' : ℝ} {u₁ u₂ : Sample d S → Contact d n → ℝ}

omit [StandardBorelSpace S] in
theorem isEnvironment_side (hF : IsMassLevel 𝔟 s K c V F m κ₀) (side : Bool) :
    (F.sideEnv V m κ₀ side).IsEnvironment s K F.U := by
  cases side
  · exact hF.environment
  · exact (EnvironmentTranspose.proof d n s S _ K F.U hF.environment).1

/-- **The split**: `R_{l,Z}(χ, y) ≤ 2 Σ_side Σ_i Σ_κ Var 𝓕_{side,i,κ}(u_side)`. -/
theorem sampleVariance_le_sum (hd : 1 ≤ d) (hK : 1 ≤ K) (hF : IsMassLevel 𝔟 s K c V F m κ₀)
    (hW : IsLevel V c' W)
    (hu : IsMinimizer V F b u₁ u₂) (l : ℝ) (χ : Vec d → ℝ) (y : Vec d)
    (hχ : tsupport χ ⊆ ellipsoid 0 1) :
    sampleVariance V F W b u₁ u₂ l χ y ≤
      2 * ∑ side : Bool, ∑ i : Fin d, ∑ κ : Bool,
        evariance (fluxSample (F.sideEnv V m κ₀ side) F.U (sampleWeight χ (l • W.A) y)
          (testLoad W side i κ) (sideVolt u₁ u₂ side)) V.law := by
  have hU1 := hF.level.one_le
  have hU : 0 < F.U := by linarith
  have hsU : 0 < √F.U := Real.sqrt_pos.2 hU
  have hW0 : 0 ≤ W.U := by linarith [hW.one_le]
  have hP : IsProbabilityMeasure V.law := hF.cellEnv.isProbabilityMeasure
  have hE := isEnvironment_side hF
  set ψ := sampleWeight χ (l • W.A) y with hψ
  obtain ⟨Z, hZ⟩ := exists_finset_sampleWeight hχ (l • W.A) y
  rw [← hψ] at hZ
  have hsol : ∀ side, (F.sideEnv V m κ₀ side).IsSolution F.U (sideSlope F b side)
      (sideVolt u₁ u₂ side) := isSolution_side hu
  have hL2 : ∀ side b₁, MemLp (fluxSample (F.sideEnv V m κ₀ side) F.U ψ b₁
      (sideVolt u₁ u₂ side)) 2 V.law := by
    intro side b₁
    have h := memLp_fluxSample (hE side) hU (hsol side) hZ b₁
    rwa [sideEnv_law] at h
  -- the fields of the sample variance
  set g : Sample d S → Vec d := fun x =>
    ∑ z ∈ Z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1) with hg
  set j : Sample d S → Vec d := fun x =>
    ∑ z ∈ Z, ψ z • (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - b.2) with hj
  have hR : sampleVariance V F W b u₁ u₂ l χ y =
      ENNReal.ofReal F.U⁻¹ * meanNormSq V (fun x => W.A *ᵥ g x) +
        ENNReal.ofReal (W.U / F.U) * meanNormSq V fun x => W.A⁻¹ *ᵥ (j x - W.Km *ᵥ g x) := by
    have e1 : ∀ x, (∑' z, ψ z • (cellSlope (cellVolt (u₁ x + u₂ x) z) - b.1)) = g x :=
      fun x => tsum_eq_sum fun z hz => by rw [hZ z hz, zero_smul]
    have e2 : ∀ x, (∑' z, ψ z • (cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - b.2)) = j x :=
      fun x => tsum_eq_sum fun z hz => by rw [hZ z hz, zero_smul]
    simp only [← e1, ← e2]
    rfl
  -- the two solutions
  have hslope : ∀ x z, cellSlope (cellVolt (u₁ x + u₂ x) z) =
      cellSlope (cellVolt (u₁ x) z) + cellSlope (cellVolt (u₂ x) z) := by
    intro x z
    funext i
    simp only [cellSlope, cellVolt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hmom : ∀ x z, cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) =
      cellMoment ((F.sideEnv V m κ₀ false).physCurrent F.U u₁ x z) -
        cellMoment ((F.sideEnv V m κ₀ true).physCurrent F.U u₂ x z) := by
    intro x z
    have e : pairCurrent F (u₁ x) (u₂ x) x z =
        (F.sideEnv V m κ₀ false).physCurrent F.U u₁ x z -
          (F.sideEnv V m κ₀ true).physCurrent F.U u₂ x z := smul_sub _ _ _
    funext i
    simp only [e, cellMoment, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hM := hF.level.isMeanMatrix
  have hJ0 : (∫ x, cellMoment ((F.sideEnv V m κ₀ false).physCurrent F.U u₁ x 0) ∂V.law) =
      (F.T + F.Km) *ᵥ sideSlope F b false := hM.current _ _ hu.forward
  have hJ1 : (∫ x, cellMoment ((F.sideEnv V m κ₀ true).physCurrent F.U u₂ x 0) ∂V.law) =
      (F.T - F.Km) *ᵥ sideSlope F b true := hM.current_transpose _ _ hu.adjoint
  have hTT : F.T * F.T⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM.posDef.det_pos.ne')
  have hsum : sideSlope F b false + sideSlope F b true = b.1 := by
    funext i
    simp only [sideSlope, sideSign, splitSlope, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, Pi.neg_apply]
    ring
  have hdiff : (F.T + F.Km) *ᵥ sideSlope F b false - (F.T - F.Km) *ᵥ sideSlope F b true =
      b.2 := by
    set t : Vec d := F.T⁻¹ *ᵥ (b.2 - F.Km *ᵥ b.1) with ht
    have hTt : F.T *ᵥ t = b.2 - F.Km *ᵥ b.1 := by rw [ht, mulVec_mulVec, hTT, one_mulVec]
    have e1 : sideSlope F b false = (1 / 2 : ℝ) • (b.1 + t) := by
      simp only [sideSlope, sideSign, splitSlope, ← ht, Bool.false_eq_true, ↓reduceIte, one_smul]
    have e2 : sideSlope F b true = (1 / 2 : ℝ) • (b.1 - t) := by
      simp only [sideSlope, sideSign, splitSlope, ← ht, ↓reduceIte, neg_one_smul, ← sub_eq_add_neg]
    rw [e1, e2]
    simp only [mulVec_smul, mulVec_add, mulVec_sub, add_mulVec, sub_mulVec, hTt]
    module
  set D : Fin d → Bool → Sample d S → ℝ := fun i κ x =>
    fluxSample (F.sideEnv V m κ₀ false) F.U ψ (testLoad W false i κ) u₁ x -
      fluxSample (F.sideEnv V m κ₀ true) F.U ψ (testLoad W true i κ) u₂ x with hD
  set μ : Bool → Fin d → Bool → ℝ := fun side i κ =>
    ∫ x, fluxSample (F.sideEnv V m κ₀ side) F.U ψ (testLoad W side i κ)
      (sideVolt u₁ u₂ side) x ∂V.law with hμ
  have hμv : ∀ side i κ, μ side i κ = (√F.U)⁻¹ * (∑ z ∈ Z, ψ z) *
      ((testLoad W side i κ).1 ⬝ᵥ (∫ x, cellMoment ((F.sideEnv V m κ₀ side).physCurrent F.U
        (sideVolt u₁ u₂ side) x 0) ∂V.law) + (testLoad W side i κ).2 ⬝ᵥ sideSlope F b side) := by
    intro side i κ
    have h := integral_fluxSample hd hK hU1 (hE side) (hsol side) hZ (testLoad W side i κ)
    rwa [sideEnv_law] at h
  have hcent : ∀ i κ x, D i κ x - (μ false i κ - μ true i κ) =
      (√F.U)⁻¹ * ((fwdLoad W i κ).1 ⬝ᵥ j x + (fwdLoad W i κ).2 ⬝ᵥ g x) := by
    intro i κ x
    set a := (fwdLoad W i κ).1 with ha
    set q := (fwdLoad W i κ).2 with hq
    have hl0 : testLoad W false i κ = (a, q) := by
      simp only [testLoad, sideSign, Bool.false_eq_true, ↓reduceIte, one_smul, ← ha, ← hq]
    have hl1 : testLoad W true i κ = (a, -q) := by
      simp only [testLoad, sideSign, ↓reduceIte, neg_one_smul, ← ha, ← hq]
    have hm0 : μ false i κ = (√F.U)⁻¹ * (∑ z ∈ Z, ψ z) *
        (a ⬝ᵥ ((F.T + F.Km) *ᵥ sideSlope F b false) + q ⬝ᵥ sideSlope F b false) := by
      rw [hμv, hl0, ← hJ0]
      rfl
    have hm1 : μ true i κ = (√F.U)⁻¹ * (∑ z ∈ Z, ψ z) *
        (a ⬝ᵥ ((F.T - F.Km) *ᵥ sideSlope F b true) - q ⬝ᵥ sideSlope F b true) := by
      rw [hμv, hl1, ← hJ1, sub_eq_add_neg (a ⬝ᵥ _), ← neg_dotProduct]
      rfl
    have hmean : μ false i κ - μ true i κ =
        (√F.U)⁻¹ * ∑ z ∈ Z, ψ z * (a ⬝ᵥ b.2 + q ⬝ᵥ b.1) := by
      rw [hm0, hm1, ← Finset.sum_mul, mul_assoc, mul_assoc, ← mul_sub, ← mul_sub]
      congr 2
      conv_rhs => rw [← hdiff, ← hsum]
      rw [dotProduct_sub, dotProduct_add q]
      ring
    have hj' : a ⬝ᵥ j x = ∑ z ∈ Z, ψ z *
        (a ⬝ᵥ cellMoment (pairCurrent F (u₁ x) (u₂ x) x z) - a ⬝ᵥ b.2) := by
      simp only [hj, dotProduct_sum, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    have hg' : q ⬝ᵥ g x = ∑ z ∈ Z, ψ z *
        (q ⬝ᵥ cellSlope (cellVolt (u₁ x + u₂ x) z) - q ⬝ᵥ b.1) := by
      simp only [hg, dotProduct_sum, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    simp only [hD]
    rw [hmean, fluxSample_eq_sum hU hZ, fluxSample_eq_sum hU hZ, hl0, hl1, hj', hg',
      ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    rw [hmom, hslope, dotProduct_sub, dotProduct_add, neg_dotProduct]
    ring
  -- the two components in the direction `e_i`
  have hAg : ∀ i x, (fwdLoad W i false).1 ⬝ᵥ j x + (fwdLoad W i false).2 ⬝ᵥ g x =
      (W.A *ᵥ g x) i := by
    intro i x
    simp only [fwdLoad, Bool.cond_false, zero_dotProduct, zero_add]
    rw [← transpose_levelA W, mulVec_transpose, ← dotProduct_mulVec, transpose_levelA,
      single_dotProduct, one_mul]
  have hBg : ∀ i x, (fwdLoad W i true).1 ⬝ᵥ j x + (fwdLoad W i true).2 ⬝ᵥ g x =
      √W.U * (W.A⁻¹ *ᵥ (j x - W.Km *ᵥ g x)) i := by
    intro i x
    have hsym : ∀ v : Vec d, (W.A⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ v = (W.A⁻¹ *ᵥ v) i := by
      intro v
      rw [← transpose_levelA_inv W, mulVec_transpose, ← dotProduct_mulVec, transpose_levelA_inv,
        single_dotProduct, one_mul]
    have hsk : (W.Km *ᵥ (W.A⁻¹ *ᵥ Pi.single i 1)) ⬝ᵥ g x =
        -((W.A⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ (W.Km *ᵥ g x)) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hW.isMeanMatrix.skew,
        neg_mulVec, neg_dotProduct, dotProduct_comm]
    simp only [fwdLoad, Bool.cond_true, smul_dotProduct, smul_eq_mul, hsk, hsym, ← mul_add,
      ← sub_eq_add_neg, mulVec_sub, Pi.sub_apply]
  have hFm : ∀ side b₁, AEStronglyMeasurable (fluxSample (F.sideEnv V m κ₀ side) F.U ψ b₁
      (sideVolt u₁ u₂ side)) V.law := fun side b₁ => (hL2 side b₁).aestronglyMeasurable
  have hDm : ∀ i κ, AEMeasurable (D i κ) V.law := fun i κ =>
    ((hFm false _).aemeasurable.sub (hFm true _).aemeasurable)
  have hA : ∀ i x, F.U⁻¹ * (W.A *ᵥ g x) i ^ 2 =
      (D i false x - (μ false i false - μ true i false)) ^ 2 := by
    intro i x
    rw [hcent, hAg, mul_pow, inv_pow, Real.sq_sqrt hU.le]
  have hB : ∀ i x, W.U / F.U * (W.A⁻¹ *ᵥ (j x - W.Km *ᵥ g x)) i ^ 2 =
      (D i true x - (μ false i true - μ true i true)) ^ 2 := by
    intro i x
    rw [hcent, hBg, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hU.le, Real.sq_sqrt hW0]
    ring
  have hcomp : ∀ (i : Fin d) (κ : Bool) (t : ℝ) (f : Sample d S → ℝ), 0 ≤ t →
      (∀ x, t * f x ^ 2 = (D i κ x - (μ false i κ - μ true i κ)) ^ 2) →
      ENNReal.ofReal t * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂V.law =
        ∫⁻ x, ENNReal.ofReal ((D i κ x - (μ false i κ - μ true i κ)) ^ 2) ∂V.law := by
    intro i κ t f ht h
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => by rw [← ENNReal.ofReal_mul ht, h]
  -- measurability of the components
  have hmg : ∀ i, AEMeasurable (fun x => (W.A *ᵥ g x) i) V.law := by
    intro i
    have h : (fun x => (W.A *ᵥ g x) i) = fun x =>
        √F.U * (D i false x - (μ false i false - μ true i false)) := by
      funext x
      rw [hcent, hAg, mul_inv_cancel_left₀ hsU.ne']
    rw [h]
    exact ((hDm i false).sub_const _).const_mul _
  have hmj : ∀ i, AEMeasurable (fun x => (W.A⁻¹ *ᵥ (j x - W.Km *ᵥ g x)) i) V.law := by
    intro i
    have hsW : √W.U ≠ 0 := (Real.sqrt_pos.2 (by linarith [hW.one_le])).ne'
    have h : (fun x => (W.A⁻¹ *ᵥ (j x - W.Km *ᵥ g x)) i) = fun x =>
        (√W.U)⁻¹ * (√F.U * (D i true x - (μ false i true - μ true i true))) := by
      funext x
      rw [hcent, hBg, mul_inv_cancel_left₀ hsU.ne', inv_mul_cancel_left₀ hsW]
    rw [h]
    exact (((hDm i true).sub_const _).const_mul _).const_mul _
  have hRD : sampleVariance V F W b u₁ u₂ l χ y = ∑ i, ∑ κ : Bool,
      ∫⁻ x, ENNReal.ofReal ((D i κ x - (μ false i κ - μ true i κ)) ^ 2) ∂V.law := by
    rw [hR, meanNormSq_eq_sum hmg, meanNormSq_eq_sum hmj, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, add_comm, hcomp i true _ _ (div_nonneg hW0 hU.le) (hB i),
      hcomp i false _ _ (inv_nonneg.2 hU.le) (hA i)]
  have hev : ∀ side i κ, evariance (fluxSample (F.sideEnv V m κ₀ side) F.U ψ
      (testLoad W side i κ) (sideVolt u₁ u₂ side)) V.law =
      ∫⁻ x, ENNReal.ofReal ((fluxSample (F.sideEnv V m κ₀ side) F.U ψ (testLoad W side i κ)
        (sideVolt u₁ u₂ side) x - μ side i κ) ^ 2) ∂V.law := by
    intro side i κ
    exact evariance_eq_lintegral_ofReal _ _
  rw [hRD, Fintype.sum_bool, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun κ _ => ?_
  rw [hev, hev, add_comm]
  exact lintegral_sq_sub_le (hFm false _) (hFm true _) _ _

/-- The split with a common bound on each side. -/
theorem sampleVariance_le_of_bound (hd : 1 ≤ d) (hK : 1 ≤ K)
    (hF : IsMassLevel 𝔟 s K c V F m κ₀) (hW : IsLevel V c' W)
    (hu : IsMinimizer V F b u₁ u₂) (l : ℝ) (χ : Vec d → ℝ) (y : Vec d)
    (hχ : tsupport χ ⊆ ellipsoid 0 1) (X : Bool → ℝ≥0∞)
    (hX : ∀ side i κ, evariance (fluxSample (F.sideEnv V m κ₀ side) F.U
      (sampleWeight χ (l • W.A) y) (testLoad W side i κ) (sideVolt u₁ u₂ side)) V.law ≤ X side) :
    sampleVariance V F W b u₁ u₂ l χ y ≤ ENNReal.ofReal (4 * d) * (X false + X true) := by
  refine (sampleVariance_le_sum hd hK hF hW hu l χ y hχ).trans ?_
  refine (mul_le_mul_right (Finset.sum_le_sum fun side _ => Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun κ _ => hX side i κ) 2).trans_eq ?_
  have h4 : ENNReal.ofReal (4 * d) = 4 * (d : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  simp only [Fintype.sum_bool, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, h4, Nat.cast_ofNat]
  ring

end Split

end HDHC.CompactK12
