module

public import HDHC.Defs.Compact.SanityCarrier
public import HDHC.Defs.Cube.Sanity
public import HDHC.Defs.SanityLinear
public import HDHC.Proofs.Exterior.Costs
public import HDHC.Statements.Walk.MeanComparison
public import Mathlib.Analysis.Matrix.PosDef

/-!
# The parts of the trial for a large level

Strips from ramps, admissible pairs with corrections, the existence of the lists of means, and the
comparison of the forms `𝒢_U`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

/-! ## Strips from ramps -/

section Ramps

variable {d : ℕ} {z₀ : Fin d → ℤ} {L : ℕ}

theorem innerBox_anti {a a' : ℝ} (h : a ≤ a') : innerBox z₀ L a' ⊆ innerBox z₀ L a :=
  fun _ hy i => ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩

theorem isClosed_innerBox (a : ℝ) : IsClosed (innerBox z₀ L a) := by
  have : innerBox z₀ L a = ⋂ i, {y : Vec d | z₀ i - 1 / 2 + a ≤ y i ∧
      y i ≤ z₀ i + L - 1 / 2 - a} := by
    ext y
    simp [innerBox]
  rw [this]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)

/-- A function that is constant off a closed set has no gradient there. -/
theorem vecGrad_eq_zero_of_const {C : Set (Vec d)} (hC : IsClosed C) {f : Vec d → ℝ} {c : ℝ}
    (hf : ∀ y ∉ C, f y = c) : ∀ y ∉ C, vecGrad f y = 0 := by
  intro y hy
  have h : f =ᶠ[nhds y] fun _ => c := by
    filter_upwards [hC.isOpen_compl.mem_nhds hy] with y' hy' using hf y' hy'
  funext i
  rw [vecGrad, h.fderiv_eq, fderiv_const_apply]
  rfl

theorem coordDeriv_sub {A : Mat d} {k : ℕ} (j : Fin k → Fin d) {f g : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : Vec d) :
    coordDeriv A j (fun x => f x - g x) y = coordDeriv A j f y - coordDeriv A j g y := by
  have ha : ContDiff ℝ ∞ fun w : Vec d => y + A *ᵥ w := by
    have : (fun w : Vec d => y + A *ᵥ w) = fun w => y + Matrix.mulVecLin A w := rfl
    rw [this]
    exact contDiff_const.add (Matrix.mulVecLin A).toContinuousLinearMap.contDiff
  have h1 : ContDiffAt ℝ k (fun w : Vec d => f (y + A *ᵥ w)) 0 :=
    ((hf.comp ha).of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ k (fun w : Vec d => g (y + A *ᵥ w)) 0 :=
    ((hg.comp ha).of_le (by exact_mod_cast le_top)).contDiffAt
  have h := iteratedFDeriv_sub_apply h1 h2
  unfold coordDeriv
  have e : (fun w : Vec d => f (y + A *ᵥ w) - g (y + A *ᵥ w)) =
      (fun w => f (y + A *ᵥ w)) - fun w => g (y + A *ᵥ w) := rfl
  rw [e, h]
  rfl

theorem abs_coordDeriv_one_le {A : Mat d} {k : ℕ} (j : Fin k → Fin d) (y : Vec d) :
    |coordDeriv A j (fun _ : Vec d => (1 : ℝ)) y| ≤ 1 := by
  unfold coordDeriv
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp

variable {a a' : ℝ} {M : ℕ → ℝ} {r r' : Vec d → ℝ}

theorem IsRamp.isStrip_sub (hr : IsRamp z₀ L a M r) (hr' : IsRamp z₀ L a' M r') (ha : 0 ≤ a)
    (h1 : a ≤ a') (h2 : a' ≤ 2 * a) :
    IsStrip z₀ L a (fun k => 2 * |M k| + 1) fun y => r y - r' y where
  contDiff := hr.contDiff.sub hr'.contDiff
  eq_zero y hy := by
    rw [hr.eq_one y (innerBox_anti (by linarith) hy), hr'.eq_one y (innerBox_anti (by linarith) hy),
      sub_self]
  grad_eq_zero := vecGrad_eq_zero_of_const (isClosed_innerBox a) (c := 0) fun y hy => by
    rw [hr.eq_zero y hy, hr'.eq_zero y fun h => hy (innerBox_anti h1 h), sub_self]
  deriv_le k j y := by
    rw [coordDeriv_sub j hr.contDiff hr'.contDiff]
    have e1 := hr.deriv_le a ha le_rfl k j y
    have e2 := hr'.deriv_le a ha h1 k j y
    have := abs_sub (coordDeriv (a • 1) j r y) (coordDeriv (a • 1) j r' y)
    linarith [le_abs_self (M k)]

theorem IsRamp.isStrip_sub_one (hr : IsRamp z₀ L a M r) (ha : 0 ≤ a) :
    IsStrip z₀ L a (fun k => 2 * |M k| + 1) fun y => r y - 1 where
  contDiff := hr.contDiff.sub contDiff_const
  eq_zero y hy := by rw [hr.eq_one y (innerBox_anti (by linarith) hy), sub_self]
  grad_eq_zero := vecGrad_eq_zero_of_const (isClosed_innerBox a) (c := 0 - 1) fun y hy => by
    rw [hr.eq_zero y hy]
  deriv_le k j y := by
    rw [coordDeriv_sub j hr.contDiff contDiff_const]
    have e1 := hr.deriv_le a ha le_rfl k j y
    have e2 := abs_coordDeriv_one_le (A := a • 1) j y
    have := abs_sub (coordDeriv (a • 1) j r y) (coordDeriv (a • 1) j (fun _ => (1 : ℝ)) y)
    linarith [le_abs_self (M k), abs_nonneg (M k)]

theorem IsRamp.isStrip_one_sub (hr : IsRamp z₀ L a M r) (ha : 0 ≤ a) :
    IsStrip z₀ L a (fun k => 2 * |M k| + 1) fun y => 1 - r y where
  contDiff := contDiff_const.sub hr.contDiff
  eq_zero y hy := by rw [hr.eq_one y (innerBox_anti (by linarith) hy), sub_self]
  grad_eq_zero := vecGrad_eq_zero_of_const (isClosed_innerBox a) (c := 1 - 0) fun y hy => by
    rw [hr.eq_zero y hy]
  deriv_le k j y := by
    rw [coordDeriv_sub j contDiff_const hr.contDiff]
    have e1 := hr.deriv_le a ha le_rfl k j y
    have e2 := abs_coordDeriv_one_le (A := a • 1) j y
    have := abs_sub (coordDeriv (a • 1) j (fun _ => (1 : ℝ)) y) (coordDeriv (a • 1) j r y)
    linarith [le_abs_self (M k), abs_nonneg (M k)]

theorem isCompact_innerBox : IsCompact (innerBox z₀ L a) := by
  refine (isCompact_univ_pi fun i => isCompact_Icc (a := (z₀ i : ℝ) - 1 / 2 + a)
    (b := (z₀ i : ℝ) + L - 1 / 2 - a)).of_isClosed_subset (isClosed_innerBox a) fun y hy i _ => hy i

end Ramps

/-! ## Admissible pairs and corrections -/

section Admissible

variable {d n : ℕ}

theorem glue_step (z : Fin d → ℤ) (a : Terminal d n) : glue (z + a.step) a.opposite = glue z a := by
  obtain ⟨i, p, s⟩ := a
  cases p <;> simp [glue, Terminal.step, Terminal.opposite, Pi.single_neg, sub_eq_add_neg]

/-- The sum over the two cells of a terminal. -/
theorem glueSum_glue (f : (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (a : Terminal d n) :
    glueSum f (glue z a) = f z a + f (z + a.step) a.opposite := by
  have hinj : ∀ (z' : Fin d → ℤ) (b : Terminal d n), glue z' b = glue z a →
      (z' = z ∧ b = a) ∨ (z' = z + a.step ∧ b = a.opposite) := by
    rintro z' ⟨i', p', s'⟩ h
    obtain ⟨i, p, s⟩ := a
    simp only [glue, Prod.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨h1, rfl, h2⟩ := h
    obtain rfl := eq_of_heq h2
    cases p <;> cases p' <;> simp_all [Terminal.step, Terminal.opposite, sub_eq_iff_eq_add]
    all_goals simp [Pi.single_neg]
  have hne : z ≠ z + a.step := by
    intro h
    have := congrFun h a.dir
    simp only [Pi.add_apply, Terminal.step, Pi.single_eq_same] at this
    split_ifs at this <;> omega
  have hne' : a ≠ a.opposite := by
    intro h
    have := congrArg Terminal.positive h
    simp [Terminal.opposite] at this
  have hz : ∀ z', (∑ b, if glue z' b = glue z a then f z' b else 0) =
      (if z' = z then f z a else 0) + if z' = z + a.step then f (z + a.step) a.opposite else 0 := by
    intro z'
    by_cases h1 : z' = z
    · subst h1
      rw [ite_eq_left rfl, ite_eq_right hne, add_zero, Finset.sum_eq_single a]
      · rw [ite_eq_left rfl]
      · intro b _ hb
        rw [ite_eq_right]
        intro h
        rcases hinj _ _ h with h | h
        · exact hb h.2
        · exact hne h.1
      · simp
    · rw [ite_eq_right h1, zero_add]
      by_cases h2 : z' = z + a.step
      · subst h2
        rw [ite_eq_left rfl, Finset.sum_eq_single a.opposite]
        · rw [ite_eq_left (glue_step z a)]
        · intro b _ hb
          rw [ite_eq_right]
          intro h
          rcases hinj _ _ h with h | h
          · exact h1 h.1
          · exact hb h.2
        · simp
      · rw [ite_eq_right h2]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right]
        intro h
        rcases hinj _ _ h with h | h
        · exact h1 h.1
        · exact h2 h.1
  unfold glueSum
  simp only [hz]
  rw [tsum_eq_sum (s := {z, z + a.step}), Finset.sum_pair hne]
  · simp [hne, hne.symm]
  · intro z' hz'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    simp [hz'.1, hz'.2]

/-- A correction on the cube does not change the load. -/
theorem IsAdmissiblePair.add_correction {Q : Finset (Fin d → ℤ)} {b : BlockVec d}
    {f h : (Fin d → ℤ) → Terminal d n → ℝ} (hf : IsAdmissiblePair Q b f h)
    {y : Contact d n → ℝ} {k : (Fin d → ℤ) → Terminal d n → ℝ}
    (hy : IsCorrection (Q : Set (Fin d → ℤ)) y k) :
    IsAdmissiblePair Q b (fun z => f z + cellVolt y z) (fun z => h z + k z) where
  zeroTotal z hz := PriceN2.isZeroTotal_add (hf.zeroTotal z hz) (hy.isCurrentField.1 z)
  voltage_shared z hz x hx := by
    simp only [Pi.add_apply, cellVolt, glue_step, hf.voltage_shared z hz x hx]
  current_shared z hz x hx := by
    have h1 := hy.isCurrentField.2 (glue z x)
    rw [glueSum_glue] at h1
    simp only [Pi.add_apply, hf.current_shared z hz x hx]
    linarith
  voltage_exterior z hz x hx := by
    have h1 := congrFun (hy.volt_eq_zero (z + x.step) (by simpa using hx)) x.opposite
    simp only [cellVolt, glue_step, Pi.zero_apply] at h1
    simp only [Pi.add_apply, cellVolt, h1, add_zero, hf.voltage_exterior z hz x hx]
  current_exterior z hz x hx := by
    have h1 := hy.isCurrentField.2 (glue z x)
    rw [glueSum_glue, hy.current_eq_zero (z + x.step) (by simpa using hx)] at h1
    simp only [Pi.zero_apply, add_zero] at h1
    simp only [Pi.add_apply, h1, add_zero, hf.current_exterior z hz x hx]

theorem IsAdmissiblePair.add_corrections {Q : Finset (Fin d → ℤ)} {b : BlockVec d}
    {f h : (Fin d → ℤ) → Terminal d n → ℝ} (hf : IsAdmissiblePair Q b f h) {ι : Type}
    (s : Finset ι) {y : ι → Contact d n → ℝ} {k : ι → (Fin d → ℤ) → Terminal d n → ℝ}
    (hy : ∀ i ∈ s, IsCorrection (Q : Set (Fin d → ℤ)) (y i) (k i)) :
    IsAdmissiblePair Q b (fun z a => f z a + ∑ i ∈ s, cellVolt (y i) z a)
      (fun z a => h z a + ∑ i ∈ s, k i z a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | insert i s hi ih =>
    have h1 := (ih fun j hj => hy j (Finset.mem_insert_of_mem hj)).add_correction
      (hy i (Finset.mem_insert_self i s))
    convert h1 using 3 with z a z a
    · rw [Finset.sum_insert hi]; simp only [Pi.add_apply]; ring
    · rw [Finset.sum_insert hi]; simp only [Pi.add_apply]; ring

end Admissible

/-! ## Matrices of a level -/

section LevelMatrix

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}

theorem IsLevel.posDef_M (hF : IsLevel V c F) : F.M.PosDef :=
  hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (by linarith [hF.one_le]))

theorem IsLevel.posDef_A (hF : IsLevel V c F) : F.A.PosDef := by
  have h1 : F.A * F.A = F.M := psdSqrt_mul_self hF.posDef_M.posSemidef
  refine (psdSqrt_posSemidef F.M).posDef_iff_isUnit.2 ?_
  have h2 : IsUnit (F.A * F.A) := h1 ▸ hF.posDef_M.isUnit
  exact isUnit_of_mul_isUnit_left h2

theorem IsLevel.vecNormSq_A (hF : IsLevel V c F) (a : Vec d) :
    vecNormSq (F.A *ᵥ a) = √F.U * a ⬝ᵥ F.T *ᵥ a := by
  have h1 : F.A * F.A = F.M := psdSqrt_mul_self hF.posDef_M.posSemidef
  have h2 : F.Aᵀ = F.A := psdSqrt_transpose F.M
  have h3 : vecNormSq (F.A *ᵥ a) = (F.A *ᵥ a) ⬝ᵥ (F.A *ᵥ a) := rfl
  rw [h3, dotProduct_mulVec, vecMul_mulVec, h2, h1, Level.M, vecMul_smul, smul_dotProduct,
    ← dotProduct_mulVec, smul_eq_mul]

theorem opNorm_le_of_sq {A : Mat d} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a, vecNormSq (A *ᵥ a) ≤ t ^ 2 * vecNormSq a) : opNorm A ≤ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ ht fun v => ?_
  have h1 : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ 2 = vecNormSq w.ofLp := fun w => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [vecNormSq, vecDot, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun i _ => pow_two _
  have h2 := h v.ofLp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, h1, h1]
  simpa using h2

/-- `‖A_U‖ + ‖A_U⁻¹‖` is at most a power of `2KU`, from (6.22). -/
theorem opNorm_A_add_le (hF : IsLevel V c F) {K c' : ℝ} (hK : 1 ≤ K) (hc' : 0 ≤ c')
    (h : ∀ a : Vec d, (2 * K) ^ (-c') * vecNormSq a ≤ √F.U * a ⬝ᵥ F.T *ᵥ a ∧
      √F.U * a ⬝ᵥ F.T *ᵥ a ≤ (2 * K) ^ c' * F.U * vecNormSq a) :
    opNorm F.A + opNorm F.A⁻¹ ≤ (2 * K * F.U) ^ (c' + 2) := by
  have hU := hF.one_le
  have hb : 2 ≤ 2 * K * F.U := by nlinarith
  have hb0 : 0 < 2 * K * F.U := by linarith
  have hdet : IsUnit F.A.det := (Matrix.isUnit_iff_isUnit_det _).1 hF.posDef_A.isUnit
  have hp : (2 * K) ^ c' ≤ (2 * K * F.U) ^ c' :=
    Real.rpow_le_rpow (by linarith) (by nlinarith) hc'
  have h1le : 1 ≤ (2 * K * F.U) ^ c' := Real.one_le_rpow (by linarith) hc'
  have e1 : (2 * K * F.U) ^ (c' + 1) = (2 * K * F.U) ^ c' * (2 * K * F.U) := by
    rw [Real.rpow_add hb0, Real.rpow_one]
  have e2 : (2 * K * F.U) ^ (c' + 2) = (2 * K * F.U) ^ (c' + 1) * (2 * K * F.U) := by
    rw [show c' + 2 = c' + 1 + 1 by ring, Real.rpow_add hb0 (c' + 1), Real.rpow_one]
  set P := (2 * K * F.U) ^ (c' + 1) with hP
  have hP1 : 1 ≤ P := by rw [e1]; nlinarith
  have h1 : opNorm F.A ≤ P := by
    refine opNorm_le_of_sq (by linarith) fun a => ?_
    have hv : 0 ≤ vecNormSq a := vecNormSq_nonneg a
    rw [hF.vecNormSq_A]
    refine (h a).2.trans (mul_le_mul_of_nonneg_right ?_ hv)
    have : (2 * K) ^ c' * F.U ≤ P := by
      rw [e1]
      refine mul_le_mul hp (by nlinarith) (by linarith) (by linarith)
    nlinarith
  have h2 : opNorm F.A⁻¹ ≤ P := by
    refine opNorm_le_of_sq (by linarith) fun a => ?_
    have hv : 0 ≤ vecNormSq (F.A⁻¹ *ᵥ a) := vecNormSq_nonneg _
    have h3 := (h (F.A⁻¹ *ᵥ a)).1
    rw [← hF.vecNormSq_A, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec,
      Real.rpow_neg (by linarith), inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg a))
    have : (2 * K) ^ c' ≤ P := by rw [e1]; nlinarith
    nlinarith
  rw [e2]
  nlinarith

end LevelMatrix

end HDHC
