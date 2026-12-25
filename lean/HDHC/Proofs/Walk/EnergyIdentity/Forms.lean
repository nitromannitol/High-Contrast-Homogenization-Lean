module

public import HDHC.Proofs.Walk.AffineEnvironment.Moments

/-!
# The two quadratic forms of the iteration

Helpers of packet W7: for voltages that are bounded at every terminal, `[v w]_m = 𝔼 Σ_{P_0} m v w`
and `𝔼 ⟨v, 𝖠_{C_0} w⟩` are convergent integrals; they are bilinear, `meanSq` and `meanEnergy` are
their values on the diagonal, and both square roots satisfy the triangle inequality.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.WalkW7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}
  {v w : Sample d S → Contact d n → ℝ}

/-- Measurable and, at every terminal, bounded almost surely. -/
structure IsBdd (E : WalkEnv d n S) (v : Sample d S → Contact d n → ℝ) : Prop where
  meas : ∀ y, Measurable fun x => v x y
  bound : ∀ y, ∃ b, ∀ᵐ x ∂E.law, |v x y| ≤ b

theorem IsBdd.sub (hv : IsBdd E v) (hw : IsBdd E w) : IsBdd E fun x y => v x y - w x y where
  meas y := (hv.meas y).sub (hw.meas y)
  bound y := by
    obtain ⟨a, ha⟩ := hv.bound y
    obtain ⟨b, hb⟩ := hw.bound y
    exact ⟨a + b, by
      filter_upwards [ha, hb] with x h1 h2
      exact (abs_sub _ _).trans (add_le_add h1 h2)⟩

theorem IsBdd.add (hv : IsBdd E v) (hw : IsBdd E w) : IsBdd E fun x y => v x y + w x y where
  meas y := (hv.meas y).add (hw.meas y)
  bound y := by
    obtain ⟨a, ha⟩ := hv.bound y
    obtain ⟨b, hb⟩ := hw.bound y
    exact ⟨a + b, by
      filter_upwards [ha, hb] with x h1 h2
      exact (abs_add_le _ _).trans (add_le_add h1 h2)⟩

theorem IsBdd.const_mul (hv : IsBdd E v) (r : ℝ) : IsBdd E fun x y => r * v x y where
  meas y := (hv.meas y).const_mul r
  bound y := by
    obtain ⟨a, ha⟩ := hv.bound y
    exact ⟨|r| * a, by
      filter_upwards [ha] with x h1
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)⟩

/-! ## Squares -/

/-- `[v w]_m`. -/
noncomputable def bil (E : WalkEnv d n S) (v w : Sample d S → Contact d n → ℝ) : ℝ :=
  ∫ x, faceSum 0 (fun y => E.mass x y * v x y * w x y) ∂E.law

theorem integrable_mass (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (y : FacePlace d n) :
    Integrable (fun x => E.mass x (0, y)) E.law := by
  refine (integrable_faceSum_mass hE hK).mono' (hE.measurable_mass _).aestronglyMeasurable ?_
  filter_upwards [ae_good hE] with x hx
  have h0 : ∀ y : Contact d n, 0 ≤ E.mass x y := mass_nonneg_of_speedMass hx.2
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]
  exact Finset.single_le_sum (f := fun y => E.mass x (0, y)) (fun _ _ => h0 _)
    (Finset.mem_univ y)

theorem integrable_mass_mul (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hv : IsBdd E v)
    (hw : IsBdd E w) (y : FacePlace d n) :
    Integrable (fun x => E.mass x (0, y) * v x (0, y) * w x (0, y)) E.law := by
  obtain ⟨a, ha⟩ := hv.bound (0, y)
  obtain ⟨b, hb⟩ := hw.bound (0, y)
  refine ((integrable_mass hE hK y).mul_bdd (c := a) (hv.meas _).aestronglyMeasurable
    ha).mul_bdd (c := b) (hw.meas _).aestronglyMeasurable hb

theorem integrable_bil (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hv : IsBdd E v)
    (hw : IsBdd E w) :
    Integrable (fun x => faceSum 0 fun y => E.mass x y * v x y * w x y) E.law := by
  simp only [faceSum]
  exact integrable_finsetSum _ fun y _ => integrable_mass_mul hE hK hv hw y

theorem bil_self_nonneg (hE : E.IsEnvironment s K U) (v : Sample d S → Contact d n → ℝ) :
    0 ≤ bil E v v := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_good hE] with x hx
  refine Finset.sum_nonneg fun y _ => ?_
  dsimp only
  rw [mul_assoc]
  exact mul_nonneg (mass_nonneg_of_speedMass hx.2 _) (mul_self_nonneg _)

theorem meanSq_eq (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hv : IsBdd E v) :
    E.meanSq v = ENNReal.ofReal (bil E v v) := by
  have h : (fun x => faceSum 0 fun y => E.mass x y * v x y ^ 2) =
      fun x => faceSum 0 fun y => E.mass x y * v x y * v x y := by
    funext x
    exact Finset.sum_congr rfl fun y _ => by ring
  have hi := integrable_bil hE hK hv hv
  rw [bil, ofReal_integral_eq_lintegral_ofReal hi, WalkEnv.meanSq]
  · exact lintegral_congr fun x => congrArg _ (congrFun h x)
  · filter_upwards [ae_good hE] with x hx
    refine Finset.sum_nonneg fun y _ => ?_
    dsimp only
    rw [mul_assoc]
    exact mul_nonneg (mass_nonneg_of_speedMass hx.2 _) (mul_self_nonneg _)

theorem bil_quadratic (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hv : IsBdd E v)
    (hw : IsBdd E w) (r : ℝ) :
    bil E (fun x y => r * v x y + w x y) (fun x y => r * v x y + w x y) =
      bil E v v * (r * r) + 2 * bil E v w * r + bil E w w := by
  have h : (fun x => faceSum 0 fun y =>
        E.mass x y * (r * v x y + w x y) * (r * v x y + w x y)) = fun x =>
      (r * r) * (faceSum 0 fun y => E.mass x y * v x y * v x y) +
        (2 * r) * (faceSum 0 fun y => E.mass x y * v x y * w x y) +
        faceSum 0 fun y => E.mass x y * w x y * w x y := by
    funext x
    simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h1 := (integrable_bil hE hK hv hv).const_mul (r * r)
  have h2 := (integrable_bil hE hK hv hw).const_mul (2 * r)
  have h3 := integrable_bil hE hK hw hw
  have h12 : Integrable (fun x => (r * r) * (faceSum 0 fun y => E.mass x y * v x y * v x y) +
      (2 * r) * (faceSum 0 fun y => E.mass x y * v x y * w x y)) E.law := h1.add h2
  rw [bil, h, integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
  simp only [bil]
  ring

/-- The triangle inequality for a quadratic form that is nonnegative on a line. -/
theorem sqrt_add_le_of_quadratic {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ r : ℝ, 0 ≤ A * (r * r) + 2 * C * r + B) : √(A + 2 * C + B) ≤ √A + √B := by
  have h1 := discrim_le_zero h
  rw [discrim] at h1
  have h2 : C ≤ √A * √B := by
    rw [← Real.sqrt_mul hA]
    exact le_trans (le_abs_self C) (Real.abs_le_sqrt (by nlinarith))
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  have h3 := Real.sq_sqrt hA
  have h4 := Real.sq_sqrt hB
  nlinarith

theorem sqrt_bil_add_le (hE : E.IsEnvironment s K U) (hK : 1 ≤ K) (hv : IsBdd E v)
    (hw : IsBdd E w) :
    √(bil E (fun x y => v x y + w x y) fun x y => v x y + w x y) ≤
      √(bil E v v) + √(bil E w w) := by
  have h := bil_quadratic hE hK hv hw 1
  simp only [one_mul, mul_one] at h
  rw [h]
  refine sqrt_add_le_of_quadratic (bil_self_nonneg hE v) (bil_self_nonneg hE w) fun r => ?_
  rw [← bil_quadratic hE hK hv hw r]
  exact bil_self_nonneg hE _

/-! ## Energies -/

/-- `𝔼 ⟨v, 𝖠_{C_0} w⟩`. -/
noncomputable def den (E : WalkEnv d n S) (v w : Sample d S → Contact d n → ℝ) : ℝ :=
  ∫ x, cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (w x) 0) ∂E.law

theorem integrable_den (hE : E.IsEnvironment s K U) (hv : IsBdd E v) (hw : IsBdd E w) :
    Integrable (fun x => cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (w x) 0)) E.law := by
  have := hE.isProbabilityMeasure
  simp only [dotProduct, mulVec, cellVolt, Finset.mul_sum]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  obtain ⟨c, hc⟩ := hv.bound (glue 0 a)
  obtain ⟨c', hc'⟩ := hw.bound (glue 0 b)
  have hw' : Integrable (fun x => w x (glue 0 b)) E.law :=
    Integrable.of_bound (hw.meas _).aestronglyMeasurable c' hc'
  have hA : Integrable (fun x => E.field x 0 a b * w x (glue 0 b)) E.law :=
    hw'.bdd_mul (c := E.rateBound * contactArea d n)
      (measurable_map_entry hE 0 a b).aestronglyMeasurable
      ((ae_abs_map_le hE).mono fun x hx => hx 0 a b)
  exact hA.bdd_mul (c := c) (hv.meas _).aestronglyMeasurable hc

theorem cellE_eq_dotProduct (A : (Fin d → ℤ) → CellMap d n) (z : Fin d → ℤ)
    (u : Contact d n → ℝ) : cellE A z u = cellVolt u z ⬝ᵥ (A z *ᵥ cellVolt u z) :=
  pairing_eq_dotProduct _ _ _

theorem den_self_nonneg (hE : E.IsEnvironment s K U) (v : Sample d S → Contact d n → ℝ) :
    0 ≤ den E v v := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_isNetwork hE] with x hx
  change 0 ≤ cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (v x) 0)
  rw [← cellE_eq_dotProduct]
  exact (hx 0).energy_nonneg _

theorem meanEnergy_eq (hE : E.IsEnvironment s K U) (hv : IsBdd E v) :
    E.meanEnergy v = ENNReal.ofReal (den E v v) := by
  rw [den, ofReal_integral_eq_lintegral_ofReal (integrable_den hE hv hv), WalkEnv.meanEnergy]
  · exact lintegral_congr fun x => congrArg _ (cellE_eq_dotProduct _ _ _)
  · filter_upwards [ae_isNetwork hE] with x hx
    change 0 ≤ cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (v x) 0)
    rw [← cellE_eq_dotProduct]
    exact (hx 0).energy_nonneg _

theorem den_quadratic (hE : E.IsEnvironment s K U) (hv : IsBdd E v) (hw : IsBdd E w) (r : ℝ) :
    den E (fun x y => r * v x y + w x y) (fun x y => r * v x y + w x y) =
      den E v v * (r * r) + 2 * ((den E v w + den E w v) / 2) * r + den E w w := by
  have h : (fun x => cellVolt (fun y => r * v x y + w x y) 0 ⬝ᵥ
        (E.field x 0 *ᵥ cellVolt (fun y => r * v x y + w x y) 0)) = fun x =>
      (r * r) * (cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (v x) 0)) +
        r * (cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (w x) 0)) +
        r * (cellVolt (w x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (v x) 0)) +
        cellVolt (w x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (w x) 0) := by
    funext x
    have h1 : cellVolt (fun y => r * v x y + w x y) (0 : Fin d → ℤ) =
        r • cellVolt (v x) 0 + cellVolt (w x) 0 := rfl
    rw [h1]
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have h1 := (integrable_den hE hv hv).const_mul (r * r)
  have h2 := (integrable_den hE hv hw).const_mul r
  have h3 := (integrable_den hE hw hv).const_mul r
  have h4 := integrable_den hE hw hw
  have h12 : Integrable (fun x => (r * r) * (cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (v x) 0))
      + r * (cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (w x) 0))) E.law := h1.add h2
  have h123 : Integrable (fun x => (r * r) *
      (cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (v x) 0))
      + r * (cellVolt (v x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (w x) 0))
      + r * (cellVolt (w x) 0 ⬝ᵥ (E.field x 0 *ᵥ cellVolt (v x) 0))) E.law := h12.add h3
  rw [den, h, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul]
  simp only [den]
  ring

theorem sqrt_den_add_le (hE : E.IsEnvironment s K U) (hv : IsBdd E v) (hw : IsBdd E w) :
    √(den E (fun x y => v x y + w x y) fun x y => v x y + w x y) ≤
      √(den E v v) + √(den E w w) := by
  have h := den_quadratic hE hv hw 1
  simp only [one_mul, mul_one] at h
  rw [h]
  refine sqrt_add_le_of_quadratic (den_self_nonneg hE v) (den_self_nonneg hE w) fun r => ?_
  rw [← den_quadratic hE hv hw r]
  exact den_self_nonneg hE _

end HDHC.WalkW7
