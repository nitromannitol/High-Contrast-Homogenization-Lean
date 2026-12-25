module

public import HDHC.Defs.Compact.Minimum
public import HDHC.Proofs.Three.GridHitting.Current

/-!
# The smooth cutoff of the two plates, in the coordinates of a box

For the lemma on the price of the plates: `ξ` is one where `ρ_y ≤ 5/4`, zero where `ρ_y ≥ 7/4`, with
`|v · ∇ξ| ≤ C / g`, `|v_i · ∇ξ| ≤ C / r`, and in the same way for higher derivatives. Here the frame
is `e` and the four sides are `4 R i`.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped ContDiff

namespace HDHC.ExtE

/-- The cutoff on the line: one on `[-5/4, 5/4]`, zero off `(-7/4, 7/4)`. -/
noncomputable def cut1 (s : ℝ) : ℝ := Real.smoothTransition ((49 - 16 * s ^ 2) / 24)

/-- The cutoff of the cube. -/
noncomputable def cube (s : Vec 4) : ℝ := ∏ i, cut1 (s i)

/-- The coordinates of a box with the frame `e` and the sides `4 R i`. -/
noncomputable def toBox (e : Fin 4 → Vec 4) (R : Fin 4 → ℝ) : Vec 4 →L[ℝ] Vec 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w i => vecDot (e i) w / (4 * R i)
      map_add' := fun a b => by
        funext i
        simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := fun c a => by
        funext i
        simp only [vecDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c,
          ← Finset.mul_sum, mul_div_assoc] }

theorem toBox_apply (e : Fin 4 → Vec 4) (R : Fin 4 → ℝ) (w : Vec 4) (i : Fin 4) :
    toBox e R w i = vecDot (e i) w / (4 * R i) := rfl

/-- The cutoff of the box centred at `y`. -/
noncomputable def boxCut (e : Fin 4 → Vec 4) (R : Fin 4 → ℝ) (y x : Vec 4) : ℝ :=
  cube (toBox e R (x - y))

theorem contDiff_cut1 : ContDiff ℝ ∞ cut1 :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const 24)

theorem cut1_eq_one {s : ℝ} (h : |s| ≤ 5 / 4) : cut1 s = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := pow_le_pow_left₀ (abs_nonneg s) h 2
  rw [sq_abs] at this
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem cut1_eq_zero {s : ℝ} (h : 7 / 4 ≤ |s|) : cut1 s = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at this
  rw [div_le_iff₀ (by norm_num)]
  linarith

theorem contDiff_cube : ContDiff ℝ ∞ cube :=
  contDiff_prod fun i _ => contDiff_cut1.comp (contDiff_apply ℝ ℝ i)

theorem cube_eq_one {s : Vec 4} (h : ∀ i, |s i| ≤ 5 / 4) : cube s = 1 :=
  Finset.prod_eq_one fun i _ => cut1_eq_one (h i)

theorem cube_eq_zero {s : Vec 4} (h : ∃ i, 7 / 4 ≤ |s i|) : cube s = 0 := by
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (cut1_eq_zero hi)

theorem hasCompactSupport_cube : HasCompactSupport cube := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec 4) 2) fun s hs => ?_
  refine cube_eq_zero ?_
  by_contra h
  rw [not_exists] at h
  refine hs ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs]
  linarith [not_le.1 (h i)]

/-- The derivative of the cutoff of the cube vanishes inside the inner cube and off the outer one. -/
theorem fderiv_cube_eq_zero {s : Vec 4} (h : (∀ i, |s i| < 5 / 4) ∨ ∃ i, 7 / 4 < |s i|) :
    fderiv ℝ cube s = 0 := by
  rcases h with h | ⟨i, hi⟩
  · have ho : IsOpen {t : Vec 4 | ∀ i, |t i| < 5 / 4} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_apply i).abs continuous_const
    have he : cube =ᶠ[nhds s] fun _ => (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (ho.mem_nhds h) fun t ht => cube_eq_one fun i => (ht i).le
    rw [he.fderiv_eq]
    exact fderiv_const_apply _
  · have ho : IsOpen {t : Vec 4 | 7 / 4 < |t i|} :=
      isOpen_lt continuous_const (continuous_apply i).abs
    have he : cube =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (ho.mem_nhds hi) fun t ht => cube_eq_zero ⟨i, le_of_lt ht⟩
    rw [he.fderiv_eq]
    exact fderiv_const_apply _

/-! ## The cutoff of a box -/

variable (e : Fin 4 → Vec 4) (R : Fin 4 → ℝ) (y : Vec 4)

theorem contDiff_boxCut : ContDiff ℝ ∞ (boxCut e R y) :=
  contDiff_cube.comp ((toBox e R).contDiff.comp (contDiff_id.sub contDiff_const))

variable {e R y}

private theorem abs_toBox_eq {i : Fin 4} (hR : 0 < R i) (w : Vec 4) :
    |toBox e R w i| = |vecDot (e i) w| / (4 * R i) := by
  rw [toBox_apply, abs_div, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hR)]

theorem boxCut_eq_one (hR : ∀ i, 0 < R i) {x : Vec 4} (h : ∀ i, |vecDot (e i) (x - y)| ≤ 5 * R i) :
    boxCut e R y x = 1 := by
  refine cube_eq_one fun i => ?_
  rw [abs_toBox_eq (hR i), div_le_iff₀ (mul_pos (by norm_num) (hR i))]
  linarith [h i]

theorem boxCut_eq_zero (hR : ∀ i, 0 < R i) {x : Vec 4}
    (h : ∃ i, 7 * R i ≤ |vecDot (e i) (x - y)|) : boxCut e R y x = 0 := by
  obtain ⟨i, hi⟩ := h
  refine cube_eq_zero ⟨i, ?_⟩
  rw [abs_toBox_eq (hR i), le_div_iff₀ (mul_pos (by norm_num) (hR i))]
  linarith

/-- The derivative in a direction, through the coordinates of the box. -/
theorem dir_comp_toBox {f : Vec 4 → ℝ} (hf : ContDiff ℝ ∞ f) (a : Vec 4) :
    GridHit.dir a (fun x => f (toBox e R (x - y))) =
      fun x => GridHit.dir (toBox e R a) f (toBox e R (x - y)) := by
  funext x
  have h1 : HasFDerivAt (fun x : Vec 4 => toBox e R (x - y)) (toBox e R) x := by
    simpa using (toBox e R).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
  have h2 := ((hf.differentiable (by simp) _).hasFDerivAt.comp x h1).fderiv
  change fderiv ℝ (f ∘ fun x => toBox e R (x - y)) x a = _
  rw [h2]
  rfl

/-- The gradient of the cutoff vanishes off the shell between the two boxes. -/
theorem vgrad_boxCut_eq_zero (hR : ∀ i, 0 < R i) {x : Vec 4}
    (h : (∀ i, |vecDot (e i) (x - y)| < 5 * R i) ∨ ∃ i, 7 * R i < |vecDot (e i) (x - y)|) :
    GridHit.vgrad (boxCut e R y) x = 0 := by
  have h0 : fderiv ℝ cube (toBox e R (x - y)) = 0 := by
    refine fderiv_cube_eq_zero ?_
    rcases h with h | ⟨i, hi⟩
    · refine .inl fun i => ?_
      rw [abs_toBox_eq (hR i), div_lt_iff₀ (mul_pos (by norm_num) (hR i))]
      linarith [h i]
    · refine .inr ⟨i, ?_⟩
      rw [abs_toBox_eq (hR i), lt_div_iff₀ (mul_pos (by norm_num) (hR i))]
      linarith
  funext j
  change GridHit.dir (Pi.single j 1) (fun x => cube (toBox e R (x - y))) x = 0
  rw [dir_comp_toBox contDiff_cube]
  change fderiv ℝ cube (toBox e R (x - y)) _ = 0
  rw [h0]
  rfl

theorem tsupport_vgrad_boxCut (hR : ∀ i, 0 < R i) :
    tsupport (GridHit.vgrad (boxCut e R y)) ⊆
      {x | (∀ i, |vecDot (e i) (x - y)| ≤ 7 * R i) ∧ ∃ i, 5 * R i ≤ |vecDot (e i) (x - y)|} := by
  have hc : ∀ i, Continuous fun x : Vec 4 => |vecDot (e i) (x - y)| := fun i => by
    simp only [vecDot, Pi.sub_apply]
    fun_prop
  refine closure_minimal (fun x hx => ?_) ?_
  · rw [Function.mem_support] at hx
    refine ⟨fun i => le_of_not_gt fun h => hx (vgrad_boxCut_eq_zero hR (.inr ⟨i, h⟩)), ?_⟩
    by_contra h
    rw [not_exists] at h
    exact hx (vgrad_boxCut_eq_zero hR (.inl fun i => not_le.1 (h i)))
  · simp only [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
    exact (isClosed_iInter fun i => isClosed_le (hc i) continuous_const).inter
      (isClosed_iUnion_of_finite fun i => isClosed_le continuous_const (hc i))

theorem contDiff_vgrad_boxCut : ContDiff ℝ ∞ (GridHit.vgrad (boxCut e R y)) :=
  contDiff_pi.2 fun _ => GridHit.contDiff_dir (contDiff_boxCut e R y) _

theorem hasCompactSupport_vgrad_boxCut (hR : ∀ i, 0 < R i)
    (he : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) :
    HasCompactSupport (GridHit.vgrad (boxCut e R y)) := by
  set Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of e with hQ
  have h1 : Q * Qᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply, ← he i j]
    rfl
  have h2 : Qᵀ * Q = 1 := mul_eq_one_comm.1 h1
  set f : Vec 4 → Vec 4 := fun t => y + Qᵀ *ᵥ t with hf
  have hfc : Continuous f := by
    rw [hf]
    exact continuous_const.add (Continuous.matrix_mulVec continuous_const continuous_id)
  have hK : IsCompact (f '' Set.univ.pi fun i => Set.Icc (-(7 * R i)) (7 * R i)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image hfc
  refine IsCompact.of_isClosed_subset hK (isClosed_tsupport _) fun x hx => ?_
  obtain ⟨hx7, -⟩ := tsupport_vgrad_boxCut hR hx
  refine ⟨Q *ᵥ (x - y), fun i _ => abs_le.1 (hx7 i), ?_⟩
  simp only [hf, Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, add_sub_cancel]

/-! ## Derivatives of low order -/

private theorem norm_toBox_le (he : ∀ i j, |e i j| ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ i, ρ ≤ R i)
    (a : Vec 4) : ‖toBox e R a‖ ≤ ρ⁻¹ * ‖a‖ := by
  have h0 : 0 ≤ ρ⁻¹ * ‖a‖ := mul_nonneg (inv_nonneg.2 hρ.le) (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg h0]
  intro i
  have hR : 0 < R i := hρ.trans_le (h i)
  have h4 : |vecDot (e i) a| ≤ 4 * ‖a‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h5 : ∀ j ∈ Finset.univ, |e i j * a j| ≤ ‖a‖ := fun j _ => by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (he i j)).trans ?_
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm a j
    refine (Finset.sum_le_sum h5).trans_eq ?_
    simp
  rw [Real.norm_eq_abs, abs_toBox_eq hR, div_le_iff₀ (mul_pos (by norm_num) hR)]
  refine h4.trans ?_
  have h6 : 1 ≤ ρ⁻¹ * R i := by
    rw [inv_mul_eq_div, one_le_div hρ]
    exact h i
  calc 4 * ‖a‖ = 4 * ‖a‖ * 1 := (mul_one _).symm
    _ ≤ 4 * ‖a‖ * (ρ⁻¹ * R i) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = ρ⁻¹ * ‖a‖ * (4 * R i) := by ring

/-- The derivatives of order two and three of the cutoff are at most `C / ρ²` if all sides are at
least `ρ ≥ 1`. -/
theorem exists_boxCut_dir_bounds : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (e : Fin 4 → Vec 4) (R : Fin 4 → ℝ) (y : Vec 4) (ρ : ℝ), (∀ i j, |e i j| ≤ 1) → 1 ≤ ρ →
      (∀ i, ρ ≤ R i) →
      (∀ a b u : Vec 4, |GridHit.dir a (GridHit.dir b (boxCut e R y)) u| ≤
        C / ρ ^ 2 * ‖a‖ * ‖b‖) ∧
      ∀ a b c u : Vec 4, |GridHit.dir a (GridHit.dir b (GridHit.dir c (boxCut e R y))) u| ≤
        C / ρ ^ 2 * ‖a‖ * ‖b‖ * ‖c‖ := by
  obtain ⟨B₂, hB₂, h2⟩ := GridHit.exists_dir_bound₂ contDiff_cube hasCompactSupport_cube
  obtain ⟨B₃, hB₃, h3⟩ := GridHit.exists_dir_bound₃ contDiff_cube hasCompactSupport_cube
  refine ⟨B₂ + B₃, add_nonneg hB₂ hB₃, fun e R y ρ he hρ hR => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hi0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ0.le
  have hb : boxCut e R y = fun x => cube (toBox e R (x - y)) := rfl
  have hn := norm_toBox_le he hρ0 hR
  refine ⟨fun a b u => ?_, fun a b c u => ?_⟩
  · rw [hb, dir_comp_toBox contDiff_cube, dir_comp_toBox (GridHit.contDiff_dir contDiff_cube _)]
    refine (h2 _ _ _).trans ?_
    calc B₂ * ‖toBox e R a‖ * ‖toBox e R b‖
        ≤ (B₂ + B₃) * (ρ⁻¹ * ‖a‖) * (ρ⁻¹ * ‖b‖) := by
          gcongr
          exacts [le_add_of_nonneg_right hB₃, hn a, hn b]
      _ = (B₂ + B₃) / ρ ^ 2 * ‖a‖ * ‖b‖ := by ring
  · rw [hb, dir_comp_toBox contDiff_cube, dir_comp_toBox (GridHit.contDiff_dir contDiff_cube _),
      dir_comp_toBox (GridHit.contDiff_dir (GridHit.contDiff_dir contDiff_cube _) _)]
    refine (h3 _ _ _ _).trans ?_
    have hstep : B₃ * ‖toBox e R a‖ * ‖toBox e R b‖ * ‖toBox e R c‖ ≤
        (B₂ + B₃) * (ρ⁻¹ * ‖a‖) * (ρ⁻¹ * ‖b‖) * (ρ⁻¹ * ‖c‖) := by
      gcongr
      exacts [le_add_of_nonneg_left hB₂, hn a, hn b, hn c]
    refine hstep.trans ?_
    have hρ3 : ρ⁻¹ ^ 3 ≤ ρ⁻¹ ^ 2 := pow_le_pow_of_le_one hi0 (inv_le_one_of_one_le₀ hρ) (by norm_num)
    calc (B₂ + B₃) * (ρ⁻¹ * ‖a‖) * (ρ⁻¹ * ‖b‖) * (ρ⁻¹ * ‖c‖)
        = (B₂ + B₃) * ρ⁻¹ ^ 3 * ‖a‖ * ‖b‖ * ‖c‖ := by ring
      _ ≤ (B₂ + B₃) * ρ⁻¹ ^ 2 * ‖a‖ * ‖b‖ * ‖c‖ := by gcongr
      _ = (B₂ + B₃) / ρ ^ 2 * ‖a‖ * ‖b‖ * ‖c‖ := by rw [inv_pow]; ring

/-! ## All derivatives of the gradient, in the coordinates of a matrix -/

private theorem iteratedFDeriv_affine {f : Vec 4 → ℝ} (hf : ContDiff ℝ ∞ f)
    (T : Vec 4 →L[ℝ] Vec 4) (c : Vec 4) (k : ℕ) (v : Fin k → Vec 4) :
    iteratedFDeriv ℝ k (fun w => f (c + T w)) 0 v = iteratedFDeriv ℝ k f c (fun i => T (v i)) := by
  have hg : ContDiff ℝ ∞ fun z => f (c + z) := hf.comp (contDiff_const.add contDiff_id)
  have h := T.iteratedFDeriv_comp_right (f := fun z => f (c + z)) hg 0 (i := k)
    (mod_cast le_top)
  change iteratedFDeriv ℝ k ((fun z => f (c + z)) ∘ T) 0 v = _
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
    map_zero, add_zero]

private theorem exists_iteratedFDeriv_dir_bound (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (i : Fin 4) (s : Vec 4), ‖iteratedFDeriv ℝ k (GridHit.dir (Pi.single i 1) cube) s‖ ≤ M := by
  have h : ∀ i : Fin 4, ∃ M : ℝ,
      ∀ s, ‖iteratedFDeriv ℝ k (GridHit.dir (Pi.single i 1) cube) s‖ ≤ M := fun i => by
    have hc := GridHit.contDiff_dir contDiff_cube (Pi.single i 1 : Vec 4)
    have hs := GridHit.hasCompactSupport_dir hasCompactSupport_cube (Pi.single i 1 : Vec 4)
    exact (hs.iteratedFDeriv k).exists_bound_of_continuous
      (hc.continuous_iteratedFDeriv (mod_cast le_top))
  choose M hM using h
  refine ⟨∑ i, |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i s => ?_⟩
  refine (hM i s).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- All derivatives of the gradient of the cutoff, taken in the coordinates of a matrix whose columns
fit into the box, keep the size `1 / R i` along `e i`. -/
theorem exists_boxCut_load_bounds : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧
    ∀ (e : Fin 4 → Vec 4) (R : Fin 4 → ℝ) (y : Vec 4) (L : Mat 4),
      (∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) → (∀ i, 0 < R i) →
      (∀ i j, |vecDot (e i) (L *ᵥ Pi.single j 1)| ≤ R i) →
      ∀ (k : ℕ) (j : Fin k → Fin 4) (x : Vec 4) (i : Fin 4),
        |vecDot (e i) (coordDeriv L j (GridHit.vgrad (boxCut e R y)) x)| ≤ M k / R i := by
  choose M hM0 hM using exists_iteratedFDeriv_dir_bound
  refine ⟨M, hM0, fun e R y L he hR hL k j x i => ?_⟩
  set Lc : Vec 4 →L[ℝ] Vec 4 := LinearMap.toContinuousLinearMap (Matrix.mulVecLin L) with hLc
  set T : Vec 4 →L[ℝ] Vec 4 := (toBox e R).comp Lc with hT
  set c : Vec 4 := toBox e R (x - y) with hc
  have hLa : ∀ w, Lc w = L *ᵥ w := fun w => rfl
  -- one component of the gradient, moved to the coordinates of the matrix
  have hcomp : ∀ m : Fin 4, (fun w => GridHit.vgrad (boxCut e R y) (x + L *ᵥ w) m) =
      fun w => GridHit.dir (toBox e R (Pi.single m 1)) cube (c + T w) := by
    intro m
    funext w
    change GridHit.dir (Pi.single m 1) (fun x => cube (toBox e R (x - y))) (x + L *ᵥ w) = _
    rw [dir_comp_toBox contDiff_cube]
    change GridHit.dir _ cube (toBox e R (x + L *ᵥ w - y)) = _
    rw [show x + L *ᵥ w - y = (x - y) + Lc w by rw [hLa]; abel, map_add]
    rfl
  have hsm : ContDiff ℝ ∞ fun w => GridHit.vgrad (boxCut e R y) (x + L *ᵥ w) :=
    (contDiff_vgrad_boxCut (e := e) (R := R) (y := y)).comp
      (contDiff_const.add (Lc.contDiff))
  have happ : ∀ m : Fin 4, coordDeriv L j (GridHit.vgrad (boxCut e R y)) x m =
      iteratedFDeriv ℝ k (GridHit.dir (toBox e R (Pi.single m 1)) cube) c
        (fun l => T (Pi.single (j l) 1)) := by
    intro m
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) m).iteratedFDeriv_comp_left
      (hsm.contDiffAt (x := 0)) (i := k) (mod_cast le_top)
    have h' := congrArg (fun F => F fun l => (Pi.single (j l) 1 : Vec 4)) h
    change iteratedFDeriv ℝ k (fun w => GridHit.vgrad (boxCut e R y) (x + L *ᵥ w) m) 0 _ = _ at h'
    rw [hcomp m, iteratedFDeriv_affine (GridHit.contDiff_dir contDiff_cube _)] at h'
    exact h'.symm
  -- the sum of the components along `e i` is the derivative in the direction `i` of the cube
  have hsum : ∑ m, e i m • toBox e R (Pi.single m 1) = (4 * R i)⁻¹ • (Pi.single i 1 : Vec 4) := by
    have h1 : ∑ m, e i m • toBox e R (Pi.single m 1) = toBox e R (e i) := by
      conv_rhs => rw [← GridHit.sum_single (e i)]
      simp only [map_sum, map_smul]
    rw [h1]
    funext l
    rw [toBox_apply, he, Pi.smul_apply, Pi.single_apply]
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  have hdir : (fun s => ∑ m, e i m * GridHit.dir (toBox e R (Pi.single m 1)) cube s) =
      (4 * R i)⁻¹ • GridHit.dir (Pi.single i 1) cube := by
    funext s
    change ∑ m, e i m * fderiv ℝ cube s (toBox e R (Pi.single m 1)) =
      (4 * R i)⁻¹ * fderiv ℝ cube s (Pi.single i 1)
    have h := congrArg (fderiv ℝ cube s) hsum
    simpa only [map_sum, map_smul, smul_eq_mul] using h
  have hdot : vecDot (e i) (coordDeriv L j (GridHit.vgrad (boxCut e R y)) x) =
      (4 * R i)⁻¹ * iteratedFDeriv ℝ k (GridHit.dir (Pi.single i 1) cube) c
        (fun l => T (Pi.single (j l) 1)) := by
    have hcd : ∀ m : Fin 4, ContDiff ℝ k (GridHit.dir (toBox e R (Pi.single m 1)) cube) := fun m =>
      (GridHit.contDiff_dir contDiff_cube _).of_le (mod_cast le_top)
    have h1 : iteratedFDeriv ℝ k
          (fun s => ∑ m, (e i m • GridHit.dir (toBox e R (Pi.single m 1)) cube) s) c =
        ∑ m, e i m • iteratedFDeriv ℝ k (GridHit.dir (toBox e R (Pi.single m 1)) cube) c := by
      refine (congrFun (iteratedFDeriv_sum (u := Finset.univ)
        (f := fun m => e i m • GridHit.dir (toBox e R (Pi.single m 1)) cube) (i := k)
        fun m _ => (hcd m).const_smul (e i m)) c).trans ?_
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun m _ => iteratedFDeriv_const_smul_apply (hcd m).contDiffAt
    have h2 : (fun s => ∑ m, (e i m • GridHit.dir (toBox e R (Pi.single m 1)) cube) s) =
        (4 * R i)⁻¹ • GridHit.dir (Pi.single i 1) cube := hdir
    rw [h2, iteratedFDeriv_const_smul_apply
      ((GridHit.contDiff_dir contDiff_cube _).of_le (mod_cast le_top)).contDiffAt] at h1
    have h3 := congrArg (fun F => F fun l => T (Pi.single (j l) 1)) h1
    simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul] at h3
    rw [h3]
    exact Finset.sum_congr rfl fun m _ => by rw [happ m]
  have hTle : ∀ l, ‖T (Pi.single (j l) 1)‖ ≤ 1 := by
    intro l
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro a
    change ‖toBox e R (L *ᵥ Pi.single (j l) 1) a‖ ≤ 1
    rw [Real.norm_eq_abs, abs_toBox_eq (hR a), div_le_one (mul_pos (by norm_num) (hR a))]
    linarith [hL a (j l), hR a]
  have hbound : |iteratedFDeriv ℝ k (GridHit.dir (Pi.single i 1) cube) c
      (fun l => T (Pi.single (j l) 1))| ≤ M k := by
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul (hM k i c)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => hTle l)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hM0 k)).trans_eq (mul_one _)
  have h4 : 0 < 4 * R i := mul_pos (by norm_num) (hR i)
  rw [hdot, abs_mul, abs_inv, abs_of_pos h4, inv_mul_eq_div]
  exact div_le_div₀ (hM0 k) hbound (hR i) (by linarith [hR i])

end HDHC.ExtE
