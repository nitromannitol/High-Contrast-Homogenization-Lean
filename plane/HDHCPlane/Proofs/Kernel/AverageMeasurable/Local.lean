import Mathlib.MeasureTheory.Function.Floor
import HDHC.Proofs.Foundation.ContrastMinimizers.Quotient
import HDHCPlane.Defs.Local
import HDHCPlane.Statements.Kernel.LocalProjection
import HDHCPlane.Proofs.Kernel.MixMoment
import HDHCPlane.Proofs.Kernel.BumpKernel.Basic
import HDHCPlane.Proofs.Kernel.GaussMixture

/-!
# The local approximants `G(y)`, `F(y)` are jointly measurable

Helpers of `AverageMeasurable.Stmt`: the truncated kernel `K_{r,ϱ}` is continuous, bounded and
supported in a ball; on each cube `P_k` the matrices `G`, `F` are continuous in `y` and measurable
in the field, hence jointly measurable.
-/

open MeasureTheory Set
open scoped Topology

namespace HDHC.Plane.P9

variable {q : Mat 2} {Λ r ϱ : ℝ}

/-! ## The truncated kernel -/

theorem abs_bump_le (h : IsShape q Λ) {s : ℝ} (hs : 0 < s) (x : Vec 2) :
    |bump q s x| ≤ 4 / (Real.pi * s ^ 2 * q.det) := by
  have hd := P7.det_pos' h
  have hc : 0 ≤ 4 / (Real.pi * s ^ 2 * q.det) := by
    have := Real.pi_pos
    positivity
  rw [abs_of_nonneg (P7.bump_nonneg h s x), bump]
  refine mul_le_of_le_one_right hc (pow_le_one₀ (le_max_left _ _) (max_le zero_le_one ?_))
  have : 0 ≤ gaugeSq q x / s ^ 2 := div_nonneg (P7.gaugeSq_nonneg _ _) (sq_nonneg _)
  linarith

theorem measurable_bump_uncurry (q : Mat 2) :
    Measurable fun p : ℝ × Vec 2 => bump q p.1 p.2 := by
  have h : Measurable fun p : ℝ × Vec 2 => gaugeSq q p.2 :=
    (P7.continuous_gaugeSq q).measurable.comp measurable_snd
  unfold bump
  fun_prop

/-- The integrable majorant of `β_s` on `s > 0`. -/
theorem integrable_bumpBound (q : Mat 2) (hr : 0 < r) :
    Integrable (fun s => 4 / (Real.pi * s ^ 2 * q.det)) (mixLaw r) := by
  obtain ⟨C, hC⟩ := GaussMixture.proof.2.2.2
  have h := (hC r hr 2 (by norm_num) (by norm_num)).1.const_mul (4 / (Real.pi * q.det * r ^ 2))
  refine h.congr (ae_of_all _ fun s => ?_)
  dsimp only
  rw [Real.rpow_two]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have := hr.ne'
  field_simp

theorem ae_bound_truncKernel (h : IsShape q Λ) (x : Vec 2) :
    ∀ᵐ s ∂(mixLaw r).restrict (Ioc 0 (ϱ / 4)),
      ‖bump q s x‖ ≤ 4 / (Real.pi * s ^ 2 * q.det) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact abs_bump_le h hs.1 x

theorem continuous_truncKernel (h : IsShape q Λ) (hr : 0 < r) :
    Continuous (truncKernel q r ϱ) := by
  refine continuous_of_dominated
    (fun x => ((measurable_bump_uncurry q).comp measurable_prodMk_right).aestronglyMeasurable)
    (fun x => ae_bound_truncKernel h x) (integrable_bumpBound q hr).restrict
    (ae_of_all _ fun s => (P7.contDiff_bump q s).continuous)

theorem exists_abs_truncKernel_le (h : IsShape q Λ) (hr : 0 < r) :
    ∃ B : ℝ, ∀ x, |truncKernel q r ϱ x| ≤ B :=
  ⟨∫ s in Ioc 0 (ϱ / 4), 4 / (Real.pi * s ^ 2 * q.det) ∂(mixLaw r), fun x =>
    norm_integral_le_of_norm_le (integrable_bumpBound q hr).restrict (ae_bound_truncKernel h x)⟩

theorem truncKernel_eq_zero (h : IsShape q Λ) {x : Vec 2} (hx : Λ * (ϱ / 4) < ‖x‖) :
    truncKernel q r ϱ x = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  refine P7.bump_eq_zero hs.1 ?_
  have h1 := P7.norm_sq_le_gaugeSq h x
  have hΛ : 0 < Λ := zero_lt_one.trans_le (P7.one_le_lambda h)
  have h2 : (Λ * s) ^ 2 ≤ Λ ^ 2 * gaugeSq q x := by
    refine le_trans (pow_le_pow_left₀ (mul_nonneg hΛ.le hs.1.le) ?_ 2) h1
    exact (mul_le_mul_of_nonneg_left hs.2 hΛ.le).trans hx.le
  rw [mul_pow] at h2
  exact le_of_mul_le_mul_left h2 (pow_pos hΛ 2)

/-! ## The sides -/

/-- A power of three in `[72 Λ ϱ, 216 Λ ϱ)`. -/
theorem exists_isLocalSide (h : 0 < 72 * Λ * ϱ) : ∃ T : ℝ, IsLocalSide Λ ϱ T := by
  obtain ⟨n, h1, h2⟩ := exists_mem_Ioc_zpow h (by norm_num : (1 : ℝ) < 3)
  refine ⟨3 ^ (n + 1), ⟨n + 1, rfl⟩, h2, ?_⟩
  rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  linarith

/-! ## Continuity in the point -/

variable {T : ℝ} {k : Fin 2 → ℤ}

/-- The point of the closure of `P_k` that is closest to `y`. -/
noncomputable def clampCell (T : ℝ) (k : Fin 2 → ℤ) (y : Vec 2) : Vec 2 :=
  fun i => max (T * k i - T / 2) (min (y i) (T * k i + T / 2))

theorem continuous_clampCell (T : ℝ) (k : Fin 2 → ℤ) : Continuous (clampCell T k) :=
  continuous_pi fun i => continuous_const.max ((continuous_apply i).min continuous_const)

theorem abs_clampCell_sub_le (hT : 0 ≤ T) (y : Vec 2) (i : Fin 2) :
    |clampCell T k y i - T * k i| ≤ T / 2 := by
  have h1 : clampCell T k y i ≤ T * k i + T / 2 := max_le (by linarith) (min_le_right _ _)
  have h2 : T * k i - T / 2 ≤ clampCell T k y i := le_max_left _ _
  rw [abs_le]
  constructor <;> linarith

theorem abs_nearest_sub_le (hT : 0 < T) (y : Vec 2) (i : Fin 2) :
    |y i - T * nearest T y i| ≤ T / 2 := by
  have h1 := Int.floor_le (y i / T + 1 / 2)
  have h2 := Int.lt_floor_add_one (y i / T + 1 / 2)
  have e : y i = T * (y i / T) := (mul_div_cancel₀ _ hT.ne').symm
  have h3 := mul_le_mul_of_nonneg_left h1 hT.le
  have h4 := mul_le_mul_of_nonneg_left h2.le hT.le
  change |y i - T * (⌊y i / T + 1 / 2⌋ : ℝ)| ≤ T / 2
  rw [abs_le]
  constructor <;> nlinarith

theorem clampCell_nearest (hT : 0 < T) (y : Vec 2) : clampCell T (nearest T y) y = y := by
  funext i
  have h := abs_le.1 (abs_nearest_sub_le hT y i)
  unfold clampCell
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

/-- The set that carries all kernels `K_{r,ϱ}(· - y)` with `y` in the closure of `P_k`. -/
def carrierBox (T : ℝ) (k : Fin 2 → ℤ) (ρ : ℝ) : Set (Vec 2) :=
  univ.pi fun i => Icc (T * k i - (T / 2 + ρ)) (T * k i + (T / 2 + ρ))

theorem isCompact_carrierBox (T : ℝ) (k : Fin 2 → ℤ) (ρ : ℝ) : IsCompact (carrierBox T k ρ) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem carrierBox_subset {ρ : ℝ} (hρ : ρ < T) :
    carrierBox T k ρ ⊆ (localCube T k).toSet := by
  intro x hx i
  have h := hx i (mem_univ i)
  simp only [localCube, Pi.smul_apply, intVec, smul_eq_mul]
  constructor <;> linarith [h.1, h.2]

theorem closedBall_subset_carrierBox {ρ : ℝ} {y : Vec 2} (hy : ∀ i, |y i - T * k i| ≤ T / 2) :
    Metric.closedBall y ρ ⊆ carrierBox T k ρ := by
  intro x hx i _
  have h1 : |x i - y i| ≤ ρ := by
    have h2 : ‖(x - y) i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h2
    exact h2.trans (mem_closedBall_iff_norm.1 hx)
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 (hy i)
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

theorem truncKernel_sub_eq_zero (h : IsShape q Λ) {x y : Vec 2}
    (hx : x ∉ Metric.closedBall y (Λ * (ϱ / 4))) : truncKernel q r ϱ (x - y) = 0 := by
  rw [mem_closedBall_iff_norm, not_le] at hx
  exact truncKernel_eq_zero h hx

/-- `y ↦ ∫ K_{r,ϱ}(x - y) f(x) dx` is continuous on the closure of `P_k`. -/
theorem continuous_integral_truncKernel (h : IsShape q Λ) (hr : 0 < r) (hT : 0 ≤ T)
    {f : Vec 2 → ℝ} (hf : IntegrableOn f (carrierBox T k (Λ * (ϱ / 4)))) :
    Continuous fun y => ∫ x, truncKernel q r ϱ (x - clampCell T k y) * f x := by
  set L := carrierBox T k (Λ * (ϱ / 4)) with hL
  have hLm : MeasurableSet L := (isCompact_carrierBox _ _ _).measurableSet
  have e : (fun y => ∫ x, truncKernel q r ϱ (x - clampCell T k y) * f x) =
      fun y => ∫ x in L, truncKernel q r ϱ (x - clampCell T k y) * f x := by
    funext y
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [truncKernel_sub_eq_zero h fun hb => hx ?_, zero_mul]
    exact closedBall_subset_carrierBox (abs_clampCell_sub_le hT y) hb
  rw [e]
  obtain ⟨B, hB⟩ := exists_abs_truncKernel_le (ϱ := ϱ) h hr
  have hK := continuous_truncKernel (ϱ := ϱ) h hr
  refine continuous_of_dominated (bound := fun x => B * ‖f x‖) (fun y => ?_) (fun y => ?_)
    (hf.norm.const_mul B) (ae_of_all _ fun x => ?_)
  · exact (hK.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · exact (hK.comp (continuous_const.sub (continuous_clampCell T k))).mul continuous_const

/-! ## Integrability of the gradients and fluxes -/

theorem integrableOn_grad {U K : Set (Vec 2)} {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}
    (h : IsH1Loc U u du) (hK : IsCompact K) (hKU : K ⊆ U) (j : Fin 2) :
    IntegrableOn (fun x => du x j) K := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp_memLp'
    (h.gradMemL2 K hK hKU)).integrable one_le_two

theorem integrableOn_flux (a : CoeffSpace 2) {K : Set (Vec 2)} (hK : IsCompact K)
    {g : Vec 2 → Vec 2} (hg : ∀ j, IntegrableOn (fun x => g x j) K) (j : Fin 2) :
    IntegrableOn (fun x => matVecMul (a.field x) (g x) j) K := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec 2)
  obtain ⟨lam, Lam, -, -, hell⟩ := a.2 (max R 1) (lt_max_of_lt_right one_pos)
  have h : ∀ l : Fin 2, IntegrableOn (fun x => a.field x j l * g x l) K := by
    intro l
    refine (hg l).bdd_mul (c := Lam) ?_ ?_
    · exact ((continuous_id.matrix_elem j l).comp_aestronglyMeasurable
        a.1.aestronglyMeasurable).restrict
    · filter_upwards [ae_restrict_of_ae hell, ae_restrict_mem hK.measurableSet] with x hx hxK
      exact IsEllipticMatrix.abs_entry_le
        (hx (Metric.ball_subset_ball (le_max_left _ _) (hR hxK))) j l
  exact integrable_finsetSum _ fun l _ => h l

/-! ## The local pairs and the joint measurability -/

/-- `LocalProjection.Stmt` gives the local pair of the cube `U_k` for all samples at once. -/
theorem exists_localPair (hP : LocalProjection.Stmt) (hT : 0 < T) (k : Fin 2 → ℤ) :
    ∃ u : CoeffSpace 2 → Potential, ∀ a, IsLocalPair T k a (u a) := by
  have hs : 0 < (localCube T k).side := by
    change 0 < 3 * T
    positivity
  have h : ∀ (a : CoeffSpace 2) (i : Fin 2), ∃ (u : Vec 2 → ℝ) (du : Vec 2 → Vec 2),
      IsLocalProjection (localCube T k).toSet a (fun x => x i - T * k i) u du := by
    intro a i
    obtain ⟨u, du, h⟩ := (hP (localCube T k) hs (Pi.single i 1) (-(T * k i))).1 a
    refine ⟨u, du, ?_⟩
    convert h using 2 with x
    simp [vecDot, Pi.single_apply, sub_eq_add_neg]
  choose u du h using h
  exact ⟨fun a => ⟨u a, du a⟩, fun a i => h a i⟩

/-- For each `y` the integrals of `localG` and `localF` are measurable in the field. -/
theorem measurable_local (hP : LocalProjection.Stmt) (hT : 0 < T) {u : CoeffSpace 2 → Potential}
    (hu : ∀ a, IsLocalPair T k a (u a)) {κ : Vec 2 → ℝ} (hκ : Measurable κ)
    (hB : ∃ B : ℝ, ∀ x, |κ x| ≤ B) {K : Set (Vec 2)} (hKc : IsCompact K)
    (hKs : K ⊆ (localCube T k).toSet) (h0 : ∀ x, x ∉ K → κ x = 0) (j i : Fin 2) :
    Measurable (fun a => ∫ x, κ x * (u a).grad i x j) ∧
      Measurable fun a : CoeffSpace 2 => ∫ x, κ x * matVecMul (a.field x) ((u a).grad i x) j := by
  have hs : 0 < (localCube T k).side := by
    change 0 < 3 * T
    positivity
  have h := (hP (localCube T k) hs (Pi.single i 1) (-(T * k i))).2 (fun a => (u a).val i)
    (fun a => (u a).grad i) (fun a => ?_) κ K hκ hB hKc hKs h0 j
  · exact ⟨h.1.mono (coeffSigma_le _) le_rfl, h.2.mono (coeffSigma_le _) le_rfl⟩
  · convert hu a i using 2 with x
    simp [vecDot, Pi.single_apply, sub_eq_add_neg]

theorem measurable_nearest (T : ℝ) : Measurable (nearest (d := 2) T) :=
  measurable_pi_iff.2 fun i => by
    have h : Measurable fun y : Vec 2 => y i / T + 1 / 2 :=
      ((measurable_pi_apply (X := fun _ : Fin 2 => ℝ) i).div_const T).add_const _
    exact h.floor

/-- Gluing over the cubes `P_k`: a family that is continuous in `y` and measurable in `a`, one for
each `k`, taken at `k = nearest T y`, is jointly measurable. -/
theorem measurable_glue (T : ℝ) {F : (Fin 2 → ℤ) → Vec 2 → CoeffSpace 2 → ℝ}
    (hc : ∀ k a, Continuous fun y => F k y a) (hm : ∀ k y, Measurable (F k y)) :
    Measurable fun z : Vec 2 × CoeffSpace 2 => F (nearest T z.1) z.1 z.2 := by
  have h : Measurable fun p : (Fin 2 → ℤ) × (Vec 2 × CoeffSpace 2) => F p.1 p.2.1 p.2.2 := by
    refine measurable_from_prod_countable_right fun k => ?_
    exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := F k) (hc k)
      fun y => (hm k y).stronglyMeasurable).measurable
  exact h.comp (((measurable_nearest T).comp measurable_fst).prodMk measurable_id)

/-- **The local approximants are jointly measurable**: there are jointly measurable functions that
are `G(y)` and `F(y)` for local pairs of the cube `U_k`, `y ∈ P_k`. -/
theorem exists_measurable_local (hP : LocalProjection.Stmt) (h : IsShape q Λ) (hr : 0 < r)
    (hT : 0 < T) (hsmall : Λ * (ϱ / 4) < T) (j i : Fin 2) :
    ∃ (u : (Fin 2 → ℤ) → CoeffSpace 2 → Potential) (G F : Vec 2 × CoeffSpace 2 → ℝ),
      (∀ k a, IsLocalPair T k a (u k a)) ∧ Measurable G ∧ Measurable F ∧
      ∀ y a, G (y, a) = localG q r ϱ (u (nearest T y) a) y j i ∧
        F (y, a) = localF a.field q r ϱ (u (nearest T y) a) y j i := by
  choose u hu using fun k => exists_localPair hP hT k
  have hK := continuous_truncKernel (ϱ := ϱ) h hr
  have hint : ∀ (k : Fin 2 → ℤ) (a : CoeffSpace 2),
      (∀ l, IntegrableOn (fun x => (u k a).grad i x l) (carrierBox T k (Λ * (ϱ / 4)))) := by
    intro k a l
    exact integrableOn_grad (hu k a i).isH1Loc (isCompact_carrierBox _ _ _)
      (carrierBox_subset hsmall) l
  have hmeas : ∀ (k : Fin 2 → ℤ) (y : Vec 2),
      Measurable (fun a => ∫ x, truncKernel q r ϱ (x - clampCell T k y) * (u k a).grad i x j) ∧
      Measurable fun a : CoeffSpace 2 => ∫ x, truncKernel q r ϱ (x - clampCell T k y) *
        matVecMul (a.field x) ((u k a).grad i x) j := by
    intro k y
    obtain ⟨B, hB⟩ := exists_abs_truncKernel_le (ϱ := ϱ) h hr
    refine measurable_local hP hT (hu k)
      (hK.comp (continuous_id.sub continuous_const)).measurable ⟨B, fun x => hB _⟩
      (isCompact_closedBall (clampCell T k y) (Λ * (ϱ / 4))) ?_
      (fun x hx => truncKernel_sub_eq_zero h hx) j i
    exact (closedBall_subset_carrierBox (abs_clampCell_sub_le hT.le y)).trans
      (carrierBox_subset hsmall)
  refine ⟨u, fun z => ∫ x, truncKernel q r ϱ (x - clampCell T (nearest T z.1) z.1) *
      (u (nearest T z.1) z.2).grad i x j,
    fun z => ∫ x, truncKernel q r ϱ (x - clampCell T (nearest T z.1) z.1) *
      matVecMul (z.2.field x) ((u (nearest T z.1) z.2).grad i x) j, hu, ?_, ?_, fun y a => ?_⟩
  · exact measurable_glue T
      (F := fun k y a => ∫ x, truncKernel q r ϱ (x - clampCell T k y) * (u k a).grad i x j)
      (fun k a => continuous_integral_truncKernel h hr hT.le (hint k a j))
      fun k y => (hmeas k y).1
  · exact measurable_glue T
      (F := fun k y a => ∫ x, truncKernel q r ϱ (x - clampCell T k y) *
        matVecMul (a.field x) ((u k a).grad i x) j)
      (fun k a => continuous_integral_truncKernel h hr hT.le
        (integrableOn_flux a (isCompact_carrierBox _ _ _) (hint k a) j))
      fun k y => (hmeas k y).2
  · simp only [clampCell_nearest hT]
    exact ⟨rfl, rfl⟩

end HDHC.Plane.P9
