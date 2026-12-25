import HDHCPlane.Statements.Kernel.AverageMeasurable
import HDHCPlane.Statements.Kernel.Localization
import HDHCPlane.Proofs.Kernel.AverageMeasurable.Local
import HDHCPlane.Proofs.Kernel.AverageMeasurable.Norms
import HDHCPlane.Proofs.Kernel.LocalProjection
import HDHCPlane.Proofs.Kernel.ApproxIdentity
import HDHCPlane.Proofs.Kernel.HeatPotential
import HDHCPlane.Proofs.Kernel.AverageMeasurable.Polynomial

/-!
# Lemma `l:avgmeas`: measurability of the averages

Target: `AverageMeasurable.Stmt`, node S20. It takes `Growth.Stmt` and `Localization.Stmt` as
hypotheses; `LocalProjection` and `HeatPotential` are proved.

`V_r(y)` and `W_r(y)` are the limits, as `ϱ → ∞`, of the local matrices `G(y) - I` and
`F(y) - s̄`, which are jointly measurable. Differences of `f * g_t` are line integrals of these,
and the norms of `f - f * g_t` and `f - ⨍ f` are limits of norms of such differences.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace HDHC.Plane

namespace P9

theorem abs_entry_le_opNorm (M : Mat 2) (i j : Fin 2) : |M i j| ≤ opNorm M := by
  set T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) M with hT
  set ei : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1 with hei
  set ej : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j 1 with hej
  have h : (T ej) i = M i j := by
    simp [hT, hej, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_single]
  have h1 : ‖(T ej) i‖ ≤ ‖T ej‖ := PiLp.norm_apply_le (T ej) i
  have h2 : ‖T ej‖ ≤ opNorm M * ‖ej‖ := T.le_opNorm ej
  rw [h, Real.norm_eq_abs] at h1
  rw [hej, PiLp.norm_single, norm_one, mul_one] at h2
  exact h1.trans h2

theorem opNorm_nonneg' (M : Mat 2) : 0 ≤ opNorm M := norm_nonneg _

/-- The elementary limit behind `G(y) → I + V_r(y)`. -/
theorem tendsto_of_localization {G : ℕ → Mat 2} {Ξ : ℕ → Mat 2} {A : Mat 2} {δ ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, opNorm (G n - A * (1 - Ξ n)) ≤ ε n ∧ opNorm (Ξ n) ≤ δ n) (i j : Fin 2) :
    Tendsto (fun n => G n i j) atTop (𝓝 (A i j)) := by
  have lim : Tendsto (fun n => ε n + opNorm A * δ n) atTop (𝓝 0) := by
    simpa using hε.add (hδ.const_mul (opNorm A))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [h] with n hn
  have e : G n i j - A i j = (G n - A * (1 - Ξ n)) i j - (A * Ξ n) i j := by
    rw [mul_sub, mul_one]
    simp only [Matrix.sub_apply]
    ring
  rw [Real.norm_eq_abs, e]
  refine (abs_sub _ _).trans (add_le_add ((abs_entry_le_opNorm _ _ _).trans hn.1) ?_)
  exact (abs_entry_le_opNorm _ _ _).trans ((F4.opNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left hn.2 (opNorm_nonneg' _)))

/-! ## The oscillation on the cubes `U_k` -/

theorem localCube_subset_ellipse {q : Mat 2} {Λ T : ℝ} (h : IsShape q Λ) (hT : 0 < T)
    (y : Vec 2) : (localCube T (nearest T y)).toSet ⊆ ellipse q y (3 * T) := by
  intro x hx
  have h1 : ∀ i, |x i - y i| ≤ 2 * T := by
    intro i
    have h2 := hx i
    have h3 := abs_le.1 (abs_nearest_sub_le hT y i)
    simp only [localCube, Pi.smul_apply, intVec, smul_eq_mul] at h2
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  change gaugeSq q (x - y) < (3 * T) ^ 2
  refine (P7.gaugeSq_le h _).trans_lt ?_
  rw [P7.vecNormSq_two]
  have h4 : ∀ i, (x - y) i ^ 2 ≤ (2 * T) ^ 2 := by
    intro i
    rw [Pi.sub_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
  nlinarith [h4 0, h4 1]

theorem toReal_volume_cube (Q : Cube 2) (hQ : 0 ≤ Q.side) :
    (volume Q.toSet).toReal = Q.side ^ 2 := by
  have e : Q.toSet = univ.pi fun i => Ioo (Q.center i - Q.side / 2) (Q.center i + Q.side / 2) := by
    ext x
    simp [Cube.toSet]
  rw [e, Real.volume_pi_Ioo_toReal fun i => by linarith, Fin.prod_univ_two]
  ring

/-- `ω(y) → 0` as the side tends to infinity, by (D7). -/
theorem tendsto_localOsc {q : Mat 2} {Λ : ℝ} (h : IsShape q Λ) (φ : Potential)
    (hφ : ∀ i, IsH1Loc univ (φ.val i) (φ.grad i)) (y : Vec 2)
    (hsub : ∀ e : Vec 2, Tendsto (fun r : ℝ => r⁻¹ * oscNorm (ellipse q y r) (φ.valAt e))
      atTop (𝓝 0))
    {T : ℕ → ℝ} (hT : ∀ n, 0 < T n) (hlim : Tendsto T atTop atTop) :
    Tendsto (fun n => localOsc (T n) φ y) atTop (𝓝 0) := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans (P7.one_le_lambda h)
  have key : ∀ i : Fin 2, Tendsto
      (fun n => (T n)⁻¹ * oscNorm (localCube (T n) (nearest (T n) y)).toSet (φ.val i))
      atTop (𝓝 0) := by
    intro i
    have hval : φ.valAt (Pi.single i 1) = φ.val i := by
      funext x
      simp [Potential.valAt, Pi.single_apply]
    have h3 : Tendsto (fun n => 3 * T n) atTop atTop := hlim.const_mul_atTop three_pos
    have h4 := ((hsub (Pi.single i 1)).comp h3).const_mul (6 * Λ)
    rw [mul_zero, hval] at h4
    refine squeeze_zero (fun n => mul_nonneg (inv_nonneg.2 (hT n).le) (Real.sqrt_nonneg _))
      (fun n => ?_) h4
    have hsubset := localCube_subset_ellipse h (hT n) y
    have h3T : 0 ≤ 3 * T n := by linarith [hT n]
    have hfin := (ellipse_volume_lt_top h y (3 * T n)).ne
    have hbd : Bornology.IsBounded (ellipse q y (3 * T n)) :=
      P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape h) y _
    have hmem : MemLp (φ.val i) 2 (volume.restrict (ellipse q y (3 * T n))) :=
      memLp_of_compacts hbd fun K hK => (hφ i).memL2 K hK (subset_univ _)
    have hvol : (volume (ellipse q y (3 * T n))).toReal ≤
        (2 * Λ) ^ 2 * (volume (localCube (T n) (nearest (T n) y)).toSet).toReal := by
      rw [toReal_volume_cube _ h3T]
      refine (measureReal_ellipse_le h hΛ h3T y).trans (le_of_eq ?_)
      change (2 * Λ * (3 * T n)) ^ 2 = (2 * Λ) ^ 2 * (3 * T n) ^ 2
      ring
    have h5 := oscNorm_le_of_subset hsubset hfin hmem (by positivity) hvol
    refine (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 (hT n).le)).trans (le_of_eq ?_)
    have := (hT n).ne'
    simp only [Function.comp]
    field_simp
    ring
  have := (key 0).max (key 1)
  rwa [max_self] at this

/-! ## `V_r` and `W_r` -/

variable {c : Consts} {M : ENNReal → ℝ} {Λ : ℝ} {P : Measure (CoeffSpace 2)} {D : HomData}

/-- `V_r(y)` and `W_r(y)`, set to zero off `Ω₀`, are jointly measurable. -/
theorem measurable_heatGrad (hLoc : Localization.Stmt)
    (hc : c.IsValid) (h : IsHomLaw c M Λ P D) (hΛ : 1 ≤ Λ) (hq : IsShape D.q Λ) {r : ℝ}
    (hr : 0 < r) (j i : Fin 2) :
    Measurable (fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.V r z.1 a j i) z.2) ∧
      Measurable fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.W r z.1 a j i) z.2 := by
  obtain ⟨C₁, m₁, m, hC₁, hL⟩ := hLoc c hc
  obtain ⟨C, hC, hL⟩ := hL 1 le_rfl
  set ϱ : ℕ → ℝ := fun n => n + 2 with hϱdef
  have hϱ2 : ∀ n, 2 ≤ ϱ n := fun n => le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hϱ0 : ∀ n, 0 < ϱ n := fun n => two_pos.trans_le (hϱ2 n)
  have hϱlim : Tendsto ϱ atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hside : ∀ n, ∃ T : ℝ, IsLocalSide Λ (ϱ n) T := fun n => by
    refine exists_isLocalSide ?_
    have := hϱ0 n
    positivity
  choose T hT using hside
  have hTle : ∀ n, 72 * ϱ n ≤ T n := by
    intro n
    refine le_trans ?_ (hT n).2.1
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hΛ) (hϱ0 n).le
  have hT0 : ∀ n, 0 < T n := fun n => by linarith [hTle n, hϱ0 n]
  have hTlim : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hTle n, hϱ0 n]) hϱlim
  have hsmall : ∀ n, Λ * (ϱ n / 4) < T n := by
    intro n
    refine lt_of_lt_of_le ?_ (hT n).2.1
    have := mul_pos (zero_lt_one.trans_le hΛ) (hϱ0 n)
    linarith
  choose u G F hu hG hF hGF using fun n =>
    exists_measurable_local LocalProjection.proof hq hr (hT0 n) (hsmall n) j i
  have hΩ : MeasurableSet (Prod.snd ⁻¹' D.Ω : Set (Vec 2 × CoeffSpace 2)) :=
    measurable_snd h.measurableSet
  have lim : ∀ (y : Vec 2) (a : CoeffSpace 2), a ∈ D.Ω →
      Tendsto (fun n => G n (y, a)) atTop (𝓝 ((1 : Mat 2) j i + D.V r y a j i)) ∧
      Tendsto (fun n => F n (y, a)) atTop (𝓝 (D.sbar j i + D.W r y a j i)) := by
    intro y a ha
    have hs := h.isHomSample a ha
    set X : ℝ := D.X (translateCoeff (nearest 1 y) a) with hX
    set R : ℝ := max r X with hR
    set ω : ℕ → ℝ := fun n => localOsc (T n) (D.phi a) y with hω
    have hωlim : Tendsto ω atTop (𝓝 0) :=
      tendsto_localOsc hq (D.phi a) hs.isH1Loc y (hs.sublinear y) hT0 hTlim
    set δ : ℕ → ℝ := fun n => C * Λ ^ m * ω n with hδ
    set ε : ℕ → ℝ := fun n => C * Λ ^ m *
      ((R / r) ^ 2 * (R / ϱ n) ^ (99 / 100 : ℝ) * ω n + (1 + ω n) * (r / ϱ n) ^ 1) with hε
    have hδlim : Tendsto δ atTop (𝓝 0) := by
      simpa only [mul_zero] using hωlim.const_mul (C * Λ ^ m)
    have hεlim : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (R / ϱ n) ^ (99 / 100 : ℝ)) atTop (𝓝 0) := by
        have := (hϱlim.const_div_atTop R).rpow_const (p := (99 / 100 : ℝ))
          (Or.inr (by norm_num))
        rwa [Real.zero_rpow (by norm_num)] at this
      have h2 : Tendsto (fun n => (r / ϱ n) ^ 1) atTop (𝓝 0) := by
        simpa only [pow_one] using hϱlim.const_div_atTop r
      have := (((h1.const_mul ((R / r) ^ 2)).mul hωlim).add
        ((hωlim.const_add 1).mul h2)).const_mul (C * Λ ^ m)
      simpa only [mul_zero, add_zero, zero_mul] using this
    have hev : ∀ᶠ n in atTop, ∃ Ξ : Mat 2, opNorm Ξ ≤ δ n ∧
        opNorm (localG D.q r (ϱ n) (u n (nearest (T n) y) a) y -
          (1 + D.V r y a) * (1 - Ξ)) ≤ ε n ∧
        opNorm (localF a.field D.q r (ϱ n) (u n (nearest (T n) y) a) y -
          (D.sbar + D.W r y a) * (1 - Ξ)) ≤ ε n := by
      filter_upwards [hϱlim.eventually_ge_atTop (C₁ * Λ ^ m₁ * R)] with n hn
      obtain ⟨Ξ, h1, h2⟩ := hL Λ D.sbar a (D.phi a) (D.sig a) _ _ hs y r (ϱ n) (T n)
        (u n (nearest (T n) y) a) hr (hϱ2 n) hn (hT n) (hu n _ a)
      exact ⟨Ξ, h1, (le_add_of_nonneg_right (opNorm_nonneg' _)).trans h2,
        (le_add_of_nonneg_left (opNorm_nonneg' _)).trans h2⟩
    obtain ⟨Ξ, hΞ⟩ := hev.choice
    constructor
    · have := tendsto_of_localization
        (G := fun n => localG D.q r (ϱ n) (u n (nearest (T n) y) a) y) (Ξ := Ξ)
        (A := 1 + D.V r y a) hεlim hδlim (hΞ.mono fun n hn => ⟨hn.2.1, hn.1⟩) j i
      rw [Matrix.add_apply] at this
      exact this.congr fun n => (hGF n y a).1.symm
    · have := tendsto_of_localization
        (G := fun n => localF a.field D.q r (ϱ n) (u n (nearest (T n) y) a) y) (Ξ := Ξ)
        (A := D.sbar + D.W r y a) hεlim hδlim (hΞ.mono fun n hn => ⟨hn.2.2, hn.1⟩) j i
      rw [Matrix.add_apply] at this
      exact this.congr fun n => (hGF n y a).2.symm
  constructor
  · refine measurable_of_tendsto_metrizable
      (f := fun n => (Prod.snd ⁻¹' D.Ω).indicator fun z => G n z - (1 : Mat 2) j i)
      (fun n => ((hG n).sub_const _).indicator hΩ) (tendsto_pi_nhds.2 fun z => ?_)
    obtain ⟨y, a⟩ := z
    by_cases ha : a ∈ D.Ω
    · simp only [indicator_of_mem (show (y, a) ∈ Prod.snd ⁻¹' D.Ω from ha),
        indicator_of_mem ha]
      simpa only [add_sub_cancel_left] using ((lim y a ha).1.sub_const ((1 : Mat 2) j i))
    · simp only [indicator_of_notMem (show (y, a) ∉ Prod.snd ⁻¹' D.Ω from ha),
        indicator_of_notMem ha]
      exact tendsto_const_nhds
  · refine measurable_of_tendsto_metrizable
      (f := fun n => (Prod.snd ⁻¹' D.Ω).indicator fun z => F n z - D.sbar j i)
      (fun n => ((hF n).sub_const _).indicator hΩ) (tendsto_pi_nhds.2 fun z => ?_)
    obtain ⟨y, a⟩ := z
    by_cases ha : a ∈ D.Ω
    · simp only [indicator_of_mem (show (y, a) ∈ Prod.snd ⁻¹' D.Ω from ha),
        indicator_of_mem ha]
      simpa only [add_sub_cancel_left] using ((lim y a ha).2.sub_const (D.sbar j i))
    · simp only [indicator_of_notMem (show (y, a) ∉ Prod.snd ⁻¹' D.Ω from ha),
        indicator_of_notMem ha]
      exact tendsto_const_nhds

/-! ## Differences of `f * g_t` -/

/-- `u(x) - u(0) = ∫_0^1 x · ∇u(λ x) dλ` for `u = f_e * g_t`. -/
theorem heat_sub_heat_zero {q : Mat 2} {Λ t : ℝ} {f : Potential} (h : IsShape q Λ)
    (hf : HasGrowth q f) (ht : 0 < t) (e x : Vec 2) :
    heat q t (f.valAt e) x - heat q t (f.valAt e) 0 =
      ∫ l in Ioc (0 : ℝ) 1, ∑ i, e i * ∑ j, heatGrad q √t f (l • x) j i * x j := by
  have key : ∀ i : Fin 2, ∀ l : ℝ, HasDerivAt (fun l => heat q t (f.val i) (l • x))
      (∑ j, heatGrad q √t f (l • x) j i * x j) l := by
    intro i l
    have hm := P7.moderate_val h hf i
    have h1 := (P7.hasFDerivAt_heat h hm ht (l • x)).differentiableAt.hasFDerivAt
    have h2 := h1.comp_hasDerivAt l ((hasDerivAt_id l).smul_const x)
    rw [one_smul] at h2
    refine h2.congr_deriv ?_
    have hx : x = ∑ j, x j • (Pi.single j 1 : Vec 2) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => enter [2]; rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 := (HeatPotential.proof Λ q f h hf i).2.2.2.1 _ (Real.sqrt_pos.2 ht) (l • x) j
    rw [Real.sq_sqrt ht.le] at h3
    rw [map_smul, smul_eq_mul, mul_comm, ← h3]
    rfl
  have hcont : ∀ i j : Fin 2, Continuous fun l : ℝ => heatGrad q √t f (l • x) j i := by
    intro i j
    have hm := P7.moderate_val h hf i
    have e1 : (fun y => heatGrad q √t f y j i) =
        fun y => grad (heat q t (f.val i)) y j := by
      funext y
      have h3 := (HeatPotential.proof Λ q f h hf i).2.2.2.1 _ (Real.sqrt_pos.2 ht) y j
      rw [Real.sq_sqrt ht.le] at h3
      exact h3.symm
    have h4 : ContDiff ℝ (⊤ : ℕ∞) (heat q t (f.val i)) := by
      have h5 := P7.contDiffOn_heat h hm
      refine contDiffOn_univ.1 ?_
      exact h5.comp (contDiff_prodMk_right t).contDiffOn fun y _ => ⟨ht, mem_univ _⟩
    have h6 : Continuous fun y => grad (heat q t (f.val i)) y j :=
      (h4.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [← e1] at h6
    exact h6.comp (continuous_id.smul continuous_const)
  have hi : ∀ i : Fin 2, Continuous fun l : ℝ => ∑ j, heatGrad q √t f (l • x) j i * x j :=
    fun i => continuous_finsetSum _ fun j _ => (hcont i j).mul continuous_const
  have hfund : ∀ i : Fin 2, ∫ l in (0 : ℝ)..1, ∑ j, heatGrad q √t f (l • x) j i * x j =
      heat q t (f.val i) x - heat q t (f.val i) 0 := by
    intro i
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _ => key i l)
      ((hi i).intervalIntegrable _ _), one_smul, zero_smul]
  have hi' : ∀ i : Fin 2,
      Continuous fun l : ℝ => e i * ∑ j, heatGrad q √t f (l • x) j i * x j :=
    fun i => continuous_const.mul (hi i)
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_finsetSum
    fun i _ => (hi' i).intervalIntegrable _ _,
    P7.heat_valAt h hf ht, P7.heat_valAt h hf ht, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, hfund i, mul_sub]

/-- The differences `(f_e * g_t)(x) - (f_e * g_t)(0)`, set to zero off `Ω`, are jointly
measurable if the gradients of `f * g_t` are. -/
theorem measurable_heat_diff {q : Mat 2} {Λ t : ℝ} {Ω : Set (CoeffSpace 2)}
    {f : CoeffSpace 2 → Potential} (h : IsShape q Λ) (hf : ∀ a ∈ Ω, HasGrowth q (f a))
    (ht : 0 < t) (e : Vec 2)
    (hm : ∀ j i : Fin 2, Measurable fun z : Vec 2 × CoeffSpace 2 =>
      Ω.indicator (fun a => heatGrad q √t (f a) z.1 j i) z.2) :
    Measurable fun z : Vec 2 × CoeffSpace 2 =>
      Ω.indicator (fun a => heat q t ((f a).valAt e) z.1 - heat q t ((f a).valAt e) 0) z.2 := by
  set Φ : (Vec 2 × CoeffSpace 2) × ℝ → ℝ := fun p => ∑ i, e i * ∑ j,
    Ω.indicator (fun a => heatGrad q √t (f a) (p.2 • p.1.1) j i) p.1.2 * p.1.1 j with hΦ
  have hΦm : Measurable Φ := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    refine (Finset.measurable_fun_sum _ fun j _ => ?_).const_mul _
    have h1 : Measurable fun p : (Vec 2 × CoeffSpace 2) × ℝ => (p.2 • p.1.1, p.1.2) :=
      (measurable_snd.smul (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)
    exact ((hm j i).comp h1).mul
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
  have h2 := (hΦm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  convert h2 using 1
  funext z
  by_cases ha : z.2 ∈ Ω
  · rw [indicator_of_mem ha, heat_sub_heat_zero h (hf _ ha) ht]
    refine integral_congr_ae (ae_of_all _ fun l => ?_)
    simp only [hΦ, indicator_of_mem ha]
  · simp [hΦ, indicator_of_notMem ha]

/-! ## The norms -/

/-- The norms of the statement, for one family of potentials whose differences
`(f_e * g_t)(x) - (f_e * g_t)(0)` are jointly measurable. -/
theorem measurable_norms {q : Mat 2} {Λ : ℝ} {Ω : Set (CoeffSpace 2)}
    {f : CoeffSpace 2 → Potential} (h : IsShape q Λ) (hf : ∀ a ∈ Ω, HasGrowth q (f a))
    (e : Vec 2)
    (hm : ∀ t : ℝ, 0 < t → Measurable fun z : Vec 2 × CoeffSpace 2 =>
      Ω.indicator (fun a => heat q t ((f a).valAt e) z.1 - heat q t ((f a).valAt e) 0) z.2)
    {E : Set (Vec 2)} (hE : Bornology.IsBounded E) :
    Measurable (Ω.indicator fun a => oscNorm E ((f a).valAt e)) ∧
      ∀ t : ℝ, 0 < t → Measurable (Ω.indicator fun a =>
        intNorm E fun x => (f a).valAt e x - heat q t ((f a).valAt e) x) := by
  have hfin : volume E ≠ ⊤ := hE.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  set τ : ℕ → ℝ := fun n => 1 / (n + 1) with hτ
  have hτ0 : ∀ n, 0 < τ n := fun n => Nat.one_div_pos_of_nat
  have hτlim : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hτ0⟩
  set H : ℕ → Vec 2 × CoeffSpace 2 → ℝ := fun n z => Ω.indicator
    (fun a => heat q (τ n) ((f a).valAt e) z.1 - heat q (τ n) ((f a).valAt e) 0) z.2 with hH
  have hHm : ∀ n, Measurable (H n) := fun n => hm _ (hτ0 n)
  have hfa : ∀ a ∈ Ω, MemLp ((f a).valAt e) 2 (volume.restrict E) := fun a ha =>
    memLp_of_compacts hE (P7.memLp_valAt (hf a ha) e)
  have hheat : ∀ a ∈ Ω, ∀ t : ℝ, 0 < t →
      MemLp (heat q t ((f a).valAt e)) 2 (volume.restrict E) := fun a ha t ht =>
    P7.memLp_heat_restrict h (P7.moderate_valAt h (hf a ha) e) ht hE
  have happ : ∀ a ∈ Ω, Tendsto (fun n => intNorm E fun x =>
      heat q (τ n) ((f a).valAt e) x - (f a).valAt e x) atTop (𝓝 0) := by
    intro a ha
    refine ((P7.tendsto_intNorm_valAt_sub_heat h (hf a ha) e hE).comp hτlim).congr fun n => ?_
    exact intNorm_sub_comm _ _
  constructor
  · refine measurable_of_tendsto_metrizable
      (f := fun n a => oscNorm E fun x => H n (x, a))
      (fun n => measurable_oscNorm (hHm n) E) (tendsto_pi_nhds.2 fun a => ?_)
    by_cases ha : a ∈ Ω
    · rw [indicator_of_mem ha]
      have e1 : ∀ n, (oscNorm E fun x => H n (x, a)) =
          oscNorm E (heat q (τ n) ((f a).valAt e)) := by
        intro n
        simp only [hH, indicator_of_mem ha]
        exact oscNorm_sub_const hfin (hheat a ha _ (hτ0 n)) _
      simp only [e1]
      exact tendsto_oscNorm hfin (fun n => hheat a ha _ (hτ0 n)) (hfa a ha) (happ a ha)
    · have e1 : ∀ n, (oscNorm E fun x => H n (x, a)) = 0 := by
        intro n
        simp [hH, indicator_of_notMem ha, oscNorm, l2Norm, volumeAverage]
      simp only [e1, indicator_of_notMem ha]
      exact tendsto_const_nhds
  intro t ht
  set Dn : ℕ → Vec 2 × CoeffSpace 2 → ℝ := fun n z =>
    ∫ w, gauss q (t - τ n) (z.1 - w) * (H n z - H n (w, z.2)) with hDn
  have hDm : ∀ n, Measurable (Dn n) := by
    intro n
    have h1 : Measurable fun p : (Vec 2 × CoeffSpace 2) × Vec 2 =>
        gauss q (t - τ n) (p.1.1 - p.2) * (H n p.1 - H n (p.2, p.1.2)) := by
      refine ((P7.continuous_gauss q _).measurable.comp
        ((measurable_fst.comp measurable_fst).sub measurable_snd)).mul ?_
      exact ((hHm n).comp measurable_fst).sub
        ((hHm n).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine measurable_of_tendsto_metrizable
    (f := fun n a => intNorm E fun x => Dn n (x, a))
    (fun n => measurable_intNorm (hDm n) E) (tendsto_pi_nhds.2 fun a => ?_)
  by_cases ha : a ∈ Ω
  · rw [indicator_of_mem ha]
    have hmod := P7.moderate_valAt h (hf a ha) e
    have hev : ∀ᶠ n in atTop, τ n < t :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const ht
    have e1 : ∀ᶠ n in atTop, (intNorm E fun x => Dn n (x, a)) =
        intNorm E fun x => heat q (τ n) ((f a).valAt e) x - heat q t ((f a).valAt e) x := by
      filter_upwards [hev] with n hn
      congr 1
      funext x
      have hs : 0 < t - τ n := sub_pos.2 hn
      set F := heat q (τ n) ((f a).valAt e) with hF
      have hsg := P7.heat_semigroup h hmod (hτ0 n) hs x
      have hsum : τ n + (t - τ n) = t := by ring
      rw [hsum] at hsg
      have e2 : ∀ w, H n (x, a) - H n (w, a) = F x - F w := by
        intro w
        simp only [hH, indicator_of_mem ha, ← hF]
        ring
      have hg : Integrable fun w => gauss q (t - τ n) (x - w) :=
        (P7.integrable_gauss h hs).comp_sub_left x
      have hg1 : ∫ w, gauss q (t - τ n) (x - w) = 1 := by
        rw [integral_sub_left_eq_self (fun w => gauss q (t - τ n) w) volume x]
        exact P7.integral_gauss h hs
      simp only [hDn]
      simp only [e2, mul_sub]
      rw [integral_sub (hg.mul_const _) hsg.1, integral_mul_const, hg1, one_mul, hsg.2]
      rfl
    have lim : Tendsto (fun n => intNorm E fun x =>
        heat q (τ n) ((f a).valAt e) x - heat q t ((f a).valAt e) x) atTop
        (𝓝 (intNorm E fun x => (f a).valAt e x - heat q t ((f a).valAt e) x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (happ a ha)
      have h1 := hheat a ha _ (hτ0 n)
      have h2 := hheat a ha t ht
      have h3 := hfa a ha
      rw [Real.norm_eq_abs]
      refine (abs_intNorm_sub_le
        (f := fun x => heat q (τ n) ((f a).valAt e) x - heat q t ((f a).valAt e) x)
        (g := fun x => (f a).valAt e x - heat q t ((f a).valAt e) x)
        (h1.sub h2) (h3.sub h2)).trans (le_of_eq ?_)
      congr 1
      funext x
      ring
    exact lim.congr' (e1.mono fun n hn => hn.symm)
  · have e1 : ∀ n, (intNorm E fun x => Dn n (x, a)) = 0 := by
      intro n
      simp [hDn, hH, indicator_of_notMem ha, intNorm]
    simp only [e1, indicator_of_notMem ha]
    exact tendsto_const_nhds

end P9

open P9 in
/-- S20, `l:avgmeas`, from `Growth` and `Localization`. -/
theorem AverageMeasurable.proof_of (hG : Growth.Stmt) (hLoc : Localization.Stmt) :
    AverageMeasurable.Stmt := by
  intro c M Λ P D hc h
  have := h.isProbabilityMeasure
  obtain ⟨a₀, ha₀⟩ := h.ae_mem.exists
  have h₀ := (h.isHomSample a₀ ha₀).isHomMatrix
  have hΛ : 1 ≤ Λ := h₀.one_le
  have hq : IsShape D.q Λ := h₀.isShape
  have hVW : ∀ r : ℝ, 0 < r → ∀ j i : Fin 2,
      Measurable (fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.V r z.1 a j i) z.2) ∧
      Measurable fun z : Vec 2 × CoeffSpace 2 => D.Ω.indicator (fun a => D.W r z.1 a j i) z.2 :=
    fun r hr j i => measurable_heatGrad hLoc hc h hΛ hq hr j i
  refine ⟨hVW, fun f hf e => ?_⟩
  have hgr : ∀ a ∈ D.Ω, HasGrowth D.q (f a) := by
    intro a ha
    have := hasGrowth_of_growth hG hc (h.isHomSample a ha)
    rcases hf with rfl | rfl
    · exact this.1
    · exact this.2
  have hgrad : ∀ r : ℝ, 0 < r → ∀ j i : Fin 2, Measurable fun z : Vec 2 × CoeffSpace 2 =>
      D.Ω.indicator (fun a => heatGrad D.q r (f a) z.1 j i) z.2 := by
    intro r hr j i
    rcases hf with rfl | rfl
    · exact (hVW r hr j i).1
    · have h0 : ∀ (y : Vec 2) (a : CoeffSpace 2),
          heatGrad D.q r (D.sig a) y 0 i = D.W r y a 1 i ∧
          heatGrad D.q r (D.sig a) y 1 i = -D.W r y a 0 i := by
        intro y a
        simp [HomData.W, rot, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases j
      · have e1 : (fun z : Vec 2 × CoeffSpace 2 =>
            D.Ω.indicator (fun a => heatGrad D.q r (D.sig a) z.1 0 i) z.2) =
            fun z => D.Ω.indicator (fun a => D.W r z.1 a 1 i) z.2 := by
          funext z
          simp only [fun a => (h0 z.1 a).1]
        exact e1 ▸ (hVW r hr 1 i).2
      · have e1 : (fun z : Vec 2 × CoeffSpace 2 =>
            D.Ω.indicator (fun a => heatGrad D.q r (D.sig a) z.1 1 i) z.2) =
            fun z => -D.Ω.indicator (fun a => D.W r z.1 a 0 i) z.2 := by
          funext z
          by_cases hz : z.2 ∈ D.Ω
          · simp only [indicator_of_mem hz, (h0 z.1 z.2).2]
          · simp only [indicator_of_notMem hz, neg_zero]
        exact e1 ▸ (hVW r hr 0 i).2.neg
  have hdiff : ∀ t : ℝ, 0 < t → Measurable fun z : Vec 2 × CoeffSpace 2 =>
      D.Ω.indicator (fun a => heat D.q t ((f a).valAt e) z.1 -
        heat D.q t ((f a).valAt e) 0) z.2 := fun t ht =>
    measurable_heat_diff hq hgr ht e fun j i => hgrad _ (Real.sqrt_pos.2 ht) j i
  refine ⟨hdiff, fun E hE => measurable_norms hq hgr e hdiff ?_⟩
  rcases hE with ⟨y, r, -, rfl⟩ | ⟨Q, -, rfl⟩
  · exact P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) y r
  · exact Q.isBounded

end HDHC.Plane
