import HDHCPlane.Proofs.Kernel.HeatPotential
import HDHCPlane.Proofs.Kernel.Localization.Duality
import HDHCPlane.Statements.Kernel.Growth

/-!
# Tools for `Localization.Stmt`: the truncated kernel against `∇u`

The growth of the correctors from `l:growth`, the part of `K_{r,ϱ}` that is missing from the full
mixture (`l:avg` (ii)), and the elementary bounds on `2 × 2` matrices.
-/

open MeasureTheory Set

namespace HDHC.Plane.P10

variable {q : Mat 2} {Λ r ϱ s : ℝ} {y : Vec 2} {V : Set (Vec 2)}

/-! ## Matrices -/

theorem opNorm_le_two_mul {M : Mat 2} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |M i j| ≤ b) :
    opNorm M ≤ 2 * b := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ i, (M i 0 * x.ofLp 0 + M i 1 * x.ofLp 1) ^ 2 ≤
      2 * b ^ 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
    intro i
    have h0 : M i 0 ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.1 (h i 0)).1 (abs_le.1 (h i 0)).2
    have h1 : M i 1 ^ 2 ≤ b ^ 2 := sq_le_sq' (abs_le.1 (h i 1)).1 (abs_le.1 (h i 1)).2
    nlinarith [sq_nonneg (M i 0 * x.ofLp 1 - M i 1 * x.ofLp 0),
      mul_le_mul_of_nonneg_right (add_le_add h0 h1)
        (add_nonneg (sq_nonneg (x.ofLp 0)) (sq_nonneg (x.ofLp 1)))]
  linarith [key 0, key 1]

/-- The entries of a matrix with `0 ≤ s ≤ Λ` are bounded by `Λ`. -/
theorem abs_entry_le {Λ : ℝ} {sbar : Mat 2} (h : IsHomMatrix Λ sbar) (j m : Fin 2) :
    |sbar j m| ≤ Λ := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.one_le
  have hpos : ∀ x : Vec 2, 0 ≤ vecDot x (matVecMul sbar x) := fun x =>
    (mul_nonneg (inv_nonneg.2 hΛ) (vecNormSq_nonneg x)).trans (h.ge x)
  have h10 : sbar 1 0 = sbar 0 1 := by
    conv_lhs => rw [← h.isSymm]
    rfl
  have d0 := h.le ![1, 0]
  have d1 := h.le ![0, 1]
  have p0 := hpos ![1, 0]
  have p1 := hpos ![0, 1]
  have a1 := h.le ![1, 1]
  have a2 := h.le ![1, -1]
  have b1 := hpos ![1, 1]
  have b2 := hpos ![1, -1]
  simp [vecDot, vecNormSq, matVecMul, Fin.sum_univ_two, h10] at d0 d1 p0 p1 a1 a2 b1 b2
  rw [abs_le]
  fin_cases j <;> fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, h10] <;>
    constructor <;> linarith

/-! ## Growth -/

/-- The volume of `E_r(y)` is at most `(2 Λ r)²`. -/
theorem volume_ellipse_le (hq : IsShape q Λ) (hΛ : 0 ≤ Λ) (hr : 0 ≤ r) (y : Vec 2) :
    volume.real (ellipse q y r) ≤ (2 * Λ * r) ^ 2 := by
  have hsub : ellipse q y r ⊆
      Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r) := by
    intro x hx i _
    have h := abs_le.1 (P3.abs_sub_le_of_mem_ellipse hq hΛ hr hx i)
    constructor <;> linarith [h.1, h.2]
  have hfin : volume (Set.univ.pi fun i => Set.Icc (y i - Λ * r) (y i + Λ * r)) ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  refine (measureReal_mono hsub hfin).trans (le_of_eq ?_)
  have h0 : (0 : ℝ) ≤ 2 * Λ * r := by positivity
  have e : ∀ i : Fin 2, y i + Λ * r - (y i - Λ * r) = 2 * Λ * r := fun i => by ring
  rw [measureReal_def, volume_pi_pi]
  simp only [Real.volume_Icc, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal h0]

theorem isBounded_ellipse (hq : IsShape q Λ) (y : Vec 2) (r : ℝ) :
    Bornology.IsBounded (ellipse q y r) :=
  P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) y r

/-- A function of `H¹_loc(ℝ²)` is square integrable on the ellipses, and so is its gradient. -/
theorem memLp_ellipse (hq : IsShape q Λ) {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}
    (h : IsH1Loc univ u du) (y : Vec 2) (r : ℝ) :
    MemLp u 2 (volume.restrict (ellipse q y r)) ∧
      MemLp du 2 (volume.restrict (ellipse q y r)) := by
  have hc := (isBounded_ellipse hq y r).isCompact_closure
  exact ⟨(h.memL2 _ hc (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl),
    (h.gradMemL2 _ hc (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)⟩

/-- What the convolutions need of the correctors and stream functions, from `l:growth`. -/
theorem hasGrowth_of_growth (hG : Growth.Stmt) {c : Consts} (hc : c.IsValid) {Λ : ℝ}
    {sbar : Mat 2} {a : CoeffSpace 2} {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (hom : IsHomSample c Λ sbar a φ σ X H) :
    HasGrowth (shape sbar) φ ∧ HasGrowth (shape sbar) σ := by
  obtain ⟨m, C, hC, hgr⟩ := hG c hc
  have hq := hom.isHomMatrix.isShape
  have hΛ : 0 ≤ Λ := zero_le_one.trans hom.isHomMatrix.one_le
  have key : ∀ f : Potential, (∀ i, IsH1Loc univ (f.val i) (f.grad i)) →
      (∀ i, ∃ c₁ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, X (nearest 1 0) ≤ R →
        ∫ x in ellipse (shape sbar) 0 R, (f.val i x - c₁) ^ 2 ≤ B * R ^ 4) →
      HasGrowth (shape sbar) f := by
    intro f hf h
    refine ⟨hf, fun i => ?_⟩
    obtain ⟨c₁, B, hB, h⟩ := h i
    set X0 := X (nearest 1 0) with hX0
    have hX : 1 ≤ X0 := hom.one_le_X _
    refine ⟨(2 * B + 8 * c₁ ^ 2 * Λ ^ 2) * X0 ^ 4, 4, fun r hr => ?_⟩
    set R := max r X0 with hR
    have hR1 : 1 ≤ R := hr.trans (le_max_left _ _)
    have hRr : R ≤ r * X0 :=
      max_le (le_mul_of_one_le_right (by linarith) hX) (le_mul_of_one_le_left (by linarith) hr)
    set E := ellipse (shape sbar) 0 R with hE
    have hfin : IsFiniteMeasure (volume.restrict E) :=
      isFiniteMeasure_restrict.2 (isBounded_ellipse hq 0 R).measure_lt_top.ne
    have hm := (memLp_ellipse hq (hf i) 0 R).1
    have hd : MemLp (fun x => f.val i x - c₁) 2 (volume.restrict E) := hm.sub (memLp_const c₁)
    have h1 : ∫ x in ellipse (shape sbar) 0 r, f.val i x ^ 2 ≤ ∫ x in E, f.val i x ^ 2 := by
      refine setIntegral_mono_set hm.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
        (LE.le.eventuallySubset fun x hx => ?_)
      change gaugeSq (shape sbar) (x - 0) < R ^ 2
      exact lt_of_lt_of_le (show gaugeSq (shape sbar) (x - 0) < r ^ 2 from hx)
        (pow_le_pow_left₀ (by linarith) (le_max_left _ _) 2)
    have h2 : ∫ x in E, f.val i x ^ 2 ≤
        ∫ x in E, (2 * (f.val i x - c₁) ^ 2 + 2 * c₁ ^ 2) := by
      refine integral_mono hm.integrable_sq
        ((hd.integrable_sq.const_mul 2).add (integrable_const _)) fun x => ?_
      change f.val i x ^ 2 ≤ 2 * (f.val i x - c₁) ^ 2 + 2 * c₁ ^ 2
      nlinarith [sq_nonneg (f.val i x - 2 * c₁)]
    rw [integral_add (hd.integrable_sq.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h2
    have h3 := volume_ellipse_le hq hΛ (zero_le_one.trans hR1) (0 : Vec 2)
    rw [← hE] at h3
    have h4 := h R (le_max_right _ _)
    rw [← hE] at h4
    have h5 : ∫ x in E, f.val i x ^ 2 ≤ (2 * B + 8 * c₁ ^ 2 * Λ ^ 2) * R ^ 4 := by
      refine h2.trans ?_
      have h6 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
      have h7 : volume.real E * (2 * c₁ ^ 2) ≤ 8 * c₁ ^ 2 * Λ ^ 2 * R ^ 4 := by
        refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_
        have e : (2 * Λ * R) ^ 2 * (2 * c₁ ^ 2) = 8 * c₁ ^ 2 * Λ ^ 2 * R ^ 2 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left h6 (by positivity)
      linarith
    refine (h1.trans h5).trans ?_
    have h8 : R ^ 4 ≤ X0 ^ 4 * r ^ 4 := by
      rw [← mul_pow, mul_comm X0]
      exact pow_le_pow_left₀ (zero_le_one.trans hR1) hRr 4
    rw [mul_assoc _ (X0 ^ 4)]
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have hsum : ∀ i : Fin 2, ∃ c₁ c₂ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, X (nearest 1 0) ≤ R →
      ∫ x in ellipse (shape sbar) 0 R, (φ.val i x - c₁) ^ 2 ≤ B * R ^ 4 ∧
      ∫ x in ellipse (shape sbar) 0 R, (σ.val i x - c₂) ^ 2 ≤ B * R ^ 4 := by
    intro i
    obtain ⟨c₁, c₂, h⟩ := hgr Λ sbar a φ σ X H hom 0 (Pi.single i 1)
    have hval : ∀ (f : Potential) x, f.valAt (Pi.single i 1) x = f.val i x := fun f x => by
      fin_cases i <;> simp [Potential.valAt, Fin.sum_univ_two]
    refine ⟨c₁, c₂, C * Λ ^ m * vecNormSq (Pi.single i 1 : Vec 2),
      mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hΛ _)) (vecNormSq_nonneg _),
      fun R hR => ?_⟩
    have h := h R hR
    simp only [hval] at h
    have hfin : IsFiniteMeasure (volume.restrict (ellipse (shape sbar) 0 R)) :=
      isFiniteMeasure_restrict.2 (isBounded_ellipse hq 0 R).measure_lt_top.ne
    have h1 : Integrable (fun x => (φ.val i x - c₁) ^ 2)
        (volume.restrict (ellipse (shape sbar) 0 R)) :=
      ((memLp_ellipse hq (hom.isH1Loc i) 0 R).1.sub (memLp_const c₁)).integrable_sq
    have h2 : Integrable (fun x => (σ.val i x - c₂) ^ 2)
        (volume.restrict (ellipse (shape sbar) 0 R)) :=
      ((memLp_ellipse hq (hom.stream_isH1Loc i) 0 R).1.sub (memLp_const c₂)).integrable_sq
    rw [integral_add h1 h2] at h
    have p1 : 0 ≤ ∫ x in ellipse (shape sbar) 0 R, (φ.val i x - c₁) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have p2 : 0 ≤ ∫ x in ellipse (shape sbar) 0 R, (σ.val i x - c₂) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  constructor
  · refine key φ hom.isH1Loc fun i => ?_
    obtain ⟨c₁, c₂, B, hB, h⟩ := hsum i
    exact ⟨c₁, B, hB, fun R hR => (h R hR).1⟩
  · refine key σ hom.stream_isH1Loc fun i => ?_
    obtain ⟨c₁, c₂, B, hB, h⟩ := hsum i
    exact ⟨c₂, B, hB, fun R hR => (h R hR).2⟩

/-! ## The truncated kernel -/

theorem bump_sub_eq_zero (hs : 0 < s) {x : Vec 2} (hx : x ∉ ellipse q y s) :
    bump q s (x - y) = 0 :=
  P7.bump_eq_zero hs (not_lt.1 hx)

theorem truncKernel_sub_eq_zero {x : Vec 2} (hx : x ∉ ellipse q y (ϱ / 4)) :
    truncKernel q r ϱ (x - y) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => bump_sub_eq_zero hs.1 fun h => hx ?_
  exact lt_of_lt_of_le h (pow_le_pow_left₀ hs.1.le hs.2 2)

/-- Only the values on a set that contains `E_{ϱ/4}(y)` enter the averages against `K_{r,ϱ}`. -/
theorem integral_truncKernel_indicator (hV : ellipse q y (ϱ / 4) ⊆ V) (g : Vec 2 → ℝ) :
    ∫ x, truncKernel q r ϱ (x - y) * g x =
      ∫ x, truncKernel q r ϱ (x - y) * V.indicator g x := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ V
  · simp only [indicator_of_mem hx]
  · simp only [truncKernel_sub_eq_zero fun h => hx (hV h), zero_mul]

theorem integral_bump_indicator (hs : 0 < s) (hV : ellipse q y s ⊆ V) (g : Vec 2 → ℝ) :
    ∫ x, bump q s (x - y) * V.indicator g x = ∫ x, bump q s (x - y) * g x := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ V
  · simp only [indicator_of_mem hx]
  · simp only [bump_sub_eq_zero hs fun h => hx (hV h), zero_mul]

theorem integrable_bump_mul (h : IsShape q Λ) (hs : 0 < s) {g : Vec 2 → ℝ}
    (hg : IntegrableOn g (ellipse q y s)) : Integrable fun x => bump q s (x - y) * g x := by
  have hm : Measurable fun x => bump q s (x - y) :=
    (measurable_bump_prod q y).comp (measurable_const.prodMk measurable_id)
  have h1 : IntegrableOn (fun x => bump q s (x - y) * g x) (ellipse q y s) := by
    refine hg.bdd_mul (c := 4 / s ^ 2) hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (P7.bump_nonneg h s _)]
    exact P7.bump_le h hs _
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra hc
  exact hx (by simp [bump_sub_eq_zero hs hc])

/-- The averages against `K_{r,ϱ}` of a function that is small against every bump. -/
theorem abs_integral_truncKernel_le (h : IsShape q Λ) (hr : 0 < r)
    (hV : ellipse q y (ϱ / 4) ⊆ V) (hVm : MeasurableSet V) {g : Vec 2 → ℝ}
    (hg : IntegrableOn g V) {M C : ℝ} (hM : 0 ≤ M)
    (hC : IntegrableOn (fun s => 1 + s / r + (r / s) ^ 2) (Ioc 0 (ϱ / 4)) (mixLaw r) ∧
      ∫ s in Ioc 0 (ϱ / 4), (1 + s / r + (r / s) ^ 2) ∂(mixLaw r) ≤ C)
    (hb : ∀ s ∈ Ioc 0 (ϱ / 4), |∫ x, bump q s (x - y) * g x| ≤ M * (1 + s / r + (r / s) ^ 2)) :
    |∫ x, truncKernel q r ϱ (x - y) * V.indicator g x| ≤ M * C := by
  obtain ⟨-, hi, he⟩ := integral_truncKernel_mul (ϱ := ϱ) h hr y
    ((integrable_indicator_iff hVm).2 hg)
  rw [he]
  refine (abs_integral_le_integral_abs).trans ?_
  have h1 : ∫ s in Ioc 0 (ϱ / 4), |∫ x, bump q s (x - y) * V.indicator g x| ∂(mixLaw r) ≤
      ∫ s in Ioc 0 (ϱ / 4), M * (1 + s / r + (r / s) ^ 2) ∂(mixLaw r) := by
    refine setIntegral_mono_on hi.norm (hC.1.const_mul M) measurableSet_Ioc fun s hs => ?_
    rw [integral_bump_indicator hs.1 (fun x hx => hV
      (lt_of_lt_of_le hx (pow_le_pow_left₀ hs.1.le hs.2 2)))]
    exact hb s hs
  rw [integral_const_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hC.2 hM)

/-- `l:avg` (ii) for the truncated kernel: `∫ K_{r,ϱ}(x - y) (m + g)(x) dx` with `g` a combination
of the derivatives of `f` differs from `m + ∑ c ∇(f * g_{r²})(y)` by the part of the mixture
beyond `ϱ/4`. -/
theorem abs_integral_truncKernel_sub_le (h : IsShape q Λ) {f : Potential} (hf : HasGrowth q f)
    (hr : 0 < r) (hϱ : 0 < ϱ) (hV : ellipse q y (ϱ / 4) ⊆ V) (hVm : MeasurableSet V)
    (hVb : Bornology.IsBounded V) (m : ℝ) (c : Fin 2 → Fin 2 → ℝ) {B : ℝ}
    (hB : ∀ s, ϱ / 4 < s →
      |m + ∫ x, bump q s (x - y) * ∑ k, ∑ l, c k l * f.grad l x k| ≤ B) :
    IntegrableOn (fun x => m + ∑ k, ∑ l, c k l * f.grad l x k) V ∧
    |(∫ x, truncKernel q r ϱ (x - y) *
          V.indicator (fun x => m + ∑ k, ∑ l, c k l * f.grad l x k) x) -
        (m + ∑ k, ∑ l, c k l * heatGrad q r f y k l)| ≤
      B * (mixLaw r).real (Ioi (ϱ / 4)) := by
  set g : Vec 2 → ℝ := fun x => ∑ k, ∑ l, c k l * f.grad l x k with hg
  have hVfin : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 hVb.measure_lt_top.ne
  have hgrad : ∀ (l k : Fin 2) (W : Set (Vec 2)), Bornology.IsBounded W →
      IntegrableOn (fun x => f.grad l x k) W := by
    intro l k W hW
    have : IsFiniteMeasure (volume.restrict W) :=
      isFiniteMeasure_restrict.2 hW.measure_lt_top.ne
    refine MemLp.integrable one_le_two ?_
    exact (((hf.isH1Loc l).gradMemL2 _ hW.isCompact_closure (subset_univ _)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)).eval k
  have hgi : ∀ W : Set (Vec 2), Bornology.IsBounded W → IntegrableOn g W := fun W hW =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (hgrad l k W hW).const_mul (c k l)
  have hmg : IntegrableOn (fun x => m + g x) V := (integrable_const m).add (hgi V hVb)
  refine ⟨hmg, ?_⟩
  have hheat := fun k l => (HeatPotential.proof Λ q f h hf l).2.2.2.2.2.2 r hr y k
  set J : ℝ → ℝ := fun s => ∑ k, ∑ l, c k l * ∫ x, bump q s (x - y) * f.grad l x k with hJ
  have hJi : Integrable J (mixLaw r) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      ((hheat k l).1).const_mul (c k l)
  have hJint : ∫ s, J s ∂(mixLaw r) = ∑ k, ∑ l, c k l * heatGrad q r f y k l := by
    rw [hJ, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      ((hheat k l).1).const_mul (c k l)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => ((hheat k l).1).const_mul (c k l)]
    exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, ← (hheat k l).2]
  have hJg : ∀ s, 0 < s → ∫ x, bump q s (x - y) * g x = J s := by
    intro s hs
    have hi : ∀ k l, Integrable fun x => c k l * (bump q s (x - y) * f.grad l x k) :=
      fun k l => (integrable_bump_mul h hs
        (hgrad l k _ (isBounded_ellipse h y s))).const_mul _
    have e : (fun x => bump q s (x - y) * g x) =
        fun x => ∑ k, ∑ l, c k l * (bump q s (x - y) * f.grad l x k) := by
      funext x
      simp only [hg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [e, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hi k l]
    exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
  have hΦ : ∀ s, 0 < s → ∫ x, bump q s (x - y) * (m + g x) = m + J s := by
    intro s hs
    have h1 : Integrable fun x => bump q s (x - y) * m :=
      ((P7.integrable_bump h hs).comp_sub_right y).mul_const m
    have h2 : Integrable fun x => bump q s (x - y) * g x :=
      integrable_bump_mul h hs (hgi _ (isBounded_ellipse h y s))
    simp only [mul_add]
    rw [integral_add h1 h2, hJg s hs, integral_mul_const,
      integral_sub_right_eq_self (fun x => bump q s x) y, P7.integral_bump h hs, one_mul]
  have h0 : ∀ᵐ s ∂(mixLaw r), 0 < s := by
    rw [ae_iff]
    simp only [not_lt]
    exact P7.mixLaw_Iic_zero hr
  have hmJ : Integrable (fun s => m + J s) (mixLaw r) := (integrable_const m).add hJi
  obtain ⟨-, -, he⟩ := integral_truncKernel_mul (ϱ := ϱ) h hr y
    ((integrable_indicator_iff hVm).2 hmg)
  have he' : ∫ x, truncKernel q r ϱ (x - y) * V.indicator (fun x => m + g x) x =
      ∫ s in Ioc 0 (ϱ / 4), (m + J s) ∂(mixLaw r) := by
    rw [he]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    change ∫ x, bump q s (x - y) * V.indicator (fun x => m + g x) x = m + J s
    rw [integral_bump_indicator hs.1 (fun x hx => hV
      (lt_of_lt_of_le hx (pow_le_pow_left₀ hs.1.le hs.2 2))), hΦ s hs.1]
  have hsplit : ∫ s, (m + J s) ∂(mixLaw r) =
      (∫ s in Ioc 0 (ϱ / 4), (m + J s) ∂(mixLaw r)) +
        ∫ s in Ioi (ϱ / 4), (m + J s) ∂(mixLaw r) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hmJ.integrableOn
      hmJ.integrableOn, Ioc_union_Ioi_eq_Ioi (by positivity)]
    exact (setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [h0] with s hs hn
      exact absurd hs hn)).symm
  have htot : ∫ s, (m + J s) ∂(mixLaw r) = m + ∑ k, ∑ l, c k l * heatGrad q r f y k l := by
    rw [integral_add (integrable_const m) hJi, hJint, integral_const, probReal_univ, one_smul]
  have htail : |∫ s in Ioi (ϱ / 4), (m + J s) ∂(mixLaw r)| ≤
      B * (mixLaw r).real (Ioi (ϱ / 4)) := by
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun s hs => ?_
    have hs0 : 0 < s := lt_trans (by positivity) (mem_Ioi.1 hs)
    rw [Real.norm_eq_abs, ← hJg s hs0]
    exact hB s hs
  rw [he', ← htot, hsplit, sub_add_cancel_left, abs_neg]
  exact htail

end HDHC.Plane.P10
