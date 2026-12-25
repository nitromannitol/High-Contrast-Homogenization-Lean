module

public import HDHC.Defs.Cell.SanityTrace
public import HDHC.Proofs.Cell.TraceZero.Mollify

/-!
# Smooth approximation that vanishes near chosen faces

The density lemma, used for `HDHC.TraceZero.Stmt` and
`HDHC.NormalTraceGreen.Stmt`.

A face of the box is chosen by the predicates `Cu` (the face `x_i = hi_i`) and `Cl` (the face
`x_i = lo_i`). The hypothesis on `v ∈ H¹(O)` is Green's identity for the test functions that vanish
near the faces which are *not* chosen. It says that the trace of `v` is zero on the chosen faces,
and for no chosen face it is the definition of the weak gradient.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace HDHC.CellC2

variable {d : ℕ}

/-- **Density off faces.** There are smooth functions that vanish near the chosen faces and
converge to `v` in `H¹(O)`. -/
theorem exists_smooth_approx_off (O : Box d) (hO : O.IsNondegenerate) (Cu Cl : Fin d → Prop)
    (v : H1Function O.toSet)
    (hv : ∀ (i : Fin d) (χ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      (∃ η > 0, ∀ y : Vec d, (∀ j, ¬ Cu j → O.hi j - η < y j → χ y = 0) ∧
        ∀ j, ¬ Cl j → y j < O.lo j + η → χ y = 0) →
      ∫ y in O.toSet, (v.toFun y * (fderiv ℝ χ y) (Pi.single i 1) + v.grad y i * χ y) = 0) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, ∃ η > 0, ∀ x : Vec d, (∀ j, Cu j → O.hi j - η < x j → φ n x = 0) ∧
        ∀ j, Cl j → x j < O.lo j + η → φ n x = 0) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - v.toFun x) 2 (volume.restrict O.toSet))
        atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) - v.grad x i) 2
        (volume.restrict O.toSet)) atTop (𝓝 0) := by
  classical
  obtain ⟨s, hs, hsl⟩ : ∃ s > 0, ∀ i, 4 * s ≤ O.hi i - O.lo i := by
    let f : Option (Fin d) → ℝ := fun o => o.elim 1 fun i => (O.hi i - O.lo i) / 4
    refine ⟨Finset.univ.inf' Finset.univ_nonempty f, ?_, fun i => ?_⟩
    · refine (Finset.lt_inf'_iff _).2 fun o _ => ?_
      cases o with
      | none => exact one_pos
      | some i => exact div_pos (sub_pos.2 (hO i)) four_pos
    · have : Finset.univ.inf' Finset.univ_nonempty f ≤ (O.hi i - O.lo i) / 4 :=
        Finset.inf'_le f (Finset.mem_univ (some i))
      linarith
  -- the signs of the faces and the affine maps
  set σu : Fin d → ℝ := fun i => if Cu i then 1 else -1 with hσu
  set σl : Fin d → ℝ := fun i => if Cl i then 1 else -1 with hσl
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with he
  have he0 : ∀ n, 0 < e n := fun n => by positivity
  have he2 : ∀ n, e n ≤ 1 / 2 := fun n =>
    one_div_le_one_div_of_le two_pos (by have := n.cast_nonneg (α := ℝ); linarith)
  have het : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp, he, Nat.cast_add, Nat.cast_one]
    ring
  set p : ℕ → Fin d → ℝ := fun n i => 1 + e n * s * (σu i + σl i) / (O.hi i - O.lo i) with hp
  set q : ℕ → Fin d → ℝ := fun n i =>
    e n * s * (-σl i - (σu i + σl i) * O.lo i / (O.hi i - O.lo i)) with hq
  have hL : ∀ i, 0 < O.hi i - O.lo i := fun i => sub_pos.2 (hO i)
  have hpb : ∀ n i, 3 / 4 ≤ p n i ∧ p n i ≤ 5 / 4 := by
    intro n i
    have hσ : |σu i + σl i| ≤ 2 := by
      simp only [hσu, hσl]; split_ifs <;> norm_num
    have h1 : |e n * s * (σu i + σl i) / (O.hi i - O.lo i)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (hL i), div_le_iff₀ (hL i), abs_mul,
        abs_of_pos (mul_pos (he0 n) hs)]
      calc e n * s * |σu i + σl i| ≤ (1 / 2) * s * 2 := by
            gcongr
            exact he2 n
        _ ≤ 1 / 4 * (O.hi i - O.lo i) := by linarith [hsl i]
    have := abs_le.1 h1
    simp only [hp]
    constructor <;> linarith [this.1, this.2]
  have hp0 : ∀ n i, 0 < p n i := fun n i => lt_of_lt_of_le (by norm_num) (hpb n i).1
  have hhi : ∀ n i, p n i * O.hi i + q n i = O.hi i + e n * s * σu i := by
    intro n i
    have := (hL i).ne'
    simp only [hp, hq]
    field_simp
    ring
  have hlo : ∀ n i, p n i * O.lo i + q n i = O.lo i - e n * s * σl i := by
    intro n i
    have := (hL i).ne'
    simp only [hp, hq]
    field_simp
    ring
  set δ : ℕ → ℝ := fun n => e n * s / 2 with hδ
  have hδ0 : ∀ n, 0 < δ n := fun n => half_pos (mul_pos (he0 n) hs)
  have hδt : Tendsto δ atTop (𝓝 0) := by
    simpa [hδ] using (het.mul_const s).div_const 2
  set V : Vec d → ℝ := O.toSet.indicator v.toFun with hVdef
  set W : Fin d → Vec d → ℝ := fun i => O.toSet.indicator fun y => v.grad y i with hWdef
  have hOm := O.measurableSet_toSet
  have hV : MemLp V 2 volume := (memLp_indicator_iff_restrict hOm).2 v.memL2
  have hW : ∀ i, MemLp (W i) 2 volume := fun i =>
    (memLp_indicator_iff_restrict hOm).2 (v.gradMemL2 i)
  have hVl : LocallyIntegrable V volume := hV.locallyIntegrable one_le_two
  set φ : ℕ → Vec d → ℝ := fun n x => moll (δ n) V (diagAff (p n) (q n) x) with hφ
  have hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) := fun n =>
    (contDiff_moll (hδ0 n) hVl).comp (contDiff_diagAff _ _)
  -- the kernel vanishes if one coordinate of its argument is large
  have hker : ∀ n (t : Vec d) j, δ n < |t j| → kern (δ n) t = 0 := by
    intro n t j h
    refine kern_eq_zero (hδ0 n) (h.trans_le ?_)
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm t j
  have hOfin : volume O.toSet ≠ ⊤ := O.volume_ne_top
  obtain ⟨R, hR⟩ := O.isCompact_closedSet.isBounded.exists_norm_le
  have hRO : ∀ x ∈ O.toSet, ‖x‖ ≤ R := fun x hx => hR x (O.toSet_subset_closedSet hx)
  have hp12 : ∀ n i, 1 / 2 ≤ p n i := fun n i => le_trans (by norm_num) (hpb n i).1
  have hp1 : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 1) := fun i => by
    have := (((het.mul_const s).mul_const (σu i + σl i)).div_const (O.hi i - O.lo i)).const_add 1
    simpa [hp] using this
  have hq0 : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 0) := fun i => by
    have := (het.mul_const s).mul_const (-σl i - (σu i + σl i) * O.lo i / (O.hi i - O.lo i))
    simpa [hq] using this
  refine ⟨φ, hφs, fun n => ?_, ?_, fun i => ?_⟩
  · -- vanishing near the chosen faces
    have hes : 0 < e n * s := mul_pos (he0 n) hs
    refine ⟨e n * s / 4, by positivity, fun x => ⟨fun j hj hx => ?_, fun j hj hx => ?_⟩⟩
    · simp only [hφ, moll_apply]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ O.toSet
      swap
      · simp [hVdef, hy]
      have hσ : σu j = 1 := by simp [hσu, hj]
      have h1 : p n j * (O.hi j - x j) ≤ 5 / 4 * (e n * s / 4) :=
        (mul_le_mul_of_nonneg_left (by linarith : O.hi j - x j ≤ e n * s / 4) (hp0 n j).le).trans
          (mul_le_mul_of_nonneg_right (hpb n j).2 (by positivity))
      have h2 := hhi n j
      rw [hσ, mul_one] at h2
      have h3 : δ n < |(diagAff (p n) (q n) x - y) j| := by
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        simp only [diagAff, Pi.sub_apply, hδ]
        nlinarith [(hy j).2]
      simp [hker n _ j h3]
    · simp only [hφ, moll_apply]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ O.toSet
      swap
      · simp [hVdef, hy]
      have hσ : σl j = 1 := by simp [hσl, hj]
      have h1 : p n j * (x j - O.lo j) ≤ 5 / 4 * (e n * s / 4) :=
        (mul_le_mul_of_nonneg_left (by linarith : x j - O.lo j ≤ e n * s / 4) (hp0 n j).le).trans
          (mul_le_mul_of_nonneg_right (hpb n j).2 (by positivity))
      have h2 := hlo n j
      rw [hσ, mul_one] at h2
      have h3 : δ n < |(diagAff (p n) (q n) x - y) j| := by
        refine lt_of_lt_of_le ?_ (neg_le_abs _)
        simp only [diagAff, Pi.sub_apply, hδ]
        nlinarith [(hy j).1]
      simp [hker n _ j h3]
  · refine (tendsto_moll_comp hV hδ0 hδt hOm hOfin hRO hp12 hp1 hq0).congr fun n => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    simp [hφ, hVdef, hx]
  · -- the derivative
    have hder : ∀ n, ∀ x ∈ O.toSet, (fderiv ℝ (φ n) x) (Pi.single i 1) =
        p n i * moll (δ n) (W i) (diagAff (p n) (q n) x) := by
      intro n x hx
      have hd : Differentiable ℝ (moll (δ n) V) :=
        (contDiff_moll (hδ0 n) hVl).differentiable (by simp)
      simp only [hφ]
      rw [fderiv_comp_diagAff _ _ hd]
      congr 1
      set w := diagAff (p n) (q n) x with hw
      have hK : Differentiable ℝ (kern (d := d) (δ n)) := (contDiff_kern _).differentiable (by simp)
      have hχs : ContDiff ℝ (⊤ : ℕ∞) fun y => kern (δ n) (w - y) :=
        (contDiff_kern (δ n)).comp (contDiff_const.sub contDiff_id)
      have hχc : HasCompactSupport fun y => kern (δ n) (w - y) :=
        (hasCompactSupport_kern (hδ0 n)).comp_homeomorph (Homeomorph.subLeft w)
      have hχd : ∀ y, (fderiv ℝ (fun y => kern (δ n) (w - y)) y) (Pi.single i 1) =
          -(fderiv ℝ (kern (δ n)) (w - y)) (Pi.single i 1) := by
        intro y
        have h := ((hK (w - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub w)).fderiv
        rw [Function.comp_def] at h
        rw [h]
        simp
      have hgreen := hv i _ hχs hχc ⟨δ n, hδ0 n, fun y => ⟨fun j hj hy => ?_, fun j hj hy => ?_⟩⟩
      rotate_left
      · have hσ : σu j = -1 := by simp [hσu, hj]
        have h2 := hhi n j
        rw [hσ] at h2
        have h3 : p n j * x j ≤ p n j * O.hi j :=
          mul_le_mul_of_nonneg_left (hx j).2.le (hp0 n j).le
        refine hker n _ j (lt_of_lt_of_le ?_ (neg_le_abs _))
        simp only [hw, diagAff, Pi.sub_apply, hδ] at hy ⊢
        linarith
      · have hσ : σl j = -1 := by simp [hσl, hj]
        have h2 := hlo n j
        rw [hσ] at h2
        have h3 : p n j * O.lo j ≤ p n j * x j :=
          mul_le_mul_of_nonneg_left (hx j).1.le (hp0 n j).le
        refine hker n _ j (lt_of_lt_of_le ?_ (le_abs_self _))
        simp only [hw, diagAff, Pi.sub_apply, hδ] at hy ⊢
        linarith
      have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict O.toSet) :=
        ⟨by simpa using hOfin.lt_top⟩
      have hb : ∀ f : Vec d → ℝ, Continuous f → HasCompactSupport f →
          MemLp f 2 (volume.restrict O.toSet) := fun f hf hfc =>
        (hf.memLp_of_hasCompactSupport hfc).restrict _
      have hKd : Continuous fun y => (fderiv ℝ (kern (δ n)) (w - y)) (Pi.single i 1) :=
        (((contDiff_kern (d := d) (δ n)).continuous_fderiv (by simp)).comp
          (continuous_const.sub continuous_id)).clm_apply continuous_const
      have hKdc : HasCompactSupport fun y => (fderiv ℝ (kern (δ n)) (w - y)) (Pi.single i 1) :=
        ((hasCompactSupport_kern (d := d) (hδ0 n)).fderiv_apply ℝ _).comp_homeomorph
          (Homeomorph.subLeft w)
      have i1 : IntegrableOn (fun y => v.toFun y * (fderiv ℝ (kern (δ n)) (w - y))
          (Pi.single i 1)) O.toSet := v.memL2.integrable_mul (hb _ hKd hKdc)
      have i2 : IntegrableOn (fun y => v.grad y i * kern (δ n) (w - y)) O.toSet :=
        (v.gradMemL2 i).integrable_mul (hb _ hχs.continuous hχc)
      simp only [hχd, mul_neg] at hgreen
      rw [integral_add (f := fun y => -(v.toFun y * (fderiv ℝ (kern (δ n)) (w - y))
        (Pi.single i 1))) i1.neg i2, integral_neg, neg_add_eq_zero] at hgreen
      rw [fderiv_moll (hδ0 n) hVl, moll_apply]
      have a : (fun y => (fderiv ℝ (kern (δ n)) (w - y)) (Pi.single i 1) * V y) =
          O.toSet.indicator fun y => v.toFun y * (fderiv ℝ (kern (δ n)) (w - y))
            (Pi.single i 1) := by
        funext y
        by_cases hy : y ∈ O.toSet <;> simp [hVdef, hy, mul_comm]
      have b : (fun y => kern (δ n) (w - y) * W i y) =
          O.toSet.indicator fun y => v.grad y i * kern (δ n) (w - y) := by
        funext y
        by_cases hy : y ∈ O.toSet <;> simp [hWdef, hy, mul_comm]
      rw [a, b, integral_indicator hOm, integral_indicator hOm, hgreen]
    have hA := tendsto_moll_comp (hW i) hδ0 hδt hOm hOfin hRO hp12 hp1 hq0
    have hB : Tendsto (fun n => ‖p n i - 1‖ₑ * eLpNorm (W i) 2 (volume.restrict O.toSet))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ‖p n i - 1‖ₑ) atTop (𝓝 0) := by
        simpa using ((hp1 i).sub_const 1).enorm
      have := ENNReal.Tendsto.mul_const h1 (b := eLpNorm (W i) 2 (volume.restrict O.toSet))
        (Or.inr ((hW i).restrict _).eLpNorm_ne_top)
      simpa using this
    have h2 := (ENNReal.Tendsto.const_mul hA (a := 2) (Or.inr ENNReal.ofNat_ne_top)).add hB
    rw [mul_zero, add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    have hsplit : eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) - v.grad x i) 2
          (volume.restrict O.toSet) =
        eLpNorm (p n i • (fun x => moll (δ n) (W i) (diagAff (p n) (q n) x) - W i x) +
          (p n i - 1) • W i) 2 (volume.restrict O.toSet) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      have hWx : W i x = v.grad x i := by simp [hWdef, hx]
      simp only [hder n x hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWx]
      ring
    rw [hsplit]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_const_smul_le).trans (mul_le_mul_left ?_ _)
      rw [Real.enorm_eq_ofReal (hp0 n i).le]
      exact (ENNReal.ofReal_le_ofReal ((hpb n i).2.trans (by norm_num : (5 / 4 : ℝ) ≤ 2))).trans_eq
        (ENNReal.ofReal_ofNat 2)
    · exact eLpNorm_const_smul_le

/-- Smooth approximation in `H¹(O)` by functions on the whole space. -/
theorem exists_smooth_approx (O : Box d) (hO : O.IsNondegenerate) (v : H1Function O.toSet) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - v.toFun x) 2 (volume.restrict O.toSet))
        atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => (fderiv ℝ (φ n) x) (Pi.single i 1) - v.grad x i) 2
        (volume.restrict O.toSet)) atTop (𝓝 0) := by
  have key := exists_smooth_approx_off O hO (fun _ => False) (fun _ => False) v ?_
  · obtain ⟨φ, h1, _, h3, h4⟩ := key
    exact ⟨φ, h1, h3, h4⟩
  intro i χ hχ hχc ⟨η, hη, h⟩
  have hsub : tsupport χ ⊆ O.toSet := by
    have h1 : Function.support χ ⊆ Set.univ.pi fun j => Set.Icc (O.lo j + η) (O.hi j - η) := by
      intro y hy j _
      refine ⟨not_lt.1 fun hlt => hy ?_, not_lt.1 fun hlt => hy ?_⟩
      · exact (h y).2 j not_false hlt
      · exact (h y).1 j not_false hlt
    refine (closure_minimal h1 (isClosed_set_pi fun _ _ => isClosed_Icc)).trans fun y hy j => ?_
    have := hy j trivial
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have := v.hasWeakGradient i χ hχ hχc hsub
  have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict O.toSet) :=
    ⟨by simpa using O.volume_ne_top.lt_top⟩
  have hb : ∀ f : Vec d → ℝ, Continuous f → HasCompactSupport f →
      MemLp f 2 (volume.restrict O.toSet) := fun f hf hfc =>
    (hf.memLp_of_hasCompactSupport hfc).restrict _
  have i1 : IntegrableOn (fun y => v.toFun y * (fderiv ℝ χ y) (Pi.single i 1)) O.toSet :=
    v.memL2.integrable_mul (hb _ ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hχc.fderiv_apply ℝ _))
  have i2 : IntegrableOn (fun y => v.grad y i * χ y) O.toSet :=
    (v.gradMemL2 i).integrable_mul (hb _ hχ.continuous hχc)
  rw [integral_add i1 i2]
  linarith

end HDHC.CellC2
