import HDHCPlane.Statements.Kernel.LocalProjection
import HDHCPlane.Proofs.Iteration.Comparison.Ratio
import HDHCPlane.Proofs.Kernel.Localization.Column
import Mathlib.MeasureTheory.Function.Floor

/-!
# The local fields `G`, `F` and `𝐀` as functions of `(y, 𝐚)`

Helpers for `l:cmp` (S27): the truncated kernel is bounded and continuous, the averages of the local
functions are continuous in `y` on `P_k` and measurable in the restriction of `𝐚` to `U_k`.
-/

open MeasureTheory Set

namespace HDHC.Plane.P10

variable {Λ r ϱ T : ℝ} {q : Mat 2}

/-! ## The truncated kernel -/

theorem integrableOn_inv_sq (hr : 0 < r) (t : ℝ) :
    IntegrableOn (fun s => 4 / s ^ 2) (Ioc 0 t) (mixLaw r) := by
  obtain ⟨C, hC⟩ := GaussMixture.proof.2.2.2
  have h2 := ((hC r hr 2 (by norm_num) (by norm_num)).1).const_mul (4 / r ^ 2)
  refine (h2.mono_measure Measure.restrict_le_self).congr (ae_of_all _ fun s => ?_)
  simp only [Real.rpow_two]
  field_simp

theorem measurable_bump_radius (q : Mat 2) (x : Vec 2) : Measurable fun s => bump q s x := by
  have h := (measurable_bump_prod q 0).comp
    (measurable_id.prodMk (measurable_const (a := x)))
  simpa [Function.comp_def] using h

theorem ae_norm_bump_le (h : IsShape q Λ) (x : Vec 2) :
    ∀ᵐ s ∂((mixLaw r).restrict (Ioc 0 (ϱ / 4))), ‖bump q s x‖ ≤ 4 / s ^ 2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_of_nonneg (P7.bump_nonneg h s _)]
  exact P7.bump_le h hs.1 _

theorem continuous_truncKernel (h : IsShape q Λ) (hr : 0 < r) :
    Continuous (truncKernel q r ϱ) :=
  continuous_of_dominated
    (fun x => (measurable_bump_radius q x).aestronglyMeasurable)
    (fun x => ae_norm_bump_le h x) (integrableOn_inv_sq hr _)
    (ae_of_all _ fun s => (P7.contDiff_bump q s).continuous)

theorem abs_truncKernel_le (h : IsShape q Λ) (hr : 0 < r) :
    ∃ B : ℝ, ∀ x, |truncKernel q r ϱ x| ≤ B :=
  ⟨∫ s in Ioc 0 (ϱ / 4), 4 / s ^ 2 ∂(mixLaw r), fun x =>
    norm_integral_le_of_norm_le (integrableOn_inv_sq hr _) (ae_norm_bump_le h x)⟩

/-- `y ↦ ∫ K_{r,ϱ}(x - y) g(x) dx` is continuous for `g ∈ L¹`. -/
theorem continuous_integral_truncKernel (h : IsShape q Λ) (hr : 0 < r) {g : Vec 2 → ℝ}
    (hg : Integrable g) : Continuous fun y => ∫ x, truncKernel q r ϱ (x - y) * g x := by
  obtain ⟨B, hB⟩ := abs_truncKernel_le (ϱ := ϱ) h hr
  have hk := continuous_truncKernel (ϱ := ϱ) h hr
  refine continuous_of_dominated (bound := fun x => B * ‖g x‖) (fun y => ?_) (fun y => ?_)
    (hg.norm.const_mul B) (ae_of_all _ fun x => ?_)
  · exact (hk.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · exact (hk.comp (continuous_const.sub continuous_id)).mul continuous_const

/-! ## The boxes about `T k` -/

/-- The closed box of half side `ρ` about `T k`. -/
def box (T : ℝ) (k : Fin 2 → ℤ) (ρ : ℝ) : Set (Vec 2) :=
  univ.pi fun i => Icc (T * k i - ρ) (T * k i + ρ)

theorem isCompact_box (T : ℝ) (k : Fin 2 → ℤ) (ρ : ℝ) : IsCompact (box T k ρ) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem box_subset_localCube {ρ : ℝ} (hρ : ρ < 3 * T / 2) (k : Fin 2 → ℤ) :
    box T k ρ ⊆ (localCube T k).toSet := by
  intro x hx i
  have h := hx i (mem_univ _)
  have e : (localCube T k).center i = T * k i := by simp [localCube, intVec]
  have e2 : (localCube T k).side = 3 * T := rfl
  rw [e, e2]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- On `P_k` the kernel about `y` vanishes off the box of half side `T`. -/
theorem truncKernel_eq_zero_of_notMem_box (h : IsShape q Λ) (hΛ : 1 ≤ Λ) (hϱ : 0 < ϱ)
    (hT : 72 * Λ * ϱ ≤ T) {y x : Vec 2} {k : Fin 2 → ℤ} (hy : nearest T y = k)
    (hx : x ∉ box T k T) : truncKernel q r ϱ (x - y) = 0 := by
  refine truncKernel_sub_eq_zero fun hm => hx fun i _ => ?_
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have h1 := abs_le.1 (P3.abs_sub_le_of_mem_ellipse h hΛ0 (by positivity : 0 ≤ ϱ / 4) hm i)
  have hΛϱ : ϱ ≤ Λ * ϱ := le_mul_of_one_le_left hϱ.le hΛ
  have hT0 : 0 < T := by linarith
  have h2 := abs_le.1 (abs_sub_nearest_le hT0 y i)
  rw [hy] at h2
  have e : Λ * (ϱ / 4) ≤ T / 2 := by linarith
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-! ## The averages of the local functions -/

section Sample

variable {a : CoeffSpace 2} {k : Fin 2 → ℤ} {ψ u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}

theorem integrable_indicator_du (hT : 0 < T)
    (hu : IsLocalProjection (localCube T k).toSet a ψ u du) (j : Fin 2) :
    Integrable ((box T k T).indicator fun x => du x j) := by
  have hc := isCompact_box T k T
  have : IsFiniteMeasure (volume.restrict (box T k T)) :=
    isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
  have h := hu.isH1Loc.gradMemL2 _ hc (box_subset_localCube (by linarith) k)
  rw [integrable_indicator_iff hc.measurableSet]
  exact (h.eval j).integrable one_le_two

theorem integrable_indicator_flux (hT : 0 < T)
    (hu : IsLocalProjection (localCube T k).toSet a ψ u du) (j : Fin 2) :
    Integrable ((box T k T).indicator fun x => matVecMul (a.field x) (du x) j) := by
  have hc := isCompact_box T k T
  have : IsFiniteMeasure (volume.restrict (box T k T)) :=
    isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
  set Q : Cube 2 := ⟨T • intVec k, 5 / 2 * T⟩ with hQ
  have hQ0 : 0 < Q.side := by
    change 0 < 5 / 2 * T
    positivity
  have e : ∀ i, Q.center i = T * k i := fun i => by simp [hQ, intVec]
  have e2 : Q.side = 5 / 2 * T := rfl
  have h1 : Q.toSet ⊆ box T k (5 / 4 * T) := fun x hx i _ => by
    have := hx i
    rw [e, e2] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h2 : box T k T ⊆ Q.toSet := fun x hx i => by
    have := hx i (mem_univ _)
    rw [e, e2]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hg : MemLp du 2 (volume.restrict Q.toSet) :=
    (hu.isH1Loc.gradMemL2 _ (isCompact_box T k (5 / 4 * T))
      (box_subset_localCube (by linarith) k)).mono_measure (Measure.restrict_mono h1 le_rfl)
  have hf := (memLp_flux a hQ0 hg).mono_measure (Measure.restrict_mono h2 le_rfl)
  rw [integrable_indicator_iff hc.measurableSet]
  exact (hf.eval j).integrable one_le_two

/-- On `P_k`, `y ↦ ∫ K_{r,ϱ}(x - y) g(x) dx` is continuous if `g` is integrable on the box. -/
theorem continuousOn_integral_local (h : IsShape q Λ) (hΛ : 1 ≤ Λ) (hr : 0 < r) (hϱ : 0 < ϱ)
    (hT : 72 * Λ * ϱ ≤ T) {g : Vec 2 → ℝ} (hg : Integrable ((box T k T).indicator g)) :
    ContinuousOn (fun y => ∫ x, truncKernel q r ϱ (x - y) * g x) {y | nearest T y = k} := by
  refine (continuous_integral_truncKernel (ϱ := ϱ) h hr hg).continuousOn.congr fun y hy => ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ box T k T
  · simp only [indicator_of_mem hx]
  · simp only [truncKernel_eq_zero_of_notMem_box (r := r) h hΛ hϱ hT hy hx, zero_mul]

end Sample

/-! ## Joint measurability -/

theorem measurable_nearest (T : ℝ) : Measurable fun y : Vec 2 => nearest T y :=
  measurable_pi_iff.2 fun i => by
    have h : Measurable fun y : Vec 2 => y i := measurable_pi_apply i
    exact Measurable.floor (f := fun y : Vec 2 => y i / T + 1 / 2) ((h.div_const T).add_const _)

/-- A function that is measurable in `a` and continuous in `y` on `P` is jointly measurable on
`P × Ω`, extended by zero. -/
theorem measurable_indicator_of_continuousOn {Ω : Type*} [MeasurableSpace Ω] {P : Set (Vec 2)}
    (hP : MeasurableSet P) (f : Vec 2 → Ω → ℝ) (hm : ∀ y ∈ P, Measurable (f y))
    (hc : ∀ a, ContinuousOn (fun y => f y a) P) :
    Measurable ({z : Vec 2 × Ω | z.1 ∈ P}.indicator fun z => f z.1 z.2) := by
  set S : Set (Vec 2 × Ω) := {z | z.1 ∈ P} with hS
  have hSm : MeasurableSet S := measurable_fst hP
  have h1 : Measurable (Function.uncurry fun (y : P) (a : Ω) => f y a) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun (y : P) (a : Ω) => f y a)
      (fun a => (hc a).comp_continuous continuous_subtype_val fun y => y.2)
      (fun y => (hm y y.2).stronglyMeasurable)).measurable
  refine measurable_of_restrict_of_restrict_compl hSm ?_ ?_
  · have e : S.domRestrict (S.indicator fun z => f z.1 z.2) =
        (Function.uncurry fun (y : P) (a : Ω) => f y a) ∘
          fun z : S => ((⟨z.1.1, z.2⟩ : P), z.1.2) := by
      funext z
      exact indicator_of_mem z.2 _
    rw [e]
    exact h1.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  · have e : Sᶜ.domRestrict (S.indicator fun z => f z.1 z.2) = fun _ => 0 := by
      funext z
      exact indicator_of_notMem z.2 _
    rw [e]
    exact measurable_const

/-- The local functions of every cube `U_k` and the field `𝐀(y)` built from them, jointly measurable
on `P_k` in `y` and the restriction of `𝐚` to `U_k`. -/
theorem exists_local_field (hP : LocalProjection.Stmt) (h : IsShape q Λ) (hΛ : 1 ≤ Λ)
    (hr : 0 < r) (hϱ : 0 < ϱ) (hT : 72 * Λ * ϱ ≤ T) (S : Mat 2) :
    ∃ (U : (Fin 2 → ℤ) → CoeffSpace 2 → Potential) (A : Vec 2 → CoeffSpace 2 → Mat 2),
      (∀ k a, IsLocalPair T k a (U k a)) ∧
      (∀ y a, A y a = ratioMat S (localG q r ϱ (U (nearest T y) a) y)
        (localF a.field q r ϱ (U (nearest T y) a) y)) ∧
      ∀ (k : Fin 2 → ℤ) (j i : Fin 2),
        Measurable[(inferInstance : MeasurableSpace (Vec 2)).prod
          (coeffSigma 2 (localCube T k).toSet)]
          ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator
            fun z => A z.1 z.2 j i) := by
  have hΛϱ : ϱ ≤ Λ * ϱ := le_mul_of_one_le_left hϱ.le hΛ
  have hT0 : 0 < T := by linarith
  have hside : ∀ k, 0 < (localCube T k).side := fun k => by
    change 0 < 3 * T
    positivity
  have haff : ∀ (k : Fin 2 → ℤ) (i : Fin 2), (fun x : Vec 2 => x i - T * k i) =
      fun x => vecDot (Pi.single i 1) x + -(T * k i) := fun k i => by
    funext x
    have e : vecDot (Pi.single i 1) x = x i := by
      fin_cases i <;> simp [vecDot, Fin.sum_univ_two]
    rw [e, sub_eq_add_neg]
  have hex : ∀ (k : Fin 2 → ℤ) (i : Fin 2) (a : CoeffSpace 2),
      ∃ (u : Vec 2 → ℝ) (du : Vec 2 → Vec 2),
        IsLocalProjection (localCube T k).toSet a (fun x => x i - T * k i) u du := by
    intro k i a
    rw [haff]
    exact (hP (localCube T k) (hside k) (Pi.single i 1) (-(T * k i))).1 a
  choose u du hu using hex
  set U : (Fin 2 → ℤ) → CoeffSpace 2 → Potential :=
    fun k a => ⟨fun i => u k i a, fun i => du k i a⟩ with hU
  set A : Vec 2 → CoeffSpace 2 → Mat 2 := fun y a =>
    ratioMat S (localG q r ϱ (U (nearest T y) a) y)
      (localF a.field q r ϱ (U (nearest T y) a) y) with hA
  refine ⟨U, A, fun k a i => hu k i a, fun _ _ => rfl, fun k j i => ?_⟩
  let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 (localCube T k).toSet
  set Pk : Set (Vec 2) := {y | nearest T y = k} with hPk
  have hPm : MeasurableSet Pk := measurable_nearest T (measurableSet_singleton k)
  set Z : Set (Vec 2 × CoeffSpace 2) := {z | z.1 ∈ Pk} with hZ
  obtain ⟨B, hB⟩ := abs_truncKernel_le (ϱ := ϱ) h hr
  have hmeas : ∀ (j i : Fin 2), ∀ y ∈ Pk,
      Measurable (fun a => localG q r ϱ (U k a) y j i) ∧
      Measurable (fun a : CoeffSpace 2 => localF a.field q r ϱ (U k a) y j i) := by
    intro j i y hy
    have hk : Measurable fun x => truncKernel q r ϱ (x - y) :=
      ((continuous_truncKernel h hr).comp (continuous_id.sub continuous_const)).measurable
    have hu' : ∀ a, IsLocalProjection (localCube T k).toSet a
        (fun x => vecDot (Pi.single i 1) x + -(T * k i)) (u k i a) (du k i a) := fun a => by
      rw [← haff]
      exact hu k i a
    exact (hP (localCube T k) (hside k) (Pi.single i 1) (-(T * k i))).2 (u k i) (du k i) hu'
      (fun x => truncKernel q r ϱ (x - y)) (box T k T) hk ⟨B, fun x => hB _⟩
      (isCompact_box T k T) (box_subset_localCube (by linarith) k)
      (fun x hx => truncKernel_eq_zero_of_notMem_box h hΛ hϱ hT hy hx) j
  set G : Vec 2 × CoeffSpace 2 → Mat 2 := fun z => Matrix.of fun j i =>
    Z.indicator (fun z => localG q r ϱ (U k z.2) z.1 j i) z with hG
  set F : Vec 2 × CoeffSpace 2 → Mat 2 := fun z => Matrix.of fun j i =>
    Z.indicator (fun z => localF z.2.field q r ϱ (U k z.2) z.1 j i) z with hF
  have hGm : ∀ j i, Measurable fun z => G z j i := fun j i =>
    measurable_indicator_of_continuousOn hPm (fun y a => localG q r ϱ (U k a) y j i)
      (fun y hy => (hmeas j i y hy).1) fun a =>
        continuousOn_integral_local h hΛ hr hϱ hT (integrable_indicator_du hT0 (hu k i a) j)
  have hFm : ∀ j i, Measurable fun z => F z j i := fun j i =>
    measurable_indicator_of_continuousOn hPm
      (fun y (a : CoeffSpace 2) => localF a.field q r ϱ (U k a) y j i)
      (fun y hy => (hmeas j i y hy).2) fun a =>
        continuousOn_integral_local h hΛ hr hϱ hT (integrable_indicator_flux hT0 (hu k i a) j)
  have e : ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator fun z => A z.1 z.2 j i) =
      Z.indicator fun z => ratioMat S (G z) (F z) j i := by
    change Z.indicator _ = _
    refine indicator_congr fun z hz => ?_
    have hz' : nearest T z.1 = k := hz
    have eG : G z = localG q r ϱ (U k z.2) z.1 := by
      ext j i
      exact indicator_of_mem hz fun z : Vec 2 × CoeffSpace 2 =>
        localG q r ϱ (U k z.2) z.1 j i
    have eF : F z = localF z.2.field q r ϱ (U k z.2) z.1 := by
      ext j i
      exact indicator_of_mem hz fun z : Vec 2 × CoeffSpace 2 =>
        localF z.2.field q r ϱ (U k z.2) z.1 j i
    rw [hA, eG, eF]
    simp only [hz']
  rw [e]
  exact (measurable_ratioMat S hGm hFm j i).indicator (measurable_fst hPm)

end HDHC.Plane.P10
