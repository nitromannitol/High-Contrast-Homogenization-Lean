import HDHCPlane.Proofs.Iteration.Averaging.Variance

/-!
# One entry of an average

The three terms in the proof of Lemma `l:var`, for one entry: `Z = ∫ w G`, the field `G` is compared
with a local field `B`, and `Z = ∫ w (G - B) + ∫ w (B - 𝔼 B) + ∫ w 𝔼 B`.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace HDHC.Plane.P11

variable {P : Measure (CoeffSpace 2)} {D : HomData} {Λ : ℝ}

/-- `‖∫ w G‖_2 ≤ δ + 4 (δ + g) s + (δ + μ₀)`, where `δ` bounds `G - B`, `g` bounds `G`, `μ₀` bounds
`𝔼 G`, and `s²` bounds `(max w) T²`. -/
theorem eLpNorm_average_le (F : Facts P D Λ) {T : ℝ} (hT : 1 ≤ T)
    {B G : Vec 2 → CoeffSpace 2 → ℝ} (hB : IsLocalField T B)
    (hGm : Measurable (Function.uncurry G)) (hGL : ∀ y, MemLp (G y) 2 P) {Kb : ℝ}
    (hBb : ∀ y a, |B y a| ≤ Kb)
    {w : Vec 2 → ℝ} (hwm : Measurable w) (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w)
    (hw1 : ∫ y, w y = 1) {c₁ : ℝ} (hwb : ∀ y, w y ≤ c₁)
    {Z : CoeffSpace 2 → ℝ} (hZi : ∀ a, Integrable fun y => w y * G y a)
    (hZ : ∀ a, Z a = ∫ y, w y * G y a)
    {δ g μ₀ s : ℝ} (hδ : 0 ≤ δ) (hg : 0 ≤ g) (hμ : 0 ≤ μ₀) (hs : 0 ≤ s)
    (hHe : ∀ y, eLpNorm (fun a => G y a - B y a) 2 P ≤ ENNReal.ofReal δ)
    (hGe : ∀ y, eLpNorm (G y) 2 P ≤ ENNReal.ofReal g)
    (hmean : ∀ y, |∫ a, G y a ∂P| ≤ μ₀) (hsT : c₁ * T ^ 2 ≤ s ^ 2) :
    eLpNorm Z 2 P ≤ ENNReal.ofReal (δ + (4 * (δ + g) * s + (δ + μ₀))) := by
  have := F.prob
  have hBm := hB.measurable
  have hBy (y : Vec 2) : Measurable (B y) := hBm.comp measurable_prodMk_left
  have hBL (y : Vec 2) : MemLp (B y) 2 P :=
    MemLp.of_bound (hBy y).aestronglyMeasurable Kb
      (Eventually.of_forall fun a => by simpa only [Real.norm_eq_abs] using hBb y a)
  set H : Vec 2 → CoeffSpace 2 → ℝ := fun y a => G y a - B y a with hH
  have hHm : Measurable (Function.uncurry H) := hGm.sub hBm
  have hHL (y : Vec 2) : MemLp (H y) 2 P := (hGL y).sub (hBL y)
  have hHs (y : Vec 2) : ∫ a, H y a ^ 2 ∂P ≤ δ ^ 2 :=
    integral_sq_le_of_eLpNorm_le (hHL y) hδ (hHe y)
  have hBs (y : Vec 2) : ∫ a, B y a ^ 2 ∂P ≤ (δ + g) ^ 2 := by
    refine integral_sq_le_of_eLpNorm_le (hBL y) (add_nonneg hδ hg) ?_
    have e : B y = G y - H y := by
      funext a
      simp only [hH, Pi.sub_apply, sub_sub_cancel]
    rw [e, add_comm δ, ENNReal.ofReal_add hg hδ]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (hGe y) (hHe y))
  set μ : Vec 2 → ℝ := fun y => ∫ a, B y a ∂P with hμdef
  have hμm : Measurable μ := (hBm.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hμb (y : Vec 2) : |μ y| ≤ δ + μ₀ := by
    have h3 : |∫ a, H y a ∂P| ≤ δ := by
      have h := sq_integral_mul_le (ν := P) (c := fun _ => 1) (f := H y)
        (fun _ => zero_le_one) (integrable_const 1) (hHL y).aestronglyMeasurable
        (by simpa only [one_mul] using (hHL y).integrable_sq)
      simp only [one_mul, integral_const, probReal_univ, one_smul] at h
      exact abs_le_of_sq_le_sq (h.trans (hHs y)) hδ
    have h4 : μ y = ∫ a, G y a ∂P - ∫ a, H y a ∂P := by
      rw [← integral_sub ((hGL y).integrable one_le_two) ((hHL y).integrable one_le_two)]
      exact integral_congr_ae (Eventually.of_forall fun a => by simp only [hH, sub_sub_cancel])
    rw [h4]
    exact (abs_sub _ _).trans (by linarith [hmean y])
  have hI := integral_sq_weight_le (ν := volume) (P := P) hw0 hwm hwi hHm hHL hHs
  have hIII := integral_sq_local_le F hT hB hBb hBs hwm hw0 hwi hw1 hwb
  set I : CoeffSpace 2 → ℝ := fun a => ∫ y, w y * H y a with hIdef
  set III : CoeffSpace 2 → ℝ := fun a => ∫ y, w y * (B y a - μ y) with hIIIdef
  set II : ℝ := ∫ y, w y * μ y with hIIdef
  have hwμ : Integrable fun y => w y * μ y :=
    hwi.mul_bdd hμm.aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hμb y)
  have hII : |II| ≤ δ + μ₀ := by
    have h := norm_integral_le_of_norm_le (μ := volume) (f := fun y => w y * μ y)
      (hwi.const_mul (δ + μ₀)) (Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_of_nonneg (hw0 y), Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hμb y) (hw0 y))
    rwa [integral_const_mul, hw1, mul_one, Real.norm_eq_abs] at h
  have hsplit : Z = I + (III + fun _ => II) := by
    funext a
    have i1 : Integrable fun y => w y * B y a :=
      hwi.mul_bdd (hBm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hBb y a)
    have i2 : Integrable fun y => w y * H y a := by
      simp only [hH, mul_sub]
      exact (hZi a).sub i1
    have i3 : Integrable fun y => w y * (B y a - μ y) := by
      simp only [mul_sub]
      exact i1.sub hwμ
    have i4 : Integrable fun y => w y * (B y a - μ y) + w y * μ y := i3.add hwμ
    simp only [Pi.add_apply, hIdef, hIIIdef, hIIdef]
    rw [hZ, ← integral_add i3 hwμ, ← integral_add i2 i4]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hH]
    ring
  have hIe : eLpNorm I 2 P ≤ ENNReal.ofReal δ := by
    refine eLpNorm_two_le_of_sq hI.1 hδ (hI.2.trans ?_)
    have h : ∫ y, w y * ∫ a, H y a ^ 2 ∂P ≤ δ ^ 2 := by
      have e : ∫ y, w y * δ ^ 2 = δ ^ 2 := by rw [integral_mul_const, hw1, one_mul]
      refine le_of_le_of_eq (integral_mono_of_nonneg (Eventually.of_forall fun y => ?_)
        (hwi.mul_const _) (Eventually.of_forall fun y => ?_)) e
      · exact mul_nonneg (hw0 y) (integral_nonneg fun _ => sq_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hHs y) (hw0 y)
    rwa [hw1, one_mul]
  have hIIIe : eLpNorm III 2 P ≤ ENNReal.ofReal (4 * (δ + g) * s) := by
    refine eLpNorm_two_le_of_sq hIII.1 (mul_nonneg (by positivity) hs) (hIII.2.trans ?_)
    refine (mul_le_mul_of_nonneg_left hsT (by positivity)).trans (le_of_eq ?_)
    ring
  have hIIe : eLpNorm (fun _ : CoeffSpace 2 => II) 2 P ≤ ENNReal.ofReal (δ + μ₀) := by
    refine eLpNorm_two_le_of_sq (memLp_const II) (add_nonneg hδ hμ) ?_
    rw [integral_const, probReal_univ, one_smul]
    exact sq_le_sq' (abs_le.1 hII).1 (abs_le.1 hII).2
  have h0 : 0 ≤ 4 * (δ + g) * s := mul_nonneg (by positivity) hs
  have h1 : 0 ≤ δ + μ₀ := add_nonneg hδ hμ
  rw [hsplit, ENNReal.ofReal_add hδ (add_nonneg h0 h1), ENNReal.ofReal_add h0 h1]
  exact (eLpNorm_add_le one_le_two).trans (add_le_add hIe
    ((eLpNorm_add_le one_le_two).trans (add_le_add hIIIe hIIe)))

/-- A matrix entry of a local field, centered at a constant, is a local field. -/
theorem isLocalField_entry_sub {T : ℝ} {A : Vec 2 → CoeffSpace 2 → Mat 2} {j i : Fin 2}
    (h : ∀ k : Fin 2 → ℤ, Measurable[(inferInstance : MeasurableSpace (Vec 2)).prod
      (coeffSigma 2 (localCube T k).toSet)]
      ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator fun z => A z.1 z.2 j i))
    (s : ℝ) : IsLocalField T fun y a => A y a j i - s := by
  intro k
  have e : ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator
        fun z => A z.1 z.2 j i - s) =
      fun z => ({z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k}.indicator
          (fun z => A z.1 z.2 j i)) z - (piece T k).indicator (fun _ => s) z.1 := by
    funext z
    by_cases hz : nearest T z.1 = k
    · have h1 : z ∈ {z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k} := hz
      have h2 : z.1 ∈ piece T k := hz
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : z ∉ {z : Vec 2 × CoeffSpace 2 | nearest T z.1 = k} := hz
      have h2 : z.1 ∉ piece T k := hz
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_self]
  rw [e]
  have hk := h k
  let _ : MeasurableSpace (CoeffSpace 2) := coeffSigma 2 (localCube T k).toSet
  exact hk.sub ((measurable_const.indicator (measurableSet_piece T k)).comp measurable_fst)

end HDHC.Plane.P11
