module

public import HDHC.Statements.Walk.MarkPairing
public import HDHC.Proofs.Walk.MarkPairing.Source
public import HDHC.Proofs.Walk.MarkPairing.Law
public import HDHC.Proofs.Walk.WalkProjection.Sum
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.EnvironmentTranspose
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Pairing with the mark: proof

Target `HDHC.MarkPairing.Stmt`. The adjoint solution is the mean of the mark, and the mean of the
absolute value of the mark decays in the start with a constant that does not depend on the sample.
This gives absolute convergence against every `G` in `L²`; the identity then follows by summing over
the starts, and `G` is replaced by its projection on the record. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC

open W8 in
theorem MarkPairing.proof : MarkPairing.Stmt := by
  classical
  intro d s hd n S _ _ E K U hK hU hE p x₀ t a c B ht hB hsupp Ξ _ ν _ P path mz hPm hpathm
    hmzm hlaw hmz G hGm hG f₀ F
  have ht0 : 0 < t := by linarith
  set o : Observation d := Observation.flux a c with ho
  set Bf : Finset (Fin d → ℤ) := hB.toFinset with hBf
  have ha : ∀ z ∉ Bf, a z = 0 := fun z hz => (hsupp z (by simpa [hBf] using hz)).1
  have hc : ∀ z ∉ Bf, c z = 0 := fun z hz => (hsupp z (by simpa [hBf] using hz)).2
  have hQ := hE.isProbabilityMeasure
  set Q : Measure (Sample d S) := E.law with hQdef
  set E' : WalkEnv d n S := E.transpose with hE'def
  have hE' : E'.IsEnvironment s K U := (EnvironmentTranspose.proof d n s S E K U hE).1
  have hM := isMeasurableEnv hE
  set c1 : ℝ := max s.c 1 with hc1
  have hc11 : 1 ≤ c1 := le_max_right _ _
  -- the good samples
  have hgood : ∀ᵐ x ∂Q,
      IsNetworkField U c1 E.rateBound (E.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x) ∧
      IsNetworkField U c1 E.rateBound (fun z => (E.field x z)ᵀ) (E.weights x) := by
    have h1 : ∀ᵐ x ∂Q,
        IsNetworkField U s.c E.rateBound (fun z => (E.field x z)ᵀ) (E.weights x) :=
      hE'.isNetworkField
    filter_upwards [hE.isNetworkField, hE.isSpeedMass, h1] with x a1 a2 a3
    exact ⟨isNetworkField_mono a1 (le_max_left _ _) (by positivity),
      isSpeedMass_mono a2 (le_max_left _ _) (by positivity) a1.one_le_H,
      isNetworkField_mono a3 (le_max_left _ _) (by positivity)⟩
  have hnet : ∀ x, (E'.walk t x).net = globalNet (fun z => (E.field x z)ᵀ) := fun _ => rfl
  have hadm : ∀ x, IsNetworkField U c1 E.rateBound (fun z => (E.field x z)ᵀ) (E.weights x) →
      (∀ y, contactArea d n ≤ E.mass x y) → (E'.walk t x).IsAdmissible := fun x h1 h2 =>
    ((GlobalNetwork.proof d n hd _ fun z => (h1.regular z).isNetwork).2.2.2.2.2.2 U c1
      E.rateBound t (E.weights x) (E.mass x) h1 ht0 h2).1
  have hκ : 0 < 2 * E.rateBound := by
    obtain ⟨x, hx⟩ := hgood.exists
    exact (hadm x hx.2.2 hx.2.1.area_le).clock_pos
  -- the mark and its mean
  set J : ℕ := 2 * d + 1 with hJ
  obtain ⟨CZ, hCZ0, hCZ⟩ := exists_lexpect_mark_le (n := n) ha hc U t (2 * E.rateBound) ht hκ J
  set Z : Sample d S → Contact d n → List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ :=
    fun x y l => E.fluxMark U t a c x y l with hZ
  have hZeq : ∀ x y l, Z x y l = (E'.walk t x).mark (slopeData a) (currentData U c) y l :=
    fun _ _ _ => rfl
  set Pw : Contact d n → ℝ := fun y => ((1 + (latticeSize y.1 : ℝ)) ^ J)⁻¹ with hPw
  set Wd : Contact d n → ℝ := fun y => ((1 + (latticeSize y.1 : ℝ)) ^ (2 * d))⁻¹ with hWd
  have hPw0 : ∀ y, 0 ≤ Pw y := fun y => by positivity
  have hWd0 : ∀ y, 0 ≤ Wd y := fun y => by positivity
  have hPW : ∀ y, (1 + (latticeSize y.1 : ℝ)) * Pw y = Wd y := fun y => by
    have h1 : (1 : ℝ) + latticeSize y.1 ≠ 0 := by positivity
    simp only [hPw, hWd, hJ]
    rw [pow_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ h1, mul_one]
  have hPwWd : ∀ y, Pw y ≤ Wd y := fun y => by
    rw [← hPW]
    exact le_mul_of_one_le_left (hPw0 y)
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hmark : ∀ᵐ x ∂Q, ∀ y, (E'.walk t x).lexpect y (fun l => ENNReal.ofReal |Z x y l|) ≤
      ENNReal.ofReal (CZ * Pw y) := by
    filter_upwards [hgood] with x hx y
    exact hCZ _ (E'.walk t x) (hadm x hx.2.2 hx.2.1.area_le) (hnet x) rfl rfl hx.2.1.area_le y
  have hint : ∀ᵐ x ∂Q, ∀ y, (E'.walk t x).Integrable y (Z x y) := by
    filter_upwards [hmark] with x hx y
    exact lt_of_le_of_lt (hx y) ENNReal.ofReal_lt_top
  have hadj : ∀ᵐ x ∂Q, ∀ y, E.adjoint U t o x y = (E'.walk t x).expect y (Z x y) := by
    filter_upwards [hgood] with x hx y
    have hW := hadm x hx.2.2 hx.2.1.area_le
    have hfin : {e : (Fin d → ℤ) × Contact d n × Contact d n |
        (E'.walk t x).net.rate e.1 e.2.1 e.2.2 ≠ 0 ∧
          slopeData a e.1 e.2.1 ≠ slopeData a e.1 e.2.2}.Finite := by
      refine Set.Finite.subset (s := (fun q : (Fin d → ℤ) × Terminal d n × Terminal d n =>
        (q.1, glue q.1 q.2.1, glue q.1 q.2.2)) '' (↑Bf ×ˢ Set.univ))
        ((Bf.finite_toSet.prod Set.finite_univ).image _) ?_
      rintro ⟨z, v, v'⟩ ⟨h1, h2⟩
      obtain ⟨b, b', hb, hb'⟩ := exists_glue_of_rate_ne_zero
        (M := fun z => (E.field x z)ᵀ) h1
      have hz : z ∈ Bf := by
        by_contra hz
        exact h2 (by simp [slopeData, ha z hz, vecDot])
      exact ⟨(z, b, b'), ⟨hz, Set.mem_univ _⟩, by simp [hb, hb']⟩
    have hf : ∀ z ∉ Bf, (√U)⁻¹ • flatCurrent (n := n) (c z) = 0 := fun z hz => by
      funext i
      simp [hc z hz, flatCurrent, vecDot]
    have hkfin : (Function.support (currentData (n := n) U c)).Finite := by
      refine Set.Finite.subset (s := (fun q : (Fin d → ℤ) × Terminal d n => glue q.1 q.2) ''
        (↑Bf ×ˢ Set.univ)) ((Bf.finite_toSet.prod Set.finite_univ).image _) fun v hv => ?_
      obtain ⟨z, hz, b, hb⟩ := exists_of_glueSum_ne_zero hf hv
      exact ⟨(z, b), ⟨hz, Set.mem_univ _⟩, hb⟩
    have h1 := ((WalkMark.proof (Fin d → ℤ) (Contact d n) (E'.walk t x) hW (slopeData a)
      (currentData U c) hfin hkfin).1 y).2
    have h2 : ∀ v, (E'.walk t x).markSource (slopeData a) (currentData U c) v =
        o.source U (E.field x) (E.mass x) v := fun v =>
      markSource_eq_source (fun z => (hx.1.regular z).isNetwork) _ (hnet x) hW.regular ha hc U
        (E.mass x) v
    refine Eq.trans ?_ h1.symm
    change t * (E'.walk t x).resolvent (fun v => o.source U (E.field x) (E.mass x) v /
        E.mass x v) y = t * (E'.walk t x).resolvent (fun v =>
        (E'.walk t x).markSource (slopeData a) (currentData U c) v / E.mass x v) y
    simp only [h2]
  have hadjb : ∀ᵐ x ∂Q, ∀ y, |E.adjoint U t o x y| ≤ CZ * Pw y := by
    filter_upwards [hadj, hmark, hint, hgood] with x h1 h2 h3 hx y
    have hW := hadm x hx.2.2 hx.2.1.area_le
    have h4 : ∀ l, (E'.walk t x).pathWeight y l ≠ ∞ := fun l =>
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.le_tsum l).trans (KilledWalk.tsum_pathWeight hW y).le)
    have h5 : ∀ l, (E'.walk t x).pathWeight y l * ENNReal.ofReal |Z x y l| ≠ ∞ := fun l =>
      ENNReal.mul_ne_top (h4 l) ENNReal.ofReal_ne_top
    have h6 : ∀ l, ((E'.walk t x).pathWeight y l * ENNReal.ofReal |Z x y l|).toReal =
        ((E'.walk t x).pathWeight y l).toReal * |Z x y l| := fun l => by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    have h7 : Summable fun l => ((E'.walk t x).pathWeight y l).toReal * |Z x y l| :=
      (ENNReal.summable_toReal (h3 y).ne).congr h6
    have h8 : ∑' l, ((E'.walk t x).pathWeight y l).toReal * |Z x y l| ≤ CZ * Pw y := by
      rw [← tsum_congr h6, ← ENNReal.tsum_toReal_eq h5]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCZ0 (hPw0 y)) (h2 y)
    rw [h1]
    refine le_trans ?_ h8
    have h9 : ∀ l, ‖((E'.walk t x).pathWeight y l).toReal * Z x y l‖ =
        ((E'.walk t x).pathWeight y l).toReal * |Z x y l| := fun l => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have h10 := norm_tsum_le_tsum_norm (f := fun l =>
      ((E'.walk t x).pathWeight y l).toReal * Z x y l) (h7.congr fun l => (h9 l).symm)
    rw [tsum_congr h9] at h10
    exact h10
  -- the affine factor
  set Cp : ℝ := ∑ f : FacePlace d n, ∑ i, |(⟨f.1, true, f.2⟩ : Terminal d n).point i| with hCp
  have hCp0 : 0 ≤ Cp := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Cf : ℝ := ∑ i, |p i| * (1 + Cp + |x₀ i|) with hCf
  have hCf0 : 0 ≤ Cf := Finset.sum_nonneg fun _ _ => by positivity
  have hf₀ : ∀ y, |f₀ y| ≤ Cf * (1 + (latticeSize y.1 : ℝ)) := fun y => by
    have h1 : f₀ y = ∑ i, p i * (y.point i - x₀ i) := rfl
    rw [h1, hCf, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 : |(y.1 i : ℝ)| ≤ latticeSize y.1 := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast Finset.le_sup (f := fun i => (y.1 i).natAbs) (Finset.mem_univ i)
    have h3 : |(⟨y.2.1, true, y.2.2⟩ : Terminal d n).point i| ≤ Cp :=
      (Finset.single_le_sum
        (f := fun i => |(⟨y.2.1, true, y.2.2⟩ : Terminal d n).point i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum
          (f := fun f : FacePlace d n => ∑ i, |(⟨f.1, true, f.2⟩ : Terminal d n).point i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ y.2))
    have h4 : y.point i = (y.1 i : ℝ) + (⟨y.2.1, true, y.2.2⟩ : Terminal d n).point i := rfl
    have h5 : |y.point i - x₀ i| ≤ (latticeSize y.1 : ℝ) + Cp + |x₀ i| := by
      rw [h4]
      exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h2 h3)) le_rfl)
    have h6 : 0 ≤ (Cp + |x₀ i|) * (latticeSize y.1 : ℝ) := by positivity
    linarith only [h5, h6]
  -- moments
  obtain ⟨cm, hmom⟩ := lintegral_wsum_rpow d s.k s (q := c1 * 2) (by linarith)
  set Mm : ℝ≥0∞ := ENNReal.ofReal (c1 ^ 2) * ENNReal.ofReal ((2 * K) ^ cm) with hMm
  have hm0 : ∀ᵐ x ∂Q, ∀ y, 0 ≤ E.mass x y := by
    filter_upwards [hgood] with x hx y
    exact (contactArea_pos d n).le.trans (hx.2.1.area_le y)
  have hm2 : ∀ y : Contact d n, ∫⁻ x, ENNReal.ofReal (E.mass x y) ^ 2 ∂Q ≤ Mm := fun y => by
    have h1 : ∀ᵐ x ∂Q, ENNReal.ofReal (E.mass x y) ^ 2 ≤
        ENNReal.ofReal (c1 ^ 2) * ENNReal.ofReal (wsum E s.k x y.1) ^ (c1 * 2) := by
      filter_upwards [hgood, hm0] with x hx h0
      have hh : 1 ≤ wsum E s.k x y.1 := one_le_wsum hx.1.one_le_H _ _
      have h2 : E.mass x y ≤ c1 * wsum E s.k x y.1 ^ c1 := by
        refine le_trans ?_ (hx.2.1.mass_le y.1 _ (weightBound_wsum hx.1.one_le_H _ _))
        exact Finset.single_le_sum (f := fun f => E.mass x (y.1, f)) (fun _ _ => h0 _)
          (Finset.mem_univ y.2)
      rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) (by linarith),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_pow (h0 y)]
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (h0 y) h2 2).trans (le_of_eq ?_))
      rw [mul_pow, Real.rpow_mul (by linarith), Real.rpow_two]
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (hmom n S E K U hK hE y.1) _
  set MG : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |G x| ^ 2 ∂Q with hMG
  have hMGt : MG ≠ ∞ := by
    have h1 : ∫⁻ x, ‖G x‖ₑ ^ (2 : ℝ) ∂Q < ∞ := by
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num)
        (by norm_num) hG.eLpNorm_lt_top
      simpa using this
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h1)
    exact lintegral_congr fun x => by rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two]
  have hMmt : Mm ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hab : ∀ u v : ℝ≥0∞, u * v ≤ u ^ 2 + v ^ 2 := fun u v => by
    rcases le_total u v with h | h
    · exact le_add_left (by rw [sq]; exact mul_le_mul_left h _)
    · exact le_add_right (by rw [sq]; exact mul_le_mul_right h _)
  have hmG : ∀ y : Contact d n,
      ∫⁻ x, ENNReal.ofReal (E.mass x y) * ENNReal.ofReal |G x| ∂Q ≤ Mm + MG := fun y => by
    refine (lintegral_mono fun x => hab _ _).trans ?_
    rw [lintegral_add_left (((hM.mass y).ennreal_ofReal).pow_const _)]
    exact add_le_add (hm2 y) le_rfl
  have hWdsum : ∑' y : Contact d n, ENNReal.ofReal (Wd y) ≠ ∞ := by
    have h1 : ∑' y : Contact d n, ENNReal.ofReal (Wd y) =
        ∑' z : Fin d → ℤ, ∑' _f : FacePlace d n,
          ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹) :=
      ENNReal.tsum_prod' (f := fun y : Contact d n => ENNReal.ofReal (Wd y))
    have h2 : ∑' y : Contact d n, ENNReal.ofReal (Wd y) =
        (Fintype.card (FacePlace d n) : ℝ≥0∞) *
          ∑' z : Fin d → ℤ, ENNReal.ofReal (((1 + (latticeSize z : ℝ)) ^ (2 * d))⁻¹) := by
      rw [h1, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h2]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ne_top_of_le_ne_top (latticeSum_ne_top d) (tsum_inv_latticeSize_le d))
  -- the record
  have hfib : ∀ y x l, MeasurableSet ((fun ξ => path y ((P y).recordMap (ξ, x))) ⁻¹' {l}) :=
    fun y x l => ((hPm y).comp measurable_prodMk_right) (hpathm y l)
  have hlaw' : ∀ᵐ x ∂Q, ∀ y l, ν ((fun ξ => path y ((P y).recordMap (ξ, x))) ⁻¹' {l}) =
      (E'.walk t x).pathWeight y l := by
    rw [ae_all_iff]
    exact fun y => hlaw y
  have hmzae : ∀ᵐ x ∂Q, ∀ y, ∀ᵐ ξ ∂ν, mz y ((P y).recordMap (ξ, x)) =
      E.mass x y * Z x y (path y ((P y).recordMap (ξ, x))) := by
    rw [ae_all_iff]
    intro y
    have h1 := (Measure.measurePreserving_swap (μ := Q)
      (ν := ν)).quasiMeasurePreserving.ae (hmz y)
    exact Measure.ae_ae_of_ae_prod h1
  have hmzm' : ∀ y, Measurable fun q => mz y ((P y).recordMap q) := fun y =>
    (hmzm y).comp (hPm y)
  -- absolute convergence
  set T : Contact d n → ℝ≥0∞ := fun y => (Mm + MG) * ENNReal.ofReal (CZ * Cf * Wd y) with hT
  have hTsum : ∑' y, T y ≠ ∞ := by
    have h1 : ∀ y, T y = (Mm + MG) * ENNReal.ofReal (CZ * Cf) * ENNReal.ofReal (Wd y) :=
      fun y => by rw [hT]; simp only []; rw [ENNReal.ofReal_mul (mul_nonneg hCZ0 hCf0), mul_assoc]
    rw [tsum_congr h1, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hMmt, hMGt⟩)
      ENNReal.ofReal_ne_top) hWdsum
  have hkey : ∀ y, ∀ᵐ x ∂Q, ENNReal.ofReal (E.mass x y) * ENNReal.ofReal (CZ * Pw y) *
      (ENNReal.ofReal |f₀ y| * ENNReal.ofReal |G x|) ≤
      (ENNReal.ofReal (E.mass x y) * ENNReal.ofReal |G x|) * ENNReal.ofReal (CZ * Cf * Wd y) := by
    intro y
    refine Filter.Eventually.of_forall fun x => ?_
    have h1 : ENNReal.ofReal (CZ * Pw y) * ENNReal.ofReal |f₀ y| ≤
        ENNReal.ofReal (CZ * Cf * Wd y) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hCZ0 (hPw0 y)), ← hPW]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (mul_le_mul_of_nonneg_left (hf₀ y) (mul_nonneg hCZ0 (hPw0 y))).trans (le_of_eq ?_)
      ring
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 (ENNReal.ofReal (E.mass x y) *
      ENNReal.ofReal |G x|))
    ring
  have hFm : ∀ y, Measurable fun q : Ξ × Sample d S =>
      ENNReal.ofReal (|mz y ((P y).recordMap q)| * |f₀ y| * |G q.2|) := fun y =>
    ((((hmzm' y).norm).mul_const _).mul (hGm.comp measurable_snd).norm).ennreal_ofReal
  have hterm : ∀ y, ∫⁻ q, ENNReal.ofReal (|mz y ((P y).recordMap q)| * |f₀ y| * |G q.2|)
      ∂ν.prod Q ≤ T y := fun y => by
    rw [lintegral_prod_symm _ (hFm y).aemeasurable]
    have h1 : ∀ᵐ x ∂Q, ∫⁻ ξ, ENNReal.ofReal (|mz y ((P y).recordMap (ξ, x))| * |f₀ y| * |G x|)
        ∂ν ≤ (ENNReal.ofReal (E.mass x y) * ENNReal.ofReal |G x|) *
          ENNReal.ofReal (CZ * Cf * Wd y) := by
      filter_upwards [hmzae, hlaw', hmark, hm0, hkey y] with x a1 a2 a3 a4 a5
      have h2 : ∀ᵐ ξ ∂ν, ENNReal.ofReal (|mz y ((P y).recordMap (ξ, x))| * |f₀ y| * |G x|) =
          ENNReal.ofReal |Z x y (path y ((P y).recordMap (ξ, x)))| *
            (ENNReal.ofReal (E.mass x y) * (ENNReal.ofReal |f₀ y| * ENNReal.ofReal |G x|)) := by
        filter_upwards [a1 y] with ξ hξ
        rw [hξ, abs_mul, abs_of_nonneg (a4 y),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (a4 y) (abs_nonneg _)) (abs_nonneg _)),
          ENNReal.ofReal_mul (mul_nonneg (a4 y) (abs_nonneg _)), ENNReal.ofReal_mul (a4 y)]
        ring
      rw [lintegral_congr_ae h2, lintegral_mul_const' _ _ (ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)),
        lintegral_path_law (E'.walk t x) y (hfib y x) (a2 y)
          (fun l => ENNReal.ofReal |Z x y l|)]
      refine (mul_le_mul_left (a3 y) _).trans (le_trans (le_of_eq ?_) a5)
      ring
    refine (lintegral_mono_ae h1).trans ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_left (hmG y) _
  have hfirst : ∑' y, ∫⁻ q, ENNReal.ofReal (|mz y ((P y).recordMap q)| * |f₀ y| * |G q.2|)
      ∂ν.prod Q < ∞ :=
    lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) hTsum.lt_top
  refine ⟨hfirst, ?_, ?_⟩
  -- all starts give the observation
  · have hsm : ∀ᵐ x ∂Q, Summable fun y => E.mass x y * Wd y := by
      have h1 : ∫⁻ x, ∑' y, ENNReal.ofReal (E.mass x y) * ENNReal.ofReal (Wd y) ∂Q ≠ ∞ := by
        rw [lintegral_tsum fun y => (((hM.mass y).ennreal_ofReal).mul_const _).aemeasurable]
        refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2
          ⟨hMmt, ENNReal.one_ne_top⟩) hWdsum) ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_left ?_ _
        refine (lintegral_mono fun x => (by
          simpa using hab (ENNReal.ofReal (E.mass x y)) 1 :
          ENNReal.ofReal (E.mass x y) ≤ ENNReal.ofReal (E.mass x y) ^ 2 + 1)).trans ?_
        rw [lintegral_add_left (((hM.mass y).ennreal_ofReal).pow_const _), lintegral_one,
          measure_univ]
        exact add_le_add (hm2 y) le_rfl
      have h2 := ae_lt_top (Measurable.tsum fun y =>
        ((hM.mass y).ennreal_ofReal).mul_const _) h1
      filter_upwards [h2, hm0] with x hx h0
      refine (ENNReal.summable_toReal hx.ne).congr fun y => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 y), ENNReal.toReal_ofReal (hWd0 y)]
    filter_upwards [hsm, hm0, hadjb, hgood] with x h1 h0 h2 hx
    have hW := hadm x hx.2.2 hx.2.1.area_le
    set w : Contact d n → ℝ := E.adjoint U t o x with hw
    have hsf : Summable fun y => E.mass x y * f₀ y * w y := by
      refine Summable.of_norm_bounded (h1.mul_left (CZ * Cf)) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (h0 y), ← hPW]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hf₀ y) (h0 y)) (h2 y) (abs_nonneg _)
        (mul_nonneg (h0 y) (mul_nonneg hCf0 (by positivity)))).trans (le_of_eq ?_)
      ring
    obtain ⟨hgfin, hg0⟩ := flux_source_facts (fun z => (hx.1.regular z).isNetwork) ha hc U
      (E.mass x)
    obtain ⟨s1, e1⟩ := tsum_mass_mul_resolvent (E'.walk t x) hW hgfin hg0
    have hmw : ∀ y, E.mass x y * w y = t * ((E'.walk t x).mass y *
        (E'.walk t x).resolvent (fun v => o.source U (E.field x) (E.mass x) v /
          (E'.walk t x).mass v) y) := fun y => by
      change E.mass x y * (t * (E'.walk t x).resolvent (fun v =>
        o.source U (E.field x) (E.mass x) v / E.mass x v) y) =
        t * (E.mass x y * (E'.walk t x).resolvent (fun v =>
          o.source U (E.field x) (E.mass x) v / E.mass x v) y)
      ring
    have hsw : Summable fun y => E.mass x y * w y := by
      rw [funext hmw]
      exact s1.mul_left t
    have hsw0 : ∑' y, E.mass x y * w y = 0 := by
      rw [tsum_congr hmw, tsum_mul_left]
      exact mul_eq_zero_of_right _ e1
    have hobs := (AdjointObservation.proof d n s.k U E.rateBound c1 c1 t (E.field x)
      (E.weights x) (E.mass x) hd ht hx.1 hx.2.1).2.1 a c B p hB hsupp
    have h3 : ∀ y, E.mass x y * w y * vecDot p y.point =
        E.mass x y * f₀ y * w y + vecDot p x₀ * (E.mass x y * w y) := fun y => by
      have h4 : f₀ y = vecDot p y.point - vecDot p x₀ := by
        change ∑ i, p i * (y.point i - x₀ i) = ∑ i, p i * y.point i - ∑ i, p i * x₀ i
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
      rw [h4]
      ring
    have h5 : ∑' y, E.mass x y * w y * vecDot p y.point = ∑' y, E.mass x y * f₀ y * w y := by
      rw [tsum_congr h3, hsf.tsum_add (hsw.mul_left _), tsum_mul_left, hsw0, mul_zero, add_zero]
    change t⁻¹ * ∑' y : (Set.univ : Set (Contact d n)), E.mass x y * f₀ y * w y = _
    rw [tsum_univ fun y => E.mass x y * f₀ y * w y, ← h5]
    exact hobs.symm
  -- the identity for a set of starts
  · intro D
    have hGi : Integrable (fun q : Ξ × Sample d S => G q.2) (ν.prod Q) :=
      (measurePreserving_snd (μ := ν) (ν := Q)).integrable_comp_of_integrable
        (hG.integrable one_le_two)
    have hHi : ∀ y, Integrable (fun q => mz y ((P y).recordMap q) * f₀ y * G q.2)
        (ν.prod Q) := fun y => by
      refine ⟨((((hmzm' y).mul_const _).mul (hGm.comp measurable_snd))).aestronglyMeasurable, ?_⟩
      change ∫⁻ q, ‖mz y ((P y).recordMap q) * f₀ y * G q.2‖ₑ ∂ν.prod Q < ∞
      have h1 : ∀ q : Ξ × Sample d S, ‖mz y ((P y).recordMap q) * f₀ y * G q.2‖ₑ =
          ENNReal.ofReal (|mz y ((P y).recordMap q)| * |f₀ y| * |G q.2|) := fun q => by
        rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul]
      rw [lintegral_congr h1]
      exact lt_of_le_of_lt (ENNReal.le_tsum (f := fun y => ∫⁻ q,
        ENNReal.ofReal (|mz y ((P y).recordMap q)| * |f₀ y| * |G q.2|) ∂ν.prod Q) y) hfirst
    have hgm : ∀ y : Contact d n, Measurable fun x =>
        E.mass x y * f₀ y * E.adjoint U t o x y * G x := fun y =>
      (((hM.mass y).mul_const _).mul (hM.adjoint U t o y)).mul hGm
    have hfin : ∑' y : D, ∫⁻ x, ‖E.mass x y * f₀ y * E.adjoint U t o x y * G x‖ₑ ∂Q ≠ ∞ := by
      refine ne_top_of_le_ne_top hTsum
        (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
          (f := (Subtype.val : D → Contact d n)) Subtype.val_injective T))
      refine ENNReal.tsum_le_tsum fun y => ?_
      have h1 : ∀ᵐ x ∂Q, ‖E.mass x y * f₀ y * E.adjoint U t o x y * G x‖ₑ ≤
          (ENNReal.ofReal (E.mass x y) * ENNReal.ofReal |G x|) *
            ENNReal.ofReal (CZ * Cf * Wd y) := by
        filter_upwards [hm0, hadjb, hkey y] with x h0 h2 h3
        refine le_trans ?_ h3
        rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (h0 y),
          ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (h0 y) (abs_nonneg _)) (abs_nonneg _)),
          ENNReal.ofReal_mul (mul_nonneg (h0 y) (abs_nonneg _)), ENNReal.ofReal_mul (h0 y)]
        refine le_trans (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal (h2 y)) _) _)
          (le_of_eq ?_)
        ring
      refine (lintegral_mono_ae h1).trans ?_
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_left (hmG y) _
    have hL : ∫ x, F D x * G x ∂Q =
        t⁻¹ * ∑' y : D, ∫ x, E.mass x y * f₀ y * E.adjoint U t o x y * G x ∂Q := by
      have h1 : ∀ x, F D x * G x =
          t⁻¹ * ∑' y : D, E.mass x y * f₀ y * E.adjoint U t o x y * G x := fun x => by
        change t⁻¹ * (∑' y : D, E.mass x y * f₀ y * E.adjoint U t o x y) * G x = _
        rw [mul_assoc, ← tsum_mul_right]
      rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_const_mul,
        integral_tsum (fun y : D => (hgm y).aestronglyMeasurable) hfin]
    rw [hL]
    refine congrArg _ (tsum_congr fun y => ?_)
    set y' : Contact d n := y.1 with hy'
    have hmR0 : MeasurableSpace.comap (P y').recordMap inferInstance ≤
        (Prod.instMeasurableSpace : MeasurableSpace (Ξ × Sample d S)) := (hPm y').comap_le
    set h : Ξ × Sample d S → ℝ := fun q => mz y' ((P y').recordMap q) * f₀ y' with hh
    have hhm : StronglyMeasurable[MeasurableSpace.comap (P y').recordMap inferInstance] h :=
      (((hmzm y').comp (comap_measurable (P y').recordMap)).mul_const _).stronglyMeasurable
    have h1 : ∫ x, E.mass x y' * f₀ y' * E.adjoint U t o x y' * G x ∂Q =
        ∫ q, h q * G q.2 ∂ν.prod Q := by
      rw [integral_prod_symm (fun q => h q * G q.2) (hHi y')]
      refine integral_congr_ae ?_
      filter_upwards [hmzae, hlaw', hint, hadj] with x a1 a2 a3 a4
      have h2 : ∫ ξ, mz y' ((P y').recordMap (ξ, x)) ∂ν = E.mass x y' * E.adjoint U t o x y' := by
        rw [integral_congr_ae (a1 y'), integral_const_mul,
          integral_path_law (E'.walk t x) y' (hfib y' x) (a2 y') (a3 y'), a4 y']
      change _ = ∫ ξ, mz y' ((P y').recordMap (ξ, x)) * f₀ y' * G x ∂ν
      rw [integral_mul_const, integral_mul_const, h2]
      ring
    rw [h1]
    have h2 := condExp_mul_of_stronglyMeasurable_left (μ := ν.prod Q) (f := h)
      (g := fun q => G q.2) hhm (hHi y') hGi
    calc ∫ q, h q * G q.2 ∂ν.prod Q
        = ∫ q, (ν.prod Q)[h * fun q => G q.2 |
            MeasurableSpace.comap (P y').recordMap inferInstance] q ∂ν.prod Q :=
          (integral_condExp hmR0).symm
      _ = ∫ q, h q * (ν.prod Q)[fun q => G q.2 |
            MeasurableSpace.comap (P y').recordMap inferInstance] q ∂ν.prod Q :=
          integral_congr_ae h2

end HDHC
