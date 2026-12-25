module

public import HDHC.Defs.Walk.Iteration
public import HDHC.Proofs.Walk.IterationLimit.Cells
public import HDHC.Proofs.Walk.IterationLimit.Constant
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Facts for the choice of the weights

Helpers for `IterationChoice.Stmt`: the mean mass of a face, the size of an affine function on a
face, and the uniform weights on a box.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W9

variable {d n : ℕ}

/-- The number of cells of a lattice box. -/
theorem card_latticeBox (k : ℕ) (z : Fin d → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ d := by
  rw [latticeBox, Pi.card_Icc]
  have : ∀ i : Fin d, (Finset.Icc (z i - (k : ℤ)) (z i + k)).card = 2 * k + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  simp [this]

theorem latticeSize_le_of_mem {k : ℕ} {z : Fin d → ℤ} (hz : z ∈ latticeBox k 0) :
    latticeSize z ≤ k := by
  rw [W3.mem_latticeBox] at hz
  refine Finset.sup_le fun i _ => ?_
  have := hz i
  simp only [Pi.zero_apply] at this
  omega

/-- The uniform weights on the box of radius `l`. -/
noncomputable def boxWeight (l : ℕ) (z : Fin d → ℤ) : ℝ :=
  if z ∈ latticeBox l 0 then ((latticeBox (d := d) l 0).card : ℝ)⁻¹ else 0

theorem boxWeight_nonneg (l : ℕ) (z : Fin d → ℤ) : 0 ≤ boxWeight l z := by
  unfold boxWeight
  split
  · positivity
  · exact le_rfl

theorem boxWeight_of_notMem {l : ℕ} {z : Fin d → ℤ} (hz : z ∉ latticeBox l 0) :
    boxWeight l z = 0 := ite_eq_right hz

theorem card_box_pos (l : ℕ) : (0 : ℝ) < ((latticeBox (d := d) l 0).card : ℝ) := by
  rw [card_latticeBox]
  positivity

theorem sum_boxWeight (l : ℕ) : ∑ z ∈ latticeBox (d := d) l 0, boxWeight l z = 1 := by
  rw [Finset.sum_congr rfl fun z hz => show boxWeight l z =
    ((latticeBox (d := d) l 0).card : ℝ)⁻¹ from ite_eq_left hz, Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ (card_box_pos l).ne']

theorem isAverageWeight_boxWeight (l : ℕ) : IsAverageWeight (boxWeight (d := d) l) where
  nonneg := boxWeight_nonneg l
  finite := (latticeBox (d := d) l 0).finite_toSet.subset fun z hz => by
    by_contra h
    exact hz (boxWeight_of_notMem h)
  sum := by
    rw [tsum_eq_sum fun z hz => boxWeight_of_notMem hz]
    exact sum_boxWeight l

/-- `Σ π_z² ≤ l^{-d}`. -/
theorem sum_sq_boxWeight_le {l : ℕ} (hl : 1 ≤ l) :
    ∑ z ∈ latticeBox (d := d) l 0, boxWeight l z ^ 2 ≤ ((l : ℝ) ^ d)⁻¹ := by
  have h1 : ∑ z ∈ latticeBox (d := d) l 0, boxWeight l z ^ 2 =
      ((latticeBox (d := d) l 0).card : ℝ)⁻¹ := by
    have h2 : ∀ z ∈ latticeBox (d := d) l 0, boxWeight l z ^ 2 =
        ((latticeBox (d := d) l 0).card : ℝ)⁻¹ * boxWeight l z := by
      intro z hz
      rw [sq]
      congr 1
      exact ite_eq_left hz
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, sum_boxWeight, mul_one]
  rw [h1, card_latticeBox]
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  refine inv_anti₀ (pow_pos hl0 d) ?_
  push_cast
  exact pow_le_pow_left₀ hl0.le (by linarith) d

/-- An average of numbers with a common bound. -/
theorem lintegral_tsum_boxWeight_le {X : Type*} [MeasurableSpace X] {μ : Measure X} (l : ℕ)
    (f : (Fin d → ℤ) → X → ℝ) (hf : ∀ z, Measurable (f z)) {M : ℝ≥0∞}
    (h : ∀ z ∈ latticeBox l 0, ∫⁻ x, ENNReal.ofReal (f z x) ∂μ ≤ M) :
    ∫⁻ x, ∑' z, ENNReal.ofReal (boxWeight l z * f z x) ∂μ ≤ M := by
  have h1 : ∀ x, ∑' z, ENNReal.ofReal (boxWeight l z * f z x) =
      ∑ z ∈ latticeBox l 0, ENNReal.ofReal (boxWeight l z) * ENNReal.ofReal (f z x) := by
    intro x
    rw [tsum_eq_sum (s := latticeBox l 0) fun z hz => by simp [boxWeight_of_notMem hz]]
    exact Finset.sum_congr rfl fun z _ => ENNReal.ofReal_mul (boxWeight_nonneg l z)
  simp only [h1]
  rw [lintegral_finsetSum _ fun z _ => ((hf z).ennreal_ofReal.const_mul _)]
  refine (Finset.sum_le_sum fun z hz => ?_).trans_eq (show
    ∑ z ∈ latticeBox (d := d) l 0, ENNReal.ofReal (boxWeight l z) * M = M by
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun z _ => boxWeight_nonneg l z,
      sum_boxWeight, ENNReal.ofReal_one, one_mul])
  rw [lintegral_const_mul _ (hf z).ennreal_ofReal]
  exact mul_le_mul_right (h z hz) _

/-- `|p · y|² ≤ d |p|² (l + 1)²` for `y ∈ P_z`, `|z|_∞ ≤ l`. -/
theorem sq_vecDot_point_le (p : Vec d) {z : Fin d → ℤ} {l : ℕ} (hz : latticeSize z ≤ l)
    (c : FacePlace d n) :
    vecDot p (Contact.point ((z, c) : Contact d n)) ^ 2 ≤ d * vecNormSq p * ((l : ℝ) + 1) ^ 2 := by
  have h1 : ∀ i, Contact.point ((z, c) : Contact d n) i ^ 2 ≤ ((l : ℝ) + 1) ^ 2 := by
    intro i
    have h2 : (z i).natAbs ≤ l :=
      (Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans hz
    have h3 : |(z i : ℝ)| ≤ l := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast h2
    have h4 := Terminal.point_mem (⟨c.1, true, c.2⟩ : Terminal d n) i
    refine sq_le_sq' ?_ ?_ <;>
    · have h5 := abs_le.1 h3
      have h6 := abs_le.1 h4
      simp only [Contact.point, Pi.add_apply, intVec]
      linarith [h5.1, h5.2, h6.1, h6.2]
  have h7 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p (Contact.point ((z, c) : Contact d n))
  have h8 : ∑ i, p i ^ 2 = vecNormSq p := by simp [vecNormSq, vecDot, sq]
  have h9 : ∑ i, Contact.point ((z, c) : Contact d n) i ^ 2 ≤ d * ((l : ℝ) + 1) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h1 i).trans_eq ?_
    simp
  rw [h8] at h7
  have h10 : 0 ≤ vecNormSq p := h8 ▸ Finset.sum_nonneg fun i _ => sq_nonneg _
  refine h7.trans ((mul_le_mul_of_nonneg_left h9 h10).trans_eq ?_)
  ring

variable {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-- The mass of a face has a mean of size `(2K)^c`, with `c` depending on `d` and `𝔰` only. -/
theorem lintegral_faceMass_le (d : ℕ) (s : WalkConst) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (E : WalkEnv d n S) (K U : ℝ), 1 ≤ K →
      E.IsEnvironment s K U → ∀ z : Fin d → ℤ,
        ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ∂E.law ≤ ENNReal.ofReal ((2 * K) ^ c) := by
  set c₁ : ℝ := max s.c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  set N : ℝ := c₁ * ((2 * s.k + 1) ^ d : ℕ) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨max (s.cH c₁) 0 + N, add_nonneg (le_max_right _ _) hN0, ?_⟩
  intro n S _ E K U hK hE z
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have hw : ∀ w, ∫⁻ x, ENNReal.ofReal (E.weights x w) ^ c₁ ∂E.law ≤
      ENNReal.ofReal ((2 * K) ^ max (s.cH c₁) 0) := by
    intro w
    have h := (measurePreserving_shift hE w).lintegral_comp
      (f := fun x => ENNReal.ofReal (E.weights x 0) ^ c₁)
      (((hE.measurable_weight.comp (measurable_pi_apply 0)).ennreal_ofReal).pow_const c₁)
    have h' : ∫⁻ x, ENNReal.ofReal (E.weights x w) ^ c₁ ∂E.law =
        ∫⁻ x, ENNReal.ofReal (E.weights x 0) ^ c₁ ∂E.law := by
      refine Eq.trans ?_ h
      simp only [WalkEnv.weights, shiftSample, zero_add]
    rw [h']
    exact (hE.moment c₁ hc₁1).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)))
  have hae : ∀ᵐ x ∂E.law, ENNReal.ofReal (faceSum z (E.mass x)) ≤
      ENNReal.ofReal c₁ * ∑ w ∈ latticeBox s.k z, ENNReal.ofReal (E.weights x w) ^ c₁ := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x hx hm
    have hne : (latticeBox s.k z).Nonempty := ⟨z, by
      rw [W3.mem_latticeBox]
      intro i
      omega⟩
    obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup' hne (E.weights x)
    set h := E.weights x y with hh
    have h1 : 1 ≤ h := hx.one_le_H y
    have h0 : 0 ≤ h := zero_le_one.trans h1
    have hle : faceSum z (E.mass x) ≤ s.c * h ^ s.c :=
      hm.mass_le z h fun w hw => hmax ▸ Finset.le_sup' (E.weights x) hw
    have hle' : faceSum z (E.mass x) ≤ c₁ * h ^ c₁ := by
      refine hle.trans ?_
      rcases le_or_gt s.c 0 with hs | hs
      · exact (mul_nonpos_of_nonpos_of_nonneg hs (Real.rpow_nonneg h0 _)).trans
          (mul_nonneg (by linarith) (Real.rpow_nonneg h0 _))
      · exact mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)) (Real.rpow_nonneg h0 _)
          (by linarith)
    refine (ENNReal.ofReal_le_ofReal hle').trans ?_
    rw [ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_rpow_of_nonneg h0 (by linarith)]
    exact mul_le_mul_right (Finset.single_le_sum
      (f := fun w => ENNReal.ofReal (E.weights x w) ^ c₁) (fun _ _ => zero_le) hy) _
  refine (lintegral_mono_ae hae).trans ?_
  have hm : ∀ w, Measurable fun x : Sample d S => ENNReal.ofReal (E.weights x w) ^ c₁ :=
    fun w => ((hE.measurable_weight.comp (measurable_pi_apply w)).ennreal_ofReal).pow_const c₁
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun w _ => hm w),
    lintegral_finsetSum _ fun w _ => hm w]
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ fun w _ => hw w) _).trans ?_
  rw [card_latticeBox, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by linarith), ← hN, ← ENNReal.ofReal_mul hN0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_add (by linarith), mul_comm ((2 * K) ^ max (s.cH c₁) 0)]
  exact mul_le_mul_of_nonneg_right (le_rpow_self_of_two_le h2K hN0)
    (Real.rpow_nonneg (by linarith) _)

/-- From the voltage `u_t` to the corrector `φ_t = u_t - p · x` on a face. -/
theorem lintegral_corr_le (hE : E.IsEnvironment s K U) {p : Vec d} {t : ℝ}
    (hvm : ∀ y, Measurable fun x => E.volt p t x y) {b : Sample d S → ℝ} (hb : Measurable b)
    {z : Fin d → ℤ} {l : ℕ} (hz : latticeSize z ≤ l) :
    ∫⁻ x, ENNReal.ofReal (faceSum z fun y => E.mass x y * (E.corr p t x y - b x) ^ 2) ∂E.law ≤
      2 * ∫⁻ x, ENNReal.ofReal
          (faceSum z fun y => E.mass x y * (E.volt p t x y - b x) ^ 2) ∂E.law +
        ENNReal.ofReal (2 * d * vecNormSq p * ((l : ℝ) + 1) ^ 2) *
          ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) ∂E.law := by
  set A : ℝ := 2 * d * vecNormSq p * ((l : ℝ) + 1) ^ 2 with hA
  have hA0 : 0 ≤ A := by
    have h : 0 ≤ vecNormSq p := by
      rw [vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
    rw [hA]
    exact mul_nonneg (mul_nonneg (by positivity) h) (sq_nonneg _)
  have hfm : Measurable fun x => ENNReal.ofReal (faceSum z (E.mass x)) :=
    (Finset.measurable_sum _ fun _ _ => hE.measurable_mass _).ennreal_ofReal
  have hgm : Measurable fun x => ENNReal.ofReal
      (faceSum z fun y => E.mass x y * (E.volt p t x y - b x) ^ 2) :=
    (Finset.measurable_sum _ fun _ _ => (hE.measurable_mass _).mul
      (((hvm _).sub hb).pow_const 2)).ennreal_ofReal
  have hpt : ∀ᵐ x ∂E.law,
      ENNReal.ofReal (faceSum z fun y => E.mass x y * (E.corr p t x y - b x) ^ 2) ≤
        2 * ENNReal.ofReal (faceSum z fun y => E.mass x y * (E.volt p t x y - b x) ^ 2) +
          ENNReal.ofReal A * ENNReal.ofReal (faceSum z (E.mass x)) := by
    filter_upwards [hE.isSpeedMass] with x hx
    have hm : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos d n).le.trans (hx.area_le y)
    have h1 : 0 ≤ faceSum z fun y => E.mass x y * (E.volt p t x y - b x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)
    have h2 : 0 ≤ faceSum z (E.mass x) := Finset.sum_nonneg fun _ _ => hm _
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hA0,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two h1) (mul_nonneg hA0 h2)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    have h3 := sq_vecDot_point_le p hz c
    have h4 : (E.corr p t x (z, c) - b x) ^ 2 ≤ 2 * (E.volt p t x (z, c) - b x) ^ 2 + A := by
      rw [WalkEnv.corr, hA]
      nlinarith [sq_nonneg (E.volt p t x (z, c) - b x +
        vecDot p (Contact.point ((z, c) : Contact d n)))]
    refine (mul_le_mul_of_nonneg_left h4 (hm _)).trans_eq ?_
    ring
  refine (lintegral_mono_ae hpt).trans_eq ?_
  rw [lintegral_add_left (hgm.const_mul _), lintegral_const_mul _ hgm,
    lintegral_const_mul _ hfm]

end HDHC.W9
