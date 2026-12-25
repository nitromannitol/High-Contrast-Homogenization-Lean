module

public import HDHC.Statements.Walk.MassVariance
public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Defs.Walk.Iteration
import HDHC.Proofs.Walk.IterationChoice.Facts

/-!
# Uniform weights on the cells of an ellipsoid

Helpers of the target `EarlierDecay.Stmt`: the weights of the iteration are uniform on the lattice
points of the ellipsoid `l A B(0,1)`; their number is at least the volume of the ellipsoid of half
the size, and (6.4) bounds the variance of the averages.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.K13

variable {d : ℕ}

/-! ## Uniform weights on a finite set -/

/-- The uniform weights on a finite set of cells. -/
noncomputable def setWeight (Z : Finset (Fin d → ℤ)) (z : Fin d → ℤ) : ℝ :=
  if z ∈ Z then (Z.card : ℝ)⁻¹ else 0

theorem setWeight_of_notMem {Z : Finset (Fin d → ℤ)} {z : Fin d → ℤ} (h : z ∉ Z) :
    setWeight Z z = 0 := ite_eq_right h

theorem setWeight_nonneg (Z : Finset (Fin d → ℤ)) (z : Fin d → ℤ) : 0 ≤ setWeight Z z := by
  unfold setWeight
  split
  · positivity
  · exact le_rfl

theorem sum_setWeight {Z : Finset (Fin d → ℤ)} (hZ : Z.Nonempty) : ∑ z ∈ Z, setWeight Z z = 1 := by
  have h : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  rw [Finset.sum_congr rfl fun z hz => show setWeight Z z = (Z.card : ℝ)⁻¹ from ite_eq_left hz,
    Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h.ne']

theorem isAverageWeight_setWeight {Z : Finset (Fin d → ℤ)} (hZ : Z.Nonempty) :
    IsAverageWeight (setWeight Z) where
  nonneg := setWeight_nonneg Z
  finite := Z.finite_toSet.subset fun z hz => by
    by_contra h
    exact hz (setWeight_of_notMem h)
  sum := by
    rw [tsum_eq_sum fun z hz => setWeight_of_notMem hz]
    exact sum_setWeight hZ

theorem sum_sq_setWeight {Z B : Finset (Fin d → ℤ)} (hZ : Z.Nonempty) (hB : Z ⊆ B) :
    ∑ z ∈ B, setWeight Z z ^ 2 = (Z.card : ℝ)⁻¹ := by
  rw [← Finset.sum_subset hB fun z _ hz => by rw [setWeight_of_notMem hz, zero_pow two_ne_zero]]
  have h : ∀ z ∈ Z, setWeight Z z ^ 2 = (Z.card : ℝ)⁻¹ * setWeight Z z := by
    intro z hz
    rw [sq, show setWeight Z z = (Z.card : ℝ)⁻¹ from ite_eq_left hz]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sum_setWeight hZ, mul_one]

theorem lintegral_tsum_setWeight_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Z : Finset (Fin d → ℤ)} (hZ : Z.Nonempty) (f : (Fin d → ℤ) → X → ℝ)
    (hf : ∀ z, Measurable (f z)) {M : ℝ≥0∞}
    (h : ∀ z ∈ Z, ∫⁻ x, ENNReal.ofReal (f z x) ∂μ ≤ M) :
    ∫⁻ x, ∑' z, ENNReal.ofReal (setWeight Z z * f z x) ∂μ ≤ M := by
  have h1 : ∀ x, ∑' z, ENNReal.ofReal (setWeight Z z * f z x) =
      ∑ z ∈ Z, ENNReal.ofReal (setWeight Z z) * ENNReal.ofReal (f z x) := by
    intro x
    rw [tsum_eq_sum (s := Z) fun z hz => by
      rw [setWeight_of_notMem hz, zero_mul, ENNReal.ofReal_zero]]
    exact Finset.sum_congr rfl fun z _ => ENNReal.ofReal_mul (setWeight_nonneg _ _)
  simp_rw [h1]
  rw [lintegral_finsetSum _ fun z _ => (hf z).ennreal_ofReal.const_mul _]
  refine (Finset.sum_le_sum (g := fun z => ENNReal.ofReal (setWeight Z z) * M) fun z hz => ?_).trans
    ?_
  · rw [lintegral_const_mul _ (hf z).ennreal_ofReal]
    exact mul_le_mul_right (h z hz) _
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun z _ => setWeight_nonneg _ _,
    sum_setWeight hZ, ENNReal.ofReal_one, one_mul]

/-! ## The cells with center in an ellipsoid -/

open Classical in
/-- The lattice points of the ellipsoid `L B(0,1)` in the box of radius `R`. -/
noncomputable def ellPoints (L : Mat d) (R : ℕ) : Finset (Fin d → ℤ) :=
  (latticeBox R 0).filter fun z => intVec z ∈ ellipsoid 0 L

theorem ellPoints_subset (L : Mat d) (R : ℕ) : ellPoints L R ⊆ latticeBox R 0 := by
  classical
  exact Finset.filter_subset _ _

theorem mem_of_mem_ellPoints {L : Mat d} {R : ℕ} {z : Fin d → ℤ} (h : z ∈ ellPoints L R) :
    intVec z ∈ ellipsoid 0 L := by
  classical
  exact (Finset.mem_filter.1 h).2

theorem mem_latticeBox_of_abs_le {z : Fin d → ℤ} {R : ℕ} (h : ∀ i, |(z i : ℝ)| ≤ R) :
    z ∈ latticeBox R 0 := by
  rw [latticeBox, Finset.mem_Icc]
  have h' : ∀ i, -(R : ℤ) ≤ z i ∧ z i ≤ R := fun i => by
    have := abs_le.1 (h i)
    exact_mod_cast this
  exact ⟨fun i => by simpa using (h' i).1, fun i => by simpa using (h' i).2⟩

/-- A lattice point of `l A B(0,1)` has coordinates at most `l τ` if `|A w| ≤ τ |w|`. -/
theorem abs_le_of_mem_ellipsoid {A : Mat d} {l τ : ℝ} (hl : 0 ≤ l) (hτ : 0 ≤ τ)
    (hA : ∀ w : Vec d, vecNormSq (A *ᵥ w) ≤ τ ^ 2 * vecNormSq w) {z : Fin d → ℤ}
    (hz : intVec z ∈ ellipsoid 0 (l • A)) (i : Fin d) : |(z i : ℝ)| ≤ l * τ := by
  obtain ⟨w, hw, e⟩ := hz
  have h1 : (z i : ℝ) = l * (A *ᵥ w) i := by
    have := congrFun e i
    simpa [intVec, smul_mulVec] using this
  have h2 : (A *ᵥ w) i ^ 2 ≤ τ ^ 2 := by
    have h3 : (A *ᵥ w) i * (A *ᵥ w) i ≤ vecNormSq (A *ᵥ w) :=
      Finset.single_le_sum (f := fun i => (A *ᵥ w) i * (A *ᵥ w) i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [sq]
    exact h3.trans ((hA w).trans (mul_le_of_le_one_right (sq_nonneg _) hw.le))
  rw [h1, abs_mul, abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq h2 hτ) hl

/-- The number of lattice points of `l A B(0,1)` is at least the volume of `(l/2) A B(0,1)`, if the
shortest radius of `s A B(0,1)` is at least `10 d` for some `s ≤ l`. -/
theorem le_card_ellPoints (hd : 1 ≤ d) {A : Mat d} (hA : A.PosDef) {s l : ℝ} (hs : 0 < s)
    (hsl : s ≤ l) (hr : HasRadiusGE (s • A) (10 * d)) {R : ℕ}
    (hR : ∀ z : Fin d → ℤ, intVec z ∈ ellipsoid 0 (l • A) → ∀ i, |(z i : ℝ)| ≤ R) :
    (l / 2) ^ d * A.det * (volume (eucBall d)).toReal ≤ (ellPoints (l • A) R).card := by
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0 < l := hs.trans_le hsl
  set L : Mat d := (s / (2 * d)) • A with hL
  have hLpos : L.PosDef := hA.smul (div_pos hs (by positivity))
  have hLr : HasRadiusGE L 1 := by
    intro w
    have h := hr w
    have e : vecNormSq (L *ᵥ w) = (2 * d : ℝ)⁻¹ ^ 2 * vecNormSq ((s • A) *ᵥ w) := by
      have : L *ᵥ w = (2 * d : ℝ)⁻¹ • (s • A) *ᵥ w := by
        rw [hL, smul_mulVec, smul_mulVec, smul_smul]
        congr 1
        ring
      rw [this]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e, one_pow, one_mul]
    have h5 : (2 * d : ℝ)⁻¹ ^ 2 * ((10 * d) ^ 2 * vecNormSq w) = 25 * vecNormSq w := by
      field_simp
      ring
    have h6 := mul_le_mul_of_nonneg_left h (sq_nonneg (2 * d : ℝ)⁻¹)
    rw [h5] at h6
    exact le_trans (le_mul_of_one_le_left (vecNormSq_nonneg w) (by norm_num)) h6
  set a : ℝ := l * d / s with ha
  have ha0 : 0 < a := by rw [ha]; exact div_pos (mul_pos hl (by linarith)) hs
  have had : (d : ℝ) ≤ a := by
    rw [ha, le_div_iff₀ hs, mul_comm]
    exact mul_le_mul_of_nonneg_right hsl (by positivity)
  have haL : a • L = (l / 2) • A := by
    rw [hL, smul_smul, ha]
    congr 1
    field_simp
  have haL2 : (a + a) • L = l • A := by
    rw [add_smul, haL, ← add_smul, add_halves]
  let Q : (Fin d → ℤ) → Set (Vec d) := fun z =>
    Set.univ.pi fun i => Set.Ico ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)
  have hvol : ∀ z, volume (Q z) = 1 := fun z => by
    rw [Real.volume_pi_Ico]
    simp only [show ∀ t : ℝ, t + 1 / 2 - (t - 1 / 2) = 1 by intro t; ring]
    simp
  have hcover : ellipsoid 0 ((l / 2) • A) ⊆ ⋃ z ∈ ellPoints (l • A) R, Q z := by
    intro y hy
    set z : Fin d → ℤ := fun i => ⌊y i + 1 / 2⌋ with hz
    have hzy : ∀ i, (z i : ℝ) - 1 / 2 ≤ y i ∧ y i < z i + 1 / 2 := fun i => by
      have h1 := Int.floor_le (y i + 1 / 2)
      have h2 := Int.lt_floor_add_one (y i + 1 / 2)
      simp only [hz]
      constructor <;> linarith
    have hmem : intVec z ∈ ellipsoid 0 (l • A) := by
      rw [← haL2]
      refine mem_ellipsoid_add hLpos hLr ha0 ha0.le (haL ▸ hy) ?_
      refine (vecNormSq_le_of_abs_le (s := 1 / 2) fun i => ?_).trans ?_
      · simp only [Pi.sub_apply, intVec, abs_le]
        constructor <;> linarith [(hzy i).1, (hzy i).2]
      · have h1 : (d : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) had 2
        nlinarith
    refine Set.mem_iUnion₂.2 ⟨z, ?_, fun i _ => hzy i⟩
    classical
    exact Finset.mem_filter.2 ⟨mem_latticeBox_of_abs_le (hR z hmem), hmem⟩
  have h1 : volume (ellipsoid 0 ((l / 2) • A)) ≤ (ellPoints (l • A) R).card := by
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
    simp only [hvol, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdet : ((l / 2) • A).det = (l / 2) ^ d * A.det := by
    rw [det_smul, Fintype.card_fin]
  have h0 : 0 ≤ (l / 2) ^ d * A.det := mul_nonneg (pow_nonneg (by linarith) _) hA.det_pos.le
  rw [volume_ellipsoid, hdet, abs_of_nonneg h0] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h0, ENNReal.toReal_natCast] at h2

theorem ellPoints_nonempty {A : Mat d} {l : ℝ} {R : ℕ} : (ellPoints (l • A) R).Nonempty := by
  classical
  refine ⟨0, Finset.mem_filter.2 ⟨mem_latticeBox_of_abs_le fun i => by simp, 0, ?_, ?_⟩⟩
  · simp [vecNormSq, vecDot]
  · funext i
    simp [intVec]

theorem volume_eucBall_toReal_pos : 0 < (volume (eucBall d)).toReal :=
  ENNReal.toReal_pos volume_eucBall_pos.ne' volume_eucBall_lt_top.ne

/-! ## The variance -/

/-- (VAR): `t'⁻¹ Var F_π(t) ≤ (2K)^c t'^δ √U t' / #Z · e_t` for `t ≤ t'` and the uniform weights
`π` on a set `Z` in a box of radius `R`. -/
theorem set_variance (hvar : MassVariance.Stmt) (d : ℕ) (s : WalkConst) (b δ : ℝ) (hd1 : 1 ≤ d)
    (hδ0 : 0 < δ) : ∃ cX : ℝ, 0 ≤ cX ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ (p : Vec d) (Z : Finset (Fin d → ℤ)) (R : ℕ),
      Z.Nonempty → Z ⊆ latticeBox R 0 → ∀ t t' : ℝ, U ≤ t → t ≤ t' →
      2 * (R : ℝ) + 1 ≤ (2 * K) ^ b * t →
        ENNReal.ofReal t'⁻¹ * E.averageVar p (setWeight Z) t ≤
          ENNReal.ofReal ((2 * K) ^ cX * t' ^ δ * (√U * t' / Z.card)) * E.slopeEnergy p t := by
  obtain ⟨cv, hvar⟩ := hvar d s b hd1 δ hδ0
  refine ⟨max cv 0, le_max_right _ _, ?_⟩
  intro n S _ _ E K U hK hU hE p Z R hZ hZR t t' hUt htt hside
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have ht1 : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := by linarith
  have ht'0 : 0 < t' := lt_of_lt_of_le ht0 htt
  have hbox : latticeBox (d := d) R 0 = Finset.Icc (fun _ => -(R : ℤ)) fun _ => (R : ℤ) := by
    simp only [latticeBox, Pi.zero_apply, zero_sub, zero_add]
  have h := (hvar n S E K U hK hU hE p t (setWeight Z) (fun _ => -(R : ℤ)) (fun _ => (R : ℤ))
    hUt (fun _ => by
      refine le_trans (le_of_eq ?_) hside
      push_cast
      ring)
    (fun z hz => setWeight_of_notMem fun h => hz (hbox ▸ hZR h))).2.2
  rw [← hbox, sum_sq_setWeight hZ hZR] at h
  rw [WalkEnv.averageVar]
  refine (mul_le_mul_right h _).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [lossFactor, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (inv_nonneg.2 ht'0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (2 * K) ^ cv ≤ (2 * K) ^ max cv 0 :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have h2 : t ^ δ ≤ t' ^ δ := Real.rpow_le_rpow ht0.le htt hδ0.le
  have h3 : t'⁻¹ * t ^ 2 ≤ t' := by
    rw [inv_mul_le_iff₀ ht'0, ← sq]
    exact pow_le_pow_left₀ ht0.le htt 2
  calc t'⁻¹ * ((2 * K) ^ cv * t ^ δ * (√U * t ^ 2 * (Z.card : ℝ)⁻¹))
      = (2 * K) ^ cv * t ^ δ * (√U * (t'⁻¹ * t ^ 2) * (Z.card : ℝ)⁻¹) := by ring
    _ ≤ (2 * K) ^ max cv 0 * t' ^ δ * (√U * t' * (Z.card : ℝ)⁻¹) := by
        refine mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
            (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]

end HDHC.K13
