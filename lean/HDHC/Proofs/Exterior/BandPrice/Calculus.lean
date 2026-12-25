module

public import HDHC.Defs.Exterior.Trial
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.CubeSup
public import HDHC.Proofs.Compact.MeanPotential.Segment

/-!
# Bounds for derivatives in the coordinates of a matrix

Helper of `BandPrice.Stmt`. A function is `B`-bounded to the order `N` at `y` if its derivatives of
order at most `N` in the coordinates of `L` at `y` are at most `B`. Sums, products, derivatives
along segments and ramps.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d : ℕ}

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `w ↦ y + L w`. -/
@[expose] noncomputable def chart (L : Mat d) (y w : Vec d) : Vec d := y + L *ᵥ w

theorem contDiff_chart (L : Mat d) (y : Vec d) : ContDiff ℝ ∞ (chart L y) :=
  contDiff_const.add (Matrix.mulVecLin L).toContinuousLinearMap.contDiff

/-- The derivatives of order at most `N` in the coordinates of `L` at `y` are at most `B`. -/
@[expose] def Bdd (L : Mat d) (y : Vec d) (N : ℕ) (g : Vec d → E) (B : ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ 0 ≤ B ∧ ∀ k ≤ N, ‖iteratedFDeriv ℝ k (g ∘ chart L y) 0‖ ≤ B

variable {L : Mat d} {y : Vec d} {N : ℕ}

theorem Bdd.contDiff_comp {g : Vec d → E} {B : ℝ} (h : Bdd L y N g B) :
    ContDiff ℝ ∞ (g ∘ chart L y) :=
  h.1.comp (contDiff_chart L y)

theorem le_top_nat (k : ℕ) : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

theorem Bdd.mono {g : Vec d → E} {B B' : ℝ} (h : Bdd L y N g B) (hB : B ≤ B') : Bdd L y N g B' :=
  ⟨h.1, h.2.1.trans hB, fun k hk => (h.2.2 k hk).trans hB⟩

/-- From the derivatives in the coordinates of `L`. -/
theorem bdd_of_coordDeriv {g : Vec d → E} (hg : ContDiff ℝ ∞ g) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k ≤ N, ∑ j : Fin k → Fin d, ‖coordDeriv L j g y‖ ≤ B) : Bdd L y N g B := by
  refine ⟨hg, hB, fun k hk => le_trans ?_ (h k hk)⟩
  have hgc : ContDiff ℝ ∞ (g ∘ chart L y) := hg.comp (contDiff_chart L y)
  have h1 := enorm_iteratedFDeriv_le hgc k 0
  have e : ∀ j : Fin k → Fin d, coordDeriv 1 j (g ∘ chart L y) 0 = coordDeriv L j g y := by
    intro j
    unfold coordDeriv
    congr 2
    funext w
    simp [chart]
  simp only [e, ← ofReal_norm] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => norm_nonneg _)).1 h1

/-- To the derivatives in the coordinates of a matrix whose columns are not longer. -/
theorem Bdd.norm_coordDeriv_le {g : Vec d → E} {B : ℝ} (h : Bdd L y N g B) {M : Mat d}
    (hL : IsUnit L.det) (hM : ∀ i, ‖(L⁻¹ * M) *ᵥ Pi.single i 1‖ ≤ 1) {k : ℕ} (hk : k ≤ N)
    (j : Fin k → Fin d) : ‖coordDeriv M j g y‖ ≤ B := by
  have e : coordDeriv M j g y = iteratedFDeriv ℝ k (g ∘ chart L y) 0
      fun i => (L⁻¹ * M) *ᵥ Pi.single (j i) 1 := by
    have h1 : coordDeriv M j g y = coordDeriv (L⁻¹ * M) j (g ∘ chart L y) 0 := by
      unfold coordDeriv
      congr 2
      funext w
      simp only [Function.comp_apply, chart, zero_add, mulVec_mulVec, ← Matrix.mul_assoc,
        mul_nonsing_inv L hL, Matrix.one_mul]
    rw [h1, coordDeriv_eq_apply _ _ h.contDiff_comp]
  rw [e]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.2.2 k hk)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hM _

theorem Bdd.norm_apply_le {g : Vec d → E} {B : ℝ} (h : Bdd L y N g B) : ‖g y‖ ≤ B := by
  have h1 := h.2.2 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h1
  simpa [chart] using h1

theorem Bdd.add {g g' : Vec d → E} {B B' : ℝ} (h : Bdd L y N g B) (h' : Bdd L y N g' B') :
    Bdd L y N (fun x => g x + g' x) (B + B') := by
  refine ⟨h.1.add h'.1, add_nonneg h.2.1 h'.2.1, fun k hk => ?_⟩
  have e : (fun x => g x + g' x) ∘ chart L y = g ∘ chart L y + g' ∘ chart L y := rfl
  rw [e, iteratedFDeriv_add_apply (h.contDiff_comp.of_le (le_top_nat k)).contDiffAt
    (h'.contDiff_comp.of_le (le_top_nat k)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h.2.2 k hk) (h'.2.2 k hk))

theorem Bdd.clm {g : Vec d → E} {B : ℝ} (h : Bdd L y N g B) (T : E →L[ℝ] F) :
    Bdd L y N (fun x => T (g x)) (‖T‖ * B) := by
  refine ⟨T.contDiff.comp h.1, mul_nonneg (norm_nonneg _) h.2.1, fun k hk => ?_⟩
  have e : (fun x => T (g x)) ∘ chart L y = T ∘ (g ∘ chart L y) := rfl
  rw [e]
  refine (T.norm_iteratedFDeriv_comp_left h.contDiff_comp.contDiffAt (le_top_nat k)).trans ?_
  exact mul_le_mul_of_nonneg_left (h.2.2 k hk) (norm_nonneg _)

theorem Bdd.sub {g g' : Vec d → E} {B B' : ℝ} (h : Bdd L y N g B) (h' : Bdd L y N g' B') :
    Bdd L y N (fun x => g x - g' x) (B + B') := by
  have h'' : Bdd L y N (fun x => -g' x) B' := by
    refine (h'.clm (-ContinuousLinearMap.id ℝ E)).mono ?_
    rw [norm_neg]
    exact mul_le_of_le_one_left h'.2.1 ContinuousLinearMap.norm_id_le
  simpa only [sub_eq_add_neg] using h.add h''

theorem Bdd.bilin {f : Vec d → E} {g : Vec d → F} {Bf Bg : ℝ} (hf : Bdd L y N f Bf)
    (hg : Bdd L y N g Bg) (P : E →L[ℝ] F →L[ℝ] G) (hP : ‖P‖ ≤ 1) :
    Bdd L y N (fun x => P (f x) (g x)) (2 ^ N * Bf * Bg) := by
  have hBf := hf.2.1
  have hBg := hg.2.1
  refine ⟨(P.contDiff.comp hf.1).clm_apply hg.1, by positivity, fun k hk => ?_⟩
  have h := P.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf.contDiff_comp hg.contDiff_comp 0
    (n := k) (le_top_nat k) hP
  refine le_trans h ?_
  have h1 : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (f ∘ chart L y) 0‖ * ‖iteratedFDeriv ℝ (k - i) (g ∘ chart L y) 0‖ ≤
        (k.choose i : ℝ) * (Bf * Bg) := by
    intro i hi
    have hik : i ≤ k := by
      have := Finset.mem_range.1 hi
      omega
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2.2 i (hik.trans hk))
      (hg.2.2 (k - i) (by omega)) (norm_nonneg _) hBf) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hBf hBg)
  push_cast
  exact pow_le_pow_right₀ one_le_two hk

theorem Bdd.smul {f : Vec d → ℝ} {g : Vec d → E} {Bf Bg : ℝ} (hf : Bdd L y N f Bf)
    (hg : Bdd L y N g Bg) : Bdd L y N (fun x => f x • g x) (2 ^ N * Bf * Bg) := by
  refine hf.bilin hg (ContinuousLinearMap.lsmul ℝ ℝ) ?_
  exact ContinuousLinearMap.opNorm_lsmul_le

theorem Bdd.mul {f g : Vec d → ℝ} {Bf Bg : ℝ} (hf : Bdd L y N f Bf)
    (hg : Bdd L y N g Bg) : Bdd L y N (fun x => f x * g x) (2 ^ N * Bf * Bg) :=
  hf.smul hg

theorem Bdd.pi {g : Fin d → Vec d → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, Bdd L y N (g i) B) :
    Bdd L y N (fun x i => g i x) (d * B) := by
  have e : (fun x i => g i x) = fun x => ∑ i, ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i
      (g i x) := by
    funext x
    simp only [ContinuousLinearMap.single_apply]
    exact (Finset.univ_sum_single fun i => g i x).symm
  have key : ∀ s : Finset (Fin d), Bdd L y N (fun x => ∑ i ∈ s,
      ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i (g i x)) (s.card * B) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp [contDiff_const], by simp, fun k _ => ?_⟩
      have e0 : (fun x => ∑ i ∈ (∅ : Finset (Fin d)),
          ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i (g i x)) ∘ chart L y = 0 := by
        funext x
        simp
      rw [e0]
      simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one]
      have h1 : Bdd L y N (fun x => ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) a (g a x))
          B := by
        refine ((h a).clm _).mono (mul_le_of_le_one_left hB ?_)
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
        rw [one_mul, ContinuousLinearMap.single_apply]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
          rcases eq_or_ne i a with rfl | hi
          · rw [Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hi, norm_zero]
            exact norm_nonneg _
      rw [add_mul, one_mul, add_comm (s.card * B)]
      exact h1.add ih
  have h1 := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [e]
  exact h1

theorem Bdd.sum {ι : Type*} (s : Finset ι) {g : ι → Vec d → E} {B : ℝ}
    (h : ∀ i ∈ s, Bdd L y N (g i) B) : Bdd L y N (fun x => ∑ i ∈ s, g i x) (s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp [contDiff_const], by simp, fun k _ => ?_⟩
    have e0 : (fun x => ∑ i ∈ (∅ : Finset ι), g i x) ∘ chart L y = 0 := by
      funext x
      simp
    rw [e0]
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm (s.card * B)]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ## Averages along segments -/

/-- A derivative of an average along segments is the average of the derivative. -/
theorem iteratedFDeriv_segInt {w : Vec d → ℝ} (hw : Continuous w) (hws : HasCompactSupport w)
    {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) : ∀ (k : ℕ) (v : Fin k → Vec d),
      (fun x => iteratedFDeriv ℝ k (MeanPotential.segInt w f) x v) =
        MeanPotential.segInt w fun z => iteratedFDeriv ℝ k f z v := by
  have hfs : ContDiff ℝ ∞ (MeanPotential.segInt w f) := MeanPotential.contDiff_segInt hw hws hf
  have hlt : ∀ k : ℕ, (k : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k =>
    WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k)
  intro k
  induction k with
  | zero =>
    intro v
    funext x
    simp
  | succ k ih =>
    intro v
    funext x
    have hd1 : Differentiable ℝ (iteratedFDeriv ℝ k (MeanPotential.segInt w f)) :=
      hfs.differentiable_iteratedFDeriv (hlt k)
    have hg : ContDiff ℝ ∞ fun z => iteratedFDeriv ℝ k f z (Fin.tail v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Vec d) ℝ (Fin.tail v)).contDiff.comp
        (hf.iteratedFDeriv_right (by exact_mod_cast le_top))
    have hd2 : Differentiable ℝ (iteratedFDeriv ℝ k f) := hf.differentiable_iteratedFDeriv (hlt k)
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply (hd1 x), ih (Fin.tail v),
      (MeanPotential.hasFDerivAt_segInt hw hws hg x).fderiv]
    have hgd : Continuous (fderiv ℝ fun z => iteratedFDeriv ℝ k f z (Fin.tail v)) :=
      hg.continuous_fderiv (by simp)
    have hint : Integrable (fun p : ℝ × Vec d =>
        w p.2 • fderiv ℝ (fun z => iteratedFDeriv ℝ k f z (Fin.tail v)) (x - p.1 • p.2))
        (MeanPotential.segMeasure d) := MeanPotential.integrable_seg hw hws hgd x
    rw [MeanPotential.segInt, ContinuousLinearMap.integral_apply hint, MeanPotential.segInt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [_root_.smul_apply]
    rw [fderiv_continuousMultilinear_apply_const_apply (hd2 _), iteratedFDeriv_succ_apply_left]

theorem coordDeriv_segInt {w : Vec d → ℝ} (hw : Continuous w) (hws : HasCompactSupport w)
    {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (M : Mat d) {k : ℕ} (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv M j (MeanPotential.segInt w f) x =
      MeanPotential.segInt w (coordDeriv M j f) x := by
  have e : coordDeriv M j f = fun z => iteratedFDeriv ℝ k f z fun i => M *ᵥ Pi.single (j i) 1 :=
    funext (coordDeriv_eq_apply M j hf)
  rw [coordDeriv_eq_apply M j (MeanPotential.contDiff_segInt hw hws hf), e]
  exact congrFun (iteratedFDeriv_segInt hw hws hf k _) x

/-! ## Ramps -/

theorem norm_toCLM_le (M : Mat d) {t : ℝ} (ht : 0 ≤ t) (h : ∀ v : Vec d, ‖M *ᵥ v‖ ≤ t * ‖v‖) :
    ‖(Matrix.mulVecLin M).toContinuousLinearMap‖ ≤ t :=
  ContinuousLinearMap.opNorm_le_bound _ ht h

/-- The derivatives of a ramp at its own scale. -/
theorem norm_iteratedFDeriv_ramp_le {z₀ : Fin d → ℤ} {L₀ : ℕ} {a : ℝ} {M : ℕ → ℝ}
    {r : Vec d → ℝ} (hr : IsRamp z₀ L₀ a M r) (ha : 0 < a) (y : Vec d) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (r ∘ chart (a • 1) y) 0‖ ≤ d ^ k * |M k| := by
  have hc : ContDiff ℝ ∞ (r ∘ chart (a • 1) y) := hr.contDiff.comp (contDiff_chart _ _)
  have h1 := enorm_iteratedFDeriv_le hc k 0
  have e : ∀ j : Fin k → Fin d,
      coordDeriv 1 j (r ∘ chart (a • 1) y) 0 = coordDeriv (a • 1) j r y := by
    intro j
    unfold coordDeriv
    congr 2
    funext w
    simp [chart]
  simp only [e, ← ofReal_norm] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => norm_nonneg _)).1 h1
  refine h2.trans ((Finset.sum_le_sum (g := fun _ => |M k|) fun j _ => ?_).trans_eq ?_)
  · rw [Real.norm_eq_abs]
    exact (hr.deriv_le a ha.le le_rfl k j y).trans (le_abs_self _)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]

theorem chart_eq_comp {a : ℝ} (ha : a ≠ 0) (L : Mat d) (y : Vec d) :
    chart L y = chart (a • 1) y ∘ fun w => (a⁻¹ • L) *ᵥ w := by
  funext w
  simp only [chart, Function.comp_apply, smul_mulVec, one_mulVec, smul_smul,
    mul_inv_cancel₀ ha, one_smul]

/-- A ramp minus one, in the coordinates of a matrix `L` not larger than its width. -/
theorem bdd_ramp {z₀ : Fin d → ℤ} {L₀ : ℕ} {a : ℝ} {M : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L₀ a M r) (ha : 0 < a) {L : Mat d} (y : Vec d)
    (hL : ∀ v : Vec d, ‖L *ᵥ v‖ ≤ d * a * ‖v‖) (N : ℕ) :
    Bdd L y N (fun x => r x - 1) (1 + ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k) * |M k|) := by
  set S : ℝ := ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k) * |M k| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  refine ⟨hr.contDiff.sub contDiff_const, by linarith, fun k hk => ?_⟩
  have hc : ContDiff ℝ ∞ (r ∘ chart (a • 1) y) := hr.contDiff.comp (contDiff_chart _ _)
  set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin (a⁻¹ • L)).toContinuousLinearMap with hT
  have hTn : ‖T‖ ≤ d := by
    refine norm_toCLM_le _ (Nat.cast_nonneg _) fun v => ?_
    rw [smul_mulVec, norm_smul, norm_inv, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (hL v) (inv_nonneg.2 ha.le)).trans_eq ?_
    field_simp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [norm_iteratedFDeriv_zero]
    have h1 := hr.nonneg (chart L y 0)
    have h2 := hr.le_one (chart L y 0)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have e : (fun x => r x - 1) ∘ chart L y = (r ∘ chart (a • 1) y ∘ T) - fun _ => 1 := by
    rw [chart_eq_comp ha.ne' L y]
    rfl
  have hcT : ContDiff ℝ ∞ (r ∘ chart (a • 1) y ∘ T) := hc.comp T.contDiff
  rw [e, iteratedFDeriv_sub_apply (hcT.of_le (le_top_nat k)).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
  rw [show r ∘ chart (a • 1) y ∘ T = (r ∘ chart (a • 1) y) ∘ T from rfl,
    T.iteratedFDeriv_comp_right hc 0 (le_top_nat k), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 := norm_iteratedFDeriv_ramp_le hr ha y k
  have h2 : (d : ℝ) ^ (2 * k) * |M k| ≤ S :=
    Finset.single_le_sum (f := fun i => (d : ℝ) ^ (2 * i) * |M i|) (fun i _ => by positivity)
      (Finset.mem_range.2 (by omega))
  refine (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hTn k) (by positivity)
    (by positivity)).trans ?_
  have h3 : (d : ℝ) ^ k * |M k| * d ^ k = d ^ (2 * k) * |M k| := by
    rw [two_mul, pow_add]
    ring
  rw [h3]
  linarith

/-- A first derivative of a ramp along a fixed vector. -/
theorem bdd_fderiv_ramp {z₀ : Fin d → ℤ} {L₀ : ℕ} {a : ℝ} {M : ℕ → ℝ} {r : Vec d → ℝ}
    (hr : IsRamp z₀ L₀ a M r) (ha : 0 < a) {L : Mat d} (y : Vec d)
    (hL : ∀ v : Vec d, ‖L *ᵥ v‖ ≤ d * a * ‖v‖) (N : ℕ) (v : Vec d) {t : ℝ} (ht : 0 ≤ t)
    (hv : ‖v‖ ≤ t * a) :
    Bdd L y N (fun x => fderiv ℝ r x v)
      (t * ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k + 1) * |M (k + 1)|) := by
  set S : ℝ := ∑ k ∈ Finset.range (N + 1), (d : ℝ) ^ (2 * k + 1) * |M (k + 1)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  have hrd : ContDiff ℝ ∞ (fderiv ℝ r) := hr.contDiff.fderiv_right (by exact_mod_cast le_top)
  refine ⟨hrd.clm_apply contDiff_const, mul_nonneg ht hS0, fun k hk => ?_⟩
  set h : Vec d → ℝ := r ∘ chart (a • 1) y with hh
  have hc : ContDiff ℝ ∞ h := hr.contDiff.comp (contDiff_chart _ _)
  set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin (a⁻¹ • L)).toContinuousLinearMap with hT
  have hTn : ‖T‖ ≤ d := by
    refine norm_toCLM_le _ (Nat.cast_nonneg _) fun w => ?_
    rw [smul_mulVec, norm_smul, norm_inv, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (hL w) (inv_nonneg.2 ha.le)).trans_eq ?_
    field_simp
  set w : Vec d := a⁻¹ • v with hw
  have hwn : ‖w‖ ≤ t := by
    rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_eq_div, div_le_iff₀ ha]
    exact hv
  set G₀ : Vec d → ℝ := fun z => fderiv ℝ h z w with hG₀
  have hfh : ContDiff ℝ ∞ (fderiv ℝ h) := hc.fderiv_right (by exact_mod_cast le_top)
  have hG₀c : ContDiff ℝ ∞ G₀ := hfh.clm_apply contDiff_const
  have e : (fun x => fderiv ℝ r x v) ∘ chart L y = G₀ ∘ T := by
    funext z
    have h1 : chart L y z = chart (a • 1) y (T z) := congrFun (chart_eq_comp ha.ne' L y) z
    have h2 : HasFDerivAt h ((fderiv ℝ r (chart (a • 1) y (T z))).comp
        (a • ContinuousLinearMap.id ℝ (Vec d))) (T z) := by
      have h3 : HasFDerivAt (chart (a • 1) y) (a • ContinuousLinearMap.id ℝ (Vec d)) (T z) := by
        have e3 : chart (a • 1) y = fun z : Vec d => y + a • z := by
          funext z'
          simp [chart, smul_mulVec]
        rw [e3]
        exact ((hasFDerivAt_id (T z)).const_smul a).const_add y
      exact ((hr.contDiff.differentiable (by simp)) _).hasFDerivAt.comp (T z) h3
    change fderiv ℝ r (chart L y z) v = fderiv ℝ h (T z) w
    rw [h1, h2.fderiv, hw]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [e, T.iteratedFDeriv_comp_right hG₀c 0 (le_top_nat k), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ‖iteratedFDeriv ℝ k G₀ 0‖ ≤ t * ‖iteratedFDeriv ℝ (k + 1) h 0‖ := by
    have e1 : G₀ = (ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ h := rfl
    rw [e1]
    refine ((ContinuousLinearMap.apply ℝ ℝ w).norm_iteratedFDeriv_comp_left hfh.contDiffAt
      (le_top_nat k)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ ht fun φ => ?_
    rw [ContinuousLinearMap.apply_apply, mul_comm t]
    exact (φ.le_opNorm w).trans (mul_le_mul_of_nonneg_left hwn (norm_nonneg _))
  have h2 := norm_iteratedFDeriv_ramp_le hr ha y (k + 1)
  have h3 : (d : ℝ) ^ (2 * k + 1) * |M (k + 1)| ≤ S :=
    Finset.single_le_sum (f := fun i => (d : ℝ) ^ (2 * i + 1) * |M (i + 1)|)
      (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
  refine (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 ht))
    (pow_le_pow_left₀ (norm_nonneg _) hTn k) (by positivity) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 ht)
  rw [show 2 * k + 1 = (k + 1) + k by ring, pow_add]
  ring

end HDHC.X8
