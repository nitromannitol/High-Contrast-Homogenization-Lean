module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Three.Trial
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.CutoffDerivatives
public import HDHC.Proofs.Compact.MeanPotential.Means
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Compact.ResidualVoltage.Cutoff
public import HDHC.Proofs.Exterior.StripFlat.Cells
public import HDHC.Proofs.Exterior.StripSlope.Cutoff
public import HDHC.Proofs.Exterior.TrialParts

/-!
# The strip of a wide multiplier

Helper of `WideStripSlope.Stmt` and `WideStripLocal.Stmt`. The gradient of a multiplier `ξ` of a
strip of width `w` is supported in a compact shell; the derivatives of `ξ` in any directions; the
volume of the neighborhood of the shell.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.CompactK2 (eLen eLen_nonneg)
open HDHC.X6 (nearCells mem_innerBox_of_far)
open HDHC.X7.Slope (eLen_single_one HasScaleBound abs_apply_le_eLen stripConst mulVec_vecGrad_apply)

namespace HDHC.H8

variable {d : ℕ} {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}

/-! ## The support of the gradient -/

/-- The open box of the points at distance more than `a` from the boundary of the cube. -/
def openBox (z₀ : Fin d → ℤ) (L : ℕ) (a : ℝ) : Set (Vec d) :=
  {y | ∀ i, z₀ i - 1 / 2 + a < y i ∧ y i < z₀ i + L - 1 / 2 - a}

/-- The shell outside of which `∇ξ` vanishes. -/
def stripSet (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ) : Set (Vec d) :=
  innerBox z₀ L w \ openBox z₀ L (6 * w)

theorem isOpen_openBox (a : ℝ) : IsOpen (openBox z₀ L a) := by
  have h : openBox z₀ L a = ⋂ i, {y : Vec d | z₀ i - 1 / 2 + a < y i ∧
      y i < z₀ i + L - 1 / 2 - a} := by
    ext y
    simp [openBox]
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_apply i) continuous_const)

theorem openBox_subset_innerBox (a : ℝ) : openBox z₀ L a ⊆ innerBox z₀ L a :=
  fun _ hy i => ⟨(hy i).1.le, (hy i).2.le⟩

theorem isCompact_stripSet : IsCompact (stripSet z₀ L w) :=
  isCompact_innerBox.diff (isOpen_openBox _)

theorem vecGrad_eq_zero_of_notMem (hξ : IsWideStrip z₀ L w M ξ) {y : Vec d}
    (hy : y ∉ stripSet z₀ L w) : vecGrad ξ y = 0 := by
  by_cases h : y ∈ innerBox z₀ L w
  · have h1 : y ∈ openBox z₀ L (6 * w) := by
      by_contra h1
      exact hy ⟨h, h1⟩
    have h2 : ξ =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_openBox _).mem_nhds h1] with y' hy'
      exact hξ.eq_zero y' (openBox_subset_innerBox _ hy')
    funext i
    rw [vecGrad, h2.fderiv_eq]
    simp
  · exact hξ.grad_eq_zero y h

/-- The points of a cell far from the faces are outside the shell. -/
theorem notMem_stripSet_of_far (hw : 0 ≤ w) {z : Fin d → ℤ} (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ nearCells z₀ L (6 * w + 1)) {y : Vec d} (hy : ∀ i, |y i - z i| ≤ 1 / 2) :
    y ∉ stripSet z₀ L w := by
  intro h
  refine h.2 fun i => ?_
  have h0 : 6 * w + 1 / 2 + 1 / 2 ≤ 6 * w + 1 + 1 / 2 := by linarith
  have h1 := mem_innerBox_of_far hz hz' (a := 6 * w + 1 / 2) hy h0 i
  have h2 : (0 : ℝ) ≤ w := hw
  constructor <;> linarith [h1.1, h1.2]

/-! ## Derivatives of the multiplier -/

theorem hasScaleBound_strip (hw : 0 < w) (hξ : IsWideStrip z₀ L w M ξ) :
    HasScaleBound w (fun k => |M k|) ξ := by
  intro k u y
  set D := iteratedFDeriv ℝ k ξ y with hD
  have he : ∀ j : Fin k → Fin d, |D fun i => Pi.single (j i) 1| ≤ |M k| / w ^ k := by
    intro j
    have h1 : coordDeriv (w • 1) j ξ y = w ^ k * D fun i => Pi.single (j i) 1 := by
      rw [coordDeriv_eq_apply _ j hξ.contDiff]
      have h2 : (fun i => (w • (1 : Mat d)) *ᵥ Pi.single (j i) (1 : ℝ)) =
          fun i => w • (Pi.single (j i) (1 : ℝ) : Vec d) := by
        funext i
        rw [smul_mulVec, one_mulVec]
      rw [h2, D.map_smul_univ (fun _ => w)]
      simp
    have h3 := (hξ.deriv_le k j y).trans (le_abs_self _)
    rw [h1, abs_mul, abs_of_pos (pow_pos hw _)] at h3
    rw [le_div_iff₀ (pow_pos hw _), mul_comm]
    exact h3
  have hu : u = fun i => ∑ l, u i l • (Pi.single l (1 : ℝ) : Vec d) := by
    funext i
    exact pi_eq_sum_univ' (u i)
  have hsum : D u = ∑ r : Fin k → Fin d, (∏ i, u i (r i)) * D fun i => Pi.single (r i) 1 := by
    conv_lhs => rw [hu]
    rw [D.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [D.map_smul_univ (fun i => u i (r i))]
    rfl
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∀ r : Fin k → Fin d, |(∏ i, u i (r i)) * D fun i => Pi.single (r i) 1| ≤
      (∏ i, |u i (r i)|) * (|M k| / w ^ k) := by
    intro r
    rw [abs_mul, Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left (he r) (Finset.prod_nonneg fun i _ => abs_nonneg _)
  refine (Finset.sum_le_sum fun r _ => h4 r).trans ?_
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i l => |u i l|)]
  have h5 : ∏ i, ∑ l, |u i l| ≤ ∏ i, (d : ℝ) * eLen (u i) := by
    refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _)
      fun i _ => ?_
    refine (Finset.sum_le_sum fun l _ => abs_apply_le_eLen (u i) l).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The two bounds of `PotentialPrice.Stmt` on the cutoff, for `A` of norm at most `a` and `L` of
norm at most `w`. -/
theorem strip_cutoff_bounds (hd : 1 ≤ d) (hw : 0 < w) (hξ : IsWideStrip z₀ L w M ξ)
    {A Lm : Mat d} (hA : Aᵀ = A) {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ v, eLen (A *ᵥ v) ≤ a * eLen v)
    (hL : ∀ v, eLen (Lm *ᵥ v) ≤ w * eLen v) {h k : ℕ} (hk : k ≤ h) (j : Fin k → Fin d)
    (y : Vec d) :
    √(vecNormSq (coordDeriv Lm j (fun y' => A *ᵥ vecGrad ξ y') y)) ≤ stripConst d h M * a / w ∧
      ∀ i, √(vecNormSq (coordDeriv Lm j (fun y' => A *ᵥ hessCol ξ i y') y)) ≤
        stripConst d h M * a / w ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb := hasScaleBound_strip hw hξ
  have hM : ∀ m, m ≤ h + 2 → |M m| ≤ 1 + ∑ k ∈ Finset.range (h + 3), |M k| := fun m hm =>
    (Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_left zero_le_one)
  set T := 1 + ∑ k ∈ Finset.range (h + 3), |M k| with hT
  have hT0 : 0 ≤ T := by positivity
  have hsm : ∀ v : Vec d, ContDiff ℝ ∞ fun y => fderiv ℝ ξ y v := fun v =>
    TrialLoad.contDiff_fderiv_apply hξ.contDiff v
  have hcol : ∀ l : Fin d, eLen (A *ᵥ Pi.single l 1) ≤ a := fun l => by
    have h1 := ha (Pi.single l 1)
    rwa [eLen_single_one, mul_one] at h1
  have hC : stripConst d h M = (d : ℝ) ^ (h + 4) * T := rfl
  have key : ∀ (g : Fin d → Vec d → ℝ), (∀ l, ContDiff ℝ ∞ (g l)) → ∀ (V : Vec d → Vec d),
      ContDiff ℝ ∞ V → (∀ y l, V y l = g l y) → ∀ t : ℝ, 0 ≤ t →
      (∀ l, |coordDeriv Lm j (g l) y| ≤ t) → √(vecNormSq (coordDeriv Lm j V y)) ≤ d * t := by
    intro g hg V hV hVg t ht hle
    refine TrialLoad.sqrt_vecNormSq_le ht fun l => ?_
    have h1 := coordDeriv_clm Lm j hV (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l) y
    have h2 : (fun y => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l) (V y)) = g l :=
      funext fun y => hVg y l
    rw [h2] at h1
    change |(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l) (coordDeriv Lm j V y)| ≤ t
    rw [← h1]
    exact hle l
  have hgrad : ContDiff ℝ ∞ (vecGrad ξ) := TrialLoad.contDiff_vecGrad_of_smooth hξ.contDiff
  have hmul : ContDiff ℝ ∞ fun v : Vec d => A *ᵥ v :=
    (LinearMap.toContinuousLinearMap (Matrix.toLin' A)).contDiff
  have hpow : ∀ m, m ≤ h + 3 → (d : ℝ) ^ m * (d : ℝ) ≤ (d : ℝ) ^ (h + 4) := fun m hm => by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hd1 (by omega)
  constructor
  · have hle : ∀ l, |coordDeriv Lm j (fun y => fderiv ℝ ξ y (A *ᵥ Pi.single l 1)) y| ≤
        T * ((d : ℝ) * a / w) * (d : ℝ) ^ k := by
      intro l
      have h1 := hb.fderiv_apply hξ.contDiff (A *ᵥ Pi.single l 1)
      have h0 : 0 ≤ eLen (A *ᵥ Pi.single l 1) := eLen_nonneg _
      refine (h1.abs_coordDeriv_le (hsm _) hw hL (by positivity) j y).trans ?_
      have h2 := hcol l
      have h3 := hM (k + 1) (by omega)
      gcongr
    have h1 := key (fun l y => fderiv ℝ ξ y (A *ᵥ Pi.single l 1)) (fun l => hsm _)
      (fun y' => A *ᵥ vecGrad ξ y') (hmul.comp hgrad)
      (fun y l => mulVec_vecGrad_apply hA ξ y l) _ (by positivity) hle
    refine h1.trans ?_
    have e : (d : ℝ) * (T * ((d : ℝ) * a / w) * (d : ℝ) ^ k) =
        (d : ℝ) ^ (k + 1) * d * T * a / w := by
      rw [pow_succ]; ring
    rw [e, hC]
    have := hpow (k + 1) (by omega)
    gcongr
  · intro i
    set g : Fin d → Vec d → ℝ := fun l y =>
      fderiv ℝ (fun y => fderiv ℝ ξ y (A *ᵥ Pi.single l 1)) y (Pi.single i 1) with hg
    have hgs : ∀ l, ContDiff ℝ ∞ (g l) := fun l => TrialLoad.contDiff_fderiv_apply (hsm _) _
    have hess : ContDiff ℝ ∞ (hessCol ξ i) :=
      (ContinuousLinearMap.apply ℝ (Vec d) (Pi.single i 1 : Vec d)).contDiff.comp
        (hgrad.fderiv_right (by simp))
    have hVg : ∀ y l, (A *ᵥ hessCol ξ i y) l = g l y := by
      intro y l
      let T1 : Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
      have h1 : (fun y => T1 (vecGrad ξ y)) = fun y => fderiv ℝ ξ y (A *ᵥ Pi.single l 1) :=
        funext fun y => mulVec_vecGrad_apply hA ξ y l
      have h2 : fderiv ℝ (fun y => T1 (vecGrad ξ y)) y = T1.comp (fderiv ℝ (vecGrad ξ) y) :=
        (T1.hasFDerivAt.comp y ((hgrad.differentiable (by simp) y).hasFDerivAt)).fderiv
      change T1 (fderiv ℝ (vecGrad ξ) y (Pi.single i 1)) = _
      rw [hg]
      dsimp only
      rw [← h1, h2]
      rfl
    have hle : ∀ l, |coordDeriv Lm j (g l) y| ≤
        T * ((d : ℝ) * a / w) * ((d : ℝ) / w) * (d : ℝ) ^ k := by
      intro l
      have h1 := (hb.fderiv_apply hξ.contDiff (A *ᵥ Pi.single l 1)).fderiv_apply (hsm _)
        (Pi.single i 1)
      have h0 : 0 ≤ eLen (A *ᵥ Pi.single l 1) := eLen_nonneg _
      have h2 := hcol l
      have h3 := hM (k + 1 + 1) (by omega)
      refine (h1.abs_coordDeriv_le (hgs l) hw hL ?_ j y).trans ?_
      · rw [eLen_single_one]
        positivity
      · rw [eLen_single_one, mul_one]
        gcongr
    have h1 := key g hgs (fun y' => A *ᵥ hessCol ξ i y') (hmul.comp hess) hVg _ (by positivity)
      hle
    refine h1.trans ?_
    have e : (d : ℝ) * (T * ((d : ℝ) * a / w) * ((d : ℝ) / w) * (d : ℝ) ^ k) =
        (d : ℝ) ^ (k + 2) * d * T * a / w ^ 2 := by
      rw [pow_add]; ring
    rw [e, hC]
    have := hpow (k + 2) (by omega)
    gcongr

/-- `|∇ξ| ≤ d² M 1 / w`. -/
theorem vecNormSq_vecGrad_le (hd : 1 ≤ d) (hw : 0 < w) (hξ : IsWideStrip z₀ L w M ξ)
    (y : Vec d) : vecNormSq (vecGrad ξ y) ≤ ((d : ℝ) * (|M 1| * d / w)) ^ 2 := by
  have h : ∀ i, |vecGrad ξ y i| ≤ |M 1| * d / w := by
    intro i
    have h1 := hasScaleBound_strip hw hξ 1 (fun _ => Pi.single i 1) y
    rw [iteratedFDeriv_one_apply] at h1
    change |fderiv ℝ ξ y (Pi.single i 1)| ≤ _
    simpa only [Finset.univ_unique, Finset.prod_singleton, eLen_single_one, mul_one,
      mul_div_assoc] using h1
  have h2 := TrialLoad.sqrt_vecNormSq_le (by positivity) h
  have h0 : 0 ≤ vecNormSq (vecGrad ξ y) := by
    unfold vecNormSq vecDot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  calc vecNormSq (vecGrad ξ y) = √(vecNormSq (vecGrad ξ y)) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

/-! ## The volume near the shell -/

/-- The points within `4 w` of the shell, in the maximum norm. -/
def wideShell (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ) : Set (Vec d) :=
  {y | (∀ i, z₀ i - 1 / 2 - 3 * w ≤ y i ∧ y i ≤ z₀ i + L - 1 / 2 + 3 * w) ∧
    ∃ i, y i ≤ z₀ i - 1 / 2 + 10 * w ∨ z₀ i + L - 1 / 2 - 10 * w ≤ y i}

theorem measurableSet_wideShell : MeasurableSet (wideShell z₀ L w) := by
  have h : wideShell z₀ L w = (⋂ i, {y : Vec d | z₀ i - 1 / 2 - 3 * w ≤ y i ∧
      y i ≤ z₀ i + L - 1 / 2 + 3 * w}) ∩ ⋃ i, {y : Vec d | y i ≤ z₀ i - 1 / 2 + 10 * w ∨
      z₀ i + L - 1 / 2 - 10 * w ≤ y i} := by
    ext y
    simp [wideShell]
  rw [h]
  refine (MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iUnion fun i => ?_)
  · exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)
  · exact (measurableSet_le (measurable_pi_apply i) measurable_const).union
      (measurableSet_le measurable_const (measurable_pi_apply i))

theorem mem_wideShell {p y : Vec d} (_hw : 0 ≤ w) (hp : p ∈ stripSet z₀ L w)
    (h : ∀ i, |y i - p i| ≤ 4 * w) : y ∈ wideShell z₀ L w := by
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hp.1 i
    have h2 := abs_le.1 (h i)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := hp.2
    simp only [openBox, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at h1
    obtain ⟨i, hi⟩ := h1
    have h2 := abs_le.1 (h i)
    refine ⟨i, hi.imp (fun h3 => ?_) fun h3 => ?_⟩ <;> linarith [h2.1, h2.2]

theorem volume_wideShell_le (hw : 0 ≤ w) (h2 : 2 * w ≤ L) :
    volume (wideShell z₀ L w) ≤
      ENNReal.ofReal (2 * d * (13 * w) * (4 * (L : ℝ)) ^ (d - 1)) := by
  classical
  let I : Fin d → Set ℝ := fun j => Set.Icc (z₀ j - 1 / 2 - 3 * w) (z₀ j + L - 1 / 2 + 3 * w)
  let T : Fin d → ℝ → Set (Vec d) := fun i a =>
    Set.univ.pi (Function.update I i (Set.Icc a (a + 13 * w)))
  have hsub : wideShell z₀ L w ⊆
      ⋃ i, T i (z₀ i - 1 / 2 - 3 * w) ∪ T i (z₀ i + L - 1 / 2 - 10 * w) := by
    rintro y ⟨hy, i, hi⟩
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have key : ∀ a : ℝ, a ≤ y i → y i ≤ a + 13 * w → y ∈ T i a := by
      intro a h1 h3 j _
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact ⟨h1, h3⟩
      · rw [Function.update_of_ne hj]; exact hy j
    rcases hi with hi | hi
    · exact Or.inl (key _ (hy i).1 (by linarith))
    · exact Or.inr (key _ (by linarith) (by linarith [(hy i).2]))
  have hT : ∀ i a, volume (T i a) ≤ ENNReal.ofReal (13 * w * (4 * (L : ℝ)) ^ (d - 1)) := by
    intro i a
    rw [volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Real.volume_Icc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) ?_
    have h4 : ∏ j ∈ Finset.univ.erase i, volume (Function.update I i
          (Set.Icc a (a + 13 * w)) j) ≤
        ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (4 * (L : ℝ)) := by
      refine Finset.prod_le_prod fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine h4.trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have h5 : ∀ i, volume (T i (z₀ i - 1 / 2 - 3 * w) ∪ T i (z₀ i + L - 1 / 2 - 10 * w)) ≤
      ENNReal.ofReal (13 * w * (4 * (L : ℝ)) ^ (d - 1)) +
        ENNReal.ofReal (13 * w * (4 * (L : ℝ)) ^ (d - 1)) := fun i =>
    (measure_union_le _ _).trans (add_le_add (hT i _) (hT i _))
  refine (Finset.sum_le_sum fun i _ => h5 i).trans_eq ?_
  have h6 : 0 ≤ 13 * w * (4 * (L : ℝ)) ^ (d - 1) := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_add h6 h6, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  congr 1
  ring

end HDHC.H8
