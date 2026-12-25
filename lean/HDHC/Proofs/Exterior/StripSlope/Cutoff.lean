module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Exterior.Trial
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.CutoffDerivatives
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Exterior.FaceLoads.Box
public import HDHC.Proofs.Exterior.StripFlat.Cells

/-!
# The multiplier of a strip

Helper of `StripSlope.Stmt`. The gradient of the multiplier of a strip of width `w` lives at
distance between `w` and `4w` from the boundary of the cube, and its derivatives are bounded in the
directions of length at most `w`. The rules for `HasScaleBound` are used also for the wide strips of
the dimension three, in `Proofs/Three/WideStripSlope/Geometry.lean`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff
open HDHC.CompactK2 (eLen eLen_nonneg)

namespace HDHC.X7.Slope

variable {d : ℕ} {z₀ : Fin d → ℤ} {L : ℕ} {w : ℝ} {M : ℕ → ℝ} {ξ : Vec d → ℝ}

/-! ## The support of the gradient -/

/-- The gradient vanishes at the points of the inner box of `4w` that have a margin. -/
theorem vecGrad_eq_zero_of_deep (hξ : IsStrip z₀ L w M ξ) {y : Vec d}
    (hy : ∀ p, 4 * w < X3.faceCoord z₀ L y p) : vecGrad ξ y = 0 := by
  have h1 : ∀ᶠ y' in nhds y, ∀ p, 4 * w < X3.faceCoord z₀ L y' p :=
    Filter.eventually_all.2 fun p =>
      (X3.continuous_faceCoord p).continuousAt.eventually_const_lt (hy p)
  have h2 : ξ =ᶠ[nhds y] fun _ => (0 : ℝ) := by
    filter_upwards [h1] with y' hy'
    refine hξ.eq_zero y' fun i => ?_
    exact (X3.mem_innerBox_iff (z₀ := z₀) (L := L)).1 (fun p => (hy' p).le) i
  funext i
  rw [vecGrad, h2.fderiv_eq]
  simp

/-- The gradient lives in the collar of the inner box. -/
theorem mem_of_vecGrad_ne_zero (hξ : IsStrip z₀ L w M ξ) {y : Vec d} (hy : vecGrad ξ y ≠ 0) :
    y ∈ X3.innerBox z₀ L w ∩ X3.collar z₀ L (4 * w) := by
  refine ⟨?_, ?_⟩
  · by_contra h
    refine hy (hξ.grad_eq_zero y fun h' => h ?_)
    exact X3.mem_innerBox_iff.2 h'
  · by_contra h
    refine hy (vecGrad_eq_zero_of_deep hξ fun p => ?_)
    exact lt_of_not_ge fun h' => h ⟨p, h'⟩

/-- On a cell far from the faces the gradient vanishes, at the center and on the faces. -/
theorem vecGrad_eq_zero_far (hξ : IsStrip z₀ L w M ξ) {z : Fin d → ℤ} (hz : z ∈ cubeCells z₀ L)
    (hz' : z ∉ X6.nearCells z₀ L (4 * w + 1)) {y : Vec d} (hy : ∀ i, |y i - z i| ≤ 1 / 2) :
    vecGrad ξ y = 0 := by
  refine vecGrad_eq_zero_of_deep hξ fun p => ?_
  have h0 : 4 * w + 1 / 2 + 1 / 2 ≤ 4 * w + 1 + 1 / 2 := by linarith
  have h1 := X6.mem_innerBox_of_far hz hz' (a := 4 * w + 1 / 2) hy h0
  have h2 : y ∈ X3.innerBox z₀ L (4 * w + 1 / 2) := X3.mem_innerBox_iff.2 h1
  have h3 := h2 p
  linarith

theorem card_nearCells_strip (hd : 1 ≤ d) (z₀ : Fin d → ℤ) (L : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    ((X6.nearCells z₀ L (4 * w + 1)).card : ℝ) ≤ 12 * d * (w * (L : ℝ) ^ (d - 1)) := by
  have h0 : 0 ≤ 4 * w + 1 := by linarith
  refine (X6.card_nearCells_le z₀ L h0).trans ?_
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 ≤ (L : ℝ) ^ (d - 1) := by positivity
  have h3 : 2 * (d : ℝ) * (4 * w + 1 + 1) ≤ 12 * d * w := by
    have : 4 * w + 1 + 1 ≤ 6 * w := by linarith
    calc 2 * (d : ℝ) * (4 * w + 1 + 1) ≤ 2 * d * (6 * w) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  calc _ ≤ 12 * d * w * (L : ℝ) ^ (d - 1) := mul_le_mul_of_nonneg_right h3 h2
    _ = _ := by ring

/-! ## Derivatives of the multiplier -/

theorem eLen_single_one (i : Fin d) : eLen (Pi.single i (1 : ℝ) : Vec d) = 1 := by
  have h : eLen (Pi.single i (1 : ℝ) : Vec d) = ‖(EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin d))‖ := rfl
  rw [h, EuclideanSpace.single, PiLp.norm_single, norm_one]

/-- The derivatives of `g` of every order are bounded by `c k` in the lengths of the directions
measured in the scale `w`. -/
def HasScaleBound (w : ℝ) (c : ℕ → ℝ) (g : Vec d → ℝ) : Prop :=
  ∀ (k : ℕ) (u : Fin k → Vec d) y,
    |iteratedFDeriv ℝ k g y u| ≤ c k * ∏ i, ((d : ℝ) * eLen (u i) / w)

theorem abs_apply_le_eLen (v : Vec d) (i : Fin d) : |v i| ≤ eLen v := by
  have h := PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) i
  simpa [eLen, Real.norm_eq_abs] using h

theorem hasScaleBound_strip (hw : 0 < w) (hξ : IsStrip z₀ L w M ξ) :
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

theorem HasScaleBound.fderiv_apply {c : ℕ → ℝ} {g : Vec d → ℝ} (h : HasScaleBound w c g)
    (hg : ContDiff ℝ ∞ g) (v : Vec d) :
    HasScaleBound w (fun k => c (k + 1) * ((d : ℝ) * eLen v / w)) fun y => fderiv ℝ g y v := by
  intro k u y
  have e : iteratedFDeriv ℝ k (fun y => fderiv ℝ g y v) y u =
      iteratedFDeriv ℝ (k + 1) g y (Fin.snoc u v) := by
    have h1 : (fun y => fderiv ℝ g y v) =
        (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ g := rfl
    have h2 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_left _ h2.contDiffAt
      (by exact_mod_cast le_top), iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    rfl
  rw [e]
  refine (h (k + 1) (Fin.snoc u v) y).trans_eq ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- A derivative in the directions `L e_j` with `‖L‖ ≤ w`. -/
theorem HasScaleBound.abs_coordDeriv_le {c : ℕ → ℝ} {g : Vec d → ℝ} (h : HasScaleBound w c g)
    (hg : ContDiff ℝ ∞ g) (hw : 0 < w) {Lm : Mat d} (hL : ∀ v, eLen (Lm *ᵥ v) ≤ w * eLen v)
    {k : ℕ} (hc : 0 ≤ c k) (j : Fin k → Fin d) (y : Vec d) :
    |coordDeriv Lm j g y| ≤ c k * (d : ℝ) ^ k := by
  rw [coordDeriv_eq_apply Lm j hg]
  refine (h k _ y).trans (mul_le_mul_of_nonneg_left ?_ hc)
  have h1 : ∀ i : Fin k, (d : ℝ) * eLen (Lm *ᵥ Pi.single (j i) 1) / w ≤ d := by
    intro i
    have h2 := hL (Pi.single (j i) 1)
    rw [eLen_single_one, mul_one] at h2
    rw [div_le_iff₀ hw]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have h3 : ∀ i : Fin k, 0 ≤ (d : ℝ) * eLen (Lm *ᵥ Pi.single (j i) 1) / w := fun i => by
    have := eLen_nonneg (Lm *ᵥ Pi.single (j i) 1)
    positivity
  refine (Finset.prod_le_prod₀ (fun i _ => h3 i) fun i _ => h1 i).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The constant of the derivative bounds of the multiplier up to the order `h`. -/
def stripConst (d h : ℕ) (M : ℕ → ℝ) : ℝ :=
  (d : ℝ) ^ (h + 4) * (1 + ∑ k ∈ Finset.range (h + 3), |M k|)

theorem one_le_stripConst (hd : 1 ≤ d) (h : ℕ) (M : ℕ → ℝ) : 1 ≤ stripConst d h M :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hd))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem mulVec_vecGrad_apply {A : Mat d} (hA : Aᵀ = A) (ξ : Vec d → ℝ) (y : Vec d) (l : Fin d) :
    (A *ᵥ vecGrad ξ y) l = fderiv ℝ ξ y (A *ᵥ Pi.single l 1) := by
  have h1 : A *ᵥ Pi.single l (1 : ℝ) = ∑ i, A l i • (Pi.single i (1 : ℝ) : Vec d) := by
    have h2 : A *ᵥ Pi.single l (1 : ℝ) = fun i => A l i := by
      funext i
      rw [mulVec_single_one]
      change A i l = A l i
      conv_lhs => rw [← hA]
      rfl
    rw [h2]
    exact pi_eq_sum_univ' _
  rw [h1, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

/-- The two bounds of `PotentialPrice.Stmt` on the cutoff, for `A` of norm at most `a` and `L` of
norm at most `w`. -/
theorem strip_cutoff_bounds (hd : 1 ≤ d) (hw : 0 < w) (hξ : IsStrip z₀ L w M ξ)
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
theorem vecNormSq_vecGrad_le (hd : 1 ≤ d) (hw : 0 < w) (hξ : IsStrip z₀ L w M ξ)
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

end HDHC.X7.Slope
