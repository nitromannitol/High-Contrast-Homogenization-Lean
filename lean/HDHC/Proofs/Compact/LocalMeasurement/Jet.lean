module

public import HDHC.Proofs.Compact.LocalMeasurement.Cutoff
public import HDHC.Proofs.Compact.ShapeAxioms.Forms
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Euclidean lengths and the size of derivatives in linear coordinates

Helper of `LocalMeasurement.Stmt` (node C17a). `jet L k f x` is the norm of the derivative of order
`k` of `w ↦ f (x + L w)` at zero; it bounds `coordDeriv L j f x` for all `j` of length `k`, and it
has a product rule and a change of coordinates.
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace HDHC.K11

variable {d : ℕ}

/-! ## Euclidean lengths -/

/-- The Euclidean length. -/
noncomputable def elen (v : Vec d) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖

theorem elen_nonneg (v : Vec d) : 0 ≤ elen v := norm_nonneg _

theorem elen_sq (v : Vec d) : elen v ^ 2 = vecNormSq v := by
  rw [elen, EuclideanSpace.real_norm_sq_eq, vecNormSq, vecDot]
  exact Finset.sum_congr rfl fun i _ => by rw [sq]

theorem vecNormSq_nonneg (v : Vec d) : 0 ≤ vecNormSq v := by
  rw [← elen_sq]; positivity

theorem elen_eq_sqrt (v : Vec d) : elen v = √(vecNormSq v) := by
  rw [← elen_sq, Real.sqrt_sq (elen_nonneg v)]

theorem elen_zero : elen (0 : Vec d) = 0 := by simp [elen]

theorem elen_eq_zero {v : Vec d} : elen v = 0 ↔ v = 0 := by
  rw [elen, norm_eq_zero, WithLp.toLp_eq_zero]

theorem elen_add_le (u v : Vec d) : elen (u + v) ≤ elen u + elen v := by
  simpa only [elen, WithLp.toLp_add] using norm_add_le
    (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)

theorem elen_sub_le (u v : Vec d) : elen (u - v) ≤ elen u + elen v := by
  simpa only [elen, WithLp.toLp_sub] using norm_sub_le
    (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)

theorem elen_smul (s : ℝ) (v : Vec d) : elen (s • v) = |s| * elen v := by
  rw [elen, elen, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem elen_neg (v : Vec d) : elen (-v) = elen v := by
  rw [elen, elen, WithLp.toLp_neg, norm_neg]

theorem abs_apply_le_elen (v : Vec d) (i : Fin d) : |v i| ≤ elen v := by
  have h := PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) i
  simpa only [Real.norm_eq_abs, elen] using h

theorem norm_le_elen (v : Vec d) : ‖v‖ ≤ elen v :=
  (pi_norm_le_iff_of_nonneg (elen_nonneg v)).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_elen v i

theorem elen_le_of_abs_le {v : Vec d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) :
    elen v ≤ √d * c := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hc)
  rw [elen_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), vecNormSq, vecDot]
  refine (Finset.sum_le_card_nsmul _ _ (c ^ 2) fun i _ => ?_).trans_eq (by simp)
  have h1 := h i
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

theorem elen_le_sqrt_mul_norm (v : Vec d) : elen v ≤ √d * ‖v‖ :=
  elen_le_of_abs_le (norm_nonneg v) fun i => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i

theorem elen_mulVec_le (M : Mat d) (v : Vec d) : elen (M *ᵥ v) ≤ opNorm M * elen v := by
  have h := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  rwa [Matrix.toEuclideanCLM_toLp] at h

theorem abs_dotProduct_le_elen (u v : Vec d) : |u ⬝ᵥ v| ≤ elen u * elen v := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at h
  exact h

theorem elen_orthogonal_mulVec {Q : Mat d} (hQ : Qᵀ * Q = 1) (v : Vec d) :
    elen (Q *ᵥ v) = elen v := by
  have h : elen (Q *ᵥ v) ^ 2 = elen v ^ 2 := by
    rw [elen_sq, elen_sq, vecNormSq, vecNormSq, vecDot_eq_dotProduct, vecDot_eq_dotProduct,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  exact (pow_left_inj₀ (elen_nonneg _) (elen_nonneg _) two_ne_zero).1 h

/-! ## Jets -/

/-- `w ↦ L w` as a continuous linear map for the maximum norm. -/
noncomputable def mclm (L : Mat d) : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin L).toContinuousLinearMap

theorem mclm_apply (L : Mat d) (w : Vec d) : mclm L w = L *ᵥ w := rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The norm of the derivative of order `k` in the coordinates `w ↦ x + L w`. -/
noncomputable def jet (L : Mat d) (k : ℕ) (f : Vec d → F) (x : Vec d) : ℝ :=
  ‖iteratedFDeriv ℝ k (fun w => f (x + L *ᵥ w)) 0‖

theorem jet_nonneg (L : Mat d) (k : ℕ) (f : Vec d → F) (x : Vec d) : 0 ≤ jet L k f x :=
  norm_nonneg _

theorem contDiff_coord {f : Vec d → F} (hf : ContDiff ℝ ∞ f) (L : Mat d) (x : Vec d) :
    ContDiff ℝ ∞ fun w => f (x + L *ᵥ w) :=
  hf.comp (contDiff_const.add (mclm L).contDiff)

theorem norm_coordDeriv_le_jet (L : Mat d) {k : ℕ} (j : Fin k → Fin d) (f : Vec d → F)
    (x : Vec d) : ‖coordDeriv L j f x‖ ≤ jet L k f x := by
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  have h : ∀ i : Fin k, ‖(Pi.single (j i) 1 : Vec d)‖ = 1 := fun i => by
    rw [Pi.norm_single, norm_one]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const_one, mul_one]
  rfl

theorem jet_le_sum_coordDeriv (L : Mat d) (k : ℕ) (f : Vec d → F) (x : Vec d) :
    jet L k f x ≤ ∑ j : Fin k → Fin d, ‖coordDeriv L j f x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  set Φ := iteratedFDeriv ℝ k (fun w => f (x + L *ᵥ w)) 0 with hΦ
  have h1 : m = fun i => ∑ a : Fin d, m i a • (Pi.single a 1 : Vec d) := by
    funext i
    exact pi_eq_sum_univ' (m i)
  have h2 : Φ m = ∑ j : Fin k → Fin d, (∏ i, m i (j i)) • coordDeriv L j f x := by
    conv_lhs => rw [h1]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun j _ => Φ.map_smul_univ (fun i => m i (j i))
      (fun i => Pi.single (j i) 1)
  rw [h2, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (m i) (j i))
    (norm_nonneg _)

theorem jet_mul_matrix_le {f : Vec d → F} (hf : ContDiff ℝ ∞ f) (L M : Mat d) (k : ℕ)
    (x : Vec d) : jet (L * M) k f x ≤ jet L k f x * ‖mclm M‖ ^ k := by
  have h : (fun w => f (x + (L * M) *ᵥ w)) = fun w => (fun u => f (x + L *ᵥ u)) (mclm M w) := by
    funext w
    rw [← mulVec_mulVec]
    rfl
  unfold jet
  rw [h]
  refine (norm_iteratedFDeriv_comp_clm_le (contDiff_coord hf L x) (mclm M) k 0).trans_eq ?_
  rw [map_zero]

theorem norm_mclm_le (M : Mat d) : ‖mclm M‖ ≤ opNorm M * √d := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    fun v => ?_
  refine (norm_le_elen _).trans ((elen_mulVec_le M v).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (elen_le_sqrt_mul_norm v) (norm_nonneg _)

theorem jet_mul_le {f g : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (L : Mat d)
    (k : ℕ) (x : Vec d) :
    jet L k (fun y => f y * g y) x ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * jet L i f x * jet L (k - i) g x :=
  norm_iteratedFDeriv_mul_le (N := ∞) (contDiff_coord hf L x) (contDiff_coord hg L x) 0
    (by exact_mod_cast le_top)

theorem jet_sub_le {f g : Vec d → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (L : Mat d)
    (k : ℕ) (x : Vec d) : jet L k (fun y => f y - g y) x ≤ jet L k f x + jet L k g x := by
  have h : iteratedFDeriv ℝ k (fun w => f (x + L *ᵥ w) - g (x + L *ᵥ w)) 0 =
      iteratedFDeriv ℝ k (fun w => f (x + L *ᵥ w)) 0 -
        iteratedFDeriv ℝ k (fun w => g (x + L *ᵥ w)) 0 := by
    exact iteratedFDeriv_sub_apply
      ((contDiff_coord hf L x).contDiffAt.of_le (by exact_mod_cast le_top))
      ((contDiff_coord hg L x).contDiffAt.of_le (by exact_mod_cast le_top))
  unfold jet
  rw [h]
  exact norm_sub_le _ _

theorem jet_zero (L : Mat d) (f : Vec d → F) (x : Vec d) : jet L 0 f x = ‖f x‖ := by
  rw [jet, norm_iteratedFDeriv_zero, mulVec_zero, add_zero]

/-- A derivative is zero off the support. -/
theorem jet_eq_zero {f : Vec d → F} {x : Vec d} (hx : x ∉ tsupport f) (L : Mat d) (k : ℕ) :
    jet L k f x = 0 := by
  have h : (fun w => f (x + L *ᵥ w)) =ᶠ[nhds 0] 0 := by
    have h1 : Filter.Tendsto (fun w : Vec d => x + L *ᵥ w) (nhds 0) (nhds x) := by
      have h2 : Continuous fun w : Vec d => x + L *ᵥ w :=
        continuous_const.add (mclm L).continuous
      simpa only [mulVec_zero, add_zero] using h2.tendsto 0
    exact h1.eventually (notMem_tsupport_iff_eventuallyEq.1 hx)
  rw [jet, (h.iteratedFDeriv ℝ k).eq_of_nhds]
  simp

/-! ## The gradient in coordinates -/

theorem contDiff_vecGrad {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (vecGrad f) :=
  contDiff_pi.2 fun _ => (hf.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply
    contDiff_const

/-- `A ∇ f` for a symmetric `A` is the list of the derivatives in the directions `A e_i`. -/
theorem mulVec_vecGrad_apply {A : Mat d} (hA : Aᵀ = A) (f : Vec d → ℝ) (y : Vec d) (i : Fin d) :
    (A *ᵥ vecGrad f y) i = fderiv ℝ f y (A *ᵥ Pi.single i 1) := by
  have h1 : A *ᵥ Pi.single i 1 = ∑ j : Fin d, A i j • (Pi.single j 1 : Vec d) := by
    have h2 : A *ᵥ Pi.single i 1 = fun j => A i j := by
      rw [mulVec_single_one]
      funext j
      change A j i = A i j
      conv_rhs => rw [← hA]
      rfl
    rw [h2]
    exact pi_eq_sum_univ' _
  rw [h1, _root_.map_sum]
  change ∑ j : Fin d, A i j * vecGrad f y j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

theorem contDiff_mulVec_vecGrad {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (A : Mat d) :
    ContDiff ℝ ∞ fun y => A *ᵥ vecGrad f y :=
  (mclm A).contDiff.comp (contDiff_vecGrad hf)

/-- One derivative in the coordinates `S A` is `S` times a component of `A ∇`. -/
theorem abs_coordDeriv_succ_le {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) {A : Mat d} (hA : Aᵀ = A)
    (S : ℝ) {k : ℕ} (j : Fin (k + 1) → Fin d) (x : Vec d) :
    |coordDeriv (S • A) j f x| ≤
      |S| * |coordDeriv (S • A) (Fin.init j) (fun y => A *ᵥ vecGrad f y) x (j (Fin.last k))| := by
  set L : Mat d := S • A with hL
  set i := j (Fin.last k) with hi
  set g : Vec d → ℝ := fun y => (A *ᵥ vecGrad f y) i with hg
  have hgc : ContDiff ℝ ∞ g := contDiff_pi.1 (contDiff_mulVec_vecGrad hf A) i
  have h1 : coordDeriv L (Fin.init j) (fun y => A *ᵥ vecGrad f y) x i =
      coordDeriv L (Fin.init j) g x := by
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)
      |>.iteratedFDeriv_comp_left (f := fun w => A *ᵥ vecGrad f (x + L *ᵥ w)) (x := 0)
        (i := k) (n := ∞)
        (contDiff_coord (contDiff_mulVec_vecGrad hf A) L x).contDiffAt (by exact_mod_cast le_top)
    unfold coordDeriv
    change _ = iteratedFDeriv ℝ k (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i ∘
      fun w => A *ᵥ vecGrad f (x + L *ᵥ w)) 0 _
    rw [h2]
    rfl
  have h3 : coordDeriv L j f x = S * coordDeriv L (Fin.init j) g x := by
    have hF := contDiff_coord hf L x
    have h4 : (fun w => fderiv ℝ (fun w => f (x + L *ᵥ w)) w (Pi.single i 1)) =
        fun w => S * g (x + L *ᵥ w) := by
      funext w
      have h5 : HasFDerivAt (fun w => f (x + L *ᵥ w))
          ((fderiv ℝ f (x + L *ᵥ w)).comp (mclm L)) w := by
        have h6 : HasFDerivAt (fun w => x + L *ᵥ w) (mclm L) w :=
          (mclm L).hasFDerivAt.const_add x
        exact (hf.differentiable (by simp) _).hasFDerivAt.comp w h6
      rw [h5.fderiv, ContinuousLinearMap.comp_apply, mclm_apply, hg]
      dsimp only
      rw [mulVec_vecGrad_apply hA]
      simp only [hL, smul_mulVec, map_smul, smul_eq_mul]
    have h7 : coordDeriv L j f x =
        iteratedFDeriv ℝ k (fun w => fderiv ℝ (fun w => f (x + L *ᵥ w)) w (Pi.single i 1)) 0
          fun m => Pi.single (Fin.init j m) 1 := by
      unfold coordDeriv
      rw [iteratedFDeriv_succ_apply_right]
      have h8 : ContDiffAt ℝ ∞ (fderiv ℝ fun w => f (x + L *ᵥ w)) 0 :=
        (hF.fderiv_right (m := ∞) (by exact_mod_cast le_top)).contDiffAt
      have h9 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Vec d)).iteratedFDeriv_comp_left
        (f := fderiv ℝ fun w => f (x + L *ᵥ w)) (x := 0) (i := k) (n := ∞) h8
        (by exact_mod_cast le_top)
      change _ = iteratedFDeriv ℝ k (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : Vec d) ∘
        fderiv ℝ fun w => f (x + L *ᵥ w)) 0 _
      rw [h9]
      rfl
    rw [h7, h4]
    have h10 : iteratedFDeriv ℝ k (fun w => S • g (x + L *ᵥ w)) 0 =
        S • iteratedFDeriv ℝ k (fun w => g (x + L *ᵥ w)) 0 :=
      iteratedFDeriv_const_smul_apply'
        ((contDiff_coord hgc L x).contDiffAt.of_le (by exact_mod_cast le_top))
    simp only [smul_eq_mul] at h10
    rw [h10]
    rfl
  rw [h3, h1, abs_mul]

/-- Derivatives commute with a constant matrix. -/
theorem coordDeriv_mulVec {u : Vec d → Vec d} (hu : ContDiff ℝ ∞ u) (L M : Mat d) {k : ℕ}
    (j : Fin k → Fin d) (x : Vec d) :
    coordDeriv L j (fun y => M *ᵥ u y) x = M *ᵥ coordDeriv L j u x := by
  have h := (mclm M).iteratedFDeriv_comp_left (f := fun w => u (x + L *ᵥ w)) (x := 0) (i := k)
    (n := ∞) (contDiff_coord hu L x).contDiffAt (by exact_mod_cast le_top)
  unfold coordDeriv
  change iteratedFDeriv ℝ k (mclm M ∘ fun w => u (x + L *ᵥ w)) 0 _ = _
  rw [h]
  rfl

theorem coordDeriv_apply {u : Vec d → Vec d} (hu : ContDiff ℝ ∞ u) (L : Mat d) {k : ℕ}
    (j : Fin k → Fin d) (x : Vec d) (i : Fin d) :
    coordDeriv L j u x i = coordDeriv L j (fun y => u y i) x := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).iteratedFDeriv_comp_left
    (f := fun w => u (x + L *ᵥ w)) (x := 0) (i := k) (n := ∞)
    (contDiff_coord hu L x).contDiffAt (by exact_mod_cast le_top)
  unfold coordDeriv
  change _ = iteratedFDeriv ℝ k (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i ∘
    fun w => u (x + L *ᵥ w)) 0 _
  rw [h]
  rfl

theorem coordDeriv_prodMk {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Vec d → F} {g : Vec d → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (L : Mat d) {k : ℕ} (j : Fin k → Fin d)
    (x : Vec d) :
    coordDeriv L j (fun y => (f y, g y)) x = (coordDeriv L j f x, coordDeriv L j g x) := by
  unfold coordDeriv
  rw [iteratedFDeriv_prodMk (contDiff_coord hf L x).contDiffAt (contDiff_coord hg L x).contDiffAt
    (by exact_mod_cast le_top)]
  rfl

/-! ## The properties of a cutoff that are used -/

/-- A cutoff with transition lengths `g` in the coordinates of `A`, up to derivatives of order
`n + 1`, with the constant `C`. -/
structure IsCut (A : Mat d) (η : Vec d → ℝ) (C g : ℝ) (n : ℕ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  nonneg : ∀ y, 0 ≤ η y
  le_one : ∀ y, η y ≤ 1
  d1 : ∀ y v, |fderiv ℝ η y v| ≤ C / g * elen (A⁻¹ *ᵥ v)
  d2 : ∀ y v u, |fderiv ℝ (fun y => fderiv ℝ η y v) y u| ≤
    C / g ^ 2 * elen (A⁻¹ *ᵥ v) * elen (A⁻¹ *ᵥ u)
  jet_dir : ∀ (L : Mat d) (ρ : ℝ), 0 ≤ ρ → (∀ w, elen (A⁻¹ *ᵥ (L *ᵥ w)) ≤ ρ * ‖w‖) →
    ∀ e : Vec d, elen e ≤ 1 → ∀ (x : Vec d), ∀ k ≤ n,
      jet L k (fun y => fderiv ℝ η y (A *ᵥ e)) x ≤ C * (ρ + 1) ^ k / g ^ (k + 1)

end HDHC.K11
