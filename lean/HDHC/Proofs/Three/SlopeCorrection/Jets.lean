module

public import HDHC.Proofs.Compact.RandomLoads.Measurable
public import HDHC.Proofs.Compact.CutoffDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Sizes of the derivatives in linear coordinates

Helpers for `SlopeCorrection.Stmt`: the norm `jet L F k x` of the `k`-th derivative of `w ↦ F (x + L
w)` at zero, its relation with `coordDeriv`, the rule of Leibniz, a linear change of the
coordinates, and the derivatives of a function against those of `A ∇`.
-/

@[expose] public section

open Matrix
open scoped ContDiff

namespace HDHC.H11

variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The map `w ↦ L w`. -/
noncomputable def mclm (L : Mat d) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin L)

@[simp] theorem mclm_apply (L : Mat d) (w : Vec d) : mclm L w = L *ᵥ w := rfl

/-- The norm of the `k`-th derivative of `f` in the coordinates `w`, `x + L w`. -/
noncomputable def jet (L : Mat d) (f : Vec d → E) (k : ℕ) (x : Vec d) : ℝ :=
  ‖iteratedFDeriv ℝ k (fun w : Vec d => f (x + L *ᵥ w)) 0‖

theorem jet_nonneg (L : Mat d) (f : Vec d → E) (k : ℕ) (x : Vec d) : 0 ≤ jet L f k x :=
  norm_nonneg _

theorem contDiff_shift {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (L : Mat d) (x : Vec d) :
    ContDiff ℝ ∞ fun w : Vec d => f (x + L *ᵥ w) :=
  hf.comp (contDiff_const.add (mclm L).contDiff)

theorem norm_single_le (i : Fin d) : ‖(Pi.single i 1 : Vec d)‖ ≤ 1 := by
  rw [Pi.norm_single, norm_one]

theorem norm_coordDeriv_le_jet (L : Mat d) {k : ℕ} (j : Fin k → Fin d) (f : Vec d → E)
    (x : Vec d) : ‖coordDeriv L j f x‖ ≤ jet L f k x := by
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_single_le _

theorem jet_le_sum (L : Mat d) (f : Vec d → E) (k : ℕ) (x : Vec d) :
    jet L f k x ≤ ∑ j : Fin k → Fin d, ‖coordDeriv L j f x‖ :=
  CompactK5.norm_multilinear_le_sum _

theorem jet_zero (L : Mat d) (f : Vec d → E) (x : Vec d) : jet L f 0 x = ‖f x‖ := by
  rw [jet, norm_iteratedFDeriv_zero, mulVec_zero, add_zero]

theorem jet_eq_comp {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (L : Mat d) (k : ℕ) (x : Vec d) :
    jet L f k x = ‖(iteratedFDeriv ℝ k f x).compContinuousLinearMap fun _ => mclm L‖ := by
  have h : ContDiff ℝ ∞ fun y : Vec d => f (x + y) := hf.comp (contDiff_const.add contDiff_id)
  have h1 := (mclm L).iteratedFDeriv_comp_right h (0 : Vec d) (i := k) (by exact_mod_cast le_top)
  have h2 : ((fun y : Vec d => f (x + y)) ∘ mclm L) = fun w => f (x + L *ᵥ w) := rfl
  rw [h2] at h1
  rw [jet, h1, map_zero, iteratedFDeriv_comp_add_left, add_zero]

theorem continuous_jet {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (L : Mat d) (k : ℕ) :
    Continuous (jet L f k) := by
  have h : jet L f k = fun x => ‖ContinuousMultilinearMap.compContinuousLinearMapL
      (𝕜 := ℝ) (fun _ : Fin k => mclm L) (iteratedFDeriv ℝ k f x)‖ :=
    funext fun x => jet_eq_comp hf L k x
  rw [h]
  exact ((ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))).norm

/-- A linear change of the coordinates. -/
theorem jet_mul {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (L M : Mat d) {m : ℝ} (hm : 0 ≤ m)
    (hM : ∀ u : Vec d, ‖M *ᵥ u‖ ≤ m * ‖u‖) (k : ℕ) (x : Vec d) :
    jet (L * M) f k x ≤ jet L f k x * m ^ k := by
  have h := (mclm M).iteratedFDeriv_comp_right (contDiff_shift hf L x) (0 : Vec d) (i := k)
    (by exact_mod_cast le_top)
  have h2 : ((fun w : Vec d => f (x + L *ᵥ w)) ∘ mclm M) = fun w => f (x + (L * M) *ᵥ w) := by
    funext w
    simp only [Function.comp_apply, mclm_apply, mulVec_mulVec]
  rw [h2, map_zero] at h
  rw [jet, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h3 : ‖mclm M‖ ≤ m := ContinuousLinearMap.opNorm_le_bound _ hm hM
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => h3).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The rule of Leibniz. -/
theorem jet_smul_le {c : Vec d → ℝ} {g : Vec d → E} (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g)
    (L : Mat d) (k : ℕ) (x : Vec d) :
    jet L (fun y => c y • g y) k x ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * jet L c i x * jet L g (k - i) x :=
  norm_iteratedFDeriv_smul_le (contDiff_shift hc L x) (contDiff_shift hg L x) 0
    (by exact_mod_cast le_top)

/-- Leibniz' rule with a bound `B` for the derivatives of the factor `c`. -/
theorem jet_smul_le_of_bound {c : Vec d → ℝ} {g : Vec d → E} (hc : ContDiff ℝ ∞ c)
    (hg : ContDiff ℝ ∞ g) (L : Mat d) {k h : ℕ} (hk : k ≤ h) (x : Vec d) {B : ℝ}
    (hB : ∀ i ≤ h, jet L c i x ≤ B) :
    jet L (fun y => c y • g y) k x ≤ B * 2 ^ h * ∑ i ∈ Finset.range (h + 1), jet L g i x := by
  have hB0 : 0 ≤ B := (jet_nonneg _ _ _ _).trans (hB 0 (Nat.zero_le _))
  have hS : ∀ i, i ≤ h → jet L g i x ≤ ∑ i ∈ Finset.range (h + 1), jet L g i x := fun i hi =>
    Finset.single_le_sum (f := fun i => jet L g i x) (fun _ _ => jet_nonneg _ _ _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (h + 1), jet L g i x :=
    Finset.sum_nonneg fun _ _ => jet_nonneg _ _ _ _
  refine (jet_smul_le hc hg L k x).trans ?_
  have h1 : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * jet L c i x * jet L g (k - i) x ≤
      (k.choose i : ℝ) * (B * ∑ i ∈ Finset.range (h + 1), jet L g i x) := by
    intro i hi
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hi' : i ≤ h := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hk
    exact mul_le_mul (hB i hi') (hS _ ((Nat.sub_le _ _).trans hk)) (jet_nonneg _ _ _ _) hB0
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  calc (2 : ℝ) ^ k * (B * ∑ i ∈ Finset.range (h + 1), jet L g i x)
      ≤ 2 ^ h * (B * ∑ i ∈ Finset.range (h + 1), jet L g i x) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) (mul_nonneg hB0 hS0)
    _ = _ := by ring

/-- Leibniz' rule with a bound `B` for the derivatives of the factor `g`. -/
theorem jet_smul_le_of_bound' {c : Vec d → ℝ} {g : Vec d → E} (hc : ContDiff ℝ ∞ c)
    (hg : ContDiff ℝ ∞ g) (L : Mat d) {k h : ℕ} (hk : k ≤ h) (x : Vec d) {B : ℝ}
    (hB : ∀ i ≤ h, jet L g i x ≤ B) :
    jet L (fun y => c y • g y) k x ≤ B * 2 ^ h * ∑ i ∈ Finset.range (h + 1), jet L c i x := by
  have hB0 : 0 ≤ B := (jet_nonneg _ _ _ _).trans (hB 0 (Nat.zero_le _))
  have hS : ∀ i, i ≤ h → jet L c i x ≤ ∑ i ∈ Finset.range (h + 1), jet L c i x := fun i hi =>
    Finset.single_le_sum (f := fun i => jet L c i x) (fun _ _ => jet_nonneg _ _ _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (h + 1), jet L c i x :=
    Finset.sum_nonneg fun _ _ => jet_nonneg _ _ _ _
  refine (jet_smul_le hc hg L k x).trans ?_
  have h1 : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * jet L c i x * jet L g (k - i) x ≤
      (k.choose i : ℝ) * ((∑ i ∈ Finset.range (h + 1), jet L c i x) * B) := by
    intro i hi
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hi' : i ≤ h := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hk
    exact mul_le_mul (hS i hi') (hB _ ((Nat.sub_le _ _).trans hk)) (jet_nonneg _ _ _ _) hS0
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  calc (2 : ℝ) ^ k * ((∑ i ∈ Finset.range (h + 1), jet L c i x) * B)
      ≤ 2 ^ h * ((∑ i ∈ Finset.range (h + 1), jet L c i x) * B) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) (mul_nonneg hS0 hB0)
    _ = _ := by ring

theorem jet_sub_le {f g : Vec d → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (L : Mat d)
    (k : ℕ) (x : Vec d) : jet L (fun y => f y - g y) k x ≤ jet L f k x + jet L g k x := by
  have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k) (x := (0 : Vec d))
    ((contDiff_shift hf L x).of_le (by exact_mod_cast le_top)).contDiffAt
    ((contDiff_shift hg L x).of_le (by exact_mod_cast le_top)).contDiffAt
  unfold jet
  change ‖iteratedFDeriv ℝ k ((fun w => f (x + L *ᵥ w)) - fun w => g (x + L *ᵥ w)) 0‖ ≤ _
  rw [h]
  exact norm_sub_le _ _

theorem jet_clm_le (Λ : E →L[ℝ] F) {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (L : Mat d) (k : ℕ)
    (x : Vec d) : jet L (fun y => Λ (f y)) k x ≤ ‖Λ‖ * jet L f k x :=
  Λ.norm_iteratedFDeriv_comp_left ((contDiff_shift hf L x).contDiffAt (x := 0)) (n := k)
    (by exact_mod_cast le_top)

/-! ## A function against `A ∇` -/

theorem fderiv_shift {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (L : Mat d) (x u v : Vec d) :
    fderiv ℝ (fun w => f (x + L *ᵥ w)) u v = fderiv ℝ f (x + L *ᵥ u) (L *ᵥ v) := by
  have h1 : HasFDerivAt (fun w : Vec d => x + L *ᵥ w) (mclm L) u := (mclm L).hasFDerivAt.const_add x
  have h2 := ((hf.differentiable (by simp)) (x + L *ᵥ u)).hasFDerivAt.comp u h1
  exact congrFun (congrArg DFunLike.coe h2.fderiv) v

theorem fderiv_apply_eq_dot (f : Vec d → ℝ) (y v : Vec d) :
    fderiv ℝ f y v = vecGrad f y ⬝ᵥ v := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The derivative of `f` through the field `A ∇ f`, for a symmetric `A` and `L = r A`. -/
theorem jet_succ_le {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) {A : Mat d} (hA : Aᵀ = A) {r : ℝ}
    (hr : 0 ≤ r) (k : ℕ) (x : Vec d) :
    jet (r • A) f (k + 1) x ≤ r * d * jet (r • A) (fun y => A *ᵥ vecGrad f y) k x := by
  set G : Vec d → Vec d := fun y => A *ᵥ vecGrad f y with hG
  have hGs : ContDiff ℝ ∞ G := (mclm A).contDiff.comp (TrialLoad.contDiff_vecGrad_of_smooth hf)
  set P : Vec d →ₗ[ℝ] Vec d →L[ℝ] ℝ :=
    { toFun := fun g => r • ∑ i, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]
        rw [smul_comm] } with hP
  set T : Vec d →L[ℝ] Vec d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap P with hT
  have hTap : ∀ g v : Vec d, T g v = r * (g ⬝ᵥ v) := by
    intro g v
    change (r • ∑ i, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) v = _
    simp [dotProduct, ContinuousLinearMap.proj_apply]
  have hTn : ‖T‖ ≤ r * d := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hTap, norm_mul, Real.norm_of_nonneg hr]
    have h1 : ‖g ⬝ᵥ v‖ ≤ d * (‖g‖ * ‖v‖) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (‖g‖ * ‖v‖) fun i _ => ?_).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm g i) (norm_le_pi_norm v i) (norm_nonneg _)
        (norm_nonneg _)
    calc r * ‖g ⬝ᵥ v‖ ≤ r * (d * (‖g‖ * ‖v‖)) := mul_le_mul_of_nonneg_left h1 hr
      _ = r * d * ‖g‖ * ‖v‖ := by ring
  have hfd : fderiv ℝ (fun w => f (x + (r • A) *ᵥ w)) = fun u => T (G (x + (r • A) *ᵥ u)) := by
    funext u
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_shift hf, fderiv_apply_eq_dot, hTap, hG, smul_mulVec r A v]
    refine (dotProduct_smul r _ _).trans ?_
    rw [smul_eq_mul]
    have h1 : (A *ᵥ vecGrad f (x + (r • A) *ᵥ u)) ⬝ᵥ v =
        vecGrad f (x + (r • A) *ᵥ u) ⬝ᵥ (A *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA]
    rw [h1, smul_mulVec]
  have h1 : jet (r • A) f (k + 1) x = jet (r • A) (fun y => T (G y)) k x := by
    unfold jet
    rw [← norm_iteratedFDeriv_fderiv, hfd]
  rw [h1]
  exact (jet_clm_le T hGs _ k x).trans (mul_le_mul_of_nonneg_right hTn (jet_nonneg _ _ _ _))

/-- The field `A ∇ χ` through the derivatives of `χ`, for a symmetric `A` and `L = r A`. -/
theorem jet_grad_le {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) {A : Mat d} (hA : Aᵀ = A) {r : ℝ}
    (hr : 0 < r) (k : ℕ) (x : Vec d) :
    jet (r • A) (fun y => A *ᵥ vecGrad χ y) k x ≤ r⁻¹ * jet (r • A) χ (k + 1) x := by
  set L : Mat d := r • A with hL
  set P : (Vec d →L[ℝ] ℝ) →ₗ[ℝ] Vec d :=
    { toFun := fun S i => r⁻¹ * S (Pi.single i 1)
      map_add' := fun a b => by
        funext i
        simp only [_root_.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c a => by
        funext i
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring } with hP
  have hPn : ∀ S : Vec d →L[ℝ] ℝ, ‖P S‖ ≤ r⁻¹ * ‖S‖ := by
    intro S
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    change ‖r⁻¹ * S (Pi.single i 1)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr.le)
    exact (S.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le i))
  set T : (Vec d →L[ℝ] ℝ) →L[ℝ] Vec d := LinearMap.mkContinuous P r⁻¹ hPn with hT
  have hTn : ‖T‖ ≤ r⁻¹ := LinearMap.mkContinuous_norm_le _ (inv_nonneg.2 hr.le) _
  set φ : Vec d → ℝ := fun w => χ (x + L *ᵥ w) with hφ
  have hφs : ContDiff ℝ ∞ φ := contDiff_shift hχ L x
  have hfd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφs.fderiv_right (by simp)
  have h1 : (fun w => A *ᵥ vecGrad χ (x + L *ᵥ w)) = fun w => T (fderiv ℝ φ w) := by
    funext w i
    change (A *ᵥ vecGrad χ (x + L *ᵥ w)) i = r⁻¹ * fderiv ℝ φ w (Pi.single i 1)
    have h3 : fderiv ℝ φ w (Pi.single i 1) =
        r * (vecGrad χ (x + (r • A) *ᵥ w) ⬝ᵥ (A *ᵥ Pi.single i 1)) := by
      rw [hφ, fderiv_shift hχ, fderiv_apply_eq_dot, hL, smul_mulVec r A (Pi.single i 1)]
      exact (dotProduct_smul r _ _).trans (smul_eq_mul _ _)
    rw [h3, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    have h2 : vecGrad χ (x + (r • A) *ᵥ w) ⬝ᵥ (A *ᵥ Pi.single i 1) =
        (A *ᵥ vecGrad χ (x + (r • A) *ᵥ w)) ⬝ᵥ Pi.single i 1 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA]
    rw [h2, dotProduct_single, mul_one]
  have h2 : jet L (fun y => A *ᵥ vecGrad χ y) k x = ‖iteratedFDeriv ℝ k (T ∘ fderiv ℝ φ) 0‖ := by
    unfold jet
    rw [h1]
    rfl
  rw [h2]
  refine (T.norm_iteratedFDeriv_comp_left (x := 0) hfd.contDiffAt (n := k)
    (by exact_mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_right hTn (norm_nonneg _)

end HDHC.H11
