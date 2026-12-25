module

public import HDHC.Proofs.Compact.DifferenceCost.Levels
public import HDHC.Proofs.Compact.PotentialPrice.Rules
public import HDHC.Statements.Compact.PotentialPrice

/-!
# Price and slope of the potential terms (C21)

Target: `PotentialPrice.Stmt`. The level bounds (6.22) come from `LevelDecay` and the proved
`MeanComparison`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.PriceRules

open HDHC.DiffCost

variable {d : ℕ}

theorem contDiff_vecGrad {θ : Vec d → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (vecGrad θ) :=
  contDiff_pi.2 fun i => contDiff_fderiv_apply' hθ (Pi.single i 1)

/-- The columns of `A⁻¹ σ A⁻¹`. -/
noncomputable def tauCol (A : Mat d) (σ : Vec d → Mat d) (m : Fin d) (y : Vec d) : Vec d :=
  (A⁻¹ * σ y * A⁻¹) *ᵥ Pi.single m 1

theorem tauCol_apply (A : Mat d) (σ : Vec d → Mat d) (m i : Fin d) (y : Vec d) :
    tauCol A σ m y i = ∑ b, (∑ a, A⁻¹ i a * σ y a b) * A⁻¹ b m := by
  rw [tauCol, mulVec_single_one]
  simp [Matrix.col_apply, Matrix.mul_apply]

theorem contDiff_tauCol (A : Mat d) {σ : Vec d → Mat d}
    (hσ : ∀ i j, ContDiff ℝ ∞ fun y => σ y i j) (m : Fin d) : ContDiff ℝ ∞ (tauCol A σ m) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [tauCol_apply]
  exact ContDiff.sum fun b _ =>
    (ContDiff.sum fun a _ => contDiff_const.mul (hσ a b)).mul contDiff_const

theorem measurable_tauCol {Ω : Type*} [MeasurableSpace Ω] (A : Mat d) {σ : Ω → Vec d → Mat d}
    (hσ : ∀ y i j, Measurable fun x => σ x y i j) (m : Fin d) (y : Vec d) :
    Measurable fun x => tauCol A (σ x) m y := by
  refine Measurable.of_eval fun i => ?_
  simp only [tauCol_apply]
  exact Finset.measurable_fun_sum _ fun b _ =>
    (Finset.measurable_fun_sum _ fun a _ => (hσ y a b).const_mul _).mul_const _

/-- `A⁻¹ σ b = Σ_m (A b)_m τ_m`. -/
theorem inv_mulVec_sigma {A : Mat d} (hA : IsUnit A.det) (σ : Vec d → Mat d) (y b : Vec d) :
    A⁻¹ *ᵥ (σ y *ᵥ b) = ∑ m, (A *ᵥ b) m • tauCol A σ m y := by
  have h1 : A⁻¹ *ᵥ (σ y *ᵥ b) = (A⁻¹ * σ y * A⁻¹) *ᵥ (A *ᵥ b) := by
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc (A⁻¹ * σ y), Matrix.nonsing_inv_mul _ hA,
      mul_one]
  rw [h1]
  conv_lhs => rw [pi_eq_sum_univ' (A *ᵥ b)]
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun m _ => mulVec_smul _ _ _

theorem sigma_mulVec {A : Mat d} (hA : IsUnit A.det) (σ : Vec d → Mat d) (y b : Vec d) :
    σ y *ᵥ b = A *ᵥ ∑ m, (A *ᵥ b) m • tauCol A σ m y := by
  rw [← inv_mulVec_sigma hA, mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec]

private theorem vecNormSq_add_le (a b : Vec d) :
    vecNormSq (a + b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
  simp only [vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (a i - b i)]

private theorem vecNormSq_smul_eq (t : ℝ) (a : Vec d) :
    vecNormSq (t • a) = t ^ 2 * vecNormSq a := by
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `|Σ_m c_m v_m|² ≤ d C Σ |v_m|²` if `c_m² ≤ C`. -/
theorem vecNormSq_sum_le_of_sq_le (c : Fin d → ℝ) (v : Fin d → Vec d) {C : ℝ}
    (hc : ∀ m, c m ^ 2 ≤ C) :
    vecNormSq (∑ m, c m • v m) ≤ d * C * ∑ m, vecNormSq (v m) := by
  refine (TrialLoad.vecNormSq_sum_smul_le c v).trans ?_
  rw [Fintype.card_fin, mul_assoc, Finset.mul_sum _ _ C]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_right (hc m) (vecNormSq_nonneg _)) (Nat.cast_nonneg _)

/-- The derivatives of the two fields of the price, at one sample and one point. -/
theorem vecNormSq_price_le {A M : Mat d} {r t T : ℝ} (hM : M = t • (r • A))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {φ : Vec d → ℝ} {g : Vec d → Vec d}
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (y : Vec d) {k : ℕ} (J : Fin k → Fin d)
    (hT : ∀ i : ℕ, i ≤ k → ∀ I : Fin i → Fin d, vecNormSq (coordDeriv M I g y) ≤ T) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → Σ i : ℕ, Fin i → Fin d),
      Fintype.card ι = 2 ^ k ∧ (∀ l, (a l).1 ≤ k ∧ (b l).1 ≤ k) ∧
      vecNormSq (coordDeriv M J (fun y => φ y • g y) y) ≤
        2 ^ k * T * ∑ l, coordDeriv (r • A) (a l).2 φ y ^ 2 ∧
      ∀ τ : Fin d → Vec d → Vec d, (∀ m, ContDiff ℝ ∞ (τ m)) →
        vecNormSq (coordDeriv M J (fun y => ∑ m, g y m • τ m y) y) ≤
          d * 2 ^ k * T * ∑ p : Fin d × ι, vecNormSq (coordDeriv (r • A) (b p.2).2 (τ p.1) y) := by
  obtain ⟨ι, hι, a, b, hc, hab, hL⟩ := TrialLoad.exists_leibniz (Vec d) M k J
  have hT0 : 0 ≤ T := (vecNormSq_nonneg _).trans (hT 0 (Nat.zero_le _) Fin.elim0)
  have hpow : ∀ i : ℕ, (t ^ i) ^ 2 ≤ 1 := fun i =>
    pow_le_one₀ (pow_nonneg ht0 _) (pow_le_one₀ ht0 ht1)
  refine ⟨ι, hι, a, b, hc, hab, ?_, fun τ hτ => ?_⟩
  · rw [hL φ g hφ hg y]
    refine (TrialLoad.vecNormSq_sum_smul_le _ _).trans ?_
    rw [hc, mul_assoc, Finset.mul_sum _ _ T]
    push_cast
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)
    rw [mul_comm T]
    refine mul_le_mul ?_ (hT _ (hab l).2 _) (vecNormSq_nonneg _) (sq_nonneg _)
    rw [hM, coordDeriv_smul_matrix t (r • A) _ hφ, smul_eq_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (hpow _)
  · have hgm : ∀ m, ContDiff ℝ ∞ fun y => g y m := fun m => contDiff_pi.1 hg m
    have e : coordDeriv M J (fun y => ∑ m, g y m • τ m y) y =
        ∑ p : Fin d × ι, coordDeriv M (a p.2).2 (fun y => g y p.1) y •
          coordDeriv M (b p.2).2 (τ p.1) y := by
      rw [coordDeriv_sum M J Finset.univ (f := fun m y => g y m • τ m y)
        (fun m => (hgm m).smul (hτ m)), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun m _ => hL _ _ (hgm m) (hτ m) y
    rw [e]
    refine (TrialLoad.vecNormSq_sum_smul_le _ _).trans ?_
    have hcard : (Fintype.card (Fin d × ι) : ℝ) = d * 2 ^ k := by
      rw [Fintype.card_prod, Fintype.card_fin, hc]; push_cast; ring
    rw [hcard, mul_assoc (d * 2 ^ k : ℝ), Finset.mul_sum _ _ T]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
    refine mul_le_mul ?_ ?_ (vecNormSq_nonneg _) hT0
    · rw [coordDeriv_coord M _ hg]
      exact (sq_apply_le _ _).trans (hT _ (hab p.2).1 _)
    · rw [hM, coordDeriv_smul_matrix t (r • A) _ (hτ p.1), vecNormSq_smul_eq]
      exact mul_le_of_le_one_left (vecNormSq_nonneg _) (hpow _)

/-- The first derivatives of the two fields, at one sample and one point. -/
theorem vecNormSq_slope_le {A Km : Mat d} {κ W r w Th : ℝ} (hA : IsUnit A.det) (hd : 1 ≤ d)
    (hκ : 1 ≤ κ) (hW : 0 ≤ W) (hr : 0 < r)
    (hinv : ∀ a : Vec d, vecNormSq (A⁻¹ *ᵥ a) ≤ κ * vecNormSq a)
    (hent : ∀ a b, |A⁻¹ a b| ≤ κ)
    (hup : ∀ a : Vec d, vecNormSq (A *ᵥ a) ≤ κ * W * vecNormSq a)
    (hdr : ∀ a : Vec d, vecNormSq (Km *ᵥ a) ≤ κ * vecNormSq (A *ᵥ a))
    {φ : Vec d → ℝ} {θ : Vec d → ℝ} {σ : Vec d → Mat d} (hφ : ContDiff ℝ ∞ φ)
    (hθ : ContDiff ℝ ∞ θ) (hσ : ∀ i j, ContDiff ℝ ∞ fun y => σ y i j) (y : Vec d) (i : Fin d)
    (hg : vecNormSq (A *ᵥ vecGrad θ y) ≤ Th)
    (hh : vecNormSq (A *ᵥ hessCol θ i y) ≤ Th / w ^ 2) :
    vecNormSq (fderiv ℝ (fun y => φ y • vecGrad θ y) y (Pi.single i 1)) +
        vecNormSq (fderiv ℝ (fun y => φ y • (Km *ᵥ vecGrad θ y) + σ y *ᵥ vecGrad θ y) y
          (Pi.single i 1)) ≤
      6 * d * κ ^ 3 * Th * (φ y ^ 2 / w ^ 2 +
          ∑ l, coordDeriv (r • A) (fun _ : Fin 1 => l) φ y ^ 2 / r ^ 2) +
        4 * d ^ 2 * κ ^ 3 * W * Th * ((∑ m, vecNormSq (tauCol A σ m y) / w ^ 2) +
          ∑ p : Fin d × Fin d,
            vecNormSq (coordDeriv (r • A) (fun _ : Fin 1 => p.2) (tauCol A σ p.1) y) / r ^ 2) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hTh : 0 ≤ Th := (vecNormSq_nonneg _).trans hg
  have hG : ContDiff ℝ ∞ (vecGrad θ) := contDiff_vecGrad hθ
  have hGd : DifferentiableAt ℝ (vecGrad θ) y := hG.differentiable (by simp) y
  have hφd : DifferentiableAt ℝ φ y := hφ.differentiable (by simp) y
  have hτ : ∀ m, ContDiff ℝ ∞ (tauCol A σ m) := contDiff_tauCol A hσ
  have hτd : ∀ m, DifferentiableAt ℝ (tauCol A σ m) y := fun m =>
    (hτ m).differentiable (by simp) y
  obtain ⟨e, he⟩ : ∃ e : Vec d, e = Pi.single i 1 := ⟨_, rfl⟩
  obtain ⟨CA, hCA⟩ : ∃ T : Vec d →L[ℝ] Vec d, T = LinearMap.toContinuousLinearMap (mulVecLin A) :=
    ⟨_, rfl⟩
  obtain ⟨CK, hCK⟩ : ∃ T : Vec d →L[ℝ] Vec d, T = LinearMap.toContinuousLinearMap (mulVecLin Km) :=
    ⟨_, rfl⟩
  have hCAa : ∀ v, CA v = A *ᵥ v := fun v => by rw [hCA]; rfl
  have hCKa : ∀ v, CK v = Km *ᵥ v := fun v => by rw [hCK]; rfl
  -- the derivative of `a`
  have hda : fderiv ℝ (fun y => φ y • vecGrad θ y) y e =
      φ y • hessCol θ i y + fderiv ℝ φ y e • vecGrad θ y := by
    rw [fderiv_fun_smul hφd hGd]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      hessCol, he]
  obtain ⟨da, hdadef⟩ : ∃ v : Vec d, v = fderiv ℝ (fun y => φ y • vecGrad θ y) y e := ⟨_, rfl⟩
  -- the derivative of `σ ∇θ`
  obtain ⟨gm, hgm⟩ : ∃ g : Vec d → Vec d, g = fun y => A *ᵥ vecGrad θ y := ⟨_, rfl⟩
  have hgmd : ∀ m, DifferentiableAt ℝ (fun y => gm y m) y := fun m => by
    have h1 : DifferentiableAt ℝ gm y := by
      have h2 : gm = fun y => CA (vecGrad θ y) := by
        rw [hgm]; funext z; rw [hCAa]
      rw [h2]; exact CA.differentiableAt.comp y hGd
    exact differentiableAt_pi.1 h1 m
  have hdg : ∀ m, fderiv ℝ (fun y => gm y m) y e = (A *ᵥ hessCol θ i y) m := fun m => by
    have h2 : (fun y => gm y m) =
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) m).comp CA) ∘
          vecGrad θ := by
      funext z
      simp [hgm, hCAa]
    rw [h2, fderiv_comp y (ContinuousLinearMap.differentiableAt _) hGd,
      ContinuousLinearMap.fderiv]
    simp [hCAa, hessCol, he]
  obtain ⟨v, hv⟩ : ∃ v : Vec d, v = ∑ m, (gm y m • fderiv ℝ (tauCol A σ m) y e +
      (A *ᵥ hessCol θ i y) m • tauCol A σ m y) := ⟨_, rfl⟩
  have hdσ : fderiv ℝ (fun y => σ y *ᵥ vecGrad θ y) y e = A *ᵥ v := by
    have h1 : (fun y => σ y *ᵥ vecGrad θ y) =
        CA ∘ fun y => ∑ m, gm y m • tauCol A σ m y := by
      funext z
      rw [Function.comp_apply, hCAa, sigma_mulVec hA σ z, hgm]
    have h2 : DifferentiableAt ℝ (fun y => ∑ m, gm y m • tauCol A σ m y) y :=
      DifferentiableAt.fun_sum fun m _ => (hgmd m).smul (hτd m)
    rw [h1, fderiv_comp y CA.differentiableAt h2, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, hCAa, fderiv_fun_sum fun m _ => (hgmd m).fun_smul (hτd m),
      _root_.sum_apply, hv]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fderiv_fun_smul (hgmd m) (hτd m)]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, hdg]
  have hdB : fderiv ℝ (fun y => φ y • (Km *ᵥ vecGrad θ y) + σ y *ᵥ vecGrad θ y) y e =
      Km *ᵥ da + A *ᵥ v := by
    have had : DifferentiableAt ℝ (fun y => φ y • vecGrad θ y) y := hφd.smul hGd
    have h1 : (fun y => φ y • (Km *ᵥ vecGrad θ y)) = CK ∘ fun y => φ y • vecGrad θ y := by
      funext z
      rw [Function.comp_apply, hCKa, mulVec_smul]
    have h2 : DifferentiableAt ℝ (fun y => φ y • (Km *ᵥ vecGrad θ y)) y := by
      rw [h1]; exact CK.differentiableAt.comp y had
    have h3 : DifferentiableAt ℝ (fun y => σ y *ᵥ vecGrad θ y) y := by
      refine differentiableAt_pi.2 fun a => ?_
      simp only [mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun b _ =>
        ((hσ a b).differentiable (by simp) y).mul (differentiableAt_pi.1 hGd b)
    rw [fderiv_fun_add h2 h3, _root_.add_apply, hdσ, h1,
      fderiv_comp y CK.differentiableAt had, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply, hCKa, ← hdadef]
  rw [← he, ← hdadef, hdB]
  -- the bounds
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = φ y ^ 2 / w ^ 2 +
      ∑ l, coordDeriv (r • A) (fun _ : Fin 1 => l) φ y ^ 2 / r ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y : ℝ, Y = ∑ m, vecNormSq (tauCol A σ m y) / w ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y : ℝ, Y = ∑ p : Fin d × Fin d,
      vecNormSq (coordDeriv (r • A) (fun _ : Fin 1 => p.2) (tauCol A σ p.1) y) / r ^ 2 := ⟨_, rfl⟩
  rw [← hX, ← hY0, ← hY1]
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun l _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hY00 : 0 ≤ Y0 := hY0 ▸ Finset.sum_nonneg fun m _ =>
    div_nonneg (vecNormSq_nonneg _) (sq_nonneg _)
  have hY10 : 0 ≤ Y1 := hY1 ▸ Finset.sum_nonneg fun m _ =>
    div_nonneg (vecNormSq_nonneg _) (sq_nonneg _)
  have hdκ : 1 ≤ d * κ ^ 2 := one_le_mul_of_one_le_of_one_le hd1 (one_le_pow₀ hκ)
  have hdφ : fderiv ℝ φ y e ^ 2 ≤
      d * κ ^ 2 * ∑ l, coordDeriv (r • A) (fun _ : Fin 1 => l) φ y ^ 2 / r ^ 2 := by
    rw [he, ← Finset.sum_div]
    refine (sq_fderiv_le hA hr hent hφ y i).trans_eq ?_
    ring
  have hAda : vecNormSq (A *ᵥ da) ≤ 2 * (d * κ ^ 2 * Th * X) := by
    have e1 : A *ᵥ da = φ y • (A *ᵥ hessCol θ i y) + fderiv ℝ φ y e • (A *ᵥ vecGrad θ y) := by
      rw [hdadef, hda, mulVec_add, mulVec_smul, mulVec_smul]
    rw [e1]
    refine (vecNormSq_add_le _ _).trans ?_
    rw [vecNormSq_smul_eq, vecNormSq_smul_eq]
    have h1 : φ y ^ 2 * vecNormSq (A *ᵥ hessCol θ i y) ≤
        d * κ ^ 2 * (Th * (φ y ^ 2 / w ^ 2)) := by
      refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
      have h2 : φ y ^ 2 * (Th / w ^ 2) = Th * (φ y ^ 2 / w ^ 2) := by ring
      rw [h2]
      exact le_mul_of_one_le_left (mul_nonneg hTh (div_nonneg (sq_nonneg _) (sq_nonneg _))) hdκ
    have h3 : fderiv ℝ φ y e ^ 2 * vecNormSq (A *ᵥ vecGrad θ y) ≤
        d * κ ^ 2 * (Th * ∑ l, coordDeriv (r • A) (fun _ : Fin 1 => l) φ y ^ 2 / r ^ 2) := by
      refine (mul_le_mul hdφ hg (vecNormSq_nonneg _) ?_).trans_eq (by ring)
      exact mul_nonneg (zero_le_one.trans hdκ)
        (Finset.sum_nonneg fun l _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
    have e2 : d * κ ^ 2 * Th * X = d * κ ^ 2 * (Th * (φ y ^ 2 / w ^ 2)) +
        d * κ ^ 2 * (Th * ∑ l, coordDeriv (r • A) (fun _ : Fin 1 => l) φ y ^ 2 / r ^ 2) := by
      rw [hX]; ring
    linarith only [h1, h3, e2]
  have hdτ : ∑ m, vecNormSq (fderiv ℝ (tauCol A σ m) y e) ≤ d * κ ^ 2 * Y1 := by
    rw [hY1, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [he, ← Finset.sum_div]
    refine (vecNormSq_fderiv_le hA hr hent (hτ m) y i).trans_eq ?_
    ring
  have hv2 : vecNormSq v ≤ 2 * d ^ 2 * κ ^ 2 * Th * (Y0 + Y1) := by
    rw [hv, Finset.sum_add_distrib]
    refine (vecNormSq_add_le _ _).trans ?_
    have h1 : vecNormSq (∑ m, gm y m • fderiv ℝ (tauCol A σ m) y e) ≤
        d * Th * (d * κ ^ 2 * Y1) := by
      refine (vecNormSq_sum_le_of_sq_le _ _ (C := Th) fun m => ?_).trans
        (mul_le_mul_of_nonneg_left hdτ (mul_nonneg (Nat.cast_nonneg _) hTh))
      rw [hgm]
      exact (sq_apply_le _ _).trans hg
    have h2 : vecNormSq (∑ m, (A *ᵥ hessCol θ i y) m • tauCol A σ m y) ≤ d * Th * Y0 := by
      refine (vecNormSq_sum_le_of_sq_le _ _ (C := Th / w ^ 2) fun m =>
        (sq_apply_le _ _).trans hh).trans_eq ?_
      rw [hY0, ← Finset.sum_div]
      ring
    have h3 : d * Th * Y0 ≤ d ^ 2 * κ ^ 2 * Th * Y0 := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hTh) hY00
      calc (d : ℝ) = d * 1 := (mul_one _).symm
        _ ≤ d * (d * κ ^ 2) := mul_le_mul_of_nonneg_left hdκ (Nat.cast_nonneg _)
        _ = d ^ 2 * κ ^ 2 := by ring
    have e1 : d * Th * (d * κ ^ 2 * Y1) = d ^ 2 * κ ^ 2 * Th * Y1 := by ring
    linarith only [h1, h2, h3, e1]
  have h1 : vecNormSq da ≤ κ * (2 * (d * κ ^ 2 * Th * X)) := by
    have e1 : A⁻¹ *ᵥ (A *ᵥ da) = da := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, one_mulVec]
    have h2 := hinv (A *ᵥ da)
    rw [e1] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hAda hκ0)
  have h2 : vecNormSq (Km *ᵥ da) ≤ κ * (2 * (d * κ ^ 2 * Th * X)) :=
    (hdr da).trans (mul_le_mul_of_nonneg_left hAda hκ0)
  have h3 : vecNormSq (A *ᵥ v) ≤ κ * W * (2 * d ^ 2 * κ ^ 2 * Th * (Y0 + Y1)) :=
    (hup v).trans (mul_le_mul_of_nonneg_left hv2 (mul_nonneg hκ0 hW))
  have h4 := vecNormSq_add_le (Km *ᵥ da) (A *ᵥ v)
  have e1 : κ * (2 * (d * κ ^ 2 * Th * X)) = 2 * (d * κ ^ 3 * Th * X) := by ring
  have e2 : κ * W * (2 * d ^ 2 * κ ^ 2 * Th * (Y0 + Y1)) =
      2 * (d ^ 2 * κ ^ 3 * W * Th * (Y0 + Y1)) := by ring
  have e3 : 6 * d * κ ^ 3 * Th * X = 6 * (d * κ ^ 3 * Th * X) := by ring
  have e4 : 4 * d ^ 2 * κ ^ 3 * W * Th * (Y0 + Y1) =
      4 * (d ^ 2 * κ ^ 3 * W * Th * (Y0 + Y1)) := by ring
  linarith only [h1, h2, h3, h4, e1, e2, e3, e4]

end HDHC.PriceRules

namespace HDHC

open HDHC.DiffCost HDHC.PriceRules

/-- C21 from `LevelDecay`. -/
theorem PotentialPrice.proof_of (hdec : LevelDecay.Stmt) : PotentialPrice.Stmt := by
  intro d 𝔟 E₀ β e c E h hd hE₀ hβ hc hE h1
  have hd1 : 1 ≤ d := by omega
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hβ0 : 0 ≤ β := le_of_lt (lt_trans (by norm_num) hβ.half_lt)
  obtain ⟨κ, hκ, hlb⟩ := exists_levelBounds hdec d 𝔟 c hd hc
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 20 * (d : ℝ) ^ 4 + (1 + (d : ℝ) ^ 2) * 4 ^ h := ⟨_, rfl⟩
  have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hd1'
  have h4h : (0 : ℝ) ≤ (1 + (d : ℝ) ^ 2) * 4 ^ h := by positivity
  have hN1 : 1 ≤ N := by rw [hN]; linarith only [hd4, h4h]
  refine ⟨N + 3 * κ, by linarith only [hN1, hκ], ?_⟩
  intro n S _ _ V K hn hK hV W hW q U D Th R w r θ φ σ hq hWU hD hTh hR hw hSr hθ hφm hσm
    hφs hσs hH1 hH2 a B y
  have hLB := hlb n S V K hn hK hV W hW
  have hA := hLB.posDef
  have hAu := hLB.isUnit_det
  have hW1 : 1 ≤ W.U := hW.one_le
  have hW0 : 0 < W.U := lt_of_lt_of_le one_pos hW1
  have hU0 : 0 ≤ U := hW0.le.trans hWU
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = W.radius β e E K := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := hs ▸ (Real.one_le_rpow hW1 hβ0).trans
    (hE₀.one_level β e c E hβ hc hE n S V K hn hK hV W hW).1
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hr0 : 0 < r := lt_of_lt_of_le hs0 (hs ▸ hSr)
  have hLM : W.L β e E K = (s / r) • (r • W.A) := by
    rw [smul_smul, div_mul_cancel₀ _ hr0.ne', hs]; rfl
  have ht0 : 0 ≤ s / r := div_nonneg hs0.le hr0.le
  have ht1 : s / r ≤ 1 := (div_le_one hr0).2 (hs ▸ hSr)
  have hUD : 0 ≤ U * D ^ 2 := mul_nonneg hU0 (sq_nonneg _)
  have hUW : 0 ≤ U / W.U * D ^ 2 := mul_nonneg (div_nonneg hU0 hW0.le) (sq_nonneg _)
  have hGs : ContDiff ℝ ∞ (vecGrad θ) := contDiff_vecGrad hθ
  obtain ⟨g, hg⟩ : ∃ g : Vec d → Vec d, g = fun y => W.A *ᵥ vecGrad θ y := ⟨_, rfl⟩
  have hgs : ContDiff ℝ ∞ g := by
    rw [hg]
    exact (LinearMap.toContinuousLinearMap (mulVecLin W.A)).contDiff.comp hGs
  have hτs : ∀ x m, ContDiff ℝ ∞ (tauCol W.A (σ x) m) := fun x m =>
    contDiff_tauCol W.A (hσs x) m
  have hτm : ∀ y m, Measurable fun x => tauCol W.A (σ x) m y := fun y m =>
    measurable_tauCol W.A hσm m y
  have hvm : Measurable fun v : Vec d => vecNormSq v := by
    have h3 : Continuous fun v : Vec d => vecNormSq v := by
      unfold vecNormSq vecDot; fun_prop
    exact h3.measurable
  have hone : ∀ m : Fin d, vecNormSq (Pi.single m 1 : Vec d) = 1 := fun m => by
    simp [vecNormSq, vecDot, Pi.single_apply]
  -- the random quantities and their norms
  have hXm : ∀ (k : ℕ) (j : Fin k → Fin d),
      Measurable fun x => coordDeriv (r • W.A) j (φ x) y ^ 2 := fun k j =>
    (measurable_coordDeriv (r • W.A) hφs hφm j y).pow_const 2
  have hYm : ∀ (m : Fin d) (k : ℕ) (j : Fin k → Fin d),
      Measurable fun x => vecNormSq (coordDeriv (r • W.A) j (tauCol W.A (σ x) m) y) :=
    fun m k j => hvm.comp (measurable_coordDeriv (r • W.A) (fun x => hτs x m)
      (fun z => hτm z m) j y)
  have hXn : ∀ k ≤ h, ∀ j : Fin k → Fin d,
      lqNorm q (fun x => ENNReal.ofReal (coordDeriv (r • W.A) j (φ x) y ^ 2)) V.law ≤
        ENNReal.ofReal (U * D ^ 2) := fun k hk j =>
    (hH1 y (Pi.single ⟨0, hd1⟩ 1) (hone _) k hk j).1
  have hYn : ∀ (m : Fin d), ∀ k ≤ h, ∀ j : Fin k → Fin d,
      lqNorm q (fun x => ENNReal.ofReal
          (vecNormSq (coordDeriv (r • W.A) j (tauCol W.A (σ x) m) y))) V.law ≤
        ENNReal.ofReal (U / W.U * D ^ 2) := fun m k hk j =>
    (hH1 y (Pi.single m 1) (hone m) k hk j).2
  have hTh2 : ∀ k ≤ h, ∀ j : Fin k → Fin d,
      vecNormSq (coordDeriv (W.L β e E K) j g y) ≤ (Th / R) ^ 2 := fun k hk j => by
    have h3 := (hH2 y k hk j).1
    rw [← hg] at h3
    have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    rwa [Real.sq_sqrt (vecNormSq_nonneg _)] at h4
  -- the constant
  have hNK : N ≤ (2 * K) ^ N := le_two_mul_rpow hK hN1
  have hconst : ∀ (M Z : ℝ) (p : ℕ), p ≤ 3 → 0 ≤ Z → M ≤ N →
      M * ((2 * K) ^ κ) ^ p * Z ≤ (2 * K) ^ (N + 3 * κ) * Z := by
    intro M Z p hp hZ hM
    refine mul_le_mul_of_nonneg_right ?_ hZ
    rw [Real.rpow_add h2K0]
    refine mul_le_mul (hM.trans hNK) ?_ (pow_nonneg (Real.rpow_nonneg h2K0.le _) _)
      (Real.rpow_nonneg h2K0.le _)
    refine (pow_le_pow_right₀ (Real.one_le_rpow h2K hκ) hp).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]
    congr 1
    push_cast
    ring
  constructor
  · -- the price
    intro k hk j
    have key := fun x => vecNormSq_price_le (A := W.A) hLM ht0 ht1 (hφs x) hgs y j
      (T := (Th / R) ^ 2) fun i hi I => hTh2 i (hi.trans hk) I
    -- the lists of directions do not depend on the sample
    obtain ⟨ι, hι, a', b', hc, hab, hL⟩ :=
      TrialLoad.exists_leibniz (Vec d) (W.L β e E K) k j
    have hT0 : 0 ≤ (Th / R) ^ 2 := sq_nonneg _
    have hpow : ∀ i : ℕ, ((s / r) ^ i) ^ 2 ≤ 1 := fun i =>
      pow_le_one₀ (pow_nonneg ht0 _) (pow_le_one₀ ht0 ht1)
    have hpt : ∀ x, W.form (coordDeriv (W.L β e E K) j (fun y' => (a x y', B x y')) y) ≤
        (2 ^ k * (Th / R) ^ 2 / W.U) * ∑ l, coordDeriv (r • W.A) (a' l).2 (φ x) y ^ 2 +
          (d * 2 ^ k * (Th / R) ^ 2) * ∑ p : Fin d × ι,
            vecNormSq (coordDeriv (r • W.A) (b' p.2).2 (tauCol W.A (σ x) p.1) y) := by
      intro x
      have has : ContDiff ℝ ∞ (a x) := (hφs x).smul hGs
      have hBs : ContDiff ℝ ∞ (B x) := by
        refine ((hφs x).smul
          ((LinearMap.toContinuousLinearMap (mulVecLin W.Km)).contDiff.comp hGs)).add
          (contDiff_pi.2 fun i => ?_)
        simp only [mulVec, dotProduct]
        exact ContDiff.sum fun b _ => (hσs x i b).mul (contDiff_pi.1 hGs b)
      have hps : ContDiff ℝ ∞ fun y' => (a x y', B x y') := has.prodMk hBs
      set M := W.L β e E K with hMdef
      have e1 : (coordDeriv M j (fun y' => (a x y', B x y')) y).1 = coordDeriv M j (a x) y :=
        (coordDeriv_clm M j hps (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) y).symm
      have e2 : (coordDeriv M j (fun y' => (a x y', B x y')) y).2 = coordDeriv M j (B x) y :=
        (coordDeriv_clm M j hps (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) y).symm
      have e3 : W.A *ᵥ coordDeriv M j (a x) y = coordDeriv M j (fun y => φ x y • g y) y := by
        rw [← coordDeriv_mulVec W.A M j has]
        congr 1
        funext z
        simp only [a, hg, mulVec_smul]
      have e4 : W.A⁻¹ *ᵥ (coordDeriv M j (B x) y - W.Km *ᵥ coordDeriv M j (a x) y) =
          coordDeriv M j (fun y => ∑ m, g y m • tauCol W.A (σ x) m y) y := by
        have hKa : ContDiff ℝ ∞ fun y => W.Km *ᵥ a x y :=
          (LinearMap.toContinuousLinearMap (mulVecLin W.Km)).contDiff.comp has
        have hσG : ContDiff ℝ ∞ fun y => σ x y *ᵥ vecGrad θ y := by
          refine contDiff_pi.2 fun i => ?_
          simp only [mulVec, dotProduct]
          exact ContDiff.sum fun b _ => (hσs x i b).mul (contDiff_pi.1 hGs b)
        have e5 : coordDeriv M j (B x) y - W.Km *ᵥ coordDeriv M j (a x) y =
            coordDeriv M j (fun y => σ x y *ᵥ vecGrad θ y) y := by
          have e6 : B x = fun y => ∑ i : Bool, cond i (W.Km *ᵥ a x y) (σ x y *ᵥ vecGrad θ y) := by
            funext z
            simp only [B, a, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, mulVec_smul]
          rw [e6, coordDeriv_sum M j Finset.univ (f := fun (i : Bool) y =>
            cond i (W.Km *ᵥ a x y) (σ x y *ᵥ vecGrad θ y)) (fun i => by cases i <;> assumption),
            Fintype.sum_bool]
          simp only [Bool.cond_true, Bool.cond_false]
          rw [coordDeriv_mulVec W.Km M j has]
          abel
        rw [e5, ← coordDeriv_mulVec W.A⁻¹ M j hσG]
        congr 1
        funext z
        rw [inv_mulVec_sigma hAu (σ x) z, hg]
      have hfirst : vecNormSq (coordDeriv M j (fun y => φ x y • g y) y) ≤
          2 ^ k * (Th / R) ^ 2 * ∑ l, coordDeriv (r • W.A) (a' l).2 (φ x) y ^ 2 := by
        rw [hL (φ x) g (hφs x) hgs y]
        refine (TrialLoad.vecNormSq_sum_smul_le _ _).trans ?_
        rw [hc, mul_assoc (2 ^ k : ℝ), Finset.mul_sum _ _ ((Th / R) ^ 2)]
        push_cast
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)
        rw [mul_comm ((Th / R) ^ 2)]
        refine mul_le_mul ?_ (hTh2 _ ((hab l).2.trans hk) _) (vecNormSq_nonneg _) (sq_nonneg _)
        rw [hLM, coordDeriv_smul_matrix (s / r) (r • W.A) _ (hφs x), smul_eq_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (hpow _)
      have hgm : ∀ m, ContDiff ℝ ∞ fun y => g y m := fun m => contDiff_pi.1 hgs m
      have hsecond : vecNormSq
            (coordDeriv M j (fun y => ∑ m, g y m • tauCol W.A (σ x) m y) y) ≤
          d * 2 ^ k * (Th / R) ^ 2 * ∑ p : Fin d × ι,
            vecNormSq (coordDeriv (r • W.A) (b' p.2).2 (tauCol W.A (σ x) p.1) y) := by
        have e7 : coordDeriv M j (fun y => ∑ m, g y m • tauCol W.A (σ x) m y) y =
            ∑ p : Fin d × ι, coordDeriv M (a' p.2).2 (fun y => g y p.1) y •
              coordDeriv M (b' p.2).2 (tauCol W.A (σ x) p.1) y := by
          rw [coordDeriv_sum M j Finset.univ (f := fun m y => g y m • tauCol W.A (σ x) m y)
            (fun m => (hgm m).smul (hτs x m)), Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun m _ => hL _ _ (hgm m) (hτs x m) y
        rw [e7]
        refine (TrialLoad.vecNormSq_sum_smul_le _ _).trans ?_
        have hcard : (Fintype.card (Fin d × ι) : ℝ) = d * 2 ^ k := by
          rw [Fintype.card_prod, Fintype.card_fin, hc]; push_cast; ring
        rw [hcard, mul_assoc (d * 2 ^ k : ℝ), Finset.mul_sum _ _ ((Th / R) ^ 2)]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by positivity)
        refine mul_le_mul ?_ ?_ (vecNormSq_nonneg _) hT0
        · rw [coordDeriv_coord M _ hgs]
          exact (sq_apply_le _ _).trans (hTh2 _ ((hab p.2).1.trans hk) _)
        · rw [hLM, coordDeriv_smul_matrix (s / r) (r • W.A) _ (hτs x p.1), vecNormSq_smul_eq]
          exact mul_le_of_le_one_left (vecNormSq_nonneg _) (hpow _)
      rw [TrialLoad.form_eq_sq hW, e1, e2, e3, e4]
      refine add_le_add ?_ hsecond
      refine (div_le_div_of_nonneg_right hfirst hW0.le).trans_eq ?_
      ring
    refine (lqNorm_le_two_sums (Q := V.law) hq
      (X := fun l x => coordDeriv (r • W.A) (a' l).2 (φ x) y ^ 2)
      (Y := fun (p : Fin d × ι) x =>
        vecNormSq (coordDeriv (r • W.A) (b' p.2).2 (tauCol W.A (σ x) p.1) y))
      (fun l => hXm _ _) (fun p => hYm _ _ _) (fun l x => sq_nonneg _)
      (fun p x => vecNormSq_nonneg _) (by positivity) (by positivity) hUD hUW
      (fun l => hXn _ ((hab l).1.trans hk) _) (fun p => hYn _ _ ((hab p.2).2.trans hk) _)
      hpt).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : (Fintype.card (Fin d × ι) : ℝ) = d * 2 ^ k := by
      rw [Fintype.card_prod, Fintype.card_fin, hc]; push_cast; ring
    have hcard' : (Fintype.card ι : ℝ) = 2 ^ k := by rw [hc]; push_cast; ring
    rw [hcard, hcard']
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = Th ^ 2 * (U / W.U) * D ^ 2 / R ^ 2 := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := by
      rw [hZ]
      exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hU0 hW0.le))
        (sq_nonneg _)) (sq_nonneg _)
    have e8 : 2 ^ k * (Th / R) ^ 2 / W.U * (2 ^ k * (U * D ^ 2)) +
        d * 2 ^ k * (Th / R) ^ 2 * (d * 2 ^ k * (U / W.U * D ^ 2)) =
        (1 + (d : ℝ) ^ 2) * 4 ^ k * ((2 * K) ^ κ) ^ 0 * Z := by
      rw [hZ, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
      ring
    rw [e8, ← hZ]
    refine hconst _ Z 0 (by norm_num) hZ0 ?_
    have h4k : (4 : ℝ) ^ k ≤ 4 ^ h := pow_le_pow_right₀ (by norm_num) hk
    rw [hN]
    have := mul_le_mul_of_nonneg_left h4k (by positivity : (0 : ℝ) ≤ 1 + (d : ℝ) ^ 2)
    linarith only [this, hd4]
  · -- the slope
    intro i
    obtain ⟨κ', hκ'⟩ : ∃ k' : ℝ, k' = (2 * K) ^ κ := ⟨_, rfl⟩
    have hκ'1 : 1 ≤ κ' := hκ' ▸ Real.one_le_rpow h2K hκ
    have hκ'0 : 0 ≤ κ' := zero_le_one.trans hκ'1
    have hinv : ∀ v : Vec d, vecNormSq (W.A⁻¹ *ᵥ v) ≤ κ' * vecNormSq v := fun v =>
      hκ' ▸ hLB.vecNormSq_inv_le hK v
    have hent : ∀ a b, |W.A⁻¹ a b| ≤ κ' := fun a b => hκ' ▸ hLB.abs_inv_le hK hκ a b
    have hup : ∀ v : Vec d, vecNormSq (W.A *ᵥ v) ≤ κ' * W.U * vecNormSq v := fun v =>
      hκ' ▸ hLB.up v
    have hdr : ∀ v : Vec d, vecNormSq (W.Km *ᵥ v) ≤ κ' * vecNormSq (W.A *ᵥ v) := fun v =>
      hκ' ▸ hLB.drift v
    have hg0 : vecNormSq (W.A *ᵥ vecGrad θ y) ≤ (Th / R) ^ 2 := by
      have h3 := hTh2 0 (Nat.zero_le _) Fin.elim0
      rw [coordDeriv_zero, hg] at h3
      exact h3
    have hh0 : vecNormSq (W.A *ᵥ hessCol θ i y) ≤ (Th / R) ^ 2 / w ^ 2 := by
      have h3 := (hH2 y 0 (Nat.zero_le _) Fin.elim0).2 i
      rw [coordDeriv_zero] at h3
      have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
      rw [Real.sq_sqrt (vecNormSq_nonneg _)] at h4
      refine h4.trans_eq ?_
      rw [div_pow, div_pow, div_div, mul_pow]
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = U * D ^ 2 * (1 / r ^ 2 + 1 / w ^ 2) := ⟨_, rfl⟩
    have hrw : 0 ≤ 1 / r ^ 2 + 1 / w ^ 2 :=
      add_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (div_nonneg zero_le_one (sq_nonneg _))
    have hM0 : 0 ≤ M := hM ▸ mul_nonneg hUD hrw
    have hMW : 0 ≤ M / W.U := div_nonneg hM0 hW0.le
    have hscale : ∀ (f : Sample d S → ℝ) (t A0 A1 : ℝ), 0 < t → 0 ≤ A0 → 0 ≤ A1 →
        lqNorm q (fun x => ENNReal.ofReal (f x)) V.law ≤ ENNReal.ofReal A0 →
        A0 / t ≤ A1 → lqNorm q (fun x => ENNReal.ofReal (f x / t)) V.law ≤ ENNReal.ofReal A1 := by
      intro f t A0 A1 ht hA0 _ hf hle
      have e : (fun x => ENNReal.ofReal (f x / t)) =
          fun x => ENNReal.ofReal t⁻¹ * ENNReal.ofReal (f x) := by
        funext x
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), inv_mul_eq_div]
      rw [e, CompactK2.lqNorm_const_mul (lt_of_lt_of_le one_pos hq) ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right hf _).trans ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), inv_mul_eq_div]
      exact ENNReal.ofReal_le_ofReal hle
    have hr2 : 0 < r ^ 2 := pow_pos hr0 2
    have hw2 : 0 < w ^ 2 := pow_pos hw 2
    have hXr : U * D ^ 2 / r ^ 2 ≤ M := by
      rw [hM, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg zero_le_one hw2.le)) hUD
    have hXw : U * D ^ 2 / w ^ 2 ≤ M := by
      rw [hM, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (div_nonneg zero_le_one hr2.le)) hUD
    have eMW : M / W.U = U / W.U * D ^ 2 * (1 / r ^ 2 + 1 / w ^ 2) := by
      rw [hM]; ring
    have hYr : U / W.U * D ^ 2 / r ^ 2 ≤ M / W.U := by
      rw [eMW, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg zero_le_one hw2.le)) hUW
    have hYw : U / W.U * D ^ 2 / w ^ 2 ≤ M / W.U := by
      rw [eMW, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (div_nonneg zero_le_one hr2.le)) hUW
    obtain ⟨X, hX⟩ : ∃ X : Unit ⊕ Fin d → Sample d S → ℝ, X = Sum.elim
        (fun _ x => φ x y ^ 2 / w ^ 2)
        (fun l x => coordDeriv (r • W.A) (fun _ : Fin 1 => l) (φ x) y ^ 2 / r ^ 2) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : Fin d ⊕ (Fin d × Fin d) → Sample d S → ℝ, Y = Sum.elim
        (fun m x => vecNormSq (tauCol W.A (σ x) m y) / w ^ 2)
        (fun p x => vecNormSq (coordDeriv (r • W.A) (fun _ : Fin 1 => p.2)
          (tauCol W.A (σ x) p.1) y) / r ^ 2) := ⟨_, rfl⟩
    have hXmeas : ∀ s, Measurable (X s) := by
      rw [hX]
      rintro (u | l)
      · exact ((hφm y).pow_const 2).div_const _
      · exact (hXm _ _).div_const _
    have hYmeas : ∀ s, Measurable (Y s) := by
      rw [hY]
      rintro (m | p)
      · exact (hvm.comp (hτm y m)).div_const _
      · exact (hYm _ _ _).div_const _
    have hX0 : ∀ s x, 0 ≤ X s x := by
      rw [hX]
      rintro (u | l) x <;> exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hY0 : ∀ s x, 0 ≤ Y s x := by
      rw [hY]
      rintro (m | p) x <;> exact div_nonneg (vecNormSq_nonneg _) (sq_nonneg _)
    have hXb : ∀ s, lqNorm q (fun x => ENNReal.ofReal (X s x)) V.law ≤ ENNReal.ofReal M := by
      rw [hX]
      rintro (u | l)
      · have h3 := hXn 0 (Nat.zero_le _) Fin.elim0
        simp only [coordDeriv_zero] at h3
        exact hscale _ _ _ _ hw2 hUD hM0 h3 hXw
      · exact hscale _ _ _ _ hr2 hUD hM0 (hXn 1 h1 _) hXr
    have hYb : ∀ s, lqNorm q (fun x => ENNReal.ofReal (Y s x)) V.law ≤
        ENNReal.ofReal (M / W.U) := by
      rw [hY]
      rintro (m | p)
      · have h3 := hYn m 0 (Nat.zero_le _) Fin.elim0
        simp only [coordDeriv_zero] at h3
        exact hscale _ _ _ _ hw2 hUW hMW h3 hYw
      · exact hscale _ _ _ _ hr2 hUW hMW (hYn _ 1 h1 _) hYr
    have hpt : ∀ x, vecNormSq (fderiv ℝ (a x) y (Pi.single i 1)) +
          vecNormSq (fderiv ℝ (B x) y (Pi.single i 1)) ≤
        (6 * d * κ' ^ 3 * (Th / R) ^ 2) * ∑ s, X s x +
          (4 * d ^ 2 * κ' ^ 3 * W.U * (Th / R) ^ 2) * ∑ s, Y s x := by
      intro x
      have h3 := vecNormSq_slope_le (A := W.A) (Km := W.Km) (κ := κ') (W := W.U) (r := r)
        (w := w) (Th := (Th / R) ^ 2) hAu hd1 hκ'1 hW0.le hr0 hinv hent hup hdr (hφs x) hθ
        (hσs x) y i hg0 hh0
      refine h3.trans_eq ?_
      rw [hX, hY, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    refine (lqNorm_le_two_sums (Q := V.law) hq hXmeas hYmeas hX0 hY0 (by positivity)
      (mul_nonneg (mul_nonneg (by positivity) hW0.le) (sq_nonneg _)) hM0 hMW hXb hYb
      hpt).trans (ENNReal.ofReal_le_ofReal ?_)
    have hc1 : (Fintype.card (Unit ⊕ Fin d) : ℝ) = 1 + d := by simp
    have hc2 : (Fintype.card (Fin d ⊕ (Fin d × Fin d)) : ℝ) = d + d * d := by simp
    rw [hc1, hc2]
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (Th / R) ^ 2 * M := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := hZ ▸ mul_nonneg (sq_nonneg _) hM0
    have e1 : 6 * d * κ' ^ 3 * (Th / R) ^ 2 * ((1 + d) * M) +
        4 * d ^ 2 * κ' ^ 3 * W.U * (Th / R) ^ 2 * ((d + d * d) * (M / W.U)) =
        (6 * d * (1 + d) + 4 * d ^ 2 * (d + d * d)) * κ' ^ 3 * Z := by
      rw [hZ]
      have := hW0.ne'
      field_simp
    have hcoef : 6 * d * (1 + d) + 4 * d ^ 2 * (d + d * d) ≤ N := by
      have h2 : (d : ℝ) ≤ (d : ℝ) ^ 4 := le_self_pow₀ hd1' (by norm_num)
      have h3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1' (by norm_num)
      have h5 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := pow_le_pow_right₀ hd1' (by norm_num)
      have e2 : 6 * d * (1 + d) + 4 * d ^ 2 * (d + d * d) =
          6 * (d : ℝ) + 6 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 4 := by ring
      rw [e2, hN]
      linarith only [h2, h3, h5, h4h]
    rw [e1, hκ']
    refine (hconst _ Z 3 le_rfl hZ0 hcoef).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h2K0.le _))
    have h6 : 1 / r ^ 2 + 1 / w ^ 2 ≤ (1 / r + 1 / w) ^ 2 := by
      have h7 : 0 ≤ (1 / r) * (1 / w) :=
        mul_nonneg (div_nonneg zero_le_one hr0.le) (div_nonneg zero_le_one hw.le)
      have h8 : (1 / r + 1 / w) ^ 2 = 1 / r ^ 2 + 1 / w ^ 2 + 2 * ((1 / r) * (1 / w)) := by ring
      linarith only [h7, h8]
    have e3 : Th ^ 2 * U * D ^ 2 / R ^ 2 * (1 / r + 1 / w) ^ 2 =
        (Th / R) ^ 2 * (U * D ^ 2 * (1 / r + 1 / w) ^ 2) := by ring
    rw [hZ, hM, e3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hUD) (sq_nonneg _)

end HDHC
