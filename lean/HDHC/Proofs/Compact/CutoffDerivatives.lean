module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Statements.Compact.PotentialPrice

/-!
# The derivatives of a cutoff in the coordinates of a lower level

The hypothesis of C21 on `θ`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ContDiff

namespace HDHC

namespace TrialLoad

variable {d : ℕ}

/-- A derivative of a cutoff in any directions. -/
theorem _root_.HDHC.IsCutoff.abs_iteratedFDeriv_le {M : Mat d} {x₀ : Vec d} {m : ℕ} {θ : Vec d → ℝ}
    (hθ : IsCutoff M x₀ m θ) (hM : M.det ≠ 0) {k : ℕ} (hk : k ≤ m) (x : Vec d)
    (v : Fin k → Vec d) :
    |iteratedFDeriv ℝ k θ x v| ≤ ∏ i, (d * eLen (M⁻¹ *ᵥ v i)) := by
  have hv : v = fun i => ∑ l, (M⁻¹ *ᵥ v i) l • (M *ᵥ Pi.single l (1 : ℝ)) := by
    funext i
    have h1 : M *ᵥ (M⁻¹ *ᵥ v i) = v i := mulVec_inv_mulVec hM _
    have h2 : M⁻¹ *ᵥ v i = ∑ l, (M⁻¹ *ᵥ v i) l • (Pi.single l (1 : ℝ) : Vec d) :=
      pi_eq_sum_univ' _
    conv_lhs => rw [← h1, h2, mulVec_sum]
    simp only [mulVec_smul]
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum]
  have hterm : ∀ l : Fin k → Fin d, |iteratedFDeriv ℝ k θ x fun i =>
      (M⁻¹ *ᵥ v i) (l i) • (M *ᵥ Pi.single (l i) (1 : ℝ))| ≤ ∏ i, eLen (M⁻¹ *ᵥ v i) := fun l => by
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, abs_mul,
      ← coordDeriv_eq_apply M l hθ.contDiff, Finset.abs_prod]
    have h1 : ∏ i, |(M⁻¹ *ᵥ v i) (l i)| ≤ ∏ i, eLen (M⁻¹ *ᵥ v i) := by
      gcongr with i
      exact abs_apply_le_eLen _ _
    calc _ ≤ (∏ i, eLen (M⁻¹ *ᵥ v i)) * 1 := mul_le_mul h1 (hθ.deriv_le k hk l x) (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ => eLen_nonneg _)
      _ = _ := mul_one _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans
    (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_mul_distrib]
  simp

theorem contDiff_fderiv_apply {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (v : Vec d) :
    ContDiff ℝ ∞ fun y => fderiv ℝ f y v :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem iteratedFDeriv_fderiv_apply {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) (v : Vec d) {k : ℕ}
    (y : Vec d) (u : Fin k → Vec d) :
    iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) y u =
      iteratedFDeriv ℝ (k + 1) f y (Fin.snoc u v) := by
  have h1 : (fun y => fderiv ℝ f y v) =
      ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ f := rfl
  have h2 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_left _ h2.contDiffAt (by exact_mod_cast le_top),
    iteratedFDeriv_succ_apply_right]
  simp [Fin.init_snoc]

/-- The components of `A ∇θ` are derivatives of `θ` in the directions of the rows of `A`. -/
theorem mulVec_vecGrad_apply (A : Mat d) (f : Vec d → ℝ) (y : Vec d) (a : Fin d) :
    (A *ᵥ vecGrad f y) a = fderiv ℝ f y (Aᵀ *ᵥ Pi.single a 1) := by
  have h : Aᵀ *ᵥ Pi.single a (1 : ℝ) = ∑ l, A a l • (Pi.single l (1 : ℝ) : Vec d) := by
    funext i
    simp [mulVec_single, Finset.sum_apply, Pi.single_apply]
  rw [h, map_sum]
  simp only [map_smul, smul_eq_mul]
  rfl

theorem sqrt_vecNormSq_le {v : Vec d} {t : ℝ} (ht : 0 ≤ t) (h : ∀ a, |v a| ≤ t) :
    √(vecNormSq v) ≤ d * t := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; simp [vecNormSq, vecDot]
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast h0
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc vecNormSq v = ∑ i, |v i| ^ 2 := by simp [vecNormSq, vecDot, sq]
    _ ≤ ∑ _i : Fin d, t ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = d * t ^ 2 := by simp
    _ ≤ (d * t) ^ 2 := by rw [mul_pow]; gcongr; nlinarith

theorem contDiff_vecGrad_of_smooth {f : Vec d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (vecGrad f) :=
  contDiff_pi.2 fun _ => contDiff_fderiv_apply hf _

theorem coordDeriv_apply (L : Mat d) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → Vec d}
    (hf : ContDiff ℝ ∞ f) (y : Vec d) (a : Fin d) :
    coordDeriv L j f y a = coordDeriv L j (fun y => f y a) y :=
  (coordDeriv_clm L j hf (ContinuousLinearMap.proj a) y).symm

/-- The hypothesis of `PotentialPrice` on the cutoff. Here `M` is `R A_U`, `L` is `L_Z = S A_Z`, and
`P` bounds the matrices `M⁻¹ L`, `R M⁻¹ A_Z` and `R M⁻¹`. -/
theorem _root_.HDHC.IsCutoff.potential_bounds {M L A : Mat d} {x₀ : Vec d} {m h : ℕ} {θ : Vec d → ℝ}
    (hθ : IsCutoff M x₀ m θ) (hM : M.det ≠ 0) (hm : h + 2 ≤ m) (hA : Aᵀ = A) {R P : ℝ} (hR : 0 < R)
    (hP : 1 ≤ P) (hL : ∀ i, d * eLen (M⁻¹ *ᵥ (L *ᵥ Pi.single i 1)) ≤ P)
    (hAP : ∀ i, d * eLen (M⁻¹ *ᵥ (A *ᵥ Pi.single i 1)) ≤ P / R)
    (h1P : ∀ i, d * eLen (M⁻¹ *ᵥ Pi.single i 1) ≤ P / R) (y : Vec d) {k : ℕ} (hk : k ≤ h)
    (j : Fin k → Fin d) :
    √(vecNormSq (coordDeriv L j (fun y' => A *ᵥ vecGrad θ y') y)) ≤ d * P ^ (h + 2) / R ∧
      ∀ i, √(vecNormSq (coordDeriv L j (fun y' => A *ᵥ hessCol θ i y') y)) ≤
        d * P ^ (h + 2) / (R * R) := by
  have hP0 : 0 < P := by linarith
  have hs := hθ.contDiff
  have hu : ∏ i, ((d : ℝ) * eLen (M⁻¹ *ᵥ (L *ᵥ Pi.single (j i) 1))) ≤ P ^ k := by
    calc _ ≤ ∏ _i : Fin k, P := Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (Nat.cast_nonneg d) (eLen_nonneg _)) fun i _ => hL (j i)
      _ = P ^ k := by simp
  have hu0 : 0 ≤ ∏ i, ((d : ℝ) * eLen (M⁻¹ *ᵥ (L *ᵥ Pi.single (j i) 1))) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg d) (eLen_nonneg _)
  have hmul : ∀ {B : Mat d} {f : Vec d → Vec d}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun y => B *ᵥ f y := fun {B f} hf =>
    (LinearMap.toContinuousLinearMap (Matrix.toLin' B)).contDiff.comp hf
  constructor
  · rw [mul_div_assoc]
    refine sqrt_vecNormSq_le (by positivity) fun a => ?_
    rw [coordDeriv_apply L j (hmul (contDiff_vecGrad_of_smooth hs))]
    simp only [mulVec_vecGrad_apply, hA]
    rw [coordDeriv_eq_apply L j (contDiff_fderiv_apply hs _), iteratedFDeriv_fderiv_apply hs]
    refine (hθ.abs_iteratedFDeriv_le hM (by omega) y _).trans ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    calc _ ≤ P ^ k * (P / R) := mul_le_mul hu (hAP a)
          (mul_nonneg (Nat.cast_nonneg d) (eLen_nonneg _)) (by positivity)
      _ = P ^ (k + 1) / R := by rw [pow_succ]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ hP (by omega)) hR.le
  · intro i
    rw [mul_div_assoc]
    refine sqrt_vecNormSq_le (by positivity) fun a => ?_
    have hhess : ∀ y', (A *ᵥ hessCol θ i y') a =
        fderiv ℝ (fun y => fderiv ℝ θ y (A *ᵥ Pi.single a 1)) y' (Pi.single i 1) := fun y' => by
      let T : Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
      have h1 : (fun y => fderiv ℝ θ y (A *ᵥ Pi.single a 1)) = T ∘ vecGrad θ := by
        funext z
        have h2 := mulVec_vecGrad_apply A θ z a
        rw [hA] at h2
        exact h2.symm
      have hd : DifferentiableAt ℝ (vecGrad θ) y' :=
        (contDiff_vecGrad_of_smooth hs).differentiable (by simp) y'
      rw [h1, fderiv_comp y' T.differentiableAt hd, ContinuousLinearMap.fderiv]
      rfl
    have hhc : ContDiff ℝ ∞ (hessCol θ i) :=
      ((contDiff_vecGrad_of_smooth hs).fderiv_right (by simp)).clm_apply contDiff_const
    rw [coordDeriv_apply L j (hmul hhc)]
    simp only [hhess]
    rw [coordDeriv_eq_apply L j (contDiff_fderiv_apply (contDiff_fderiv_apply hs _) _),
      iteratedFDeriv_fderiv_apply (contDiff_fderiv_apply hs _), iteratedFDeriv_fderiv_apply hs]
    refine (hθ.abs_iteratedFDeriv_le hM (by omega) y _).trans ?_
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h0 : ∀ v : Vec d, 0 ≤ (d : ℝ) * eLen v := fun v =>
      mul_nonneg (Nat.cast_nonneg d) (eLen_nonneg _)
    calc _ ≤ P ^ k * (P / R) * (P / R) := mul_le_mul
          (mul_le_mul hu (h1P i) (h0 _) (by positivity)) (hAP a) (h0 _) (by positivity)
      _ = P ^ (k + 2) / (R * R) := by rw [pow_add]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_right₀ hP (by omega)) (by positivity)

end TrialLoad

end HDHC
