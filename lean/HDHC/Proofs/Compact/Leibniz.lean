module

public import HDHC.Proofs.Compact.ChainFields

/-!
# The product of a cutoff and a field

The Leibniz rule for `coordDeriv`, and the form `𝒢_W` as a sum of two squares.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

theorem coordDeriv_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Mat d) {k : ℕ}
    (j₀ : Fin d) (j : Fin k → Fin d) {f : Vec d → E} (hf : ContDiff ℝ ∞ f) (y : Vec d) :
    coordDeriv L (Fin.cons j₀ j : Fin (k + 1) → Fin d) f y =
      fderiv ℝ (coordDeriv L j f) y (L *ᵥ Pi.single j₀ 1) := by
  rw [coordDeriv_succ L _ hf, Fin.tail_cons, Fin.cons_zero]

/-- **Leibniz.** The derivative of order `k` of `θ g` is a sum of `2^k` products. The lists of
directions do not depend on the functions. -/
theorem exists_leibniz (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Mat d) (k : ℕ) :
    ∀ J : Fin k → Fin d, ∃ (ι : Type) (_ : Fintype ι) (a b : ι → Σ i : ℕ, Fin i → Fin d),
      Fintype.card ι = 2 ^ k ∧ (∀ l, (a l).1 ≤ k ∧ (b l).1 ≤ k) ∧
      ∀ (θ : Vec d → ℝ) (g : Vec d → E), ContDiff ℝ ∞ θ → ContDiff ℝ ∞ g → ∀ y,
        coordDeriv L J (fun y => θ y • g y) y =
          ∑ l, coordDeriv L (a l).2 θ y • coordDeriv L (b l).2 g y := by
  induction k with
  | zero =>
    intro J
    refine ⟨Unit, inferInstance, fun _ => ⟨0, J⟩, fun _ => ⟨0, J⟩, by simp, by simp, ?_⟩
    intro θ g _ _ y
    simp [coordDeriv_zero]
  | succ k ih =>
    intro J
    obtain ⟨ι, hι, a, b, hc, hab, h⟩ := ih (Fin.tail J)
    refine ⟨ι ⊕ ι, inferInstance,
      Sum.elim (fun l => ⟨(a l).1 + 1, Fin.cons (J 0) (a l).2⟩) a,
      Sum.elim b (fun l => ⟨(b l).1 + 1, Fin.cons (J 0) (b l).2⟩), ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, hc]; ring
    · rintro (l | l) <;> have := hab l <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
    · intro θ g hθ hg y
      have hs : ContDiff ℝ ∞ fun y => θ y • g y := hθ.smul hg
      rw [coordDeriv_succ L J hs, funext (h θ g hθ hg), Fintype.sum_sum_type]
      have hdθ : ∀ l, DifferentiableAt ℝ (coordDeriv L (a l).2 θ) y := fun l =>
        (contDiff_coordDeriv L _ hθ).differentiable (by simp) y
      have hdg : ∀ l, DifferentiableAt ℝ (coordDeriv L (b l).2 g) y := fun l =>
        (contDiff_coordDeriv L _ hg).differentiable (by simp) y
      rw [fderiv_fun_sum fun l _ => (hdθ l).fun_smul (hdg l), _root_.sum_apply,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [fderiv_fun_smul (hdθ l) (hdg l)]
      simp only [Sum.elim_inl, Sum.elim_inr, coordDeriv_cons L _ _ hθ, coordDeriv_cons L _ _ hg,
        _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply]
      rw [add_comm]

/-- `𝒢_W(p, q) = |A_W p|² / W + |A_W⁻¹ (q - K_W p)|²`. -/
theorem form_eq_sq [MeasurableSpace S] {V : CellEnv d S} {c : ℝ} {F : Level d n S}
    (hF : IsLevel V c F) (b : BlockVec d) :
    F.form b = vecNormSq (F.A *ᵥ b.1) / F.U +
      vecNormSq (F.A⁻¹ *ᵥ (b.2 - F.Km *ᵥ b.1)) := by
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have hr0 : 0 < √F.U := Real.sqrt_pos.2 hU0
  have hrr : √F.U * √F.U = F.U := Real.mul_self_sqrt hU0.le
  have hM : F.M.PosDef := hF.isMeanMatrix.posDef.smul hr0
  have hA := Level.posDef_A hF
  have h1 : vecNormSq (F.A *ᵥ b.1) = √F.U * (b.1 ⬝ᵥ (F.T *ᵥ b.1)) := by
    rw [Level.A, CompactK1.vecNormSq_psdSqrt hM.posSemidef, Level.M, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  set w := b.2 - F.Km *ᵥ b.1 with hw
  have hTu : IsUnit F.T.det := hF.isMeanMatrix.posDef.det_pos.ne'.isUnit
  have h2 : vecNormSq (F.A⁻¹ *ᵥ w) = (√F.U)⁻¹ * (w ⬝ᵥ (F.T⁻¹ *ᵥ w)) := by
    set v := F.A⁻¹ *ᵥ w with hv
    have hAv : F.A *ᵥ v = w := mulVec_inv_mulVec hA.det_pos.ne' w
    have hAA : F.A * F.A = F.M := psdSqrt_mul_self hM.posSemidef
    have hMi : F.M⁻¹ = (√F.U)⁻¹ • F.T⁻¹ := inv_smul_mat hr0.ne' hTu
    have e1 : F.M⁻¹ *ᵥ w = F.A⁻¹ *ᵥ v := by
      rw [← hAA, Matrix.mul_inv_rev, ← mulVec_mulVec]
    have e2 : vecNormSq v = w ⬝ᵥ (F.M⁻¹ *ᵥ w) := by
      have e3 : v ⬝ᵥ (F.A *ᵥ (F.A⁻¹ *ᵥ v)) = (F.A *ᵥ v) ⬝ᵥ (F.A⁻¹ *ᵥ v) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, show F.Aᵀ = F.A from psdSqrt_transpose _]
      rw [mulVec_inv_mulVec hA.det_pos.ne'] at e3
      rw [e1, ← hAv, ← e3]
      rfl
    rw [e2, hMi, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 : ∀ {r U a c : ℝ}, 0 < r → r * r = U → (a + c) / r = r * a / U + r⁻¹ * c := by
    rintro r U a c hr rfl
    field_simp
  rw [h1, h2, Level.form, meanForm, ← hw]
  exact h3 hr0 hrr

theorem vecNormSq_sum_smul_le {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → Vec d) :
    vecNormSq (∑ l, c l • v l) ≤ Fintype.card ι * ∑ l, c l ^ 2 * vecNormSq (v l) := by
  have h : ∀ i, (∑ l, c l • v l) i * (∑ l, c l • v l) i ≤
      Fintype.card ι * ∑ l, c l ^ 2 * (v l i * v l i) := fun i => by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l => c l * v l i)
    rw [Finset.card_univ] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sq]
    refine h1.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  calc vecNormSq (∑ l, c l • v l) ≤ ∑ i, Fintype.card ι * ∑ l, c l ^ 2 * (v l i * v l i) := by
        unfold vecNormSq vecDot
        exact Finset.sum_le_sum fun i _ => h i
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.mul_sum]
        rfl

/-- The form of a sum. -/
theorem form_sum_smul_le [MeasurableSpace S] {V : CellEnv d S} {c₀ : ℝ} {F : Level d n S}
    (hF : IsLevel V c₀ F) {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → BlockVec d) :
    F.form (∑ l, c l • v l) ≤ Fintype.card ι * ∑ l, c l ^ 2 * F.form (v l) := by
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  have h1 : F.A *ᵥ (∑ l, c l • v l).1 = ∑ l, c l • (F.A *ᵥ (v l).1) := by
    rw [Prod.fst_sum, mulVec_sum]
    simp only [Prod.smul_fst, mulVec_smul]
  have h2 : F.A⁻¹ *ᵥ ((∑ l, c l • v l).2 - F.Km *ᵥ (∑ l, c l • v l).1) =
      ∑ l, c l • (F.A⁻¹ *ᵥ ((v l).2 - F.Km *ᵥ (v l).1)) := by
    rw [Prod.fst_sum, Prod.snd_sum, mulVec_sum, ← Finset.sum_sub_distrib, mulVec_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Prod.smul_fst, Prod.smul_snd, mulVec_smul, ← smul_sub, mulVec_smul]
  simp only [form_eq_sq hF]
  rw [h1, h2]
  calc _ ≤ (Fintype.card ι * ∑ l, c l ^ 2 * vecNormSq (F.A *ᵥ (v l).1)) / F.U +
        Fintype.card ι * ∑ l, c l ^ 2 * vecNormSq (F.A⁻¹ *ᵥ ((v l).2 - F.Km *ᵥ (v l).1)) := by
        gcongr <;> exact vecNormSq_sum_smul_le _ _
    _ = _ := by
        rw [mul_div_assoc, ← mul_add, Finset.sum_div, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun l _ => by ring

theorem form_nonneg [MeasurableSpace S] {V : CellEnv d S} {c₀ : ℝ} {F : Level d n S}
    (hF : IsLevel V c₀ F) (b : BlockVec d) : 0 ≤ F.form b := by
  rw [form_eq_sq hF]
  have hU0 : 0 < F.U := by linarith [hF.one_le]
  exact add_nonneg (div_nonneg (vecNormSq_nonneg _) hU0.le) (vecNormSq_nonneg _)

/-- The derivatives of `θ g` for a cutoff `θ` with bounded derivatives and a random field `g`. -/
theorem lqNorm_form_cutoff_le [MeasurableSpace S] {V : CellEnv d S} {c₀ : ℝ} {F : Level d n S}
    (hF : IsLevel V c₀ F) (L : Mat d) {q : ℝ} (hq : 1 ≤ q) {g : Sample d S → Vec d → BlockVec d}
    (hg : ∀ x, ContDiff ℝ ∞ (g x)) (hm : ∀ y, Measurable fun x => g x y) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {h : ℕ} {t : ℝ} {B : ℝ≥0∞} {y : Vec d}
    (ht : ∀ k ≤ h, ∀ J : Fin k → Fin d, |coordDeriv L J θ y| ≤ t)
    (hB : ∀ k ≤ h, ∀ J : Fin k → Fin d,
      lqNorm q (fun x => ENNReal.ofReal (F.form (coordDeriv L J (g x) y))) V.law ≤ B) {k : ℕ}
    (hk : k ≤ h) (J : Fin k → Fin d) :
    lqNorm q (fun x => ENNReal.ofReal (F.form (coordDeriv L J (fun y => θ y • g x y) y))) V.law ≤
      ENNReal.ofReal ((2 ^ h) ^ 2 * t ^ 2) * B := by
  obtain ⟨ι, hι, a, b, hc, hab, hL⟩ := exists_leibniz (BlockVec d) L k J
  have hq0 : 0 < q := by linarith
  have ht0 : 0 ≤ t := (abs_nonneg _).trans (ht 0 (Nat.zero_le _) Fin.elim0)
  have hpow : (2 : ℝ) ^ k ≤ 2 ^ h := pow_le_pow_right₀ one_le_two hk
  have hmeas : ∀ l, Measurable fun x =>
      ENNReal.ofReal (F.form (coordDeriv L (b l).2 (g x) y)) := fun l =>
    ((continuous_form F).measurable.comp (measurable_coordDeriv L hg hm _ y)).ennreal_ofReal
  calc _ ≤ lqNorm q (fun x => ENNReal.ofReal (2 ^ h * t ^ 2) *
        ∑ l, ENNReal.ofReal (F.form (coordDeriv L (b l).2 (g x) y))) V.law := by
        refine CompactK2.lqNorm_mono_ae hq0.le (.of_forall fun x => ?_)
        rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => form_nonneg hF _,
          ← ENNReal.ofReal_mul (by positivity), hL θ (g x) hθ (hg x) y]
        refine ENNReal.ofReal_le_ofReal ((form_sum_smul_le hF _ _).trans ?_)
        rw [hc, mul_assoc, Finset.mul_sum _ _ (t ^ 2)]
        push_cast
        refine mul_le_mul hpow (Finset.sum_le_sum fun l _ => ?_)
          (Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (form_nonneg hF _)) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (form_nonneg hF _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ht _ ((hab l).1.trans hk) _) 2
    _ = ENNReal.ofReal (2 ^ h * t ^ 2) * lqNorm q (fun x =>
        ∑ l, ENNReal.ofReal (F.form (coordDeriv L (b l).2 (g x) y))) V.law :=
        CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top _
    _ ≤ ENNReal.ofReal (2 ^ h * t ^ 2) * (ENNReal.ofReal (2 ^ h) * B) := by
        gcongr
        refine (CompactK2.lqNorm_sum_le hq _ fun l _ => (hmeas l).aemeasurable).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ B fun l _ => hB _ ((hab l).2.trans hk) _).trans ?_
        rw [Finset.card_univ, hc, nsmul_eq_mul]
        gcongr
        rw [← ENNReal.ofReal_natCast]
        push_cast
        exact ENNReal.ofReal_le_ofReal hpow
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

end TrialLoad

end HDHC
