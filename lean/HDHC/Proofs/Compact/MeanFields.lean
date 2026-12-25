module

public import HDHC.Proofs.Compact.ErrorSetting

/-!
# The ordinary derivatives of the last means

GAIN for the means `PF` and `PJ` and their derivatives in the coordinate directions. One ordinary
derivative costs `(2K)^κ / S_W`, and `W ≤ S_W²`.
-/

@[expose] public section

open MeasureTheory Matrix HDHC.CompactK2 HDHC.MeanPotential
open scoped ENNReal ContDiff

namespace HDHC

namespace TrialLoad

variable {d n : ℕ} {S : Type*}

/-- Ordinary derivatives by derivatives in the coordinates of `L`. -/
theorem coordDeriv_one_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Mat d}
    (hL : IsUnit L.det) {k : ℕ} (j : Fin k → Fin d) {f : Vec d → E} (hf : ContDiff ℝ ∞ f)
    (y : Vec d) : coordDeriv 1 j f y =
      ∑ J : Fin k → Fin d, (∏ i, L⁻¹ (J i) (j i)) • coordDeriv L J f y := by
  have hv : (fun i => (1 : Mat d) *ᵥ (Pi.single (j i) 1 : Vec d)) =
      fun i => ∑ l, L⁻¹ l (j i) • (L *ᵥ Pi.single l 1) := by
    funext i
    have h1 : ∑ l, L⁻¹ l (j i) • (L *ᵥ (Pi.single l 1 : Vec d)) =
        L *ᵥ ∑ l, L⁻¹ l (j i) • (Pi.single l 1 : Vec d) := by
      rw [mulVec_sum]; simp only [mulVec_smul]
    have h2 : ∑ l, L⁻¹ l (j i) • (Pi.single l 1 : Vec d) = L⁻¹ *ᵥ Pi.single (j i) 1 := by
      rw [mulVec_single_one]
      exact (pi_eq_sum_univ' _).symm
    rw [h1, h2, mulVec_mulVec, Matrix.mul_nonsing_inv _ hL]
  rw [coordDeriv_eq_apply 1 j hf, hv, ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, coordDeriv_eq_apply L J hf]

/-- The mean of an ordinary derivative of a random field. -/
theorem lqNorm_deriv_one_le [MeasurableSpace S] {V : CellEnv d S} {L : Mat d} (hL : IsUnit L.det)
    {t : ℝ} (ht : ∀ l i, |L⁻¹ l i| ≤ t) {q : ℝ} (hq : 1 ≤ q) {f : Sample d S → Vec d → Vec d}
    (hf : ∀ x, ContDiff ℝ ∞ (f x)) (hm : ∀ y, Measurable fun x => f x y) {k : ℕ} {B : ℝ≥0∞}
    {y : Vec d} (hB : ∀ J : Fin k → Fin d,
      lqNorm q (fun x => ENNReal.ofReal (vecNormSq (coordDeriv L J (f x) y))) V.law ≤ B)
    (j : Fin k → Fin d) :
    lqNorm q (fun x => ENNReal.ofReal (vecNormSq (coordDeriv 1 j (f x) y))) V.law ≤
      ENNReal.ofReal (((d : ℝ) ^ k) ^ 2 * (t ^ k) ^ 2) * B := by
  have hq0 : 0 < q := by linarith
  have hcard : (Fintype.card (Fin k → Fin d) : ℝ) = (d : ℝ) ^ k := by simp
  have hc : ∀ J : Fin k → Fin d, (∏ i, L⁻¹ (J i) (j i)) ^ 2 ≤ (t ^ k) ^ 2 := fun J => by
    rw [← sq_abs, Finset.abs_prod]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _) ?_ 2
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ht (J i) (j i)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∀ x, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (f x) y)) ≤
      ENNReal.ofReal ((d : ℝ) ^ k * (t ^ k) ^ 2) * ∑ J : Fin k → Fin d,
        ENNReal.ofReal (vecNormSq (coordDeriv L J (f x) y)) := fun x => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => vecNormSq_nonneg _,
      ← ENNReal.ofReal_mul (by positivity), coordDeriv_one_eq hL j (hf x) y]
    refine ENNReal.ofReal_le_ofReal ((vecNormSq_sum_smul_le _ _).trans ?_)
    rw [hcard, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_right (hc J) (vecNormSq_nonneg _)
  have hmeas : ∀ J : Fin k → Fin d, AEMeasurable (fun x =>
      ENNReal.ofReal (vecNormSq (coordDeriv L J (f x) y))) V.law := fun J =>
    (measurable_ofReal_vecNormSq.comp (measurable_coordDeriv L hf hm J y)).aemeasurable
  calc _ ≤ lqNorm q (fun x => ENNReal.ofReal ((d : ℝ) ^ k * (t ^ k) ^ 2) *
        ∑ J : Fin k → Fin d, ENNReal.ofReal (vecNormSq (coordDeriv L J (f x) y))) V.law :=
        CompactK2.lqNorm_mono_ae hq0.le (.of_forall h1)
    _ = ENNReal.ofReal ((d : ℝ) ^ k * (t ^ k) ^ 2) * lqNorm q (fun x =>
        ∑ J : Fin k → Fin d, ENNReal.ofReal (vecNormSq (coordDeriv L J (f x) y))) V.law :=
        CompactK2.lqNorm_const_mul hq0 ENNReal.ofReal_ne_top _
    _ ≤ ENNReal.ofReal ((d : ℝ) ^ k * (t ^ k) ^ 2) * (ENNReal.ofReal ((d : ℝ) ^ k) * B) := by
        gcongr
        refine (CompactK2.lqNorm_sum_le hq _ fun J _ => hmeas J).trans
          ((Finset.sum_le_card_nsmul _ _ B fun J _ => hB J).trans_eq ?_)
        rw [Finset.card_univ, nsmul_eq_mul, ← hcard, ENNReal.ofReal_natCast]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- An entry of `L_W⁻¹`. -/
theorem abs_inv_entry_le {W : Level d n S} {β e E K κ : ℝ} (hS : 0 < W.radius β e E K)
    (hA : IsUnit W.A.det) (h : ∀ v, eLen (W.A⁻¹ *ᵥ v) ≤ (2 * K) ^ κ * eLen v) (l i : Fin d) :
    |(W.L β e E K)⁻¹ l i| ≤ (2 * K) ^ κ / W.radius β e E K := by
  have h1 : (W.L β e E K)⁻¹ l i = ((W.L β e E K)⁻¹ *ᵥ (Pi.single i 1 : Vec d)) l := by
    rw [mulVec_single_one]; rfl
  have h2 : ∀ v : Vec d, |v l| ≤ eLen v := fun v => by
    rw [← Real.sqrt_sq (eLen_nonneg v), ← vecNormSq_eq_eLen_sq, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ l)
  rw [h1]
  refine (h2 _).trans ?_
  rw [show (W.L β e E K)⁻¹ = (W.radius β e E K)⁻¹ • W.A⁻¹ from inv_smul_mat hS.ne' hA, smul_mulVec,
    eLen_smul, abs_of_pos (inv_pos.2 hS), inv_mul_eq_div]
  have h3 := h (Pi.single i 1)
  rw [eLen_single, mul_one] at h3
  gcongr

/-- The two means by the two quantities of GAIN. -/
theorem fields_le_gain {W : Level d n S} {K κ : ℝ} (hK : 1 < K) (hW1 : 1 ≤ W.U)
    (hA : IsUnit W.A.det) (h : ∀ a, eLen (W.A *ᵥ a) ≤ (2 * K) ^ κ * √W.U * eLen a ∧
      eLen (W.A⁻¹ *ᵥ a) ≤ (2 * K) ^ κ * eLen a ∧
      eLen (W.Km *ᵥ a) ≤ (2 * K) ^ κ * eLen (W.A *ᵥ a)) (p q : Vec d) :
    vecNormSq p ≤ (2 * K) ^ (2 * κ) * vecNormSq (W.A *ᵥ p) ∧
      vecNormSq q ≤ (2 * K) ^ (1 + 2 * κ) * (vecNormSq (W.A *ᵥ p) +
        W.U * vecNormSq (W.A⁻¹ *ᵥ (q - W.Km *ᵥ p))) := by
  have h2K0 : 0 < 2 * K := by linarith
  have hsq : ((2 * K) ^ κ) ^ 2 = (2 * K) ^ (2 * κ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2K0.le]; congr 1; push_cast; ring
  have hU0 : 0 ≤ W.U := by linarith
  simp only [vecNormSq_eq_eLen_sq]
  constructor
  · have h1 := (h (W.A *ᵥ p)).2.1
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, one_mulVec] at h1
    rw [← hsq, ← mul_pow]
    exact pow_le_pow_left₀ (eLen_nonneg _) h1 2
  · set w := q - W.Km *ᵥ p with hw
    have h1 : eLen q ≤ eLen w + eLen (W.Km *ᵥ p) := by
      have : q = w + W.Km *ᵥ p := by rw [hw, sub_add_cancel]
      nth_rw 1 [this]
      exact eLen_add_le _ _
    have h2 := (h (W.A⁻¹ *ᵥ w)).1
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec] at h2
    have h3 := (h p).2.2
    set r := eLen (W.A⁻¹ *ᵥ w)
    set s := eLen (W.A *ᵥ p)
    have h4 : eLen q ≤ (2 * K) ^ κ * (√W.U * r + s) := by linarith
    have h5 := pow_le_pow_left₀ (eLen_nonneg _) h4 2
    have h6 : (√W.U * r + s) ^ 2 ≤ 2 * (s ^ 2 + W.U * r ^ 2) := by
      have := sq_nonneg (√W.U * r - s)
      have h7 : (√W.U * r) ^ 2 = W.U * r ^ 2 := by rw [mul_pow, Real.sq_sqrt hU0]
      nlinarith
    refine h5.trans ?_
    rw [mul_pow, hsq, Real.rpow_add h2K0, Real.rpow_one]
    have h8 : 0 ≤ s ^ 2 + W.U * r ^ 2 := by positivity
    calc (2 * K) ^ (2 * κ) * (√W.U * r + s) ^ 2 ≤
        (2 * K) ^ (2 * κ) * (2 * (s ^ 2 + W.U * r ^ 2)) := by gcongr
      _ ≤ (2 * K) ^ (2 * κ) * (2 * K * (s ^ 2 + W.U * r ^ 2)) := by gcongr; linarith
      _ = _ := by ring

/-- `PF` for the last mean of the first list. -/
noncomputable def meanF (χ : Vec d → ℝ) (L : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → Vec d :=
  kernelMean χ L (minGrad b u₁ u₂ x)

/-- `PJ` for the last mean of the first list. -/
noncomputable def meanJ (F : Level d n S) (ρ χ : Vec d → ℝ) (L : Mat d) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → Vec d :=
  kernelMean χ L (minFlux F ρ b u₁ u₂ x)

/-- The numbers of item 6: `U^{1-2g} ≤ W ≤ S²`, so that a derivative pays for `W`. -/
theorem mean_deriv_numerics {K U W S C κ g η : ℝ} {d k h : ℕ} (hd : 1 ≤ d) (hK : 1 < K)
    (hU : 1 ≤ U) (hκ : 0 ≤ κ) (hη : 0 < η) (hW : W = U ^ (1 - η)) (hg : η < 2 * g) (hS : 1 ≤ S)
    (hWS : W ≤ S ^ 2) (hk : k ≤ h) :
    ((d : ℝ) ^ k) ^ 2 * (((2 * K) ^ κ / S) ^ k) ^ 2 * ((2 * K) ^ C * U ^ (1 - 2 * g)) ≤
      (2 * K) ^ (2 * h * (d + κ) + C) * if k = 0 then U else 1 := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have hS0 : 0 < S := by linarith
  have h1 : U ^ (1 - 2 * g) ≤ W := by
    rw [hW]; exact Real.rpow_le_rpow_of_exponent_le hU (by linarith)
  have hdK : (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := HDHC.le_two_mul_rpow hK (by exact_mod_cast hd)
  have h2 : ((d : ℝ) ^ k) ^ 2 * (((2 * K) ^ κ) ^ k) ^ 2 ≤ (2 * K) ^ (2 * h * (d + κ)) := by
    calc ((d : ℝ) ^ k) ^ 2 * (((2 * K) ^ κ) ^ k) ^ 2
        ≤ (((2 * K) ^ (d : ℝ)) ^ k) ^ 2 * (((2 * K) ^ κ) ^ k) ^ 2 := by gcongr
      _ = ((2 * K) ^ (d + κ)) ^ (k * 2) := by
          rw [Real.rpow_add h2K0, ← mul_pow, ← mul_pow, ← pow_mul]
      _ = (2 * K) ^ ((d + κ) * ((k * 2 : ℕ) : ℝ)) := by
          rw [Real.rpow_mul h2K0.le, Real.rpow_natCast]
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le h2K ?_
          have h3 : (k : ℝ) ≤ h := by exact_mod_cast hk
          push_cast
          have : (d + κ) * (k * 2) ≤ (d + κ) * (h * 2) := by gcongr
          linarith
  have h4 : W / (S ^ k) ^ 2 ≤ if k = 0 then U else 1 := by
    split_ifs with h0
    · subst h0
      rw [pow_zero, one_pow, div_one, hW]
      exact (Real.rpow_le_rpow_of_exponent_le hU (by linarith : 1 - η ≤ 1)).trans_eq
        (Real.rpow_one _)
    · rw [div_le_one (by positivity)]
      refine hWS.trans (pow_le_pow_left₀ hS0.le ?_ 2)
      exact le_self_pow₀ hS h0
  have h5 : 0 ≤ (2 * K) ^ C := by positivity
  have h6 : 0 ≤ W := (by positivity : 0 ≤ U ^ (1 - 2 * g)).trans h1
  calc _ = (((d : ℝ) ^ k) ^ 2 * (((2 * K) ^ κ) ^ k) ^ 2) * (2 * K) ^ C *
        (U ^ (1 - 2 * g) / (S ^ k) ^ 2) := by rw [div_pow, div_pow]; ring
    _ ≤ (2 * K) ^ (2 * h * (d + κ)) * (2 * K) ^ C * (W / (S ^ k) ^ 2) := by gcongr
    _ ≤ (2 * K) ^ (2 * h * (d + κ)) * (2 * K) ^ C * (if k = 0 then U else 1) := by gcongr
    _ = _ := by rw [Real.rpow_add h2K0]

theorem meanFields_regular [MeasurableSpace S] (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d)
    (F : Level d n S) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ) (hχ : IsBump χ) {L : Mat d}
    (hL : L.PosDef) {b : BlockVec d} {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (hJm : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y)
    (hFm : Measurable (fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2)) :
    ((∀ x, ContDiff ℝ ∞ (meanF χ L b u₁ u₂ x)) ∧ ∀ y, Measurable fun x => meanF χ L b u₁ u₂ x y) ∧
      (∀ x, ContDiff ℝ ∞ (meanJ F ρ χ L b u₁ u₂ x)) ∧
        ∀ y, Measurable fun x => meanJ F ρ χ L b u₁ u₂ x y := by
  have h1 := contDiff_lastField hFR hd F hρ hχ hL b u₁ u₂
  have h2 := measurable_lastField hFR hd F hρ hχ L hJm hFm
  exact ⟨⟨fun x => (h1 x).fst, fun y => (h2 y).fst⟩, fun x => (h1 x).snd, fun y => (h2 y).snd⟩

/-- GAIN for `PF` and `PJ` in the coordinates of `L_W`. -/
theorem gain_fields [MeasurableSpace S] (hFR : FieldRegularity.Stmt) (hd : 1 ≤ d) (F : Level d n S)
    {V : CellEnv d S} {c K κ : ℝ} {W : Level d n S} (hW : IsLevel V c W) (hK : 1 < K)
    (h : ∀ a, eLen (W.A *ᵥ a) ≤ (2 * K) ^ κ * √W.U * eLen a ∧
      eLen (W.A⁻¹ *ᵥ a) ≤ (2 * K) ^ κ * eLen a ∧
      eLen (W.Km *ᵥ a) ≤ (2 * K) ^ κ * eLen (W.A *ᵥ a)) {ρ χ : Vec d → ℝ} (hρ : IsBump ρ)
    (hχ : IsBump χ) {L : Mat d} (hL : L.PosDef) {b : BlockVec d}
    {u₁ u₂ : Sample d S → Contact d n → ℝ}
    (hJm : ∀ y, Measurable fun x => minFlux F ρ b u₁ u₂ x y)
    (hFm : Measurable (fun q : Sample d S × Vec d => minGrad b u₁ u₂ q.1 q.2)) {k : ℕ}
    (J : Fin k → Fin d) (y : Vec d) {t : ℝ} (ht : 0 ≤ t)
    (h1 : meanNormSq V (fun x => W.A *ᵥ coordDeriv L J (meanF χ L b u₁ u₂ x) y) ≤
      ENNReal.ofReal t)
    (h2 : meanNormSq V (fun x => W.A⁻¹ *ᵥ coordDeriv L J (kernelMean χ L
      fun y => minFlux F ρ b u₁ u₂ x y - W.Km *ᵥ minGrad b u₁ u₂ x y) y) ≤
        ENNReal.ofReal (t / W.U)) :
    lqNorm 1 (fun x => ENNReal.ofReal (vecNormSq (coordDeriv L J (meanF χ L b u₁ u₂ x) y)))
        V.law ≤ ENNReal.ofReal ((2 * K) ^ (2 + 2 * κ) * t) ∧
      lqNorm 1 (fun x => ENNReal.ofReal (vecNormSq (coordDeriv L J (meanJ F ρ χ L b u₁ u₂ x) y)))
        V.law ≤ ENNReal.ofReal ((2 * K) ^ (2 + 2 * κ) * t) := by
  have h2K0 : 0 < 2 * K := by linarith
  have hW0 : 0 < W.U := by linarith [hW.one_le]
  have hA := (Level.posDef_A hW).det_pos.ne'.isUnit
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := meanFields_regular hFR hd F hρ hχ hL hJm hFm
  have hgs := contDiff_lastField hFR hd F hρ hχ hL b u₁ u₂
  have hle := fun x => fields_le_gain hK hW.one_le hA h (coordDeriv L J (meanF χ L b u₁ u₂ x) y)
    (coordDeriv L J (meanJ F ρ χ L b u₁ u₂ x) y)
  have hD : ∀ x, vecNormSq (W.A⁻¹ *ᵥ (coordDeriv L J (meanJ F ρ χ L b u₁ u₂ x) y -
      W.Km *ᵥ coordDeriv L J (meanF χ L b u₁ u₂ x) y)) = vecNormSq (W.A⁻¹ *ᵥ coordDeriv L J
        (kernelMean χ L fun y => minFlux F ρ b u₁ u₂ x y - W.Km *ᵥ minGrad b u₁ u₂ x y) y) :=
    fun x => by
      have q1 := form_lastField hFR hd F hW hρ hχ hL b u₁ u₂ x J y
      have q2 : (coordDeriv L J (lastField F ρ χ L b u₁ u₂ x) y).1 =
          coordDeriv L J (meanF χ L b u₁ u₂ x) y :=
        (coordDeriv_clm L J (hgs x) (ContinuousLinearMap.fst ℝ (Vec d) (Vec d)) y).symm
      have q3 : (coordDeriv L J (lastField F ρ χ L b u₁ u₂ x) y).2 =
          coordDeriv L J (meanJ F ρ χ L b u₁ u₂ x) y :=
        (coordDeriv_clm L J (hgs x) (ContinuousLinearMap.snd ℝ (Vec d) (Vec d)) y).symm
      rw [form_eq_sq hW, q2, q3] at q1
      exact add_left_cancel q1
  have hm1 : Measurable fun x => ENNReal.ofReal (vecNormSq (W.A *ᵥ
      coordDeriv L J (meanF χ L b u₁ u₂ x) y)) := by
    have h3 : Continuous fun v : Vec d => W.A *ᵥ v := by
      refine continuous_pi fun i => ?_
      simp only [mulVec, dotProduct]; fun_prop
    exact measurable_ofReal_vecNormSq.comp
      (h3.measurable.comp (measurable_coordDeriv L r1 r2 J y))
  have hpow : (2 * K) ^ (2 * κ) ≤ (2 * K) ^ (2 + 2 * κ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [lqNorm_one, lqNorm_one]
  constructor
  · calc _ ≤ ∫⁻ x, ENNReal.ofReal ((2 * K) ^ (2 * κ)) * ENNReal.ofReal (vecNormSq (W.A *ᵥ
          coordDeriv L J (meanF χ L b u₁ u₂ x) y)) ∂V.law := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hle x).1
      _ ≤ ENNReal.ofReal ((2 * K) ^ (2 * κ)) * ENNReal.ofReal t := by
          rw [lintegral_const_mul _ hm1]; gcongr; exact h1
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by gcongr)
  · calc _ ≤ ∫⁻ x, ENNReal.ofReal ((2 * K) ^ (1 + 2 * κ)) * (ENNReal.ofReal (vecNormSq (W.A *ᵥ
          coordDeriv L J (meanF χ L b u₁ u₂ x) y)) + ENNReal.ofReal W.U * ENNReal.ofReal
            (vecNormSq (W.A⁻¹ *ᵥ coordDeriv L J (kernelMean χ L fun y =>
              minFlux F ρ b u₁ u₂ x y - W.Km *ᵥ minGrad b u₁ u₂ x y) y))) ∂V.law := by
          refine lintegral_mono fun x => ?_
          have h3 := (hle x).2
          rw [hD x] at h3
          rw [← ENNReal.ofReal_mul hW0.le, ← ENNReal.ofReal_add (vecNormSq_nonneg _)
            (mul_nonneg hW0.le (vecNormSq_nonneg _)), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal h3
      _ ≤ ENNReal.ofReal ((2 * K) ^ (1 + 2 * κ)) *
          (ENNReal.ofReal t + ENNReal.ofReal W.U * ENNReal.ofReal (t / W.U)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          · exact h1
          · exact h2
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hW0.le, mul_div_cancel₀ _ hW0.ne',
            ← ENNReal.ofReal_add ht ht, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : (2 * K) ^ (2 + 2 * κ) = (2 * K) ^ (1 + 2 * κ) * (2 * K) := by
            rw [← Real.rpow_add_one h2K0.ne']; congr 1; ring
          rw [h4]
          have h5 : 0 ≤ (2 * K) ^ (1 + 2 * κ) * t := by positivity
          nlinarith

/-- Items 6 and 7 of C22: the ordinary derivatives of `PF` and `PJ`. -/
theorem mean_fields (hPM : PotentialMoments.Stmt) (hFR : FieldRegularity.Stmt)
    (hFB : FieldBounds.Stmt) (hdec : LevelDecay.Stmt) (hcomp : MeanComparison.Stmt) (d : ℕ)
    (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e η g Δ : ℝ) (m₀ : ℕ) (hd : 3 ≤ d)
    (hE₀ : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hη : 0 < η) (hη1 : η < 1)
    (h1 : 3 * Δ - β * η ≤ 0) (h4 : η < 2 * g) (hG : HasGain d 𝔟 E₀ β e m₀ η g) (N₁ : ℕ)
    (c E : ℝ) (hc : 1 ≤ c) (hE : E₀ e c ≤ E) (s : WalkConst) (a C₀ δ₁ M : ℝ)
    (cw : ℝ → ℝ → ℕ → ℝ → ℝ) (ha : 0 < a) (hδ₁ : 0 < δ₁) (ρ χ : Vec d → ℝ) (hρ : IsBump ρ)
    (hχ : IsBump χ) : ∃ p C : ℝ, 1 < p ∧ 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ)
      (F : Level d n S) (m : Sample d S → Contact d n → ℝ) (κ₀ T₀ : ℝ) (G : ℕ → Level d n S)
      (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x₀ : Vec d) (θ : Vec d → ℝ),
      Setting 𝔟 β e η Δ m₀ N₁ c E s a C₀ δ₁ M cw V K F m κ₀ T₀ G b u₁ u₂ x₀ θ →
      let L := (G N₁).L β e E K
      ∀ f ∈ ({meanF χ L b u₁ u₂, meanJ F ρ χ L b u₁ u₂} : Set (Sample d S → Vec d → Vec d)),
        (∀ x, ContDiff ℝ ∞ (f x)) ∧ (∀ y, Measurable fun x => f x y) ∧
        ∀ k ≤ m₀ + d + 2, ∀ (j : Fin k → Fin d) (y : Vec d),
          lqNorm 1 (fun x => ENNReal.ofReal (vecNormSq (coordDeriv 1 j (f x) y))) V.law ≤
            ENNReal.ofReal ((2 * K) ^ C * if k = 0 then F.U else 1) ∧
          lqNorm p (fun x => ENNReal.ofReal (vecNormSq (coordDeriv 1 j (f x) y))) V.law ≤
            ENNReal.ofReal ((2 * K * F.U) ^ C) := by
  obtain ⟨p₁, hp₁, hPM⟩ := hPM d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨p₂, -, hFB⟩ := hFB d 𝔟 s c a C₀ δ₁ M cw hd hc ha hδ₁
  obtain ⟨CF, -, hFB⟩ := hFB ρ hρ 0 0 0 1 le_rfl one_pos
  obtain ⟨A, hA, hgeo⟩ := exists_list_geometry hdec hcomp d 𝔟 E₀ β e η Δ hd hE₀ hβ hη hη1 h1 N₁
    c E hc hE
  obtain ⟨κ, hκ, hlev⟩ := exists_level_bounds hdec hcomp d 𝔟 c hd hc
  obtain ⟨Cg, hCg, hG⟩ := hG χ ρ hχ hρ c E hc hE
  choose C hC hPM using fun k => hPM ρ χ hρ hχ k (A + 1) (by linarith)
  set h := m₀ + d + 2 with hh
  set C' : ℝ := ∑ k ∈ Finset.range (h + 1), C k with hC'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun k _ => hC k
  set C'' : ℝ := 2 * h * (d + κ) + (2 + 2 * κ + Cg) with hC''
  refine ⟨p₁ / 2, max C'' C', by linarith, le_max_of_le_right hC'0, ?_⟩
  intro n S _ _ V K F m κ₀ T₀ G b u₁ u₂ x₀ θ hs L
  obtain ⟨hn, hK, hml, hT1, hTM, hD, hL, hb, hu, hθ⟩ := hs
  have hF := hml.level
  have hU := hF.one_le
  have h2K0 : 0 < 2 * K := by linarith
  obtain ⟨-, hS0, -, -, -, -, g5, -⟩ := hgeo n S V K hn hK hml.cellEnv F G hF hL N₁ le_rfl
  have hW := hL.level N₁ le_rfl
  have hSW := (hE₀.one_level β e c E hβ hc hE n S V K hn hK hml.cellEnv _ hW).1
  have hS1 : 1 ≤ (G N₁).radius β e E K :=
    (Real.one_le_rpow hW.one_le (by linarith [hβ.half_lt])).trans hSW
  have hWS : (G N₁).U ≤ (G N₁).radius β e E K ^ 2 := by
    have hW0 : 0 < (G N₁).U := by linarith [hW.one_le]
    calc (G N₁).U = (G N₁).U ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (G N₁).U ^ (β * 2) :=
          Real.rpow_le_rpow_of_exponent_le hW.one_le (by linarith [hβ.half_lt])
      _ = ((G N₁).U ^ β) ^ 2 := by
          rw [Real.rpow_mul hW0.le]; norm_num
      _ ≤ _ := by gcongr
  have hdet := (Level.posDef_A hW).det_pos.ne'.isUnit
  have hLp : L.PosDef := (Level.posDef_A hW).smul hS0
  obtain ⟨hJm, hFm, -⟩ := hFB n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu
  have hlv := hlev n S V K hn hK hml.cellEnv (G N₁) hW
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := meanFields_regular hFR (by omega : 1 ≤ d) F hρ hχ hLp hJm hFm
  have hgain := hG n S V K hn hK hml.cellEnv F (G N₁) hF hW hL.last hL.last_U b u₁ u₂ hb hu
  have hB1 : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le (by linarith) hU
  have hBA : 1 ≤ (2 * K * F.U) ^ A := Real.one_le_rpow hB1 hA
  have hBA' : 1 + (2 * K * F.U) ^ A ≤ (2 * K * F.U) ^ (A + 1) := by
    rw [Real.rpow_add_one (by linarith : (2 * K * F.U) ≠ 0)]
    have : 2 ≤ 2 * K * F.U := by nlinarith
    nlinarith
  have hbase := fun (k : ℕ) (hk : k ≤ h) (J : Fin k → Fin d) (y : Vec d) =>
    gain_fields hFR (by omega : 1 ≤ d) F hW hK hlv hρ hχ hLp hJm hFm J y
      (t := (2 * K) ^ Cg * F.U ^ (1 - 2 * g)) (by positivity) (hgain k hk J y).1 (hgain k hk J y).2
  have hnum : ∀ k ≤ h, ENNReal.ofReal (((d : ℝ) ^ k) ^ 2 *
      (((2 * K) ^ κ / (G N₁).radius β e E K) ^ k) ^ 2) * ENNReal.ofReal
        ((2 * K) ^ (2 + 2 * κ) * ((2 * K) ^ Cg * F.U ^ (1 - 2 * g))) ≤
      ENNReal.ofReal ((2 * K) ^ max C'' C' * if k = 0 then F.U else 1) := fun k hk => by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc ((2 * K) ^ (2 + 2 * κ)),
      ← Real.rpow_add h2K0]
    refine ENNReal.ofReal_le_ofReal ((mean_deriv_numerics (by omega) hK hU hκ hη hL.last_U h4 hS1
      hWS hk).trans ?_)
    have h6 : (0 : ℝ) ≤ if k = 0 then F.U else 1 := by split_ifs <;> linarith
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)) h6
  have hent := abs_inv_entry_le (β := β) (e := e) (E := E) (K := K) hS0 hdet fun v => (hlv v).2.1
  have hν : vecNormSq (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) : Vec d) = 1 := by
    rw [vecNormSq_eq_eLen_sq, eLen_single, one_pow]
  have hmom := fun (k : ℕ) (j : Fin k → Fin d) (y : Vec d) =>
    hPM k n S V K hn hK F m κ₀ T₀ hml hT1 hTM hD b u₁ u₂ hb hu none L 0 1 (fun N hN => by
        simp only [Option.toFinset_none, insert_empty_eq, Finset.mem_singleton] at hN
        subst hN; exact ⟨hLp, g5.trans (by linarith)⟩) (by simp [IsSkewMat]) (fun _ => rfl)
      (by
        have h5 : opNorm (1 : Mat d) ≤ 1 := opNorm_le_of_eLen zero_le_one fun v => by simp
        rw [show opNorm (0 : Mat d) = 0 by simp [opNorm]]
        linarith) j y _ hν
  have hCk : ∀ k ≤ h, ENNReal.ofReal ((2 * K * F.U) ^ C k) ≤
      ENNReal.ofReal ((2 * K * F.U) ^ max C'' C') := fun k hk =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hB1 ((Finset.single_le_sum
      (fun k _ => hC k) (Finset.mem_range.2 (by omega))).trans (le_max_right _ _)))
  intro f hf
  rcases hf with rfl | rfl
  · exact ⟨r1, r2, fun k hk j y =>
      ⟨(lqNorm_deriv_one_le hLp.det_pos.ne'.isUnit hent le_rfl r1 r2
        (fun J => (hbase k hk J y).1) j).trans (hnum k hk), (hmom k j y).1.trans (hCk k hk)⟩⟩
  · exact ⟨r3, r4, fun k hk j y =>
      ⟨(lqNorm_deriv_one_le hLp.det_pos.ne'.isUnit hent le_rfl r3 r4
        (fun J => (hbase k hk J y).2) j).trans (hnum k hk), (hmom k j y).2.1.trans (hCk k hk)⟩⟩

end TrialLoad

end HDHC
