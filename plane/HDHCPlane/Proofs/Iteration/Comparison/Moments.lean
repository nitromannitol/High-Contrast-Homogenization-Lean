import HDHCPlane.Statements.Kernel.AverageMeasurable
import HDHCPlane.Statements.Iteration.FourthMoment
import HDHCPlane.Proofs.Iteration.Comparison.Local

/-!
# The moments that `l:cmp` uses

Helpers for `l:cmp` (S27): the oscillation on `U_k` against the one on `E_{3T}(y)`, the second
moments of the squares, and the `L²` norm of the sum of all terms.
-/

open MeasureTheory Set
open scoped ENNReal

namespace HDHC.Plane.P10

/-! ## Oscillations on a subset -/

/-- `‖f - ⨍_U f‖_U ≤ K ‖f - ⨍_E f‖_E` if `U ⊆ E` and `|E| ≤ K² |U|`. -/
theorem oscNorm_le_of_subset {U E : Set (Vec 2)} (hUE : U ⊆ E)
    (hE : volume E ≠ ∞) (hU0 : 0 < volume.real U) {K : ℝ} (hK : 0 ≤ K)
    (hvol : volume.real E ≤ K ^ 2 * volume.real U) {f : Vec 2 → ℝ}
    (hf : MemLp f 2 (volume.restrict E)) : oscNorm U f ≤ K * oscNorm E f := by
  have hU : volume U ≠ ∞ := measure_ne_top_of_subset hUE hE
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hE
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU
  have hfU : MemLp f 2 (volume.restrict U) := hf.mono_measure (Measure.restrict_mono hUE le_rfl)
  set m := volumeAverage U f with hm
  set c := volumeAverage E f with hc
  have hg : MemLp (fun x => f x - m) 2 (volume.restrict U) := hfU.sub (memLp_const m)
  have hgE : MemLp (fun x => f x - c) 2 (volume.restrict E) := hf.sub (memLp_const c)
  have h0 : ∫ x in U, (f x - m) = 0 := by
    rw [integral_sub (hfU.integrable one_le_two) (integrable_const m), integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, hm]
    unfold volumeAverage
    rw [← measureReal_def, mul_inv_cancel_left₀ hU0.ne', sub_self]
  have h1 : ∫ x in U, (f x - m) ^ 2 ≤ ∫ x in U, (f x - c) ^ 2 := by
    have e : (fun x => (f x - c) ^ 2) =
        fun x => (f x - m) ^ 2 + (2 * (m - c) * (f x - m) + (m - c) ^ 2) := by
      funext x
      ring
    have i1 : Integrable (fun x => 2 * (m - c) * (f x - m)) (volume.restrict U) :=
      (hg.integrable one_le_two).const_mul _
    have i2 : Integrable (fun x => 2 * (m - c) * (f x - m) + (m - c) ^ 2) (volume.restrict U) :=
      i1.add (integrable_const _)
    rw [e, integral_add hg.integrable_sq i2, integral_add i1 (integrable_const _),
      integral_const_mul, h0, mul_zero, zero_add, integral_const, smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))
  have h2 : ∫ x in U, (f x - c) ^ 2 ≤ ∫ x in E, (f x - c) ^ 2 :=
    setIntegral_mono_set hgE.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
      (LE.le.eventuallySubset hUE)
  have hE0 : 0 < volume.real E := hU0.trans_le (measureReal_mono hUE hE)
  have e : K * √(volumeAverage E fun x => (f x - c) ^ 2) =
      √(K ^ 2 * volumeAverage E fun x => (f x - c) ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
  unfold oscNorm l2Norm
  rw [← hm, ← hc, e]
  refine Real.sqrt_le_sqrt ?_
  unfold volumeAverage
  rw [← measureReal_def, ← measureReal_def, ← mul_assoc]
  have h3 : (volume.real U)⁻¹ ≤ K ^ 2 * (volume.real E)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hE0, inv_mul_eq_div, div_le_iff₀ hU0]
    exact hvol
  exact mul_le_mul h3 (h1.trans h2) (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg K) (inv_nonneg.2 hE0.le))

/-- `U_k ⊂ E_{3T}(y)` for `y ∈ P_k`. -/
theorem localCube_subset_ellipse {q : Mat 2} {Λ T : ℝ} (hq : IsShape q Λ) (hT : 0 < T)
    (y : Vec 2) : (localCube T (nearest T y)).toSet ⊆ ellipse q y (3 * T) := by
  intro x hx
  have hd : ∀ i, |(x - y) i| ≤ 2 * T := by
    intro i
    have h := hx i
    have e : (localCube T (nearest T y)).center i = T * (nearest T y i : ℝ) := by
      simp [localCube, intVec]
    have e2 : (localCube T (nearest T y)).side = 3 * T := rfl
    rw [e, e2] at h
    have h2 := abs_le.1 (abs_sub_nearest_le hT y i)
    rw [Pi.sub_apply, abs_le]
    exact ⟨by linarith [h.1, h2.2], by linarith [h.2, h2.1]⟩
  have h1 : vecNormSq (matVecMul q⁻¹ (x - y)) ≤ vecNormSq (x - y) := by
    have h := P3.norm_inv_mulVec_le hq (x - y)
    rw [← norm_toLp_sq, ← norm_toLp_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : vecNormSq (x - y) ≤ 8 * T ^ 2 := by
    have a : ∀ i, (x - y) i * (x - y) i ≤ 2 * T * (2 * T) := fun i => by
      rw [← abs_mul_abs_self]
      exact mul_self_le_mul_self (abs_nonneg _) (hd i)
    have := add_le_add (a 0) (a 1)
    rw [vecNormSq, vecDot, Fin.sum_univ_two]
    linarith
  change vecNormSq (matVecMul q⁻¹ (x - y)) < (3 * T) ^ 2
  have h4 : 0 < T ^ 2 := pow_pos hT 2
  nlinarith

/-- `ω(y) ≤ C Λ max_e T⁻¹ ‖φ_e - ⨍‖_{E_{3T}(y)}`. -/
theorem localOsc_le_ellipse {q : Mat 2} {Λ T : ℝ} (hq : IsShape q Λ) (hΛ : 1 ≤ Λ)
    (hT : 0 < T) {φ : Potential} (hφ : ∀ i, IsH1Loc univ (φ.val i) (φ.grad i)) (y : Vec 2) :
    localOsc T φ y ≤ 6 * Λ *
      ((3 * T)⁻¹ * oscNorm (ellipse q y (3 * T)) (φ.valAt (Pi.single 0 1)) +
        (3 * T)⁻¹ * oscNorm (ellipse q y (3 * T)) (φ.valAt (Pi.single 1 1))) := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hval : ∀ i, φ.valAt (Pi.single i 1) = φ.val i := fun i => by
    funext x
    fin_cases i <;> simp [Potential.valAt, Fin.sum_univ_two]
  set E := ellipse q y (3 * T) with hE
  set U := localCube T (nearest T y) with hU
  have hUE : U.toSet ⊆ E := localCube_subset_ellipse hq hT y
  have hEt : volume E ≠ ∞ := (isBounded_ellipse hq y (3 * T)).measure_lt_top.ne
  have hUvol : volume.real U.toSet = (3 * T) ^ 2 := by
    have e2 : U.side = 3 * T := rfl
    rw [measureReal_def, Cube.volume_toSet, ENNReal.toReal_pow, e2,
      ENNReal.toReal_ofReal (by positivity)]
  have hvol : volume.real E ≤ (2 * Λ) ^ 2 * volume.real U.toSet := by
    rw [hUvol]
    refine (volume_ellipse_le hq hΛ0 (by positivity) y).trans (le_of_eq ?_)
    ring
  have hi : ∀ i, T⁻¹ * oscNorm U.toSet (φ.val i) ≤
      6 * Λ * ((3 * T)⁻¹ * oscNorm E (φ.val i)) := fun i => by
    have h := oscNorm_le_of_subset hUE hEt
      (by rw [hUvol]; positivity) (by positivity) hvol (memLp_ellipse hq (hφ i) y (3 * T)).1
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hT.le)).trans (le_of_eq ?_)
    field_simp
    ring
  have h0 : ∀ i, 0 ≤ (3 * T)⁻¹ * oscNorm E (φ.val i) := fun i =>
    mul_nonneg (inv_nonneg.2 (by positivity)) (Real.sqrt_nonneg _)
  rw [hval, hval]
  unfold localOsc
  rw [← hU]
  refine max_le ((hi 0).trans ?_) ((hi 1).trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h0 1)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h0 0)) (by positivity)

/-! ## Norms in `L^p(Ω)` -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → ℝ} {a b c : ℝ} {p : ℝ≥0∞}

theorem eLpNorm_const_mul_le' (hF : AEStronglyMeasurable F P) (hc : 0 ≤ c)
    (h : eLpNorm F p P ≤ ENNReal.ofReal a) :
    eLpNorm (fun x => c * F x) p P ≤ ENNReal.ofReal (c * a) := by
  rw [ENNReal.ofReal_mul hc]
  have h1 : eLpNorm (fun x => c * F x) p P ≤ ENNReal.ofReal c * eLpNorm F p P := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hF.const_mul c) (ae_of_all _ fun x => ?_) p
    rw [norm_mul, Real.norm_of_nonneg hc]
  exact h1.trans (by gcongr)

theorem eLpNorm_add_le_ofReal (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : eLpNorm F p P ≤ ENNReal.ofReal a) (hG : eLpNorm G p P ≤ ENNReal.ofReal b) :
    eLpNorm (fun x => F x + G x) p P ≤ ENNReal.ofReal (a + b) := by
  rw [ENNReal.ofReal_add ha hb]
  exact (eLpNorm_add_le hp).trans (add_le_add hF hG)

/-- The second moment of `F²` from `l:interp`. -/
theorem eLpNorm_sq_le (hFM : FourthMoment.Stmt) (hF : AEStronglyMeasurable F P)
    {κ α A B ϱ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4) (hα : κ ≤ α)
    (hα' : α ≤ 3 / 5) (hA : 1 ≤ A) (hB : 1 ≤ B) (hϱ : 1 ≤ ϱ)
    (h2 : eLpNorm F 2 P ≤ ENNReal.ofReal (A * ϱ ^ (-α)))
    (hn : eLpNorm F ((2 + ⌈3 / κ⌉₊ : ℕ) : ℝ≥0∞) P ≤ ENNReal.ofReal (B * ϱ ^ (-κ))) :
    eLpNorm (fun x => F x ^ 2) 2 P ≤ ENNReal.ofReal (A * B ^ 2 * ϱ ^ (-α - κ / 2)) := by
  have h4 := hFM P F κ α A B ϱ hF hκ hκ' hα hα' hA hB hϱ h2 hn
  have hϱ0 : 0 < ϱ := one_pos.trans_le hϱ
  set K := A * B ^ 2 * ϱ ^ (-α - κ / 2) with hK
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hA0 (sq_nonneg _)) (Real.rpow_nonneg hϱ0.le _)
  have hKsq : A ^ 2 * B ^ 4 * ϱ ^ (-2 * α - κ) = K ^ 2 := by
    have e : ϱ ^ (-2 * α - κ) = (ϱ ^ (-α - κ / 2)) ^ 2 := by
      rw [sq, ← Real.rpow_add hϱ0]
      congr 1
      ring
    rw [hK, e]
    ring
  rw [hKsq] at h4
  have hF2 : AEStronglyMeasurable (fun x => F x ^ 2) P := hF.pow 2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF2]
  have e : (fun x => ‖F x ^ 2‖ₑ ^ (2 : ℝ≥0∞).toReal) = fun x => ENNReal.ofReal (F x ^ 4) := by
    funext x
    rw [Real.enorm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofNat, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  rw [e, ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hK0]

/-- Hölder with the exponents `4, 4, 2`. -/
theorem eLpNorm_mul_le_four (hF : AEStronglyMeasurable F P) (hG : AEStronglyMeasurable G P)
    (ha : 0 ≤ a) (h1 : eLpNorm F 4 P ≤ ENNReal.ofReal a)
    (h2 : eLpNorm G 4 P ≤ ENNReal.ofReal b) :
    eLpNorm (fun x => F x * G x) 2 P ≤ ENNReal.ofReal (a * b) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have e : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [e, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  rw [ENNReal.ofReal_mul ha]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hF hG).trans
    (mul_le_mul' h1 h2)

/-- The `L²` norm of the sum of all the terms. -/
theorem eLpNorm_delta_le [IsProbabilityMeasure P] {Δ g f ω X : Ω → ℝ}
    (hΔ : AEStronglyMeasurable Δ P) (hΔ0 : ∀ x, 0 ≤ Δ x) (hg : AEStronglyMeasurable g P)
    (hf : AEStronglyMeasurable f P) (hω : AEStronglyMeasurable ω P)
    (hX : AEStronglyMeasurable X P) {Λ L ρ₁ ρ₂ r a1 a2 a3 a4 a5 a6 a7 a8 : ℝ}
    (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hρ1 : 0 ≤ ρ₁) (hρ2 : 0 ≤ ρ₂) (hr : 0 < r) (h1 : 0 ≤ a1)
    (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7)
    (h8 : 0 ≤ a8)
    (hpt : ∀ᵐ x ∂P, Δ x ≤ 8 * Λ * (L * (ρ₁ * ω x + ρ₂ * (1 + ω x))) +
      3200 * Λ ^ 3 * (g x ^ 2 + f x ^ 2 + (4 * L * ω x) ^ 2) + 3 * Λ * (X x / r) +
        Λ * (g x * (X x / r) + f x * (X x / r)))
    (b1 : eLpNorm ω 2 P ≤ ENNReal.ofReal a1)
    (b2 : eLpNorm (fun x => g x ^ 2) 2 P ≤ ENNReal.ofReal a2)
    (b3 : eLpNorm (fun x => f x ^ 2) 2 P ≤ ENNReal.ofReal a3)
    (b4 : eLpNorm (fun x => ω x ^ 2) 2 P ≤ ENNReal.ofReal a4)
    (b5 : eLpNorm X 2 P ≤ ENNReal.ofReal a5) (b6 : eLpNorm X 4 P ≤ ENNReal.ofReal a6)
    (b7 : eLpNorm g 4 P ≤ ENNReal.ofReal a7) (b8 : eLpNorm f 4 P ≤ ENNReal.ofReal a8) :
    eLpNorm Δ 2 P ≤ ENNReal.ofReal
      (8 * Λ * L * (ρ₁ + ρ₂) * a1 + 8 * Λ * L * ρ₂ + 3200 * Λ ^ 3 * a2 + 3200 * Λ ^ 3 * a3 +
        3200 * Λ ^ 3 * (16 * L ^ 2) * a4 + 3 * Λ / r * a5 + Λ / r * (a7 * a6) +
        Λ / r * (a8 * a6)) := by
  have c1 : 0 ≤ 8 * Λ * L * (ρ₁ + ρ₂) := by positivity
  have c2 : 0 ≤ 8 * Λ * L * ρ₂ := by positivity
  have c3 : 0 ≤ 3200 * Λ ^ 3 := by positivity
  have c4 : 0 ≤ 3200 * Λ ^ 3 * (16 * L ^ 2) := by positivity
  have c5 : 0 ≤ 3 * Λ / r := by positivity
  have c6 : 0 ≤ Λ / r := by positivity
  have T1 := eLpNorm_const_mul_le' hω c1 b1
  have T2 : eLpNorm (fun _ : Ω => 8 * Λ * L * ρ₂) 2 P ≤ ENNReal.ofReal (8 * Λ * L * ρ₂) := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_of_nonneg c2]
  have T3 := eLpNorm_const_mul_le' (F := fun x => g x ^ 2) (hg.pow 2) c3 b2
  have T4 := eLpNorm_const_mul_le' (F := fun x => f x ^ 2) (hf.pow 2) c3 b3
  have T5 := eLpNorm_const_mul_le' (F := fun x => ω x ^ 2) (hω.pow 2) c4 b4
  have T6 := eLpNorm_const_mul_le' hX c5 b5
  have T7 := eLpNorm_const_mul_le' (F := fun x => g x * X x) (hg.mul hX) c6
    (eLpNorm_mul_le_four hg hX h7 b7 b6)
  have T8 := eLpNorm_const_mul_le' (F := fun x => f x * X x) (hf.mul hX) c6
    (eLpNorm_mul_le_four hf hX h8 b8 b6)
  have p1 : 0 ≤ 8 * Λ * L * (ρ₁ + ρ₂) * a1 := mul_nonneg c1 h1
  have p3 : 0 ≤ 3200 * Λ ^ 3 * a2 := mul_nonneg c3 h2
  have p4 : 0 ≤ 3200 * Λ ^ 3 * a3 := mul_nonneg c3 h3
  have p5 : 0 ≤ 3200 * Λ ^ 3 * (16 * L ^ 2) * a4 := mul_nonneg c4 h4
  have p6 : 0 ≤ 3 * Λ / r * a5 := mul_nonneg c5 h5
  have p7 : 0 ≤ Λ / r * (a7 * a6) := mul_nonneg c6 (mul_nonneg h7 h6)
  have p8 : 0 ≤ Λ / r * (a8 * a6) := mul_nonneg c6 (mul_nonneg h8 h6)
  have S2 := eLpNorm_add_le_ofReal one_le_two p1 c2 T1 T2
  have S3 := eLpNorm_add_le_ofReal one_le_two (add_nonneg p1 c2) p3 S2 T3
  have S4 := eLpNorm_add_le_ofReal one_le_two (add_nonneg (add_nonneg p1 c2) p3) p4 S3 T4
  have S5 := eLpNorm_add_le_ofReal one_le_two
    (add_nonneg (add_nonneg (add_nonneg p1 c2) p3) p4) p5 S4 T5
  have S6 := eLpNorm_add_le_ofReal one_le_two
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg p1 c2) p3) p4) p5) p6 S5 T6
  have S7 := eLpNorm_add_le_ofReal one_le_two
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg p1 c2) p3) p4) p5) p6) p7 S6 T7
  have S8 := eLpNorm_add_le_ofReal one_le_two (add_nonneg
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg p1 c2) p3) p4) p5) p6) p7)
    p8 S7 T8
  refine le_trans (eLpNorm_mono_ae_real hΔ ?_) S8
  filter_upwards [hpt] with x hx
  rw [Real.norm_of_nonneg (hΔ0 x)]
  refine hx.trans (le_of_eq ?_)
  ring

end HDHC.Plane.P10
