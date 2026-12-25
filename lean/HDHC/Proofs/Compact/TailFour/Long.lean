module

public import HDHC.Defs.Compact.Decay
public import HDHC.Statements.Compact.CellSamples
public import HDHC.Proofs.Compact.TailFour.Estimates

/-!
# Long ellipsoids in the tail of kernel means

Used for `TailFour.Stmt`, node C8: the cells and the weight of a kernel over `l A B(0,1)`, the
choice of `t ≈ Π l²`, and the second moment of the two means for `l > Π`, from C7g and C5.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ContDiff ENNReal

namespace HDHC.K7

variable {d : ℕ}

theorem isKernel_mono {χ : Vec d → ℝ} {m m' : ℕ} (h : IsKernel m χ) (hm : m' ≤ m) :
    IsKernel m' χ :=
  ⟨h.contDiff, h.hasCompactSupport, h.support, fun k hk => h.deriv_le k (hk.trans hm)⟩

/-- The sum over the cells of a kernel over a long ellipsoid: its points are near `x`, it has at
most `(2 (d + 1))^d det L` terms, and each is at most `1 / det L`. -/
theorem ellipsoidWeight_bounds {χ : Vec d → ℝ} {m : ℕ} (hχ : IsKernel m χ) {L : Mat d}
    (hL : L.PosDef) (hr : HasRadiusGE L 1) (x : Vec d) (Z : Finset (Fin d → ℤ))
    (ψ : (Fin d → ℤ) → ℝ) (hψ : ∀ z, ψ z = L.det⁻¹ * χ (L⁻¹ *ᵥ (x - intVec z))) :
    (∀ z, ψ z ≠ 0 → ∃ w, vecNormSq w < 1 ∧ intVec z = x + L *ᵥ w) ∧
      (∀ z, |ψ z| ≤ L.det⁻¹) ∧ ∑ z ∈ Z, |ψ z| ≤ (2 * (d + 1)) ^ d := by
  have hdet : 0 < L.det := hL.det_pos
  have hsupp : ∀ z, ψ z ≠ 0 → ∃ w, vecNormSq w < 1 ∧ intVec z = x + L *ᵥ w := by
    intro z hz
    rw [hψ] at hz
    obtain ⟨w, hw, hxw⟩ := hχ.support (subset_tsupport χ (right_ne_zero_of_mul hz))
    rw [zero_add, one_mulVec] at hxw
    refine ⟨-w, ?_, ?_⟩
    · have : vecNormSq (-w) = vecNormSq w := by simp [vecNormSq, vecDot]
      rwa [this]
    · have h2 : L *ᵥ (L⁻¹ *ᵥ (x - intVec z)) = x - intVec z := by
        rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet.ne'.isUnit, one_mulVec]
      rw [hxw] at h2
      rw [mulVec_neg, h2]
      abel
  have habs : ∀ z, |ψ z| ≤ L.det⁻¹ := by
    intro z
    rw [hψ, abs_mul, abs_of_pos (inv_pos.2 hdet)]
    refine mul_le_of_le_one_right (inv_nonneg.2 hdet.le) ?_
    have h := hχ.deriv_le 0 (Nat.zero_le m) Fin.elim0 (L⁻¹ *ᵥ (x - intVec z))
    simpa [coordDeriv] using h
  refine ⟨hsupp, habs, ?_⟩
  set Z₀ := Z.filter fun z => ψ z ≠ 0 with hZ₀
  have hcount : (Z₀.card : ℝ) ≤ (1 + d) ^ d * (L.det * 2 ^ d) := by
    have h := tsum_cells_le (x₀ := x) hL hr (a := 1) one_pos (Z₀ : Set (Fin d → ℤ))
      fun z hz => by
        rw [one_smul]
        obtain ⟨w, hw, h⟩ := hsupp z (Finset.mem_filter.1 hz).2
        exact ⟨w, hw, h⟩
    rw [Z₀.tsum_subtype' fun _ => (1 : ℝ≥0∞), Finset.sum_const, nsmul_eq_mul, mul_one,
      volume_ellipsoid, abs_of_pos hdet] at h
    have h2 := h.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl volume_eucBall_le))
    have h3 : (2 : ℝ≥0∞) ^ d = ENNReal.ofReal (2 ^ d) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h3, ← ENNReal.ofReal_mul hdet.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_natCast] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (mul_nonneg hdet.le (by positivity)))).1 h2
  have h1 : ∑ z ∈ Z, |ψ z| = ∑ z ∈ Z₀, |ψ z| := by
    refine (Finset.sum_filter_of_ne fun z _ h => ?_).symm
    exact abs_ne_zero.1 h
  rw [h1]
  refine (Finset.sum_le_sum fun z _ => habs z).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (inv_nonneg.2 hdet.le)).trans_eq ?_
  rw [mul_pow, show (1 : ℝ) + d = d + 1 by ring]
  field_simp

/-- The supremum used here is bounded by the field bound of C4, which has one more term. -/
theorem lqNorm_cellSup_le {n : ℕ} {S : Type*} [MeasurableSpace S] {Q : Measure S} {p : ℝ}
    (hp : 0 ≤ p) (ρ : Vec d → ℝ) (c : Vec d) (G : S → Vec d → Vec d)
    (H : S → (Fin d → ℤ) → Terminal d n → ℝ) (z : Fin d → ℤ) (j : Fin 0 → Fin d) (A : S → ℝ≥0∞)
    (B : ℝ≥0∞)
    (h : lqNorm p (fun s => essSup (fun y => ENNReal.ofReal (vecNormSq (G s y)))
          (volume.restrict {y | y - intVec z ∈ closedCell d}) + A s +
        ⨆ y, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (cellFlux ρ c (H s z) z) y))) Q ≤ B) :
    lqNorm p (cellSup ρ c G H z) Q ≤ B := by
  refine le_trans (CompactK2.lqNorm_mono_ae hp (ae_of_all _ fun s => ?_)) h
  have h1 : (⨆ y, ENNReal.ofReal (vecNormSq (coordDeriv 1 j (cellFlux ρ c (H s z) z) y))) =
      ⨆ y, ENNReal.ofReal (vecNormSq (cellFlux ρ c (H s z) z y)) :=
    iSup_congr fun y => by simp [coordDeriv]
  unfold cellSup
  rw [h1]
  exact add_le_add le_self_add le_rfl

/-- A finite set of cells that contains the ellipsoid `x + L B(0,1)`. -/
theorem exists_ellipsoid_cells (L : Mat d) (x : Vec d) :
    ∃ Z : Finset (Fin d → ℤ),
      (∀ y w : Vec d, vecNormSq w < 1 → y = x + L *ᵥ w → cellOf y ∈ Z) ∧
      (∀ z (w : Vec d), vecNormSq w < 1 → intVec z = x + L *ᵥ w → z ∈ Z) := by
  set R : ℝ := ∑ i, ∑ j, |L i j| with hR
  have hnear : ∀ (w : Vec d), vecNormSq w < 1 → ∀ i, |(L *ᵥ w) i| ≤ R := by
    intro w hw i
    have h1 : ∀ j, |w j| ≤ 1 := fun j => by
      have h2 := Finset.single_le_sum (f := fun k => w k * w k)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
      exact abs_le_one_iff_mul_self_le_one.2 (h2.trans (le_of_lt hw))
    change |∑ j, L i j * w j| ≤ R
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      (Finset.single_le_sum (f := fun i => ∑ j, |L i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h1 j)
  have hmem : ∀ z : Fin d → ℤ, (∀ i, |x i - z i| ≤ R + 1 / 2) →
      z ∈ Fintype.piFinset fun i => Finset.Icc ⌊x i - R - 1⌋ ⌈x i + R + 1⌉ := by
    intro z hz
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 := abs_le.1 (hz i)
    exact ⟨Int.floor_le_iff.2 (by linarith [h1.2]), Int.le_ceil_iff.2 (by linarith [h1.1])⟩
  refine ⟨_, fun y w hw hy => hmem _ fun i => ?_, fun z w hw hz => hmem z fun i => ?_⟩
  · have h1 := hnear w hw i
    have h2 : (L *ᵥ w) i = y i - x i := by rw [hy, Pi.add_apply, add_sub_cancel_left]
    rw [h2, abs_sub_comm] at h1
    exact (abs_sub_le (x i) (y i) (cellOf y i)).trans (add_le_add h1 (abs_sub_cellOf_le y i))
  · have h1 := hnear w hw i
    have h2 : (L *ᵥ w) i = (z i : ℝ) - x i := by
      have h3 := congrFun hz i
      simp only [intVec, Pi.add_apply] at h3
      rw [h3, add_sub_cancel_left]
    rw [h2, abs_sub_comm] at h1
    linarith

/-- The points where a kernel over `x + L B(0,1)` does not vanish. -/
theorem exists_eq_add_mulVec {χ : Vec d → ℝ} {m : ℕ} (hχ : IsKernel m χ) {L : Mat d}
    (hL : L.PosDef) (x y : Vec d) (h : χ (L⁻¹ *ᵥ (x - y)) ≠ 0) :
    ∃ w, vecNormSq w < 1 ∧ y = x + L *ᵥ w := by
  obtain ⟨w, hw, hxw⟩ := hχ.support (subset_tsupport χ h)
  rw [zero_add, one_mulVec] at hxw
  refine ⟨-w, ?_, ?_⟩
  · have : vecNormSq (-w) = vecNormSq w := by simp [vecNormSq, vecDot]
    rwa [this]
  · have h2 : L *ᵥ (L⁻¹ *ᵥ (x - y)) = x - y := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hL.det_pos.ne'.isUnit, one_mulVec]
    rw [hxw] at h2
    rw [mulVec_neg, h2]
    abel

/-- `det (l A)⁻¹ ≤ P^d / l^d` if `‖A⁻¹‖ ≤ P`. -/
theorem inv_det_smul_le (hd : 1 ≤ d) {A : Mat d} (hA : A.PosDef) {P l : ℝ} (hl : 0 < l)
    (hAin : opNorm A⁻¹ ≤ P) : (l • A).det⁻¹ ≤ P ^ d / l ^ d := by
  have hdetA : 0 < A.det := hA.det_pos
  have h1 : (A⁻¹).det = (A.det)⁻¹ := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
  have hne : A⁻¹ ≠ 0 := by
    intro h0
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [h0, det_zero] at h1
    exact (inv_pos.2 hdetA).ne h1
  have hpos : 0 < opNorm A⁻¹ :=
    norm_pos_iff.2 ((map_ne_zero_iff _
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective).2 hne)
  have h2 := abs_det_le_opNorm_pow A⁻¹ hpos
  rw [h1, abs_of_pos (inv_pos.2 hdetA)] at h2
  have h3 : (A.det)⁻¹ ≤ P ^ d :=
    h2.trans (pow_le_pow_left₀ (show 0 ≤ opNorm A⁻¹ from norm_nonneg _) hAin d)
  rw [det_smul, Fintype.card_fin, mul_inv, div_eq_mul_inv, mul_comm (P ^ d)]
  exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 (pow_nonneg hl.le _))

/-- `l A` has shortest radius at least `l / P` if `‖A⁻¹‖ ≤ P`. -/
theorem hasRadiusGE_smul {A : Mat d} (hA : A.PosDef) {P l : ℝ} (hP : 0 < P)
    (hAin : opNorm A⁻¹ ≤ P) : HasRadiusGE (l • A) (l / P) := by
  intro w
  have h1 : A⁻¹ *ᵥ (A *ᵥ w) = w := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hA.det_pos.ne'.isUnit, one_mulVec]
  have h2 := vecNormSq_mulVec_le A⁻¹ (A *ᵥ w)
  rw [h1] at h2
  have h3 : vecNormSq w ≤ P ^ 2 * vecNormSq (A *ᵥ w) :=
    h2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ opNorm A⁻¹ from norm_nonneg _) hAin 2)
      (vecNormSq_nonneg' _))
  rw [smul_mulVec, vecNormSq_smul', div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hP 2)]
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg l)).trans_eq ?_
  ring

/-- The sum over the cells of the kernel over `x + l A B(0,1)`: it has `r = max 1 (l ‖A‖)`,
`Σ |ψ| ≤ Θ = (2 (d + 1))^d` and `Σ ψ² ≤ (P^d / l^d) Θ`. -/
theorem long_weight_bounds (hd : 1 ≤ d) {χ : Vec d → ℝ} {m : ℕ} (hχ : IsKernel m χ) {A : Mat d}
    (hA : A.PosDef) {P l : ℝ} (hl : 1 ≤ l) (hAin : opNorm A⁻¹ ≤ P)
    (hrad : HasRadiusGE (l • A) 1) (x : Vec d) (ψ : (Fin d → ℤ) → ℝ)
    (hψ : ∀ z, ψ z = (l • A).det⁻¹ * χ ((l • A)⁻¹ *ᵥ (x - intVec z))) :
    ∃ Z : Finset (Fin d → ℤ), (∀ z ∉ Z, ψ z = 0) ∧
      (∀ z, max 1 (l * opNorm A) < eucDist (intVec z) x → ψ z = 0) ∧
      ∑' z, |ψ z| ≤ (2 * (d + 1)) ^ d ∧
      ∑' z, ψ z ^ 2 ≤ P ^ d / l ^ d * (2 * (d + 1)) ^ d := by
  have hl0 : 0 < l := by linarith
  have hLpd : (l • A).PosDef := hA.smul hl0
  obtain ⟨Z, -, hZ⟩ := exists_ellipsoid_cells (l • A) x
  obtain ⟨hsupp, habs, hsum⟩ := ellipsoidWeight_bounds hχ hLpd hrad x Z ψ hψ
  have hψZ : ∀ z ∉ Z, ψ z = 0 := fun z hz => by
    by_contra h0
    obtain ⟨w, hw, hzw⟩ := hsupp z h0
    exact hz (hZ z w hw hzw)
  have hdet := inv_det_smul_le hd hA hl0 hAin
  have hmax0 : 0 ≤ P ^ d / l ^ d := le_trans (inv_nonneg.2 hLpd.det_pos.le) hdet
  refine ⟨Z, hψZ, fun z hz => ?_, ?_, ?_⟩
  · by_contra h0
    obtain ⟨w, hw, hzw⟩ := hsupp z h0
    have h1 : vecNormSq ((l • A) *ᵥ w) ≤ (l * opNorm A) ^ 2 := by
      rw [smul_mulVec, vecNormSq_smul', mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact (vecNormSq_mulVec_le A w).trans (mul_le_of_le_one_right (sq_nonneg _) hw.le)
    have h2 : eucDist (intVec z) x ≤ max 1 (l * opNorm A) := by
      change √(vecNormSq (intVec z - x)) ≤ _
      rw [hzw, add_sub_cancel_left]
      refine (Real.sqrt_le_sqrt h1).trans ?_
      rw [Real.sqrt_sq (mul_nonneg hl0.le (show 0 ≤ opNorm A from norm_nonneg _))]
      exact le_max_right _ _
    exact absurd hz (not_lt.2 h2)
  · rw [tsum_eq_sum (s := Z) fun z hz => by rw [hψZ z hz, abs_zero]]
    exact hsum
  · rw [tsum_eq_sum (s := Z) fun z hz => by rw [hψZ z hz, zero_pow two_ne_zero]]
    have h1 : ∀ z ∈ Z, ψ z ^ 2 ≤ P ^ d / l ^ d * |ψ z| := fun z _ => by
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_right ((habs z).trans hdet) (abs_nonneg _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum hmax0

/-- The first `t = 2^j T₀ ≥ T₀ max (r², l²)` is at most `2 P² T₀ l²`. -/
theorem exists_long_time {T₀ r l P : ℝ} (hT₀ : 1 ≤ T₀) (hr : 1 ≤ r) (hl : 1 ≤ l) (hP : 1 ≤ P)
    (hrP : r ≤ l * P) :
    ∃ j : ℕ, T₀ ≤ dyadicTime T₀ j ∧ r ^ 2 ≤ dyadicTime T₀ j ∧ l ^ 2 * T₀ ≤ dyadicTime T₀ j ∧
      dyadicTime T₀ j ≤ 2 * P ^ 2 * T₀ * l ^ 2 := by
  have hy1 : 1 ≤ max (r ^ 2) (l ^ 2) := le_trans (one_le_pow₀ hr) (le_max_left _ _)
  obtain ⟨j, hj1, hj2⟩ := exists_two_pow_between hy1
  have hT0 : 0 ≤ T₀ := by linarith
  have ht1 : max (r ^ 2) (l ^ 2) * T₀ ≤ dyadicTime T₀ j := mul_le_mul_of_nonneg_right hj1 hT0
  have ht2 : dyadicTime T₀ j ≤ 2 * max (r ^ 2) (l ^ 2) * T₀ :=
    mul_le_mul_of_nonneg_right hj2 hT0
  refine ⟨j, (le_mul_of_one_le_left hT0 hy1).trans ht1,
    (le_max_left _ _).trans ((le_mul_of_one_le_right (le_trans zero_le_one hy1) hT₀).trans ht1),
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hT0).trans ht1, ht2.trans ?_⟩
  have h1 : max (r ^ 2) (l ^ 2) ≤ (l * P) ^ 2 :=
    max_le (pow_le_pow_left₀ (by linarith) hrP 2)
      (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hP) 2)
  rw [show 2 * P ^ 2 * T₀ * l ^ 2 = 2 * (l * P) ^ 2 * T₀ by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) hT0

/-- The sum of the two bounds of C5 and C7g. -/
theorem tail_sum_le {D es ev e e1 y : ℝ} {d : ℕ} {Esam Bvar : ℝ≥0∞} (hD : 2 ≤ D)
    (hes : 0 ≤ es) (hev : 0 ≤ ev) (he : e = 2 + 2 * d + es + ev) (he1 : e ≤ e1) (hy : 0 ≤ y)
    (h1 : Esam ≤ ENNReal.ofReal (D ^ es * y)) (h2 : Bvar ≤ ENNReal.ofReal (D ^ ev * y)) :
    2 * Esam + 2 * ((d : ℝ≥0∞) * Bvar) ≤ ENNReal.ofReal (D ^ e1 * y) := by
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hDp : ∀ e : ℝ, 0 ≤ D ^ e := fun e => Real.rpow_nonneg hD0.le _
  have hDm : ∀ e e' : ℝ, e ≤ e' → D ^ e ≤ D ^ e' := fun e e' h =>
    Real.rpow_le_rpow_of_exponent_le hD1 h
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine (add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl (mul_le_mul' le_rfl h2))).trans ?_
  have hA0 : 0 ≤ D ^ es * y := mul_nonneg (hDp _) hy
  have hB0 : 0 ≤ D ^ ev * y := mul_nonneg (hDp _) hy
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two hA0)
      (mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) hB0))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : D ^ es ≤ D ^ (es + ev) := hDm _ _ (by linarith)
  have h4 : D ^ ev ≤ D ^ (es + ev) := hDm _ _ (by linarith)
  have h5 : 2 * D ^ es + 2 * ((d : ℝ) * D ^ ev) ≤ (2 + 2 * d) * D ^ (es + ev) := by
    have h6 := mul_le_mul_of_nonneg_left h4 hd0
    linarith
  have hc : (2 + 2 * (d : ℝ)) ≤ D ^ (2 + 2 * (d : ℝ)) := by
    have h7 := const_le_rpow (C := 2 + 2 * (d : ℝ)) (K := D / 2) (by positivity) (by linarith)
    rwa [show 2 * (D / 2) = D by ring] at h7
  have h8 : (2 + 2 * (d : ℝ)) * D ^ (es + ev) ≤ D ^ e1 := by
    refine (mul_le_mul_of_nonneg_right hc (hDp _)).trans ?_
    rw [← Real.rpow_add hD0]
    exact hDm _ _ (by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h5.trans h8) hy)
  ring

end HDHC.K7
