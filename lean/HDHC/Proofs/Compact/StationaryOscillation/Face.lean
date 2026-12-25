module

public import HDHC.Proofs.Compact.StationaryOscillation.Average
public import HDHC.Proofs.Compact.StationaryOscillation.Power
public import HDHC.Proofs.Walk.ConstantMono

/-!
# The mass norm on the faces of a cell

Helper for `StationaryOscillation.Stmt`: the second moment of `m (v - p · z - b_0)^2` on the faces
of `C_z` from the second moment of `b_z - b_0 - p · z` and the mass oscillation (5.6), with the
weights removed by interpolation.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2 MeanPotential IsotropicT1

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U t : ℝ}

/-- The exponent `pa` of the weight. -/
noncomputable def facePow (s : WalkConst) (c_A c_M : ℝ) : ℝ := max c_M (max s.c 1 + c_A)

/-- The distance of the Hölder exponent from one. -/
noncomputable def faceEps (δ bT bT' : ℝ) : ℝ := min δ 1 / (6 * (bT + bT' + 1))

/-- The exponent of `2K` that comes from the weight. -/
noncomputable def faceWeightExp (d : ℕ) (s : WalkConst) (c_A c_M : ℝ) (J1 : ℕ) (ε : ℝ) : ℝ :=
  ((((2 * J1 + 1) ^ d : ℕ) : ℝ) +
    max (s.cH (facePow s c_A c_M * ((1 + ε) / ε))) 0) * facePow s c_A c_M

/-- The constant of the pointwise bound. -/
noncomputable def faceFactor (s : WalkConst) (c_A c_M : ℝ) : ℝ :=
  2 * (2 * c_M + 4 * max s.c 1 * c_A)

theorem lqNorm_faceMass (hE : E.IsEnvironment s K U) {f : Sample d S → Contact d n → ℝ}
    (hf : ∀ y, Measurable fun x => f x y) (hfs : IsStationaryFun E.law f) (w : Fin d → ℤ)
    (q : ℝ) :
    lqNorm q (fun x => ENNReal.ofReal (faceSum w fun y => E.mass x y * f x y ^ 2)) E.law =
      lqNorm q (fun x => ENNReal.ofReal (faceSum 0 fun y => E.mass x y * f x y ^ 2)) E.law := by
  unfold lqNorm
  rw [W9.lintegral_faceMass_comp hE hf hfs w (g := fun a => ENNReal.ofReal a ^ q)
    (ENNReal.measurable_ofReal.pow_const q)]

/-- The bounds for the mean and for the second moment of `U E_{B} + ∑ m f^2`. -/
theorem box_energy_bounds (hE : E.IsEnvironment s K U) (hU : 1 ≤ U) (ht : 1 ≤ t)
    {v f : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y)
    (hf : ∀ y, Measurable fun x => f x y) (hvd : HasStationaryDiff E.law v)
    (hfs : IsStationaryFun E.law f) {𝓔 : ℝ≥0∞}
    (hen : E.meanEnergy v + ENNReal.ofReal t * E.meanSq f ≤ 𝓔) {T : ℝ≥0∞}
    (hlq : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
      ENNReal.ofReal t * lqNorm 2 (fun x => ENNReal.ofReal
        (faceSum 0 fun y => E.mass x y * f x y ^ 2)) E.law ≤ T * 𝓔)
    (B : Finset (Fin d → ℤ)) :
    let Y : Sample d S → ℝ≥0∞ := fun x =>
      ENNReal.ofReal U * ∑ u ∈ B, ENNReal.ofReal (cellE (E.field x) u (v x)) +
        ∑ u ∈ B, ENNReal.ofReal (faceSum u fun y => E.mass x y * f x y ^ 2)
    Measurable Y ∧ ∫⁻ x, Y x ∂E.law ≤ 2 * B.card * (ENNReal.ofReal U * 𝓔) ∧
      lqNorm 2 Y E.law ≤ T * (2 * B.card * (ENNReal.ofReal U * 𝓔)) := by
  intro Y
  have hEm : ∀ u, Measurable fun x => ENNReal.ofReal (cellE (E.field x) u (v x)) := fun u =>
    (W9.measurable_cellE hE hv u).ennreal_ofReal
  have hFm : ∀ u, Measurable fun x =>
      ENNReal.ofReal (faceSum u fun y => E.mass x y * f x y ^ 2) := fun u =>
    (W9.measurable_faceMass hE hf u).ennreal_ofReal
  have hEs : Measurable fun x => ∑ u ∈ B, ENNReal.ofReal (cellE (E.field x) u (v x)) :=
    Finset.measurable_sum _ fun u _ => hEm u
  have hFs : Measurable fun x =>
      ∑ u ∈ B, ENNReal.ofReal (faceSum u fun y => E.mass x y * f x y ^ 2) :=
    Finset.measurable_sum _ fun u _ => hFm u
  have hYm : Measurable Y := (hEs.const_mul _).add hFs
  have hU1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal U := ENNReal.one_le_ofReal.2 hU
  have ht1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.2 ht
  have h2 : ∀ a : ℝ≥0∞, ENNReal.ofReal U * (B.card * a) + B.card * a ≤
      2 * B.card * (ENNReal.ofReal U * a) := by
    intro a
    have h3 : (B.card : ℝ≥0∞) * a ≤ ENNReal.ofReal U * (B.card * a) :=
      le_mul_of_one_le_left' hU1
    refine (add_le_add le_rfl h3).trans_eq ?_
    ring
  refine ⟨hYm, ?_, ?_⟩
  · have h1 : E.meanEnergy v ≤ 𝓔 := le_self_add.trans hen
    have h3 : E.meanSq f ≤ 𝓔 :=
      (le_mul_of_one_le_left' ht1).trans (le_add_self.trans hen)
    have hme : ∀ u, ∫⁻ x, ENNReal.ofReal (cellE (E.field x) u (v x)) ∂E.law =
        E.meanEnergy v := fun u => W9.lintegral_cellE_comp hE hv hvd u ENNReal.measurable_ofReal
    have hms : ∀ u, ∫⁻ x, ENNReal.ofReal (faceSum u fun y => E.mass x y * f x y ^ 2) ∂E.law =
        E.meanSq f := fun u => W9.lintegral_faceMass_comp hE hf hfs u ENNReal.measurable_ofReal
    have h4 : ∫⁻ x, Y x ∂E.law =
        ENNReal.ofReal U * (B.card * E.meanEnergy v) + B.card * E.meanSq f := by
      have h5 : ∫⁻ x, Y x ∂E.law =
          ∫⁻ x, ENNReal.ofReal U * ∑ u ∈ B, ENNReal.ofReal (cellE (E.field x) u (v x)) ∂E.law +
          ∫⁻ x, ∑ u ∈ B, ENNReal.ofReal (faceSum u fun y => E.mass x y * f x y ^ 2) ∂E.law :=
        lintegral_add_left (hEs.const_mul _) _
      rw [h5, lintegral_const_mul _ hEs, lintegral_finsetSum _ fun u _ => hEm u,
        lintegral_finsetSum _ fun u _ => hFm u]
      simp only [hme, hms, Finset.sum_const, nsmul_eq_mul]
    rw [h4]
    exact (add_le_add (mul_le_mul_right (mul_le_mul_right h1 _) _)
      (mul_le_mul_right h3 _)).trans (h2 𝓔)
  · have h1 : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law ≤ T * 𝓔 :=
      le_self_add.trans hlq
    have h3 : lqNorm 2 (fun x => ENNReal.ofReal
        (faceSum 0 fun y => E.mass x y * f x y ^ 2)) E.law ≤ T * 𝓔 :=
      (le_mul_of_one_le_left' ht1).trans (le_add_self.trans hlq)
    have h4 : lqNorm 2 (fun x => ∑ u ∈ B, ENNReal.ofReal (cellE (E.field x) u (v x))) E.law ≤
        B.card * (T * 𝓔) := by
      refine (lqNorm_sum_le B hEm (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ => (lqNorm_cellE hE hv hvd u 2).trans_le h1
    have h5 : lqNorm 2 (fun x => ∑ u ∈ B,
        ENNReal.ofReal (faceSum u fun y => E.mass x y * f x y ^ 2)) E.law ≤
        B.card * (T * 𝓔) := by
      refine (lqNorm_sum_le B hFm (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u _ => (lqNorm_faceMass hE hf hfs u 2).trans_le h3
    refine (lqNorm_add_le (hEs.const_mul _) hFs (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
    rw [lqNorm_const_mul hEs _ (by norm_num : (0 : ℝ) < 2)]
    refine (add_le_add (mul_le_mul_right h4 _) h5).trans ((h2 (T * 𝓔)).trans_eq ?_)
    ring

/-- The bound for the faces of `C_z`. -/
theorem face_moment (hd : 1 ≤ d) (hE : E.IsEnvironment s K U) (hD : E.HasAdmissibleMass s U)
    (hK : 1 < K) (ht : 1 ≤ t) {c₁ c_A c_M : ℝ} (hc₁ : s.c ≤ c₁) (hc_A : 1 ≤ c_A)
    (hc_M : 1 ≤ c_M)
    (hosc : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
        ∀ (v : Contact d n → ℝ) (b : ℝ),
          (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
          ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
            c_A * h ^ c_A * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    {kM J1 : ℕ}
    (hMO : ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H → ∀ D : MassData d n s.N, D.IsAdmissible U c₁ A H →
      ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (0 : ℕ)) →
        B.Nonempty → B ⊆ Finset.Icc lo hi →
        let Bp := Finset.Icc (fun i => lo i - kM) fun i => hi i + kM
        ∀ h : ℝ, (∀ z ∈ Bp, H z ≤ h) → ∀ u F : Contact d n → ℝ,
          (∀ x, x.1 ∈ Bp → (globalNet A).op u x = D.mass x * F x) →
          ∑ z ∈ B, faceSum z (fun x => D.mass x * (u x - boxMean B u) ^ 2) ≤
            c_M * h ^ c_M * (U * ∑ z ∈ Bp, cellE A z u +
              ∑ z ∈ Bp, faceSum z fun x => D.mass x * F x ^ 2))
    (hkM : kM ≤ J1) (hk : s.k ≤ J1)
    {v f : Sample d S → Contact d n → ℝ} (hv : ∀ y, Measurable fun x => v x y)
    (hf : ∀ y, Measurable fun x => f x y) (hvd : HasStationaryDiff E.law v)
    (hfs : IsStationaryFun E.law f)
    (heq : ∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (v x) y = E.mass x y * f x y)
    (z : Fin d → ℤ) (p : Vec d) {𝓔 BX : ℝ≥0∞}
    (hen : E.meanEnergy v + ENNReal.ofReal t * E.meanSq f ≤ 𝓔) {aT bT aT' bT' δ : ℝ}
    (haT : 0 ≤ aT) (hbT : 0 ≤ bT) (haT' : 0 ≤ aT') (hbT' : 0 ≤ bT') (hδ : 0 < δ)
    (hlq : lqNorm 2 (fun x => ENNReal.ofReal (cellE (E.field x) 0 (v x))) E.law +
      ENNReal.ofReal t * lqNorm 2 (fun x => ENNReal.ofReal
        (faceSum 0 fun y => E.mass x y * f x y ^ 2)) E.law ≤ pw K t aT bT * 𝓔)
    (hY1 : ∫⁻ x, ENNReal.ofReal ((areaVal v x z - areaVal v x 0 - vecDot p (intVec z)) ^ 2)
      ∂E.law ≤ BX)
    (hY2 : lqNorm (3 / 2) (fun x => ENNReal.ofReal
      ((areaVal v x z - areaVal v x 0 - vecDot p (intVec z)) ^ 2)) E.law ≤
      pw K t aT' bT' * BX) :
    ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
        E.mass x y * (v x y - vecDot p (intVec z) - areaVal v x 0) ^ 2) ∂E.law ≤
      pw K t (faceFactor s c_A c_M + faceWeightExp d s c_A c_M J1 (faceEps δ bT bT') + aT +
          2 * (((2 * kM + 1) ^ d : ℕ) : ℝ)) (δ / 2) * (ENNReal.ofReal U * 𝓔) +
        pw K t (faceFactor s c_A c_M + faceWeightExp d s c_A c_M J1 (faceEps δ bT bT') + aT')
          (δ / 2) * BX := by
  have := hE.isProbabilityMeasure
  have hK1 : (1 : ℝ) ≤ K := hK.le
  set cs : ℝ := max s.c 1 with hcs
  have hcs1 : 1 ≤ cs := le_max_right _ _
  set pa : ℝ := facePow s c_A c_M with hpa
  have hpa1 : 1 ≤ pa := hc_M.trans (le_max_left _ _)
  have hpa0 : 0 ≤ pa := zero_le_one.trans hpa1
  set ε : ℝ := faceEps δ bT bT' with hε
  have hsum : 0 < 6 * (bT + bT' + 1) := by linarith only [hbT, hbT']
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have hε0 : 0 < ε := div_pos hmin hsum
  have hεsum : ε * (6 * (bT + bT' + 1)) = min δ 1 := div_mul_cancel₀ _ hsum.ne'
  have hm1 : min δ 1 ≤ 1 := min_le_right _ _
  have hmδ : min δ 1 ≤ δ := min_le_left _ _
  have hεT : 0 ≤ ε * bT := mul_nonneg hε0.le hbT
  have hεT' : 0 ≤ ε * bT' := mul_nonneg hε0.le hbT'
  have hε6 : ε ≤ 1 / 6 := by linarith only [hεsum, hm1, hεT, hεT']
  set p0 : ℝ := 1 + ε with hp0
  have hp1 : 1 < p0 := by linarith only [hε0, hp0]
  set q : ℝ := (1 + ε) / ε with hq
  have hq1 : 1 ≤ q := by
    rw [hq, le_div_iff₀ hε0]
    linarith only
  have hpq : p0 / (p0 - 1) = q := by rw [hp0, hq, add_sub_cancel_left]
  set cf : ℝ := faceFactor s c_A c_M with hcf
  have hcf0 : 0 ≤ cf := by
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (show 0 ≤ cs by linarith))
      (show (0 : ℝ) ≤ c_A by linarith)
    rw [hcf]
    unfold faceFactor
    linarith only [h1, hc_M, hcs]
  set B1 := latticeBox J1 z with hB1
  set B2 := latticeBox kM z with hB2
  set H : Sample d S → ℝ≥0∞ := fun x => (∑ u ∈ B1, ENNReal.ofReal (E.weight (x u))) ^ pa with hH
  set Y : Sample d S → ℝ≥0∞ := fun x =>
    ENNReal.ofReal U * ∑ u ∈ B2, ENNReal.ofReal (cellE (E.field x) u (v x)) +
      ∑ u ∈ B2, ENNReal.ofReal (faceSum u fun y => E.mass x y * f x y ^ 2) with hY
  set Y' : Sample d S → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((areaVal v x z - areaVal v x 0 - vecDot p (intVec z)) ^ 2) with hY'
  have hHm : Measurable H := by
    refine Measurable.pow_const (Finset.measurable_sum _ fun u _ => ?_) _
    exact (WalkW7.measurable_weights hE u).ennreal_ofReal
  have hY'm : Measurable Y' :=
    ((((measurable_areaVal hv z).sub (measurable_areaVal hv 0)).sub_const _).pow_const
      2).ennreal_ofReal
  have hpt : ∀ᵐ x ∂E.law, ENNReal.ofReal (faceSum z fun y =>
      E.mass x y * (v x y - vecDot p (intVec z) - areaVal v x 0) ^ 2) ≤
      ENNReal.ofReal cf * (H x * Y x + H x * Y' x) := by
    filter_upwards [hE.isNetworkField, hD, hE.isSpeedMass, heq] with x hx hDx hm hex
    obtain ⟨D, hDa, hDm⟩ := hDx
    have hUx : 1 ≤ U := hx.one_le_U
    have hx1 := hx.mono_const hc₁
    have hD1 := hDa.mono_const hx hc₁
    have hm0 : ∀ y, 0 ≤ D.mass y := fun y => by
      rw [← hDm]
      exact (contactArea_pos d n).le.trans (hm.area_le y)
    set w : (Fin d → ℤ) → ℝ := E.weights x with hw
    have hw1 : ∀ u, 1 ≤ w u := hx.one_le_H
    set h : ℝ := ∑ u ∈ B1, w u with hh
    have hz : z ∈ B1 := Finset.mem_Icc.2 ⟨fun i => by simp, fun i => by simp⟩
    have hhu : ∀ u ∈ B1, w u ≤ h := fun u hu =>
      Finset.single_le_sum (f := w) (fun a _ => zero_le_one.trans (hw1 a)) hu
    have hh1 : 1 ≤ h := (hw1 z).trans (hhu z hz)
    have hh0 : 0 < h := lt_of_lt_of_le one_pos hh1
    have hfb := face_bound (d := d) (n := n) (c₁ := c₁) (c_A := c_A) (c_M := c_M) hd hc_A hc_M
      (hosc) (N := s.N) (kM := kM) (k := s.k) (J1 := J1) (hMO) hx1 hD1 hm0 (sc := s.c)
      (fun u a hu => by rw [← hDm]; exact hm.mass_le u a hu) hkM hk z (v := v x) (f := f x)
      (fun y => by rw [← hDm]; exact hex y) hh1 hhu
    rw [← hDm] at hfb
    set bz := areaMean (cellVolt (v x) z) with hbz
    have hbz' : areaVal v x z = bz := rfl
    set b0 := areaVal v x 0 with hb0
    set Ya : ℝ := U * ∑ u ∈ B2, cellE (E.field x) u (v x) +
      ∑ u ∈ B2, faceSum u fun y => E.mass x y * f x y ^ 2 with hYa
    set X : ℝ := (areaVal v x z - b0 - vecDot p (intVec z)) ^ 2 with hX
    have hce : ∀ u, 0 ≤ cellE (E.field x) u (v x) := fun u =>
      W9.cellE_nonneg (hx.regular u).isNetwork _
    have hfs0 : ∀ u, 0 ≤ faceSum u fun y => E.mass x y * f x y ^ 2 := fun u =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (hDm ▸ hm0 _) (sq_nonneg _)
    have hU0 : 0 ≤ U := zero_le_one.trans hUx
    have hS1 : 0 ≤ ∑ u ∈ B2, cellE (E.field x) u (v x) := Finset.sum_nonneg fun u _ => hce u
    have hS2 : 0 ≤ ∑ u ∈ B2, faceSum u fun y => E.mass x y * f x y ^ 2 :=
      Finset.sum_nonneg fun u _ => hfs0 u
    have hYa0 : 0 ≤ Ya := add_nonneg (mul_nonneg hU0 hS1) hS2
    have hX0 : 0 ≤ X := sq_nonneg _
    have hpow0 : 0 ≤ h ^ pa := Real.rpow_nonneg hh0.le _
    have h1 : faceSum z (fun y => E.mass x y * (v x y - vecDot p (intVec z) - b0) ^ 2) ≤
        2 * faceSum z (fun y => E.mass x y * (v x y - bz) ^ 2) +
          2 * (faceSum z (E.mass x) * X) := by
      unfold faceSum
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have h2 : (v x (z, a) - vecDot p (intVec z) - b0) ^ 2 ≤
          2 * (v x (z, a) - bz) ^ 2 + 2 * X := by
        rw [hX, hbz']
        nlinarith only [sq_nonneg (v x (z, a) - bz - (bz - b0 - vecDot p (intVec z)))]
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ E.mass x (z, a) from hDm ▸ hm0 _)
      linear_combination h3
    have h4 : faceSum z (fun y => E.mass x y * (v x y - vecDot p (intVec z) - b0) ^ 2) ≤
        cf * (h ^ pa * Ya + h ^ pa * X) := by
      have h5 : faceSum z (fun y => E.mass x y * (v x y - bz) ^ 2) ≤
          (2 * c_M + 4 * cs * c_A) * h ^ pa * Ya := hfb.1
      have h6 : faceSum z (E.mass x) ≤ cs * h ^ pa := hfb.2
      have h7 := mul_le_mul_of_nonneg_right h6 hX0
      have h8 : 2 * cs ≤ cf := by
        have h9 : cs * 1 ≤ cs * c_A := mul_le_mul_of_nonneg_left hc_A (by linarith)
        rw [hcf]
        unfold faceFactor
        rw [← hcs]
        linarith only [h9, hc_M, hcs1]
      have h10 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hpow0 hX0)
      have h11 : cf = 2 * (2 * c_M + 4 * cs * c_A) := rfl
      rw [h11] at h10 ⊢
      linear_combination h1 + 2 * h5 + 2 * h7 + h10
    have hHx : H x = ENNReal.ofReal (h ^ pa) := by
      rw [hH]
      simp only
      rw [← ENNReal.ofReal_rpow_of_pos hh0, hh,
        ENNReal.ofReal_sum_of_nonneg fun u _ => zero_le_one.trans (hw1 u)]
      rfl
    have hYx : Y x = ENNReal.ofReal Ya := by
      rw [hY, hYa]
      simp only
      rw [ENNReal.ofReal_add (mul_nonneg hU0 hS1) hS2, ENNReal.ofReal_mul hU0,
        ENNReal.ofReal_sum_of_nonneg fun u _ => hce u,
        ENNReal.ofReal_sum_of_nonneg fun u _ => hfs0 u]
    have hY'x : Y' x = ENNReal.ofReal X := rfl
    rw [hHx, hYx, hY'x, ← ENNReal.ofReal_mul hpow0, ← ENNReal.ofReal_mul hpow0,
      ← ENNReal.ofReal_add (mul_nonneg hpow0 hYa0) (mul_nonneg hpow0 hX0),
      ← ENNReal.ofReal_mul hcf0]
    exact ENNReal.ofReal_le_ofReal h4
  have hU : 1 ≤ U := by
    obtain ⟨x, hx⟩ := hE.isNetworkField.exists
    exact hx.one_le_U
  obtain ⟨hYm, hYb, hYl⟩ := box_energy_bounds hE hU ht hv hf hvd hfs hen hlq B2
  have hHn : lqNorm (p0 / (p0 - 1)) H E.law ≤ pw K t (faceWeightExp d s c_A c_M J1 ε) 0 := by
    rw [hpq]
    have hcard : B1.card = (2 * J1 + 1) ^ d := card_box_eq J1 z
    set N1 : ℝ := (((2 * J1 + 1) ^ d : ℕ) : ℝ) with hN1
    set m1 : ℝ := max (s.cH (pa * q)) 0 with hm1'
    refine (lqNorm_weightSum_rpow_le hE hK1 B1 hpa1 hq1).trans ?_
    have h1 : ((B1.card : ℝ≥0∞)) = ENNReal.ofReal N1 := by
      rw [hcard, hN1, ENNReal.ofReal_natCast]
    have h2 : (B1.card : ℝ≥0∞) * ENNReal.ofReal ((2 * K) ^ m1) ≤ pw K t (N1 + m1) 0 := by
      have h3 : ENNReal.ofReal ((2 * K) ^ m1) = pw K t m1 0 := by
        unfold pw
        rw [Real.rpow_zero, mul_one]
      have h4 := pw_mul (t := t) hK1 ht N1 0 m1 0
      rw [add_zero] at h4
      rw [h1, h3, ← h4]
      exact mul_le_mul_left (ofReal_le_pw hK1 (Nat.cast_nonneg _)) _
    refine (ENNReal.rpow_le_rpow h2 hpa0).trans_eq ?_
    rw [pw_rpow hK1 ht _ _ hpa0, zero_mul]
    rfl
  have hexp : ∀ (a b e : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ e → e ≤ 1 → e * b ≤ δ / 2 →
      pw K t a b ^ e ≤ pw K t a (δ / 2) := by
    intro a b e ha _ he0 he1 heb
    rw [pw_rpow hK1 ht _ _ he0]
    refine pw_mono hK1 ht (mul_le_of_le_one_right ha he1) ?_
    rwa [mul_comm]
  have hHY : ∫⁻ x, H x * Y x ∂E.law ≤ pw K t (faceWeightExp d s c_A c_M J1 ε) 0 *
      (pw K t aT (δ / 2) * (2 * B2.card * (ENNReal.ofReal U * 𝓔))) := by
    refine (lintegral_weight_interp hHm hYm (s := 2) (p := p0) hp1
      (by linarith only [hp0, hε6]) hYb hYl).trans (mul_le_mul' hHn (mul_le_mul_left ?_ _))
    have h1 : (2 : ℝ) * (p0 - 1) / (p0 * (2 - 1)) = 2 * ε / (1 + ε) := by
      rw [hp0]
      ring
    have h2 : 2 * ε / (1 + ε) ≤ 2 * ε := div_le_self (by linarith only [hε0])
      (by linarith only [hε0])
    rw [h1]
    refine hexp aT bT _ haT hbT (div_nonneg (by linarith only [hε0]) (by linarith only [hε0]))
      (by linarith only [h2, hε6]) ?_
    have h3 := mul_le_mul_of_nonneg_right h2 hbT
    linarith only [h3, hεsum, hmδ, hεT, hεT', hε0]
  have hHY' : ∫⁻ x, H x * Y' x ∂E.law ≤ pw K t (faceWeightExp d s c_A c_M J1 ε) 0 *
      (pw K t aT' (δ / 2) * BX) := by
    refine (lintegral_weight_interp hHm hY'm (s := 3 / 2) (p := p0) hp1
      (by linarith only [hp0, hε6]) hY1 hY2).trans (mul_le_mul' hHn (mul_le_mul_left ?_ _))
    have h1 : (3 / 2 : ℝ) * (p0 - 1) / (p0 * (3 / 2 - 1)) = 3 * ε / (1 + ε) := by
      have h9 : (1 : ℝ) + ε ≠ 0 := by linarith only [hε0]
      rw [hp0, add_sub_cancel_left]
      field_simp
      ring
    have h2 : 3 * ε / (1 + ε) ≤ 3 * ε := div_le_self (by linarith only [hε0])
      (by linarith only [hε0])
    rw [h1]
    refine hexp aT' bT' _ haT' hbT' (div_nonneg (by linarith only [hε0])
      (by linarith only [hε0])) (by linarith only [h2, hε6]) ?_
    have h3 := mul_le_mul_of_nonneg_right h2 hbT'
    linarith only [h3, hεsum, hmδ, hεT, hεT', hε0]
  have hHYm : Measurable fun x => H x * Y x := hHm.mul hYm
  have h1 : ∫⁻ x, ENNReal.ofReal (faceSum z fun y =>
      E.mass x y * (v x y - vecDot p (intVec z) - areaVal v x 0) ^ 2) ∂E.law ≤
      ENNReal.ofReal cf * (∫⁻ x, H x * Y x ∂E.law + ∫⁻ x, H x * Y' x ∂E.law) := by
    refine (lintegral_mono_ae hpt).trans_eq ?_
    have h2 : ∫⁻ x, (H x * Y x + H x * Y' x) ∂E.law =
        ∫⁻ x, H x * Y x ∂E.law + ∫⁻ x, H x * Y' x ∂E.law := lintegral_add_left hHYm _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2]
  refine h1.trans ?_
  rw [mul_add]
  set aw := faceWeightExp d s c_A c_M J1 ε with haw
  set N2 : ℝ := (((2 * kM + 1) ^ d : ℕ) : ℝ) with hN2
  refine add_le_add ?_ ?_
  · have h2 : 2 * (B2.card : ℝ≥0∞) ≤ pw K t (2 * N2) 0 := by
      have h3 : 2 * (B2.card : ℝ≥0∞) = ENNReal.ofReal (2 * N2) := by
        rw [card_box_eq, hN2, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
      rw [h3]
      exact ofReal_le_pw hK1 (mul_nonneg zero_le_two (Nat.cast_nonneg _))
    have h4 : pw K t (cf + aw + aT + 2 * N2) (δ / 2) =
        pw K t cf 0 * (pw K t aw 0 * (pw K t aT (δ / 2) * pw K t (2 * N2) 0)) := by
      rw [pw_mul hK1 ht, pw_mul hK1 ht, pw_mul hK1 ht]
      congr 1 <;> ring
    refine (mul_le_mul' (ofReal_le_pw (t := t) hK1 hcf0) (hHY.trans
      (mul_le_mul_right (mul_le_mul_right (mul_le_mul_left h2 _) _) _))).trans_eq ?_
    rw [h4]
    simp only [mul_assoc]
  · have h4 : pw K t (cf + aw + aT') (δ / 2) =
        pw K t cf 0 * (pw K t aw 0 * pw K t aT' (δ / 2)) := by
      rw [pw_mul hK1 ht, pw_mul hK1 ht]
      congr 1 <;> ring
    refine (mul_le_mul' (ofReal_le_pw (t := t) hK1 hcf0) hHY').trans_eq ?_
    rw [h4]
    simp only [mul_assoc]

end HDHC.CompactK10
