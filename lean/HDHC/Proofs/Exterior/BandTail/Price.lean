module

public import HDHC.Proofs.Compact.CoordDeriv
public import HDHC.Proofs.Compact.MeanPotential
public import HDHC.Proofs.Exterior.BandTail.Cell
public import HDHC.Proofs.Exterior.BandTail.Pointwise
public import HDHC.Proofs.Exterior.StripFlat.Cells

/-!
# The price of a band on one cell

Helper of `BandTail.Stmt`. For one sample, the second bound of C11a turns the pointwise bounds of a
band into `k H^k Λ P² Y²`, `Y` the size of the band on the cell; the first pair costs nothing where
the ramp is one on a neighbourhood of the cell.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff Topology

namespace HDHC.X6

variable {d n : ℕ}

/-- The constant of the two bounds, `M₁` the bound of the gradient of the ramp. -/
@[expose] noncomputable def bandConst (d : ℕ) (M : ℝ) : ℝ :=
  d ^ 2 * (1 + 2 * d * M) ^ 2 + 2 * d ^ 2 * (1 + 4 * d ^ 2 * M) ^ 2

theorem bandConst_nonneg (d : ℕ) (M : ℝ) : 0 ≤ bandConst d M := by
  unfold bandConst
  positivity

/-- The price of a pair on one cell from the size of the band. -/
theorem price_le_of_size {k H Λ P Y b q p : ℝ} (hk : 0 ≤ k) (hH : 1 ≤ H) (hΛ : 0 ≤ Λ)
    (hp : p ≤ k * H ^ k * (b ^ 2 + q)) (h : b ^ 2 + q ≤ Λ * P ^ 2 * Y ^ 2) (hY : 0 ≤ Y) :
    ENNReal.ofReal p ≤ ENNReal.ofReal (k * Λ * P ^ 2) *
      (ENNReal.ofReal (H ^ k) * ENNReal.ofReal Y ^ 2) := by
  have hH0 : 0 ≤ H ^ k := Real.rpow_nonneg (by linarith) _
  rw [← ENNReal.ofReal_pow hY, ← ENNReal.ofReal_mul hH0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hp.trans ?_)
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg hk hH0)).trans_eq ?_
  ring

variable {χ : Vec d → ℝ} {A : Mat d} {l : ℝ} {Φ : Vec d → ℝ} {J : Vec d → Vec d}

theorem bandTensor_zero (y : Vec d) :
    bandTensor χ A l 0 Φ J y = bandSkew χ (l • A) ((2 * l) • A) J y := by
  have e1 : ∀ M : Mat d, driftField χ (some M) 0 (vecGrad Φ) J = kernelMean χ M J := fun M => by
    unfold driftField
    simp only [optMean, zero_mulVec, sub_zero]
  unfold bandTensor bandSkew
  rw [smul_zero, zero_add, e1, e1]

/-- **The first pair on one cell.** -/
theorem strip_cell_price (hχ : IsBump χ) (hA : A.PosDef) (hl : 1 ≤ l)
    (hopL : opNorm (l • A) ≤ opNorm ((2 * l) • A)) {P : ℝ} (hP1 : 1 ≤ P)
    (hopL' : opNorm ((2 * l) • A) ≤ 2 * l * P) (hΦ : LocallyLipschitz Φ)
    (hG : LocallyIntegrable (vecGrad Φ)) (hJ : ContDiff ℝ ∞ J) (hdiv : ∀ y, divergence J y = 0)
    {z₀ : Fin d → ℤ} {L₀ : ℕ} {M : ℕ → ℝ} {r : Vec d → ℝ} (hr : IsRamp z₀ L₀ l M r)
    {U H k : ℝ} (hk : 0 ≤ k) (hH : 1 ≤ H) (Ac : CellMap d n) (z : Fin d → ℤ)
    (hz : z ∈ cubeCells z₀ L₀)
    (hprice : ∀ (ℓ q : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U Ac ℓ q ≤ k * H ^ k * (b ^ 2 + currentNormSq q)) :
    ENNReal.ofReal (centeredPrice U Ac
        (cellVolt (bandVolt (fun y => r y - 1) (bandPot χ A l Φ)) z)
        (bandCurrent (fun y => r y - 1) (bandTensor χ A l 0 Φ J) z)) ≤
      if z ∈ nearCells z₀ L₀ (2 * l + 2) then
        ENNReal.ofReal (k * bandConst d |M 1| * P ^ 2) * (ENNReal.ofReal (H ^ k) *
          bandSize χ (l • A) ((2 * l) • A) (vecGrad Φ) J (intVec z) ^ 2)
      else 0 := by
  have hl0 : 0 < l := by linarith
  set M1 : ℝ := |M 1| with hM1
  have hM10 : 0 ≤ M1 := abs_nonneg _
  have hP0 : 0 ≤ P := by linarith
  set L : Mat d := l • A with hLdef
  set L' : Mat d := (2 * l) • A with hL'def
  have hL : L.PosDef := hA.smul hl0
  have hL' : L'.PosDef := hA.smul (by linarith : (0 : ℝ) < 2 * l)
  have hJi : LocallyIntegrable J := hJ.continuous.locallyIntegrable
  have hfs : ∀ N : Mat d, N.PosDef → ContDiff ℝ ∞ (kernelMean χ N Φ) := fun N hN =>
    MeanPotential.contDiff_kernelMean hχ hN hΦ.continuous.locallyIntegrable
  set f : Vec d → ℝ := fun y => kernelMean χ L Φ y - kernelMean χ L' Φ y with hfdef
  have hfd : Differentiable ℝ f :=
    ((hfs L hL).differentiable (by simp)).sub ((hfs L' hL').differentiable (by simp))
  set s : Vec d → Mat d := bandSkew χ L L' J with hsdef
  have hsd : ∀ i j, Differentiable ℝ fun y => s y i j := fun i j =>
    (contDiff_bandSkew hχ hL hL' hJi i j).differentiable (by simp)
  have hrd : Differentiable ℝ r := hr.contDiff.differentiable (by simp)
  have es : bandTensor χ A l 0 Φ J = s := funext fun y => bandTensor_zero y
  have hV' : Differentiable ℝ fun y => (r y - 1) * f y := (hrd.sub_const 1).mul hfd
  set Wc : Vec d → Vec d := rowDiv fun y => (r y - 1) • s y with hWc
  have eW : Wc = fun y i => (r y - 1) * (kernelMean χ L J y i - kernelMean χ L' J y i) +
      ∑ j, fderiv ℝ r y (Pi.single j 1) * s y i j := by
    funext y i
    rw [hWc, rowDiv_sub_one_smul hrd hsd, hsdef, rowDiv_bandSkew hχ hL hL' hJ hdiv]
  have hWcc : Continuous Wc := by
    rw [eW]
    refine continuous_pi fun i => ?_
    have h1 := (MeanPotential.contDiff_kernelMean hχ hL hJi).continuous
    have h2 := (MeanPotential.contDiff_kernelMean hχ hL' hJi).continuous
    have h3 : Continuous (fderiv ℝ r) := hr.contDiff.continuous_fderiv (by simp)
    have h4 : ∀ j, Continuous fun y => s y i j := fun j =>
      (contDiff_bandSkew hχ hL hL' hJi i j).continuous
    exact ((hr.contDiff.continuous.sub continuous_const).mul
      (((continuous_apply i).comp h1).sub ((continuous_apply i).comp h2))).add
      (continuous_finsetSum _ fun j _ => (h3.clm_apply continuous_const).mul (h4 j))
  have ev : cellVolt (bandVolt (n := n) (fun y => r y - 1) (bandPot χ A l Φ)) z =
      fun a => (fun y => (r y - 1) * f y) (intVec z + a.point) := by
    funext a
    change (r (glue z a).point - 1) * f (glue z a).point = _
    rw [glue_point]
  have eh : bandCurrent (n := n) (fun y => r y - 1) (bandTensor χ A l 0 Φ J) z =
      fun a => faceFlux Wc z a := by
    funext a
    rw [bandCurrent, es]
  have hp : ∀ B1 B2 : ℝ, 0 ≤ B1 →
      (∀ y ∈ cellAt (intVec z), ∀ i,
        |fderiv ℝ (fun y => (r y - 1) * f y) y (Pi.single i 1)| ≤ B1) →
      (∀ y ∈ cellAt (intVec z), ‖Wc y‖ ≤ B2) →
      ∃ b q : ℝ, b ^ 2 + q ≤ (d * B1) ^ 2 + 2 * d ^ 2 * B2 ^ 2 ∧
        centeredPrice U Ac (cellVolt (bandVolt (fun y => r y - 1) (bandPot χ A l Φ)) z)
          (bandCurrent (fun y => r y - 1) (bandTensor χ A l 0 Φ J) z) ≤
          k * H ^ k * (b ^ 2 + q) := by
    intro B1 B2 hB1 h1 h2
    have hlip := hasLipBound_of_partial (n := n) hV' (intVec z) hB1 h1
    have hcur := currentNormSq_faceFlux_cell (n := n) hWcc z h2
    refine ⟨d * B1, currentNormSq (fun a : Terminal d n => faceFlux Wc z a),
      add_le_add_right hcur _, ?_⟩
    rw [ev, eh]
    exact hprice _ _ (d * B1) (mul_nonneg (Nat.cast_nonneg _) hB1) hlip
  split_ifs with hzN
  · -- a cell near the faces
    obtain ⟨Y, hY0, hY, hb⟩ := band_cell_bounds hχ hL hL' hopL hΦ hG hJi (intVec z)
    have hsq : √(d : ℝ) ≤ d := by
      refine Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg _, ?_⟩
      exact_mod_cast Nat.le_self_pow two_ne_zero d
    have hsize : √(d : ℝ) * opNorm L' * Y ≤ d * (2 * l * P) * Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul hsq hopL' (norm_nonneg _) (Nat.cast_nonneg _)) hY0
    have hr1 : ∀ y, |r y - 1| ≤ 1 := fun y => by
      rw [abs_le]
      constructor <;> linarith [hr.nonneg y, hr.le_one y]
    have hdr : ∀ y i, |fderiv ℝ r y (Pi.single i 1)| ≤ M1 / l :=
      fun y i => abs_fderiv_ramp_le hr hl0 y i
    have hcancel : M1 / l * (d * (2 * l * P) * Y) = 2 * d * M1 * P * Y := by
      field_simp
    have hdiff : ∀ (H₀ : Vec d → Vec d) (y : Vec d) (i : Fin d),
        ‖kernelMean χ L H₀ y‖ + ‖kernelMean χ L' H₀ y‖ ≤ Y →
        |kernelMean χ L H₀ y i - kernelMean χ L' H₀ y i| ≤ Y := by
      intro H₀ y i h
      refine (abs_sub _ _).trans (le_trans (add_le_add ?_ ?_) h)
      · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (kernelMean χ L H₀ y) i
      · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (kernelMean χ L' H₀ y) i
    have hV1 : ∀ y ∈ cellAt (intVec z), ∀ i,
        |fderiv ℝ (fun y => (r y - 1) * f y) y (Pi.single i 1)| ≤
          P * (1 + 2 * d * M1) * Y := by
      intro y hy i
      obtain ⟨⟨-, -, hg⟩, -, hfb, -⟩ := hb y hy
      have h1 : ∀ N : Mat d, N.PosDef →
          fderiv ℝ (kernelMean χ N Φ) y (Pi.single i 1) = kernelMean χ N (vecGrad Φ) y i :=
        fun N hN => congrFun (congrFun (MeanPotential.vecGrad_kernelMean hχ hN hΦ) y) i
      have h2 : fderiv ℝ f y = fderiv ℝ (kernelMean χ L Φ) y - fderiv ℝ (kernelMean χ L' Φ) y :=
        fderiv_fun_sub ((hfs L hL).differentiable (by simp) y)
          ((hfs L' hL').differentiable (by simp) y)
      have hfd' : fderiv ℝ (fun y => (r y - 1) * f y) y (Pi.single i 1) =
          (r y - 1) * (kernelMean χ L (vecGrad Φ) y i - kernelMean χ L' (vecGrad Φ) y i) +
            f y * fderiv ℝ r y (Pi.single i 1) := by
        rw [fderiv_fun_mul ((hrd y).sub_const 1) (hfd y), fderiv_sub_const]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h2, _root_.sub_apply,
          h1 L hL, h1 L' hL']
      rw [hfd']
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h4 := mul_le_mul (hr1 y) (hdiff _ y i hg) (abs_nonneg _) zero_le_one
      have h5 := mul_le_mul (hfb.trans hsize) (hdr y i) (abs_nonneg _) (by positivity)
      rw [mul_comm (d * (2 * l * P) * Y), hcancel] at h5
      refine (add_le_add h4 h5).trans ?_
      have h6 : Y ≤ P * Y := le_mul_of_one_le_left hY0 hP1
      nlinarith
    have hW1 : ∀ y ∈ cellAt (intVec z), ‖Wc y‖ ≤ P * (1 + 4 * d ^ 2 * M1) * Y := by
      intro y hy
      obtain ⟨-, ⟨-, hj⟩, -, hsb⟩ := hb y hy
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [eW, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h4 := mul_le_mul (hr1 y) (hdiff _ y i hj) (abs_nonneg _) zero_le_one
      have h5 : |∑ j, fderiv ℝ r y (Pi.single j 1) * s y i j| ≤
          d * (2 * (2 * d * M1 * P * Y)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h7 : ∀ j ∈ Finset.univ, |fderiv ℝ r y (Pi.single j 1) * s y i j| ≤
            2 * (2 * d * M1 * P * Y) := by
          intro j _
          rw [abs_mul]
          have h8 : |s y i j| ≤ 2 * (d * (2 * l * P) * Y) :=
            (hsb i j).trans (mul_le_mul_of_nonneg_left hsize zero_le_two)
          refine (mul_le_mul (hdr y j) h8 (abs_nonneg _) (by positivity)).trans_eq ?_
          rw [← hcancel]
          ring
        refine (Finset.sum_le_sum h7).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (add_le_add h4 h5).trans ?_
      have h6 : Y ≤ P * Y := le_mul_of_one_le_left hY0 hP1
      nlinarith
    obtain ⟨b, q, hbq, hpr⟩ := hp _ _ (by positivity) hV1 hW1
    have hfinal : b ^ 2 + q ≤ bandConst d M1 * P ^ 2 * Y ^ 2 := by
      refine hbq.trans_eq ?_
      unfold bandConst
      ring
    rw [hY]
    exact price_le_of_size hk hH (bandConst_nonneg _ _) hpr hfinal hY0
  · -- a cell away from the faces: the multiplier vanishes
    have hfar : ∀ y ∈ cellAt (intVec z), r =ᶠ[𝓝 y] fun _ => 1 := by
      intro y hy
      have hopen : IsOpen {y' : Vec d | ∀ i, |y' i - z i| < 1} := by
        have e3 : {y' : Vec d | ∀ i, |y' i - z i| < 1} = ⋂ i, {y' : Vec d | |y' i - z i| < 1} := by
          ext y'; simp
        rw [e3]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
      have hmem : y ∈ {y' : Vec d | ∀ i, |y' i - z i| < 1} := fun i => by
        have h2 : |y i - z i| ≤ 1 / 2 := mem_cellAt.1 hy i
        linarith
      refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun y' hy' => ?_
      refine hr.eq_one y' ?_
      exact mem_innerBox_of_far hz hzN (ρ := 1) (fun i => (hy' i).le) (by linarith)
    have hV0 : ∀ y ∈ cellAt (intVec z), ∀ i,
        |fderiv ℝ (fun y => (r y - 1) * f y) y (Pi.single i 1)| ≤ 0 := by
      intro y hy i
      have h1 : (fun y => (r y - 1) * f y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hfar y hy] with y' hy'
        rw [hy', sub_self, zero_mul]
      rw [h1.fderiv_eq]
      simp
    have hW0 : ∀ y ∈ cellAt (intVec z), ‖Wc y‖ ≤ 0 := by
      intro y hy
      have h1 := (hfar y hy).self_of_nhds
      have h2 : fderiv ℝ r y = 0 := by
        rw [(hfar y hy).fderiv_eq]
        simp
      have h3 : Wc y = 0 := by
        rw [eW]
        funext i
        simp [h1, h2]
      rw [h3, norm_zero]
    obtain ⟨b, q, hbq, hpr⟩ := hp 0 0 le_rfl hV0 hW0
    refine (ENNReal.ofReal_of_nonpos (hpr.trans ?_)).le
    have h1 : b ^ 2 + q ≤ 0 := hbq.trans_eq (by ring)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk (Real.rpow_nonneg (by linarith) _)) h1

/-- **The remaining pair on one cell.** -/
theorem rest_cell_price (hd : 1 ≤ d) (hχ : IsBump χ) {L L' : Mat d} (hL : L.PosDef)
    (hL' : L'.PosDef) (hopL : opNorm L ≤ opNorm L') {P M : ℝ} (hP1 : 1 ≤ P) (hM : 0 ≤ M)
    (hΦ : LocallyLipschitz Φ) (hG : LocallyIntegrable (vecGrad Φ)) (hJ : LocallyIntegrable J)
    {U H k : ℝ} (hk : 0 ≤ k) (hH : 1 ≤ H) (Ac : CellMap d n) (z : Fin d → ℤ)
    (hprice : ∀ (ℓ q : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U Ac ℓ q ≤ k * H ^ k * (b ^ 2 + currentNormSq q)) :
    ENNReal.ofReal (centeredPrice U Ac
        (fun a => kernelMean χ L Φ (intVec z + a.point)) (faceFlux (kernelMean χ L J) z)) ≤
      ENNReal.ofReal (k * bandConst d M * P ^ 2) * (ENNReal.ofReal (H ^ k) *
        bandSize χ L L' (vecGrad Φ) J (intVec z) ^ 2) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨Y, hY0, hY, hb⟩ := band_cell_bounds hχ hL hL' hopL hΦ hG hJ (intVec z)
  have hfs : ContDiff ℝ ∞ (kernelMean χ L Φ) :=
    MeanPotential.contDiff_kernelMean hχ hL hΦ.continuous.locallyIntegrable
  have hWc : Continuous (kernelMean χ L J) :=
    (MeanPotential.contDiff_kernelMean hχ hL hJ).continuous
  have hlip := hasLipBound_of_partial (n := n) (hfs.differentiable (by simp)) (intVec z) hY0
    (fun y hy i => by
      have h1 : fderiv ℝ (kernelMean χ L Φ) y (Pi.single i 1) = kernelMean χ L (vecGrad Φ) y i :=
        congrFun (congrFun (MeanPotential.vecGrad_kernelMean hχ hL hΦ) y) i
      rw [h1, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (kernelMean χ L (vecGrad Φ) y) i).trans (hb y hy).1.1)
  have hcur := currentNormSq_faceFlux_cell (n := n) hWc z (B := Y) fun y hy => (hb y hy).2.1.1
  have hpr := hprice _ (faceFlux (kernelMean χ L J) z) (d * Y)
    (mul_nonneg (Nat.cast_nonneg _) hY0) hlip
  have hfinal : (d * Y) ^ 2 + currentNormSq (faceFlux (n := n) (kernelMean χ L J) z) ≤
      bandConst d M * P ^ 2 * Y ^ 2 := by
    refine (add_le_add_right hcur _).trans ?_
    have h1 : 3 * (d : ℝ) ^ 2 ≤ bandConst d M := by
      unfold bandConst
      have h2 : 1 ≤ (1 + 2 * d * M) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      have h3 : 1 ≤ (1 + 4 * d ^ 2 * M) ^ 2 :=
        one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (d : ℝ))
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * d ^ 2)
      linarith
    have h2 : bandConst d M ≤ bandConst d M * P ^ 2 :=
      le_mul_of_one_le_right (bandConst_nonneg _ _) (one_le_pow₀ hP1)
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg Y)
    refine le_trans (le_of_eq ?_) h3
    ring
  rw [hY]
  exact price_le_of_size hk hH (bandConst_nonneg _ _) hpr hfinal hY0

end HDHC.X6
