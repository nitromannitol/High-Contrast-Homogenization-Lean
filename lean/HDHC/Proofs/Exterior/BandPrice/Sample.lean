module

public import HDHC.Proofs.Exterior.BandPrice.Random
public import HDHC.Proofs.Exterior.TrialMeasurable
public import HDHC.Proofs.Walk.WalkProjection.Moments

/-!
# The band sampled on a cell

Helper of `BandPrice.Stmt`. The voltage `r f` and the current `face (div (r s))` of the band differ
from the flat pair of `(∇(r f), div (r s))` at the center of a cell by a pair whose price is bounded
by the derivatives of that load on the cell. The load is smooth, measurable in the sample and has no
divergence in its current part.
-/

public section

open MeasureTheory Matrix Set
open scoped ENNReal ContDiff

namespace HDHC.X8

variable {d n : ℕ} {S : Type}

/-! ## The norm of `A` -/

theorem opNorm_A_le_sqrt {F : Level d n S} (hM : F.M.PosSemidef) :
    opNorm F.A ≤ √(opNorm F.M) := by
  have h0 : 0 ≤ opNorm F.M := norm_nonneg _
  refine CompactK1.opNorm_le_of_sq (Real.sqrt_nonneg _) fun w => ?_
  rw [Real.sq_sqrt h0]
  change vecNormSq (psdSqrt F.M *ᵥ w) ≤ _
  rw [CompactK1.vecNormSq_psdSqrt hM]
  have h1 : w ⬝ᵥ (F.M *ᵥ w) ≤ √(vecNormSq w) * √(vecNormSq (F.M *ᵥ w)) :=
    (le_abs_self _).trans (MeanPotential.abs_vecDot_le _ _)
  refine h1.trans ((mul_le_mul_of_nonneg_left (sqrt_vecNormSq_le_opNorm _ _)
    (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [mul_left_comm, Real.mul_self_sqrt (CompactK1.vecNormSq_nonneg' w)]

theorem sqrt_opNorm_M_le {F : Level d n S} (hM : F.M.PosSemidef) :
    √(opNorm F.M) ≤ opNorm F.A := by
  have h : F.A * F.A = F.M := psdSqrt_mul_self hM
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
  rw [← h, sq]
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

/-! ## Derivatives of a load from the size -/

/-- The derivatives of a flat load from the derivatives of its image by the map of the form. -/
theorem vecNormSq_fderiv_le {F : Level d n S} {V W : Vec d → Vec d} (hV : Differentiable ℝ V)
    (hW : Differentiable ℝ W) {Me B l β : ℝ} (hMe : 0 ≤ Me)
    (hform : ∀ p q : Vec d, vecNormSq p + vecNormSq q ≤
      Me * (vecNormSq (formMap F (p, q)).1 + vecNormSq (formMap F (p, q)).2))
    {A : Mat d} (hA : A.PosDef) (hAi : opNorm A⁻¹ ≤ β) (hl : 0 < l) {N : ℕ} (hN : 1 ≤ N)
    {x : Vec d} (hB : Bdd (l • A) x N (fun y => formMap F (V y, W y)) B) (i : Fin d) :
    vecNormSq (fderiv ℝ V x (Pi.single i 1)) + vecNormSq (fderiv ℝ W x (Pi.single i 1)) ≤
      Me * (2 * d * (B * β / l) ^ 2) := by
  have hβ : 0 ≤ β := le_trans (norm_nonneg _) hAi
  have hB0 := hB.2.1
  set L : Mat d := l • A with hL
  set u : Vec d := L⁻¹ *ᵥ Pi.single i 1 with hu
  have hLd : IsUnit L.det := isUnit_iff_ne_zero.2 (hA.smul hl).det_pos.ne'
  have hun : ‖u‖ ≤ β / l := by
    have hinv : L⁻¹ = l⁻¹ • A⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [hL, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hl.ne', one_smul,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA.det_pos.ne')]
    have h1 : vecNormSq (Pi.single i (1 : ℝ) : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    have h2 := sqrt_vecNormSq_le_opNorm A⁻¹ (Pi.single i 1)
    rw [h1, Real.sqrt_one, mul_one] at h2
    rw [hu, hinv, smul_mulVec, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_le_sqrt_vecNormSq' _).trans (h2.trans hAi)) hl.le
  set T : Vec d → Vec d × Vec d := fun y => formMap F (V y, W y) with hT
  have hTd : Differentiable ℝ T := hB.1.differentiable (by simp)
  have hTn : ‖fderiv ℝ T x (Pi.single i 1)‖ ≤ B * β / l := by
    have h1 := hB.2.2 1 hN
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
    have h2 : HasFDerivAt (chart L x)
        ((Matrix.mulVecLin L).toContinuousLinearMap) (0 : Vec d) :=
      ((Matrix.mulVecLin L).toContinuousLinearMap.hasFDerivAt).const_add x
    have h0 : chart L x 0 = x := by simp [chart]
    have h3 : HasFDerivAt (T ∘ chart L x)
        ((fderiv ℝ T x).comp (Matrix.mulVecLin L).toContinuousLinearMap) (0 : Vec d) := by
      refine HasFDerivAt.comp (0 : Vec d) ?_ h2
      rw [h0]
      exact (hTd x).hasFDerivAt
    have h4 : fderiv ℝ T x (Pi.single i 1) = fderiv ℝ (T ∘ chart L x) 0 u := by
      rw [h3.fderiv]
      change _ = fderiv ℝ T x (L *ᵥ u)
      rw [hu, mulVec_mulVec, mul_nonsing_inv L hLd, one_mulVec]
    rw [h4, mul_div_assoc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 hun (norm_nonneg _) hB0)
  have hpair : HasFDerivAt (fun y => (V y, W y)) ((fderiv ℝ V x).prod (fderiv ℝ W x)) x :=
    (hV x).hasFDerivAt.prodMk (hW x).hasFDerivAt
  have e : fderiv ℝ T x (Pi.single i 1) =
      formMap F (fderiv ℝ V x (Pi.single i 1), fderiv ℝ W x (Pi.single i 1)) := by
    have h := ((formMap F).hasFDerivAt.comp x hpair).fderiv
    have e' : T = formMap F ∘ fun y => (V y, W y) := rfl
    rw [e', h]
    rfl
  rw [e] at hTn
  refine (hform _ _).trans (mul_le_mul_of_nonneg_left ?_ hMe)
  set w := formMap F (fderiv ℝ V x (Pi.single i 1), fderiv ℝ W x (Pi.single i 1)) with hw
  have hv : ∀ v : Vec d, ‖v‖ ≤ B * β / l → vecNormSq v ≤ d * (B * β / l) ^ 2 := by
    intro v hv
    have h1 : vecNormSq v ≤ d * ‖v‖ ^ 2 := by
      have h2 := X6.sqrt_vecNormSq_le_norm v
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt (CompactK1.vecNormSq_nonneg' v), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)] at h3
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (Nat.cast_nonneg _))
  have h1 := hv w.1 ((norm_fst_le w).trans hTn)
  have h2 := hv w.2 ((norm_snd_le w).trans hTn)
  linarith

/-! ## The price of the sampling error -/

/-- The increments of a smooth field on a cell. -/
theorem norm_sub_center_le {g : Vec d → Vec d} (hg : Differentiable ℝ g) (z : Vec d) {D : ℝ}
    (hD0 : 0 ≤ D) (h : ∀ x ∈ cellAt z, ∀ i, ‖fderiv ℝ g x (Pi.single i 1)‖ ≤ D)
    {y : Vec d} (hy : y ∈ cellAt z) : ‖g y - g z‖ ≤ d * D := by
  have hop : ∀ x ∈ cellAt z, ‖fderiv ℝ g x‖ ≤ d * D := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ i ∈ Finset.univ, ‖fderiv ℝ g x (v i • Pi.single i (1 : ℝ))‖ ≤ ‖v‖ * D := by
      intro i _
      rw [map_smul, norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (h x hx i) (norm_nonneg _) (norm_nonneg _)
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hz : z ∈ cellAt z := by
    rw [mem_cellAt, sub_self]
    intro i
    simp
  have h1 := (X6.convex_cellAt z).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
    (fun x _ => hg x) hop hz hy
  refine h1.trans (mul_le_of_le_one_right (by positivity) ?_)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  exact (mem_cellAt.1 hy i).trans (by norm_num)

/-- The price of the difference between the sampled pair and the flat pair of one cell. -/
theorem sample_price {k H U : ℝ} {A : CellMap d n}
    (hprice : ∀ (ℓ r : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      centeredPrice U A ℓ r ≤ k * H ^ k * (b ^ 2 + currentNormSq r))
    (hk : 0 ≤ k * H ^ k) {v : Vec d → ℝ} (hv : ContDiff ℝ ∞ v) {W : Vec d → Vec d}
    (hW : ContDiff ℝ ∞ W) (z : Fin d → ℤ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ cellAt (intVec z), ∀ i,
      vecNormSq (fderiv ℝ (vecGrad v) x (Pi.single i 1)) +
        vecNormSq (fderiv ℝ W x (Pi.single i 1)) ≤ D ^ 2) :
    centeredPrice U A
        (fun a => v (glue z a).point - cellFlatVolt (vecGrad v (intVec z)) a)
        (fun a => faceFlux W z a - flatCurrent (W (intVec z)) a) ≤
      3 * d ^ 4 * (k * H ^ k) * D ^ 2 := by
  set c : Vec d := intVec z with hc
  have hgs : ContDiff ℝ ∞ (vecGrad v) := contDiff_pi.2 fun i =>
    (hv.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hnorm : ∀ u : Vec d, vecNormSq u ≤ D ^ 2 → ‖u‖ ≤ D := fun u hu =>
    X6.norm_le_of_vecNormSq_le hD0 hu
  have hV : ∀ y ∈ cellAt c, ‖vecGrad v y - vecGrad v c‖ ≤ d * D := fun y hy =>
    norm_sub_center_le (hgs.differentiable (by simp)) c hD0 (fun x hx i =>
      hnorm _ ((le_add_of_nonneg_right (CompactK1.vecNormSq_nonneg' _)).trans (hD x hx i))) hy
  have hWc : ∀ y ∈ cellAt c, ‖W y - W c‖ ≤ d * D := fun y hy =>
    norm_sub_center_le (hW.differentiable (by simp)) c hD0 (fun x hx i =>
      hnorm _ ((le_add_of_nonneg_left (CompactK1.vecNormSq_nonneg' _)).trans (hD x hx i))) hy
  -- the voltage
  set g : Vec d := vecGrad v c with hg
  set Uf : Vec d → ℝ := fun y => v y - vecDot g y with hUf
  set Lg : Vec d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun y => vecDot g y
      map_add' := fun x y => by
        simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun t x => by
        simp only [vecDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring } with hLg
  have hUd : Differentiable ℝ Uf :=
    (hv.differentiable (by simp)).sub Lg.differentiable
  have hUp : ∀ y ∈ cellAt c, ∀ i, |fderiv ℝ Uf y (Pi.single i 1)| ≤ d * D := by
    intro y hy i
    have e : fderiv ℝ Uf y (Pi.single i 1) = (vecGrad v y - g) i := by
      have h := ((hv.differentiable (by simp) y).hasFDerivAt.sub (Lg.hasFDerivAt (x := y))).fderiv
      have e' : Uf = v - Lg := rfl
      rw [e', h, _root_.sub_apply]
      change fderiv ℝ v y (Pi.single i 1) - vecDot g (Pi.single i 1) = _
      have e2 : vecDot g (Pi.single i 1) = g i := by
        simp [vecDot, Pi.single_apply]
      rw [e2]
      rfl
    rw [e, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans (hV y hy)
  have hLip0 := X6.hasLipBound_of_partial (n := n) hUd c (B := d * D) (by positivity) hUp
  have hLip : HasLipBound (fun a : Terminal d n =>
      v (glue z a).point - cellFlatVolt g a) (d * (d * D)) := by
    have e : (fun a : Terminal d n => v (glue z a).point - cellFlatVolt g a) =
        fun a => Uf (c + a.point) + vecDot g c := by
      funext a
      have e1 : vecDot g (c + a.point) = vecDot g c + vecDot g a.point := by
        simp only [vecDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [glue_point, hUf, ← hc]
      simp only [cellFlatVolt, e1]
      ring
    rw [e]
    intro x y
    rw [add_sub_add_right_eq_sub]
    exact hLip0 x y
  -- the current
  have hcur : (fun a : Terminal d n => faceFlux W z a - flatCurrent (W c) a) =
      fun a => faceFlux (fun y => W y - W c) z a := by
    funext a
    rw [X5.faceFlux_sub hW.continuous continuous_const]
    congr 1
    rw [faceFlux, flatCurrent, setIntegral_const, Measure.real, TrialLoad.volume_closedCell,
      ENNReal.toReal_one, one_smul]
  have hcn := X6.currentNormSq_faceFlux_cell (n := n) (W := fun y => W y - W c)
    (hW.continuous.sub continuous_const) z (B := d * D) hWc
  have h := hprice _ (fun a => faceFlux W z a - flatCurrent (W c) a) _ (by positivity) hLip
  refine h.trans ?_
  rw [hcur]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hcn _) hk).trans_eq ?_
  ring

/-! ## The load: smoothness, divergence, measurability -/

variable {F : Level d n S} {χ : Vec d → ℝ} {B : Mat d} {l κ : ℝ} {Φ : Vec d → ℝ}
  {J : Vec d → Vec d}

theorem contDiff_vecGrad {v : Vec d → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (vecGrad v) :=
  contDiff_pi.2 fun _ => (hv.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const

theorem rowDiv_apply_eq_sum {T : Vec d → Mat d} (hT : ∀ i k, ContDiff ℝ ∞ fun y => T y i k)
    (y : Vec d) (i : Fin d) :
    rowDiv T y i = ∑ k, fderiv ℝ (fun y => T y i k) y (Pi.single k 1) := by
  change ∑ k, fderiv ℝ (fun y' => T y' i) y (Pi.single k 1) k = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_pi fun k => (hT i k).differentiable (by simp) y]
  rfl

theorem contDiff_rowDiv {T : Vec d → Mat d} (hT : ∀ i k, ContDiff ℝ ∞ fun y => T y i k) :
    ContDiff ℝ ∞ (rowDiv T) := by
  refine contDiff_pi.2 fun i => ?_
  have e : (fun y => rowDiv T y i) =
      fun y => ∑ k, fderiv ℝ (fun y => T y i k) y (Pi.single k 1) :=
    funext fun y => rowDiv_apply_eq_sum hT y i
  rw [e]
  exact ContDiff.sum fun k _ =>
    ((hT i k).fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const

namespace BandData

variable (h : BandData F χ B l κ Φ J) {ρ : Vec d → ℝ} (hρ : ContDiff ℝ ∞ ρ)

include h hρ

theorem contDiff_load_volt : ContDiff ℝ ∞ fun y => ρ y * bandPot χ B l Φ y :=
  hρ.mul h.contDiff_bandPot

theorem contDiff_load_fst : ContDiff ℝ ∞ fun y => (bandLoad F χ B l Φ J ρ y).1 :=
  contDiff_vecGrad (h.contDiff_load_volt hρ)

theorem contDiff_load_snd : ContDiff ℝ ∞ fun y => (bandLoad F χ B l Φ J ρ y).2 :=
  contDiff_rowDiv fun i k => h.contDiff_load_tensor hρ i k

theorem divergence_load (x : Vec d) :
    divergence (fun y => (bandLoad F χ B l Φ J ρ y).2) x = 0 := by
  refine X5.divergence_rowDiv_skew (fun i k => h.contDiff_load_tensor hρ i k) (fun y => ?_) x
  change (ρ y • bandTensor χ B l F.Km Φ J y)ᵀ = -(ρ y • bandTensor χ B l F.Km Φ J y)
  rw [transpose_smul, h.skew_tensor y, smul_neg]

theorem isZeroTotal_load_flux (z : Fin d → ℤ) :
    IsZeroTotal (fun a : Terminal d n =>
      faceFlux (fun y => (bandLoad F χ B l Φ J ρ y).2) z a) :=
  (X5.isCurrentField_faceFlux (n := n)
    ((h.contDiff_load_snd hρ).of_le (by exact_mod_cast le_top)) (h.divergence_load hρ)).1 z

end BandData

/-- The load vanishes where the multiplier vanishes nearby. -/
theorem bandLoad_eq_zero {ρ : Vec d → ℝ} {y : Vec d} (h : ∀ᶠ x in nhds y, ρ x = 0) :
    bandLoad F χ B l Φ J ρ y = 0 := by
  refine Prod.ext ?_ ?_
  · funext i
    have e : (fun x => ρ x * bandPot χ B l Φ x) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [h] with x hx
      rw [hx, zero_mul]
    change fderiv ℝ (fun x => ρ x * bandPot χ B l Φ x) y (Pi.single i 1) = 0
    rw [e.fderiv_eq]
    simp
  · funext i
    have e : (fun x => (ρ x • bandTensor χ B l F.Km Φ J x) i) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [h] with x hx
      rw [hx, zero_smul]
      rfl
    change ∑ k, fderiv ℝ (fun x => (ρ x • bandTensor χ B l F.Km Φ J x) i) y (Pi.single k 1) k = 0
    rw [e.fderiv_eq]
    simp

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_fderiv_single {g : Ω → Vec d → ℝ} (hg : ∀ o, ContDiff ℝ ∞ (g o))
    (hm : ∀ y, Measurable fun o => g o y) (y : Vec d) (i : Fin d) :
    Measurable fun o => fderiv ℝ (g o) y (Pi.single i 1) := by
  have h := measurable_coordDeriv (d := d) 1 hg hm (fun _ : Fin 1 => i) y
  have e : (fun o => coordDeriv 1 (fun _ : Fin 1 => i) (g o) y) =
      fun o => fderiv ℝ (g o) y (Pi.single i 1) := by
    funext o
    rw [coordDeriv_eq_apply _ _ (hg o), iteratedFDeriv_one_apply, one_mulVec]
  rwa [e] at h

theorem measurable_skewPotential {χ : Vec d → ℝ} (hχ : IsBump χ) {M : Mat d} (hM : M.PosDef)
    {D : Ω → Vec d → Vec d} (hDc : ∀ o, Continuous (D o))
    (hDm : Measurable fun p : Ω × Vec d => D p.1 p.2) (y : Vec d) (i j : Fin d) :
    Measurable fun o => skewPotential χ M (D o) y i j := by
  have key : ∀ a b : Fin d, Measurable fun o =>
      MeanPotential.segInt (MeanPotential.momentKernel χ M a) (fun z => D o z b) y := by
    intro a b
    have h1 : Measurable fun p : Ω × (ℝ × Vec d) =>
        MeanPotential.momentKernel χ M a p.2.2 • D p.1 (y - p.2.1 • p.2.2) b := by
      refine ((MeanPotential.continuous_momentKernel hχ M a).measurable.comp
        measurable_snd.snd).smul ((measurable_pi_apply b).comp ?_)
      exact hDm.comp (measurable_fst.prodMk
        (measurable_const.sub (measurable_snd.fst.smul measurable_snd.snd)))
    have : SFinite (MeanPotential.segMeasure d) := by
      unfold MeanPotential.segMeasure
      infer_instance
    exact (h1.stronglyMeasurable.integral_prod_right' (ν := MeanPotential.segMeasure d)).measurable
  have e : (fun o => skewPotential χ M (D o) y i j) = fun o =>
      MeanPotential.segInt (MeanPotential.momentKernel χ M j) (fun z => D o z i) y -
        MeanPotential.segInt (MeanPotential.momentKernel χ M i) (fun z => D o z j) y :=
    funext fun o => MeanPotential.skewPotential_apply hχ hM (hDc o) y i j
  rw [e]
  exact (key j i).sub (key i j)

/-- The load of a measurable family of fields is measurable. -/
theorem measurable_bandLoad {F : Level d n S} {χ : Vec d → ℝ} (hχ : IsBump χ) {B : Mat d}
    (hB : B.PosDef) {l : ℝ} (hl : 0 < l) {Φ : Ω → Vec d → ℝ} {J : Ω → Vec d → Vec d}
    (hΦl : ∀ o, LocallyLipschitz (Φ o)) (hJs : ∀ o, ContDiff ℝ ∞ (J o))
    (hΦm : Measurable fun p : Ω × Vec d => Φ p.1 p.2)
    (hGm : Measurable fun p : Ω × Vec d => vecGrad (Φ p.1) p.2)
    (hJm : Measurable fun p : Ω × Vec d => J p.1 p.2) {ρ : Vec d → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (y : Vec d) : Measurable fun o => bandLoad F χ B l (Φ o) (J o) ρ y := by
  have hM : ∀ i, (bandMat B l i).PosDef := posDef_bandMat hB hl
  have hΦi : ∀ o, LocallyIntegrable (Φ o) := fun o => (hΦl o).continuous.locallyIntegrable
  have hGi : ∀ o, LocallyIntegrable (vecGrad (Φ o)) := fun o =>
    MeanPotential.locallyIntegrable_vecGrad (hΦl o)
  have hJi : ∀ o, LocallyIntegrable (J o) := fun o => (hJs o).continuous.locallyIntegrable
  -- the potential of the band
  have hfs : ∀ o, ContDiff ℝ ∞ (bandPot χ B l (Φ o)) := fun o =>
    (MeanPotential.contDiff_kernelMean hχ (hM 0) (hΦi o)).sub
      (MeanPotential.contDiff_kernelMean hχ (hM 1) (hΦi o))
  have hfm : ∀ x, Measurable fun o => bandPot χ B l (Φ o) x := fun x => by
    have h : ∀ i, Measurable fun o => kernelMean χ (bandMat B l i) (Φ o) x := fun i => by
      have h1 := TrialLoad.measurable_kernelMean hχ.contDiff.continuous.measurable
        (bandMat B l i) (g := Φ) hΦm
      exact (h1.comp (measurable_prodMk_right (y := x)) :)
    exact (h 0).sub (h 1)
  -- the drifts
  set T : Vec d →L[ℝ] Vec d := (Matrix.mulVecLin F.Km).toContinuousLinearMap with hT
  have hgm : Measurable fun p : Ω × Vec d => J p.1 p.2 - F.Km *ᵥ vecGrad (Φ p.1) p.2 :=
    hJm.sub (T.continuous.measurable.comp hGm)
  have hgi : ∀ o, LocallyIntegrable fun x => J o x - F.Km *ᵥ vecGrad (Φ o) x := fun o =>
    (hJi o).sub (locallyIntegrable_clm T (hGi o))
  have hDs : ∀ i o, ContDiff ℝ ∞
      (driftField χ (some (bandMat B l i)) F.Km (vecGrad (Φ o)) (J o)) := fun i o =>
    MeanPotential.contDiff_kernelMean hχ (hM i) (hgi o)
  have hDm : ∀ i, Measurable fun p : Ω × Vec d =>
      driftField χ (some (bandMat B l i)) F.Km (vecGrad (Φ p.1)) (J p.1) p.2 := fun i =>
    TrialLoad.measurable_kernelMean hχ.contDiff.continuous.measurable (bandMat B l i)
      (g := fun o x => J o x - F.Km *ᵥ vecGrad (Φ o) x) hgm
  have hsm : ∀ x i j, Measurable fun o => bandTensor χ B l F.Km (Φ o) (J o) x i j := by
    intro x i j
    have e : (fun o => bandTensor χ B l F.Km (Φ o) (J o) x i j) = fun o =>
        bandPot χ B l (Φ o) x * F.Km i j +
          (skewPotential χ (bandMat B l 1)
              (driftField χ (some (bandMat B l 0)) F.Km (vecGrad (Φ o)) (J o)) x i j -
            skewPotential χ (bandMat B l 0)
              (driftField χ (some (bandMat B l 1)) F.Km (vecGrad (Φ o)) (J o)) x i j) := by
      funext o
      rw [bandTensor_eq]
      rfl
    rw [e]
    exact ((hfm x).mul_const _).add
      ((measurable_skewPotential hχ (hM 1) (fun o => (hDs 0 o).continuous) (hDm 0) x i j).sub
        (measurable_skewPotential hχ (hM 0) (fun o => (hDs 1 o).continuous) (hDm 1) x i j))
  have hss : ∀ o i j, ContDiff ℝ ∞ fun x => bandTensor χ B l F.Km (Φ o) (J o) x i j := by
    intro o i j
    have e : (fun x => bandTensor χ B l F.Km (Φ o) (J o) x i j) = fun x =>
        bandPot χ B l (Φ o) x * F.Km i j +
          (skewPotential χ (bandMat B l 1)
              (driftField χ (some (bandMat B l 0)) F.Km (vecGrad (Φ o)) (J o)) x i j -
            skewPotential χ (bandMat B l 0)
              (driftField χ (some (bandMat B l 1)) F.Km (vecGrad (Φ o)) (J o)) x i j) := by
      funext x
      rw [bandTensor_eq]
      rfl
    rw [e]
    exact ((hfs o).mul contDiff_const).add
      ((MeanPotential.contDiff_skewPotential hχ (hM 1) (hDs 0 o) i j).sub
        (MeanPotential.contDiff_skewPotential hχ (hM 0) (hDs 1 o) i j))
  have hT' : ∀ o i k, ContDiff ℝ ∞ fun x => (ρ x • bandTensor χ B l F.Km (Φ o) (J o) x) i k :=
    fun o i k => hρ.mul (hss o i k)
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_pi_iff.2 fun i => ?_)
  · exact measurable_fderiv_single (g := fun o x => ρ x * bandPot χ B l (Φ o) x)
      (fun o => hρ.mul (hfs o)) (fun x => (hfm x).const_mul _) y i
  · have e : (fun o => rowDiv (fun x => ρ x • bandTensor χ B l F.Km (Φ o) (J o) x) y i) =
        fun o => ∑ k, fderiv ℝ
          (fun x => (ρ x • bandTensor χ B l F.Km (Φ o) (J o) x) i k) y (Pi.single k 1) :=
      funext fun o => rowDiv_apply_eq_sum (hT' o) y i
    change Measurable fun o => rowDiv (fun x => ρ x • bandTensor χ B l F.Km (Φ o) (J o) x) y i
    rw [e]
    refine Finset.measurable_sum _ fun k _ => ?_
    exact measurable_fderiv_single
      (g := fun o x => (ρ x • bandTensor χ B l F.Km (Φ o) (J o) x) i k)
      (fun o => hT' o i k) (fun x => (hsm x i k).const_mul _) y k

end Measurable

end HDHC.X8
