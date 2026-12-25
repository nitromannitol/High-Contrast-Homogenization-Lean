import HDHCPlane.Proofs.Input.Data.Sets

/-!
# `p:data` for one sample

(D6), (D7) and (D8) at the point `y` follow from (c), Lemma `l:energy` and (d) of `p:input` for the
sample `τ_n 𝐚` at the radius `2r` or `ϱ/2`, with `n` the lattice point nearest to `y`. The matrix
`s` is the homogenized matrix after the skew part has been removed, `|s|, |s⁻¹| ≤ B` and `B² ≤ Λ`.
Used by the proof of `HDHC.Plane.Data.Stmt`.
-/

open MeasureTheory Matrix Filter
open Homogenization (translateSet)

namespace HDHC.Plane.P6

variable {s : Mat 2} {B Λ κ CI X r : ℝ} {b : CoeffSpace 2} {φ ψφ : Potential}

/-! ## Square integrability -/

theorem memLp_restrict_bounded {E : Type*} [NormedAddCommGroup E] {U : Set (Vec 2)}
    (hU : Bornology.IsBounded U) {f : Vec 2 → E}
    (hf : ∀ K : Set (Vec 2), IsCompact K → MemLp f 2 (volume.restrict K)) :
    MemLp f 2 (volume.restrict U) :=
  (hf _ hU.isCompact_closure).mono_measure (Measure.restrict_mono subset_closure le_rfl)

theorem isBounded_of_isShape {q : Mat 2} {L : ℝ} (hq : IsShape q L) (y : Vec 2) (r : ℝ) :
    Bornology.IsBounded (ellipse q y r) :=
  P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hq) y r

theorem gradAt_eq_sum (φ : Potential) (e : Vec 2) :
    φ.gradAt e = fun x => e 0 • φ.grad 0 x + e 1 • φ.grad 1 x := by
  funext x
  simp only [Potential.gradAt, Fin.sum_univ_two]

theorem memLp_slope_add_gradAt
    (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (e : Vec 2) {U : Set (Vec 2)}
    (hU : Bornology.IsBounded U) :
    MemLp (φ.gradAt e) 2 (volume.restrict U) ∧
      MemLp (fun x => e + φ.gradAt e x) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hU.measure_lt_top⟩
  have h : ∀ i, MemLp (φ.grad i) 2 (volume.restrict U) := fun i =>
    memLp_restrict_bounded hU fun K hK => (hφ i).gradMemL2 K hK (Set.subset_univ _)
  have h1 : MemLp (φ.gradAt e) 2 (volume.restrict U) := by
    rw [gradAt_eq_sum]
    exact ((h 0).const_smul (e 0)).add ((h 1).const_smul (e 1))
  exact ⟨h1, (memLp_const e).add h1⟩

/-- On a bounded set a sample is elliptic. -/
theorem ae_elliptic (b : CoeffSpace 2) {U : Set (Vec 2)} (hU : Bornology.IsBounded U)
    (hm : MeasurableSet U) :
    ∃ lam Lam : ℝ, ∀ᵐ x ∂volume.restrict U, IsEllipticMatrix lam Lam (b.field x) := by
  obtain ⟨R, hR⟩ := hU.subset_ball_lt 0 (0 : Vec 2)
  obtain ⟨lam, Lam, _, _, h⟩ := b.2 R hR.1
  refine ⟨lam, Lam, (ae_restrict_iff' hm).2 ?_⟩
  filter_upwards [h] with x hx hxU
  exact hx (hR.2 hxU)

theorem pairEnergy_flux_eq {lam Lam : ℝ} {A : Mat 2} (hA : IsEllipticMatrix lam Lam A)
    (g : Vec 2) :
    pairEnergy A (g, matVecMul A g) = 2 * vecDot g (matVecMul (symmPart A) g) ∧
      0 ≤ vecDot g (matVecMul (symmPart A) g) := by
  have hq : ∀ ξ : Vec 2, vecDot ξ (matVecMul (symmPart A) ξ) = vecDot ξ (matVecMul A ξ) := by
    intro ξ
    simp only [vecDot, matVecMul, symmPart, Fin.sum_univ_two]
    ring
  have hdet : IsUnit (symmPart A).det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    intro x y hxy
    have h1 := hA.2.2.1 (x - y)
    rw [← hq, matVecMul_eq_mulVec, mulVec_sub, sub_eq_zero.2 hxy, vecDot_eq_dotProduct,
      dotProduct_zero] at h1
    exact sub_eq_zero.1 (vecNormSq_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right h1 hA.1) (vecNormSq_nonneg _)))
  refine ⟨?_, ?_⟩
  · have h1 : matVecMul A g - matVecMul (skewPart A) g = matVecMul (symmPart A) g := by
      rw [sub_eq_iff_eq_add]
      conv_lhs => rw [← symmPart_add_skewPart A]
      simp only [matVecMul_eq_mulVec, add_mulVec]
    have h2 : matVecMul (symmPart A)⁻¹ (matVecMul (symmPart A) g) = g := by
      simp only [matVecMul_eq_mulVec]
      rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    unfold pairEnergy
    dsimp only
    rw [h1, h2]
    have h3 : vecDot (matVecMul (symmPart A) g) g = vecDot g (matVecMul (symmPart A) g) :=
      dotProduct_comm _ _
    rw [h3]
    ring
  · rw [hq]
    exact (mul_nonneg hA.1.le (vecNormSq_nonneg g)).trans (hA.2.2.1 g)

/-- The flux and the energy of a square integrable gradient on a bounded set. -/
theorem energy_facts (b : CoeffSpace 2) {U : Set (Vec 2)} (hU : Bornology.IsBounded U)
    (hm : MeasurableSet U) {g : Vec 2 → Vec 2} (hg : MemLp g 2 (volume.restrict U)) :
    MemLp (fun x => matVecMul (b.field x) (g x)) 2 (volume.restrict U) ∧
      IntegrableOn (fun x => vecDot (g x) (matVecMul (symmPart (b.field x)) (g x))) U ∧
      (∀ᵐ x ∂volume.restrict U,
        0 ≤ vecDot (g x) (matVecMul (symmPart (b.field x)) (g x))) ∧
      pairNorm b.field U (solPair b.field g) = √2 * energyNorm b.field U g := by
  obtain ⟨R, hR⟩ := hU.subset_ball_lt 0 (0 : Vec 2)
  set Q : Cube 2 := ⟨0, 2 * R⟩ with hQ
  have hUQ : U ⊆ Q.toSet := by
    intro x hx j
    have h3 := mem_ball_zero_iff.1 (hR.2 hx)
    have h4 : |x j| < R := lt_of_le_of_lt (norm_le_pi_norm x j) h3
    have h5 := abs_lt.1 h4
    constructor
    · change (0 : ℝ) - 2 * R / 2 < x j
      linarith [h5.1]
    · change x j < 0 + 2 * R / 2
      linarith [h5.2]
  have hQ0 : 0 < Q.side := mul_pos two_pos hR.1
  obtain ⟨hf, hi, _⟩ := P3.energy_of_subset_cube b Q hQ0 hm hUQ hg
  obtain ⟨lam, Lam, hell⟩ := ae_elliptic b hU hm
  have he : ∀ᵐ x ∂volume.restrict U,
      pairEnergy (b.field x) (solPair b.field g x) =
          2 * vecDot (g x) (matVecMul (symmPart (b.field x)) (g x)) ∧
        0 ≤ vecDot (g x) (matVecMul (symmPart (b.field x)) (g x)) := by
    filter_upwards [hell] with x hx
    exact pairEnergy_flux_eq hx (g x)
  refine ⟨hf, ?_, he.mono fun x hx => hx.2, ?_⟩
  · refine (hi.const_mul 2⁻¹).congr ?_
    filter_upwards [he] with x hx
    rw [hx.1]
    ring
  · have h : volumeAverage U (fun x => pairEnergy (b.field x) (solPair b.field g x)) =
        2 * volumeAverage U fun x => vecDot (g x) (matVecMul (symmPart (b.field x)) (g x)) := by
      unfold volumeAverage
      rw [mul_left_comm, ← integral_const_mul 2]
      congr 1
      exact integral_congr_ae (he.mono fun x hx => hx.1)
    unfold pairNorm energyNorm
    rw [h, Real.sqrt_mul zero_le_two]

theorem energyNorm_nonneg (A : CoeffField 2) (U : Set (Vec 2)) (g : Vec 2 → Vec 2) :
    0 ≤ energyNorm A U g := Real.sqrt_nonneg _

theorem energyNorm_congr_ae {A : CoeffField 2} {U : Set (Vec 2)} {g g' : Vec 2 → Vec 2}
    (h : g =ᵐ[volume.restrict U] g') : energyNorm A U g = energyNorm A U g' := by
  unfold energyNorm volumeAverage
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- The change of variables `x ↦ x + n` in the energy. -/
theorem energyNorm_translate (n : Fin 2 → ℤ) (b : CoeffSpace 2) (E : Set (Vec 2))
    (g : Vec 2 → Vec 2) :
    energyNorm b.field (translateSet (intVec n) E) g =
      energyNorm (translateCoeff n b).field E fun x => g (x + intVec n) := by
  unfold energyNorm
  rw [P2.volumeAverage_translateSet]
  congr 1
  unfold volumeAverage
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (translateCoeff_field_ae n b)] with x hx
  rw [hx]

/-- The energy on `E_r` is at most twice the energy on a set of four times the area. -/
theorem energyNorm_le_two_mul (b : CoeffSpace 2) {U V : Set (Vec 2)} {g : Vec 2 → Vec 2}
    (hUV : U ⊆ V) (hV : Bornology.IsBounded V) (hVm : MeasurableSet V)
    (hg : MemLp g 2 (volume.restrict V)) (hU : 0 < volume.real U)
    (hvol : volume.real V = 4 * volume.real U) :
    energyNorm b.field U g ≤ 2 * energyNorm b.field V g := by
  obtain ⟨_, hi, h0, _⟩ := energy_facts b hV hVm hg
  have h := volumeAverage_le_of_subset hUV hi h0 hU four_pos hvol
  unfold energyNorm
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]

/-! ## (c) of `p:input` with the test vectors `s^{∓1/2} η` -/

theorem weak_bounds (hs : s.PosDef) (hB : 1 ≤ B) (h1 : opNorm s ≤ B) (h2 : opNorm s⁻¹ ≤ B)
    (hBΛ : B ^ 2 ≤ Λ) (hCI : 0 ≤ CI) (cor : IsCorrector κ CI s X φ b) (hr : X ≤ r)
    (ψ : H10Function (ellipse (shape s) 0 r)) (η e : Vec 2) :
    |∫ x in ellipse (shape s) 0 r, ψ.toFun x * vecDot η (φ.gradAt e x)| ≤
        2 * CI * Λ * vecLen e * (X / r) ^ κ * r * vecLen η *
          (intNorm (ellipse (shape s) 0 r) ψ.toFun +
            r * intNormVec (ellipse (shape s) 0 r) ψ.grad) ∧
      |∫ x in ellipse (shape s) 0 r, ψ.toFun x * vecDot η (fluxError b.field s φ e x)| ≤
        2 * CI * Λ * vecLen e * (X / r) ^ κ * r * vecLen η *
          (intNorm (ellipse (shape s) 0 r) ψ.toFun +
            r * intNormVec (ellipse (shape s) 0 r) ψ.grad) := by
  have hsT : sᵀ = s := by
    have := hs.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hsym : symmPart s = s := P1.symmPart_eq_of_posDef hs
  have hsk : skewPart s = 0 := skewPart_of_isSymm hsT
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hq : IsShape (shape s) B := isShape_shape hs hB0 h1 h2
  have hr0 : 0 < r := (one_pos.trans_le cor.one_le).trans_le hr
  have hX0 : 0 ≤ X / r := div_nonneg (zero_le_one.trans cor.one_le) hr0.le
  revert ψ
  set E := ellipse (shape s) 0 r with hE
  intro ψ
  set N := intNorm E ψ.toFun + r * intNormVec E ψ.grad with hN
  have hN0 : 0 ≤ N := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg hr0.le (Real.sqrt_nonneg _))
  -- the factors of the bound
  have hslope : √(vecDot e (matVecMul s e)) ≤ √B * vecLen e := by
    unfold vecLen
    rw [← Real.sqrt_mul hB0]
    exact Real.sqrt_le_sqrt (vecDot_self_le_of_le_opNorm hs.posSemidef h1 e)
  have hplus : ∀ v : Vec 2, vecLen (matVecMul (psdSqrt s) v) ≤ √B * vecLen v := by
    intro v
    unfold vecLen
    rw [← Real.sqrt_mul hB0, vecNormSq_psdSqrt hs]
    exact Real.sqrt_le_sqrt (vecDot_self_le_of_le_opNorm hs.posSemidef h1 v)
  have hminus : ∀ v : Vec 2, vecLen (matVecMul (psdSqrt s)⁻¹ v) ≤ √B * vecLen v := by
    intro v
    unfold vecLen
    rw [← Real.sqrt_mul hB0, vecNormSq_psdSqrt_inv hs]
    exact Real.sqrt_le_sqrt (vecDot_self_le_of_le_opNorm hs.inv.posSemidef h2 v)
  have hvol : √(volume E).toReal ≤ 2 * B * r := by
    have h := volume_real_ellipse_le hq hB0 hr0.le (0 : Vec 2)
    rw [measureReal_def] at h
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * B * r)]
    exact Real.sqrt_le_sqrt h
  have hbound : ∀ η' : Vec 2, vecLen η' ≤ √B * vecLen η →
      CI * √(vecDot e (matVecMul s e)) * (X / r) ^ κ * √(volume E).toReal * vecLen η' * N ≤
        2 * CI * Λ * vecLen e * (X / r) ^ κ * r * vecLen η * N := by
    intro η' hη'
    have he0 : 0 ≤ vecLen e := Real.sqrt_nonneg _
    have hη0 : 0 ≤ vecLen η := Real.sqrt_nonneg _
    have hXκ : 0 ≤ (X / r) ^ κ := Real.rpow_nonneg hX0 _
    have h3 : 0 ≤ vecLen η' := Real.sqrt_nonneg _
    calc CI * √(vecDot e (matVecMul s e)) * (X / r) ^ κ * √(volume E).toReal * vecLen η' * N
        ≤ CI * (√B * vecLen e) * (X / r) ^ κ * (2 * B * r) * (√B * vecLen η) * N := by
          gcongr
      _ = 2 * CI * (√B * √B * B) * vecLen e * (X / r) ^ κ * r * vecLen η * N := by ring
      _ = 2 * CI * B ^ 2 * vecLen e * (X / r) ^ κ * r * vecLen η * N := by
          rw [Real.mul_self_sqrt hB0, sq]
      _ ≤ _ := by gcongr
  have hweak := cor.weak r hr
  rw [hsym, hsk] at hweak
  constructor
  · have h := hweak ψ (matVecMul (psdSqrt s)⁻¹ η) e
    refine le_trans (le_of_eq ?_) (((le_add_of_nonneg_right (abs_nonneg _)).trans h).trans
      (hbound _ (hminus η)))
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [vecDot_psdSqrt_inv_cancel hs]
  · have h := hweak ψ (matVecMul (psdSqrt s) η) e
    refine le_trans (le_of_eq ?_) (((le_add_of_nonneg_left (abs_nonneg _)).trans h).trans
      (hbound _ (hplus η)))
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [vecDot_psdSqrt_cancel hs, sub_zero]
    rfl

/-! ## (D6) -/

/-- A smooth function of compact support in `V` as an element of `H¹₀(V)`. -/
noncomputable def h10OfTest {V : Set (Vec 2)} {f : Vec 2 → ℝ} (hf : IsLocalTest V f) :
    H10Function V where
  toFun := f
  grad := grad f
  memL2 := (hf.contDiff.continuous.memLp_of_hasCompactSupport hf.hasCompactSupport).restrict V
  gradMemL2 i :=
    (((hf.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      (hf.hasCompactSupport.fderiv_apply ℝ (Pi.single i 1))).restrict V
  hasWeakGradient _ :=
    Homogenization.HasWeakPartialDerivOn.of_contDiff (hf.contDiff.of_le (by simp))
  approx _ := f
  approx_smooth _ := hf.contDiff
  approx_hasCompactSupport _ := hf.hasCompactSupport
  approx_support_subset _ := hf.tsupport_subset
  tendsto_approx := by
    have h : (fun x => f x - f x) = (0 : Vec 2 → ℝ) := funext fun _ => sub_self _
    simp only [h, eLpNorm_zero]
    exact tendsto_const_nhds
  tendsto_approx_grad i := by
    have h : (fun x => (fderiv ℝ f x) (Pi.single i 1) - grad f x i) = (0 : Vec 2 → ℝ) :=
      funext fun _ => sub_self _
    simp only [h, eLpNorm_zero]
    exact tendsto_const_nhds

/-- Convergence in `L²` gives convergence of the integrals against a function of `L²`, and of the
norms. -/
theorem tendsto_of_L2 {μ : Measure (Vec 2)} {f : ℕ → Vec 2 → ℝ} {g G : Vec 2 → ℝ}
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ) (hG : MemLp G 2 μ)
    (h : Tendsto (fun k => eLpNorm (fun x => f k x - g x) 2 μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, f k x * G x ∂μ) atTop (nhds (∫ x, g x * G x ∂μ)) ∧
      Tendsto (fun k => ∫ x, f k x ^ 2 ∂μ) atTop (nhds (∫ x, g x ^ 2 ∂μ)) := by
  have ht : Tendsto (fun k => (hf k).toLp _) atTop (nhds (hg.toLp _)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => hf k) _ hg).2 h
  have key : ∀ {u v : Vec 2 → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ),
      ∫ x, u x * v x ∂μ = inner ℝ (hu.toLp u) (hv.toLp v) := by
    intro u v hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x e1 e2
    rw [e1, e2]
    simp [mul_comm]
  constructor
  · simp only [fun k => key (hf k) hG, key hg hG]
    exact ht.inner tendsto_const_nhds
  · simp only [sq, fun k => key (hf k) (hf k), key hg hg]
    exact ht.inner ht

/-- (c) of `p:input` for `τ_n 𝐚` at the radius `2r`. -/
theorem weak_shifted (hs : s.PosDef) (hB : 1 ≤ B) (h1 : opNorm s ≤ B)
    (h2 : opNorm s⁻¹ ≤ B) (hBΛ : B ^ 2 ≤ Λ) (hCI : 0 ≤ CI) (hκ : 0 ≤ κ) {y : Vec 2}
    (cor : IsCorrector κ CI s X ψφ (translateCoeff (nearest 1 y) b))
    (hstat : ∀ i, ψφ.grad i =ᵐ[volume] fun x => φ.grad i (x + intVec (nearest 1 y)))
    (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (hr : 4 * X ≤ r)
    (ψ : H10Function (ellipse (shape s) y r)) (η e : Vec 2) :
    |∫ x in ellipse (shape s) y r, ψ.toFun x * vecDot η (φ.gradAt e x)| +
        |∫ x in ellipse (shape s) y r, ψ.toFun x * vecDot η (fluxError b.field s φ e x)| ≤
      16 * CI * Λ * vecLen e * (4 * X / r) ^ κ * r * vecLen η *
        (intNorm (ellipse (shape s) y r) ψ.toFun +
          r * intNormVec (ellipse (shape s) y r) ψ.grad) := by
  revert ψ
  set n := nearest 1 y with hn
  set q := shape s with hqd
  set E := ellipse q y r with hE
  intro ψ
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hq : IsShape q B := isShape_shape hs hB0 h1 h2
  have hΛ0 : 0 ≤ Λ := (sq_nonneg B).trans hBΛ
  have hX1 : 1 ≤ X := cor.one_le
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hEm : MeasurableSet E := P1.measurableSet_ellipse q y r
  have hEb : Bornology.IsBounded E := isBounded_of_isShape hq y r
  have : IsFiniteMeasure (volume.restrict E) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hEb.measure_lt_top⟩
  set E0 := ellipse q 0 (2 * r) with hE0
  have hsub : E ⊆ translateSet (intVec n) E0 := by
    rw [hE0, translateSet_ellipse]
    refine ellipse_subset_ellipse hr0.le ?_
    have := norm_inv_sub_nearest_le hq y
    rw [← hn] at this
    linarith
  -- the two functions against which the test function is integrated
  set F1 : Vec 2 → ℝ := fun x => vecDot η (φ.gradAt e x) with hF1
  set F2 : Vec 2 → ℝ := fun x => vecDot η (fluxError b.field s φ e x) with hF2
  have hdot : ∀ {v : Vec 2 → Vec 2}, MemLp v 2 (volume.restrict E) →
      MemLp (fun x => vecDot η (v x)) 2 (volume.restrict E) := by
    intro v hv
    have e1 : (fun x => vecDot η (v x)) = fun x => η 0 * v x 0 + η 1 * v x 1 := by
      funext x
      simp only [vecDot, Fin.sum_univ_two]
    rw [e1]
    exact ((hv.eval 0).const_mul _).add ((hv.eval 1).const_mul _)
  obtain ⟨hg, hgs⟩ := memLp_slope_add_gradAt hφ e hEb
  have hM1 : MemLp F1 2 (volume.restrict E) := hdot hg
  have hM2 : MemLp F2 2 (volume.restrict E) := by
    refine hdot ?_
    exact (energy_facts b hEb hEm hgs).1.sub (memLp_const (matVecMul s e))
  set K : ℝ := 8 * CI * Λ * vecLen e * (4 * X / r) ^ κ * r * vecLen η with hK
  have he0 : 0 ≤ vecLen e := Real.sqrt_nonneg _
  have hη0 : 0 ≤ vecLen η := Real.sqrt_nonneg _
  have hXr : 0 ≤ 4 * X / r := div_nonneg (by linarith) hr0.le
  have hK0 : 0 ≤ K := by
    have := Real.rpow_nonneg hXr κ
    positivity
  -- the bound for a smooth test function
  have htest : ∀ f : Vec 2 → ℝ, IsLocalTest E f →
      |∫ x in E, f x * F1 x| ≤ K * (intNorm E f + r * intNormVec E (grad f)) ∧
      |∫ x in E, f x * F2 x| ≤ K * (intNorm E f + r * intNormVec E (grad f)) := by
    intro f hf
    have hf0 : ∀ x, x ∉ E → f x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hf.tsupport_subset h)
    have hg0 : ∀ x, x ∉ E → grad f x = 0 := fun x hx => by
      funext i
      have : x ∉ tsupport f := fun h => hx (hf.tsupport_subset h)
      simp [grad, fderiv_of_notMem_tsupport ℝ this]
    set ft : Vec 2 → ℝ := fun x => f (x + intVec n) with hft
    have htst : IsLocalTest E0 ft := by
      refine ⟨hf.contDiff.comp (contDiff_id.add contDiff_const),
        hf.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (intVec n)), fun x hx => ?_⟩
      have hx' : x + intVec n ∈ tsupport f := by
        change x ∈ tsupport (f ∘ Homeomorph.addRight (intVec n)) at hx
        rwa [tsupport_comp_eq_preimage] at hx
      have h := hsub (hf.tsupport_subset hx')
      rw [Homogenization.mem_translateSet_iff_sub_mem, add_sub_cancel_right] at h
      exact h
    have hgrad : ∀ x, grad ft x = grad f (x + intVec n) := by
      intro x
      funext i
      have : fderiv ℝ ft x = fderiv ℝ f (x + intVec n) := fderiv_comp_add_right _
      simp [grad, this]
    -- the change of variables
    have hchange : ∀ G : Vec 2 → ℝ, (∀ x, x ∉ E → G x = 0) →
        ∫ x in E0, G (x + intVec n) = ∫ x in E, G x := by
      intro G hG
      rw [setIntegral_translate]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (by rw [hE0, translateSet_ellipse]; exact P1.measurableSet_ellipse _ _ _) hsub
        fun x hx => hG x hx.2
    have hn0 : intNorm E0 ft = intNorm E f := by
      unfold intNorm
      rw [hchange (fun x => f x ^ 2) fun x hx => by simp [hf0 x hx]]
    have hn1 : intNormVec E0 (grad ft) = intNormVec E (grad f) := by
      unfold intNormVec
      rw [show (fun x => vecNormSq (grad ft x)) =
          fun x => vecNormSq (grad f (x + intVec n)) from funext fun x => by rw [hgrad],
        hchange (fun x => vecNormSq (grad f x)) fun x hx => by
          simp [hg0 x hx, vecNormSq, vecDot]]
    have hstatAt : ψφ.gradAt e =ᵐ[volume] fun x => φ.gradAt e (x + intVec n) := by
      filter_upwards [hstat 0, hstat 1] with x e1 e2
      simp only [gradAt_eq_sum]
      rw [e1, e2]
    have hi1 : ∫ x in E0, ft x * vecDot η (ψφ.gradAt e x) = ∫ x in E, f x * F1 x := by
      rw [← hchange (fun x => f x * F1 x) fun x hx => by simp [hf0 x hx]]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hstatAt] with x hx
      rw [hx]
    have hi2 : ∫ x in E0, ft x *
          vecDot η (fluxError (translateCoeff n b).field s ψφ e x) = ∫ x in E, f x * F2 x := by
      rw [← hchange (fun x => f x * F2 x) fun x hx => by simp [hf0 x hx]]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hstatAt,
        ae_restrict_of_ae (translateCoeff_field_ae n b)] with x hx ha
      simp only [hF2, fluxError, hx, ha, hft]
    have hw := weak_bounds hs hB h1 h2 hBΛ hCI cor (r := 2 * r) (by linarith)
      (h10OfTest htst) η e
    change |∫ x in E0, ft x * vecDot η (ψφ.gradAt e x)| ≤
        2 * CI * Λ * vecLen e * (X / (2 * r)) ^ κ * (2 * r) * vecLen η *
          (intNorm E0 ft + 2 * r * intNormVec E0 (grad ft)) ∧
      |∫ x in E0, ft x * vecDot η (fluxError (translateCoeff n b).field s ψφ e x)| ≤
        2 * CI * Λ * vecLen e * (X / (2 * r)) ^ κ * (2 * r) * vecLen η *
          (intNorm E0 ft + 2 * r * intNormVec E0 (grad ft)) at hw
    rw [hi1, hi2, hn0, hn1] at hw
    have hN0 : 0 ≤ intNorm E f := Real.sqrt_nonneg _
    have hN1 : 0 ≤ intNormVec E (grad f) := Real.sqrt_nonneg _
    have hfin : 2 * CI * Λ * vecLen e * (X / (2 * r)) ^ κ * (2 * r) * vecLen η *
          (intNorm E f + 2 * r * intNormVec E (grad f)) ≤
        K * (intNorm E f + r * intNormVec E (grad f)) := by
      have h3 : (X / (2 * r)) ^ κ ≤ (4 * X / r) ^ κ := by
        refine Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) ?_ hκ
        rw [div_le_div_iff₀ (by linarith) hr0]
        nlinarith
      have h4 : intNorm E f + 2 * r * intNormVec E (grad f) ≤
          2 * (intNorm E f + r * intNormVec E (grad f)) := by nlinarith
      have h5 : 0 ≤ (X / (2 * r)) ^ κ :=
        Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
      have h6 : 0 ≤ (4 * X / r) ^ κ := Real.rpow_nonneg hXr _
      calc _ ≤ 2 * CI * Λ * vecLen e * (4 * X / r) ^ κ * (2 * r) * vecLen η *
            (2 * (intNorm E f + r * intNormVec E (grad f))) := by gcongr
        _ = _ := by rw [hK]; ring
    exact ⟨hw.1.trans hfin, hw.2.trans hfin⟩
  -- the limit along the approximating sequence
  have happ : ∀ k, IsLocalTest E (ψ.approx k) := fun k =>
    ⟨ψ.approx_smooth k, ψ.approx_hasCompactSupport k, ψ.approx_support_subset k⟩
  have hfk : ∀ k, MemLp (ψ.approx k) 2 (volume.restrict E) := fun k =>
    ((ψ.approx_smooth k).continuous.memLp_of_hasCompactSupport
      (ψ.approx_hasCompactSupport k)).restrict E
  have hgk : ∀ k i, MemLp (fun x => grad (ψ.approx k) x i) 2 (volume.restrict E) := fun k i =>
    (h10OfTest (happ k)).gradMemL2 i
  have hA := tendsto_of_L2 hfk ψ.memL2 hM1 ψ.tendsto_approx
  have hA' := tendsto_of_L2 hfk ψ.memL2 hM2 ψ.tendsto_approx
  have hD : ∀ i, Tendsto (fun k => ∫ x in E, grad (ψ.approx k) x i ^ 2) atTop
      (nhds (∫ x in E, ψ.grad x i ^ 2)) := fun i =>
    (tendsto_of_L2 (fun k => hgk k i) (ψ.gradMemL2 i) hM1 (ψ.tendsto_approx_grad i)).2
  have hvec : ∀ g : Vec 2 → Vec 2, (∀ i, MemLp (fun x => g x i) 2 (volume.restrict E)) →
      ∫ x in E, vecNormSq (g x) = (∫ x in E, g x 0 ^ 2) + ∫ x in E, g x 1 ^ 2 := by
    intro g hg'
    rw [← integral_add (hg' 0).integrable_sq (hg' 1).integrable_sq]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [vecNormSq, vecDot, Fin.sum_univ_two, sq]
  have hR : Tendsto (fun k => K * (intNorm E (ψ.approx k) +
      r * intNormVec E (grad (ψ.approx k)))) atTop
      (nhds (K * (intNorm E ψ.toFun + r * intNormVec E ψ.grad))) := by
    refine (hA.2.sqrt.add (Tendsto.const_mul r ?_)).const_mul K
    unfold intNormVec
    rw [hvec _ ψ.gradMemL2]
    simp only [fun k => hvec _ (hgk k)]
    exact ((hD 0).add (hD 1)).sqrt
  have h3 : |∫ x in E, ψ.toFun x * F1 x| ≤
      K * (intNorm E ψ.toFun + r * intNormVec E ψ.grad) :=
    le_of_tendsto_of_tendsto' hA.1.abs hR fun k => (htest _ (happ k)).1
  have h4 : |∫ x in E, ψ.toFun x * F2 x| ≤
      K * (intNorm E ψ.toFun + r * intNormVec E ψ.grad) :=
    le_of_tendsto_of_tendsto' hA'.1.abs hR fun k => (htest _ (happ k)).2
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  rw [hK]
  ring

/-! ## (D7) -/

/-- (D7), the energy: the energy of the correctors of `τ_n 𝐚` on `E_{2r}` bounds that of `𝐚` on
`E_r(y)`. -/
theorem energy_shifted {q : Mat 2} {L K X0 : ℝ} (hq : IsShape q L) {y : Vec 2}
    (hX : 1 ≤ X0)
    (hstat : ∀ i, ψφ.grad i =ᵐ[volume] fun x => φ.grad i (x + intVec (nearest 1 y)))
    (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (e : Vec 2)
    (hen : ∀ ϱ : ℝ, X0 ≤ ϱ → energyNorm (translateCoeff (nearest 1 y) b).field
      (ellipse q 0 ϱ) (fun x => e + ψφ.gradAt e x) ≤ K)
    (hr : 4 * X0 ≤ r) :
    pairNorm b.field (ellipse q y r) (corrPair b.field φ e) ≤ 3 * K := by
  set n := nearest 1 y with hn
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have h2r : 0 < 2 * r := by linarith
  set E := ellipse q y r with hE
  set V := ellipse q (intVec n) (2 * r) with hV
  have hEV : E ⊆ V := by
    refine ellipse_subset_ellipse hr0.le ?_
    have := norm_inv_sub_nearest_le hq y
    rw [← hn] at this
    linarith
  have hEb : Bornology.IsBounded E := isBounded_of_isShape hq y r
  have hVb : Bornology.IsBounded V := isBounded_of_isShape hq (intVec n) (2 * r)
  have hgE := (memLp_slope_add_gradAt hφ e hEb).2
  have hgV := (memLp_slope_add_gradAt hφ e hVb).2
  have h1 : pairNorm b.field E (corrPair b.field φ e) =
      √2 * energyNorm b.field E fun x => e + φ.gradAt e x :=
    (energy_facts b hEb (P1.measurableSet_ellipse _ _ _) hgE).2.2.2
  have h2 : energyNorm b.field E (fun x => e + φ.gradAt e x) ≤
      2 * energyNorm b.field V fun x => e + φ.gradAt e x := by
    refine energyNorm_le_two_mul b hEV hVb (P1.measurableSet_ellipse _ _ _) hgV
      (volume_real_ellipse_pos hq y hr0) ?_
    rw [volume_real_ellipse q _ h2r, volume_real_ellipse q y hr0]
    ring
  have h3 : energyNorm b.field V (fun x => e + φ.gradAt e x) =
      energyNorm (translateCoeff n b).field (ellipse q 0 (2 * r))
        fun x => e + ψφ.gradAt e x := by
    rw [hV, ← translateSet_ellipse, energyNorm_translate]
    refine energyNorm_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hstat 0, hstat 1] with x e1 e2
    simp only [gradAt_eq_sum]
    rw [e1, e2]
  have h4 := hen (2 * r) (by linarith)
  rw [← h3] at h4
  have h5 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [h1]
  refine (mul_le_mul h5 (h2.trans (mul_le_mul_of_nonneg_left h4 zero_le_two))
    (energyNorm_nonneg _ _ _) (by norm_num)).trans (le_of_eq ?_)
  ring

/-- (D7), sublinearity: from the ellipses about the origin to those about `y`. -/
theorem sublinear_recentre {q : Mat 2} {L : ℝ} (hq : IsShape q L) {f : Vec 2 → ℝ}
    (hf : ∀ K : Set (Vec 2), IsCompact K → MemLp f 2 (volume.restrict K))
    (h : Tendsto (fun r : ℝ => r⁻¹ * oscNorm (ellipse q 0 r) f) atTop (nhds 0))
    (y : Vec 2) :
    Tendsto (fun r : ℝ => r⁻¹ * oscNorm (ellipse q y r) f) atTop (nhds 0) := by
  set c := ‖WithLp.toLp 2 (q⁻¹ *ᵥ (y - 0))‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hshift : Tendsto (fun r : ℝ => (r + c)⁻¹ * oscNorm (ellipse q 0 (r + c)) f) atTop
      (nhds 0) := h.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hup : Tendsto (fun r : ℝ => (1 + c) ^ 2 *
      ((r + c)⁻¹ * oscNorm (ellipse q 0 (r + c)) f)) atTop (nhds 0) := by
    simpa using hshift.const_mul ((1 + c) ^ 2)
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (inv_nonneg.2 hr.le) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := one_pos.trans_le hr
    have hrc : 0 < r + c := by linarith
    set k := ((r + c) / r) ^ 2 with hk
    have hk0 : 0 < k := pow_pos (div_pos hrc hr0) 2
    have hsub : ellipse q y r ⊆ ellipse q 0 (r + c) := ellipse_subset_ellipse hr0.le le_rfl
    have hb : Bornology.IsBounded (ellipse q 0 (r + c)) := isBounded_of_isShape hq 0 (r + c)
    have hosc : oscNorm (ellipse q y r) f ≤ √k * oscNorm (ellipse q 0 (r + c)) f := by
      refine oscNorm_le_of_subset hsub (volume_ellipse_ne_top hq 0 (r + c))
        (memLp_restrict_bounded hb hf) (volume_real_ellipse_pos hq y hr0) hk0 ?_
      rw [volume_real_ellipse q _ hrc, volume_real_ellipse q y hr0, hk]
      field_simp
    have hsk : √k = (r + c) / r := Real.sqrt_sq (div_nonneg hrc.le hr0.le)
    rw [hsk] at hosc
    have h2 : (r + c) / r ≤ 1 + c := by
      rw [div_le_iff₀ hr0]
      nlinarith
    have h3 : 0 ≤ oscNorm (ellipse q 0 (r + c)) f := Real.sqrt_nonneg _
    calc r⁻¹ * oscNorm (ellipse q y r) f
        ≤ r⁻¹ * ((r + c) / r * oscNorm (ellipse q 0 (r + c)) f) :=
          mul_le_mul_of_nonneg_left hosc (inv_nonneg.2 hr0.le)
      _ = ((r + c) / r) ^ 2 * ((r + c)⁻¹ * oscNorm (ellipse q 0 (r + c)) f) := by
          field_simp
      _ ≤ (1 + c) ^ 2 * ((r + c)⁻¹ * oscNorm (ellipse q 0 (r + c)) f) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (inv_nonneg.2 hrc.le) h3)
          exact pow_le_pow_left₀ (div_nonneg hrc.le hr0.le) h2 2

/-! ## (D8) -/

/-- (D8): (d) of `p:input` for `τ_n 𝐚` in `E_{ϱ/2}`. -/
theorem regularity_shifted {L X0 ϱ : ℝ} {y : Vec 2} (hq : IsShape (shape s) L) (hs : s.PosDef)
    (cor : IsCorrector κ CI s X0 ψφ (translateCoeff (nearest 1 y) b)) (hCI : 0 ≤ CI)
    (hstat : ∀ i, ψφ.grad i =ᵐ[volume] fun x => φ.grad i (x + intVec (nearest 1 y)))
    (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (hϱ : 4 * (4 * X0) ≤ ϱ)
    (w : H1Function (ellipse (shape s) y ϱ))
    (hw : IsWeakSol b.field (ellipse (shape s) y ϱ) w.grad) :
    ∃ ξ : Vec 2, ∀ r : ℝ, 4 * X0 ≤ r → r ≤ ϱ / 4 →
      energyNorm b.field (ellipse (shape s) y r) (fun x => w.grad x - ξ - φ.gradAt ξ x) ≤
        16 * CI * (r / ϱ) ^ (99 / 100 : ℝ) *
          energyNorm b.field (ellipse (shape s) y ϱ) w.grad := by
  revert w hw
  set n := nearest 1 y with hn
  set q := shape s with hqd
  set V := ellipse q (intVec n) (ϱ / 2) with hV
  set U := ellipse q y ϱ with hU
  intro w hw
  have hX1 : 1 ≤ X0 := cor.one_le
  have hϱ0 : 0 < ϱ := by linarith
  have hϱ2 : 0 < ϱ / 2 := by linarith
  have hdist := norm_inv_sub_nearest_le hq y
  rw [← hn] at hdist
  have hVU : V ⊆ U := by
    refine ellipse_subset_ellipse hϱ2.le ?_
    have e : q⁻¹ *ᵥ (intVec n - y) = -(q⁻¹ *ᵥ (y - intVec n)) := by
      rw [← mulVec_neg, neg_sub]
    rw [e, WithLp.toLp_neg, norm_neg]
    linarith
  have htr : translateSet (intVec n) (ellipse q 0 (ϱ / 2)) = V := translateSet_ellipse _ _ _
  have hVo : IsOpen (translateSet (intVec n) (ellipse q 0 (ϱ / 2))) := by
    rw [htr]
    exact P1.isOpen_ellipse _ _ _
  have hsubU : translateSet (intVec n) (ellipse q 0 (ϱ / 2)) ⊆ U := htr ▸ hVU
  set wt := shiftH1 (intVec n) w hVo hsubU with hwt
  have hsol : IsWeakSol (translateCoeff n b).field (ellipse q 0 (ϱ / 2)) wt.grad := by
    rw [hwt, shiftH1_grad, translateCoeff_eq_shiftCoeff]
    exact P2.isWeakSol_shift (P3.isWeakSol_mono hw hsubU)
  have hsym : symmPart s = s := P1.symmPart_eq_of_posDef hs
  have hreg := cor.regularity (ϱ / 2) (by linarith)
  rw [hsym] at hreg
  obtain ⟨ξ, hξ⟩ := hreg wt hsol
  refine ⟨ξ, fun r hr hr' => ?_⟩
  have hr0 : 0 < r := by linarith
  have h2r : 0 < 2 * r := by linarith
  set E := ellipse q y r with hE
  set W := ellipse q (intVec n) (2 * r) with hW
  have hEW : E ⊆ W := ellipse_subset_ellipse hr0.le (by linarith)
  have hWV : W ⊆ V := ellipse_subset_ellipse h2r.le (by
    rw [sub_self, mulVec_zero, WithLp.toLp_zero, norm_zero, add_zero]
    linarith)
  have hWb : Bornology.IsBounded W := isBounded_of_isShape hq (intVec n) (2 * r)
  have hVb : Bornology.IsBounded V := isBounded_of_isShape hq (intVec n) (ϱ / 2)
  have hUb : Bornology.IsBounded U := isBounded_of_isShape hq y ϱ
  have hwU : MemLp w.grad 2 (volume.restrict U) := w.memLp_grad
  set g : Vec 2 → Vec 2 := fun x => w.grad x - ξ - φ.gradAt ξ x with hg
  have hgW : MemLp g 2 (volume.restrict W) := by
    have : IsFiniteMeasure (volume.restrict W) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hWb.measure_lt_top⟩
    exact ((hwU.mono_measure (Measure.restrict_mono (hWV.trans hVU) le_rfl)).sub
      (memLp_const ξ)).sub (memLp_slope_add_gradAt hφ ξ hWb).1
  have h1 : energyNorm b.field E g ≤ 2 * energyNorm b.field W g := by
    refine energyNorm_le_two_mul b hEW hWb (P1.measurableSet_ellipse _ _ _) hgW
      (volume_real_ellipse_pos hq y hr0) ?_
    rw [volume_real_ellipse q _ h2r, volume_real_ellipse q y hr0]
    ring
  have h2 : energyNorm b.field W g =
      energyNorm (translateCoeff n b).field (ellipse q 0 (2 * r))
        fun x => wt.grad x - ξ - ψφ.gradAt ξ x := by
    rw [hW, ← translateSet_ellipse, energyNorm_translate]
    refine energyNorm_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hstat 0, hstat 1] with x e1 e2
    simp only [hg, hwt, shiftH1_grad, gradAt_eq_sum]
    rw [e1, e2]
  have h3 := hξ (2 * r) (by linarith) (by linarith)
  have h4 : energyNorm (translateCoeff n b).field (ellipse q 0 (ϱ / 2)) wt.grad =
      energyNorm b.field V w.grad := by
    rw [hwt, shiftH1_grad, hV, ← translateSet_ellipse q (intVec n), energyNorm_translate]
  have h5 : energyNorm b.field V w.grad ≤ 2 * energyNorm b.field U w.grad := by
    refine energyNorm_le_two_mul b hVU hUb (P1.measurableSet_ellipse _ _ _) hwU
      (volume_real_ellipse_pos hq _ hϱ2) ?_
    rw [volume_real_ellipse q _ hϱ0, volume_real_ellipse q _ hϱ2]
    ring
  have h6 : (2 * r / (ϱ / 2)) ^ (99 / 100 : ℝ) ≤ 4 * (r / ϱ) ^ (99 / 100 : ℝ) := by
    have e : 2 * r / (ϱ / 2) = 4 * (r / ϱ) := by
      field_simp
      ring
    rw [e, Real.mul_rpow (by norm_num) (div_nonneg hr0.le hϱ0.le)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_nonneg hr0.le hϱ0.le) _)
    conv_rhs => rw [← Real.rpow_one 4]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h7 : 0 ≤ (r / ϱ) ^ (99 / 100 : ℝ) := Real.rpow_nonneg (div_nonneg hr0.le hϱ0.le) _
  calc energyNorm b.field E g ≤ 2 * energyNorm b.field W g := h1
    _ ≤ 2 * (CI * (2 * r / (ϱ / 2)) ^ (99 / 100 : ℝ) *
          energyNorm b.field V w.grad) := by
        rw [h2, ← h4]
        exact mul_le_mul_of_nonneg_left h3 zero_le_two
    _ ≤ 2 * (CI * (4 * (r / ϱ) ^ (99 / 100 : ℝ)) * (2 * energyNorm b.field U w.grad)) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        exact mul_le_mul (mul_le_mul_of_nonneg_left h6 hCI) h5 (energyNorm_nonneg _ _ _)
          (mul_nonneg hCI (mul_nonneg (by norm_num) h7))
    _ = _ := by ring

end HDHC.Plane.P6
