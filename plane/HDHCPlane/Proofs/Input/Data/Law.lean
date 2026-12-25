import HDHC.Defs.SanityField
import HDHCPlane.Proofs.Input.Data.Sample
import HDHCPlane.Statements.Input.CorrectorEnergy
import HDHCPlane.Statements.Kernel.StreamFunction

/-!
# The predicates of `p:data` from those of `p:input`

`homData` is the data of `p:data` for one field: `𝒳 = 4 𝒳₀`, `H = 3 max(1, 𝓢)`, the event of
`p:input` intersected with an event `G` on which the cubes are good, the correctors of `p:input` and
their stream functions. `isHomSample_of` proves (D2), (D4)-(D8) for one sample and
`isHomLaw_homData` proves (D1)-(D8). Used by the proof of `HDHC.Plane.Data.Stmt`.
-/

open MeasureTheory Matrix Filter
open scoped ENNReal

namespace HDHC.Plane.P6

/-! ## Stream functions of the flux errors -/

/-- `σ` is a stream function of the flux errors: `σ_e ∈ H¹_loc` and `W_e = R ∇σ_e`. -/
def IsStream (a : CoeffSpace 2) (sbar : Mat 2) (φ σ : Potential) : Prop :=
  (∀ i, IsH1Loc Set.univ (σ.val i) (σ.grad i)) ∧
    ∀ e : Vec 2, fluxError a.field sbar φ e =ᵐ[volume] fun x => matVecMul rot (σ.gradAt e x)

open scoped Classical in
/-- A stream function, chosen where there is one. -/
noncomputable def streamOf (sbar : Mat 2) (φ : CoeffSpace 2 → Potential) (a : CoeffSpace 2) :
    Potential :=
  if h : ∃ σ, IsStream a sbar (φ a) σ then h.choose else ⟨0, 0⟩

theorem isStream_streamOf {sbar : Mat 2} {φ : CoeffSpace 2 → Potential} {a : CoeffSpace 2}
    (h : ∃ σ, IsStream a sbar (φ a) σ) : IsStream a sbar (φ a) (streamOf sbar φ a) := by
  rw [streamOf, dite_eq_left h]
  exact h.choose_spec

/-- The flux of a corrector minus `s̄ e` is divergence free, hence has stream functions. -/
theorem exists_isStream (hS : StreamFunction.Stmt) {a : CoeffSpace 2} {sbar : Mat 2}
    {φ : Potential} (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i))
    (heq : ∀ e : Vec 2, IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x) :
    ∃ σ, IsStream a sbar φ σ := by
  have key : ∀ e : Vec 2, ∃ (σ : Vec 2 → ℝ) (dσ : Vec 2 → Vec 2), IsH1Loc Set.univ σ dσ ∧
      fluxError a.field sbar φ e =ᵐ[volume] fun x => matVecMul rot (dσ x) := by
    intro e
    have hflux : ∀ K : Set (Vec 2), IsCompact K →
        MemLp (fun x => matVecMul (a.field x) (e + φ.gradAt e x)) 2 (volume.restrict K) :=
      fun K hK => (energy_facts a hK.isBounded hK.measurableSet
        (memLp_slope_add_gradAt hφ e hK.isBounded).2).1
    have hconst : ∀ K : Set (Vec 2), IsCompact K →
        MemLp (fun _ : Vec 2 => matVecMul sbar e) 2 (volume.restrict K) := by
      intro K hK
      have : IsFiniteMeasure (volume.restrict K) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
      exact memLp_const _
    refine hS (fluxError a.field sbar φ e) (fun K hK => (hflux K hK).sub (hconst K hK))
      fun f hf => ?_
    set K := tsupport f with hKf
    have hK : IsCompact K := hf.hasCompactSupport.isCompact
    have hgrad0 : ∀ x, x ∉ K → grad f x = 0 := fun x hx => by
      funext i
      simp [grad, fderiv_of_notMem_tsupport ℝ hx]
    have hgradL : ∀ i, MemLp (fun x => grad f x i) 2 (volume.restrict K) := fun i =>
      (((hf.contDiff.continuous_fderiv (by simp)).clm_apply
        continuous_const).memLp_of_hasCompactSupport
        (hf.hasCompactSupport.fderiv_apply ℝ (Pi.single i 1))).restrict K
    have hint : ∀ {F : Vec 2 → Vec 2}, MemLp F 2 (volume.restrict K) →
        Integrable (fun x => vecDot (F x) (grad f x)) (volume.restrict K) := fun hF =>
      integrable_finsetSum _ fun i _ => (hF.eval i).integrable_mul (hgradL i)
    have hsupp : ∀ F : Vec 2 → Vec 2,
        ∫ x, vecDot (F x) (grad f x) = ∫ x in K, vecDot (F x) (grad f x) := fun F => by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      simp [hgrad0 x hx, vecDot]
    have h1 : ∫ x in K, vecDot (matVecMul (a.field x) (e + φ.gradAt e x)) (grad f x) = 0 := by
      rw [← hsupp]
      have := heq e f hf
      rwa [Measure.restrict_univ] at this
    have h2 : ∫ x in K, vecDot (matVecMul sbar e) (grad f x) = 0 := by
      rw [← hsupp]
      have hd : ∀ i : Fin 2, Integrable (fun x => grad f x i) volume := fun i =>
        ((hf.contDiff.continuous_fderiv (by simp)).clm_apply
          continuous_const).integrable_of_hasCompactSupport
          (hf.hasCompactSupport.fderiv_apply ℝ (Pi.single i 1))
      have h0 : ∀ i : Fin 2, ∫ x, grad f x i = 0 := fun i => by
        have hf' : Integrable f volume :=
          hf.contDiff.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport
        have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
          (f := f) (g := fun _ : Vec 2 => (1 : ℝ)) (v := Pi.single i 1)
          (by simp only [mul_one]; exact hd i)
          (by simp) (by simpa only [mul_one] using hf')
          (fun x _ => hf.contDiff.differentiable (by simp) x)
          (fun x _ => differentiableAt_const _)
        simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, mul_zero,
          integral_zero, mul_one] at h
        change ∫ x, (fderiv ℝ f x) (Pi.single i 1) = 0
        linarith
      simp only [vecDot]
      rw [integral_finsetSum _ fun i _ => (hd i).const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_const_mul, h0 i, mul_zero]
    have h3 : ∀ x, vecDot (fluxError a.field sbar φ e x) (grad f x) =
        vecDot (matVecMul (a.field x) (e + φ.gradAt e x)) (grad f x) -
          vecDot (matVecMul sbar e) (grad f x) := fun x => by
      simp only [fluxError, vecDot_eq_dotProduct, sub_dotProduct]
    rw [hsupp]
    simp only [h3]
    rw [integral_sub (hint (hflux K hK)) (hint (hconst K hK)), h1, h2, sub_zero]
  obtain ⟨σ0, d0, h0, e0⟩ := key (Pi.single 0 1)
  obtain ⟨σ1, d1, h1, e1⟩ := key (Pi.single 1 1)
  refine ⟨⟨![σ0, σ1], ![d0, d1]⟩, fun i => ?_, fun e => ?_⟩
  · fin_cases i
    · exact h0
    · exact h1
  have hb : ∀ j : Fin 2, φ.gradAt (Pi.single j 1) = φ.grad j := by
    intro j
    funext x
    rw [gradAt_eq_sum]
    fin_cases j <;> simp
  filter_upwards [e0, e1] with x h0x h1x
  have hW : fluxError a.field sbar φ e x =
      e 0 • fluxError a.field sbar φ (Pi.single 0 1) x +
        e 1 • fluxError a.field sbar φ (Pi.single 1 1) x := by
    have he : e = e 0 • Pi.single 0 1 + e 1 • Pi.single 1 1 := by
      funext k
      fin_cases k <;> simp
    have hg : φ.gradAt e x = e 0 • φ.grad 0 x + e 1 • φ.grad 1 x := by
      rw [gradAt_eq_sum]
    have hsum : e + φ.gradAt e x =
        e 0 • (Pi.single 0 1 + φ.grad 0 x) + e 1 • (Pi.single 1 1 + φ.grad 1 x) := by
      rw [hg]
      conv_lhs => arg 1; rw [he]
      module
    simp only [fluxError, hb]
    rw [hsum]
    conv_lhs => arg 2; arg 2; rw [he]
    simp only [matVecMul_eq_mulVec, mulVec_add, mulVec_smul]
    module
  rw [hW, h0x, h1x, gradAt_eq_sum]
  simp only [matVecMul_eq_mulVec, mulVec_add, mulVec_smul, cons_val_zero, cons_val_one]

/-! ## One sample -/

theorem isGood_mono {γ Λ Λ' : ℝ} {Q : Cube 2} {a : CoeffSpace 2} (h : IsGood γ Λ Q a)
    (hΛ : Λ ≤ Λ') : IsGood γ Λ' Q a := by
  obtain ⟨i, hi⟩ := h.side_eq
  refine ⟨⟨i, hi⟩, h.one_le.trans hΛ, fun Q' hQ' b => (h.bound Q' hQ' b).trans ?_⟩
  have h0 : 0 < Q.side := by rw [hi]; positivity
  have h1 : 0 ≤ (Q.side / Q'.side) ^ γ :=
    Real.rpow_nonneg (div_nonneg h0.le (hQ'.side_pos h0).le) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ h1)
    (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))

/-- (D2): the bounds of the homogenized matrix. -/
theorem isHomMatrix_of {s : Mat 2} {B Λ : ℝ} (hs : s.PosDef) (hB : 1 ≤ B) (h1 : opNorm s ≤ B)
    (h2 : opNorm s⁻¹ ≤ B) (hBΛ : B ≤ Λ) : IsHomMatrix Λ s := by
  have hB0 : 0 < B := one_pos.trans_le hB
  have hΛ1 : 1 ≤ Λ := hB.trans hBΛ
  refine ⟨hΛ1, ?_, fun x => ?_, fun x => ?_,
    isShape_mono (isShape_shape hs hB0.le h1 h2) hBΛ⟩
  · have := hs.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  · have h3 := vecDot_self_le_of_le_opNorm hs.inv.posSemidef h2 (matVecMul (psdSqrt s) x)
    rw [← vecNormSq_psdSqrt_inv hs, vecNormSq_psdSqrt hs] at h3
    have h4 : matVecMul (psdSqrt s)⁻¹ (matVecMul (psdSqrt s) x) = x := by
      simp only [matVecMul_eq_mulVec]
      rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_psdSqrt hs), one_mulVec]
    rw [h4] at h3
    have h5 : 0 ≤ vecDot x (matVecMul s x) := by
      rw [← vecNormSq_psdSqrt hs]; exact vecNormSq_nonneg _
    rw [inv_mul_le_iff₀ (one_pos.trans_le hΛ1)]
    exact h3.trans (mul_le_mul_of_nonneg_right hBΛ h5)
  · exact (vecDot_self_le_of_le_opNorm hs.posSemidef h1 x).trans
      (mul_le_mul_of_nonneg_right hBΛ (vecNormSq_nonneg x))

/-- A cube `n + Q_{3^i}` of side `T ∈ [8 Λ r, 24 Λ r)` contains `E_{2r}(y)`, (D4). -/
theorem exists_admissible_cube {q : Mat 2} {Λ r : ℝ} (hq : IsShape q Λ) (hΛ : 1 ≤ Λ)
    (hr : 1 ≤ r) (y : Vec 2) :
    ∃ i : ℕ, 8 * Λ * r ≤ (3 : ℝ) ^ i ∧ (3 : ℝ) ^ i < 24 * Λ * r ∧
      ellipse q y (2 * r) ⊆ (latticeCube (nearest 1 y) i).toSet := by
  have hΛr : 1 ≤ Λ * r := one_le_mul_of_one_le_of_one_le hΛ hr
  have hex : ∃ i : ℕ, 8 * Λ * r ≤ (3 : ℝ) ^ i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (8 * Λ * r) (by norm_num : (1 : ℝ) < 3)
    exact ⟨i, hi.le⟩
  classical
  set i := Nat.find hex with hi
  have h1 : 8 * Λ * r ≤ (3 : ℝ) ^ i := Nat.find_spec hex
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at h1
    linarith
  have h2 : (3 : ℝ) ^ i < 24 * Λ * r := by
    have h3 := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi0) one_pos)
    rw [← hi, not_le] at h3
    have h4 : (3 : ℝ) ^ i = 3 ^ (i - 1) * 3 := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
    rw [h4]
    linarith
  refine ⟨i, h1, h2, fun x hx j => ?_⟩
  have h3 := P3.abs_sub_le_of_mem_ellipse hq (zero_le_one.trans hΛ) (by linarith) hx j
  have h4 := abs_sub_nearest_le y j
  have h5 : |x j - intVec (nearest 1 y) j| < (3 : ℝ) ^ i / 2 := by
    have := abs_sub_le (x j) (y j) (intVec (nearest 1 y) j)
    linarith
  have h6 := abs_lt.1 h5
  simp only [latticeCube, zpow_natCast]
  exact ⟨by linarith [h6.1], by linarith [h6.2]⟩

/-- (D2), (D4)-(D8) for the sample `b`. The radius `X n` and the correctors `ψ n` are those of
`p:input` for `τ_n b`. -/
theorem isHomSample_of {c : Consts} {s : Mat 2} {B Λ κ CI CE : ℝ} {mE : ℕ} {b : CoeffSpace 2}
    {X H : (Fin 2 → ℤ) → ℝ} {ψ : (Fin 2 → ℤ) → Potential} {φ σ : Potential}
    (hs : s.PosDef) (hB : 1 ≤ B) (h1 : opNorm s ≤ B) (h2 : opNorm s⁻¹ ≤ B) (hBΛ : B ^ 2 ≤ Λ)
    (hκ : 0 ≤ κ) (hcκ : c.κ = κ) (hCI : 1 ≤ CI) (hCE : 1 ≤ CE) (hm : mE + 1 ≤ c.m)
    (hC1 : 16 * CI ≤ c.C) (hC2 : 3 * CE * (2 * CI) ^ mE ≤ c.C)
    (hEn : ∀ (κ Λ X : ℝ) (q : Mat 2) (a : CoeffSpace 2) (φ : Potential), 0 < κ → 1 ≤ Λ →
      1 ≤ X → IsShape q Λ →
      (∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) →
      (∀ e : Vec 2, IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x) →
      (∀ e : Vec 2, Tendsto (fun r : ℝ => r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse q 0 r) (φ.valAt e))
        atTop (nhds 0)) →
      (∀ i : ℤ, X ≤ (3 : ℝ) ^ i → IsGood c.γ Λ (latticeCube 0 i) a) →
      (∀ r : ℝ, X ≤ r → ∀ (ψ : H10Function (ellipse q 0 r)) (η e : Vec 2),
        |∫ x in ellipse q 0 r, ψ.toFun x * vecDot η (φ.gradAt e x)| ≤
          Λ * vecLen e * (X / r) ^ κ * r * vecLen η *
            (intNorm (ellipse q 0 r) ψ.toFun + r * intNormVec (ellipse q 0 r) ψ.grad)) →
        ∀ e : Vec 2,
          (∀ r : ℝ, X ≤ r →
            energyNorm a.field (ellipse q 0 r) (fun x => e + φ.gradAt e x) ≤
              CE * Λ ^ mE * vecLen e) ∧
          Tendsto (fun r : ℝ => r⁻¹ * oscNorm (ellipse q 0 r) (φ.valAt e)) atTop (nhds 0))
    (hκ0 : 0 < κ)
    (hcor : ∀ n, IsCorrector κ CI s (X n) (ψ n) (translateCoeff n b))
    (hcor0 : IsCorrector κ CI s (X 0) φ b)
    (hstat : ∀ n i, (ψ n).grad i =ᵐ[volume] fun x => φ.grad i (x + intVec n))
    (hgood : ∀ (n : Fin 2 → ℤ) (i : ℤ), X n ≤ (3 : ℝ) ^ i → IsGood c.γ Λ (latticeCube n i) b)
    (hgood0 : ∀ (n : Fin 2 → ℤ) (i : ℤ), X n ≤ (3 : ℝ) ^ i →
      IsGood c.γ Λ (latticeCube 0 i) (translateCoeff n b))
    (hH : ∀ n, 1 ≤ H n) (hcell : ∀ n, IsGood c.γ (Λ * H n) (unitCell n) b)
    (hσ : IsStream b s φ σ) :
    IsHomSample c Λ s b φ σ (fun n => 4 * X n) H := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hΛ1 : 1 ≤ Λ := hB.trans (hBB.trans hBΛ)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hCI0 : 0 ≤ CI := zero_le_one.trans hCI
  have hCE0 : 0 ≤ CE := zero_le_one.trans hCE
  have hM : IsHomMatrix Λ s := isHomMatrix_of hs hB h1 h2 (hBB.trans hBΛ)
  have hq : IsShape (shape s) Λ := hM.isShape
  have hsym : symmPart s = s := P1.symmPart_eq_of_posDef hs
  have hX1 : ∀ n, 1 ≤ X n := fun n => (hcor n).one_le
  have hΛm : Λ ≤ Λ ^ c.m := le_self_pow₀ hΛ1 (by omega)
  have hC0 : 0 ≤ c.C := le_trans (by positivity) hC1
  -- Lemma `l:energy` for `τ_n b`
  set Λ' := 2 * CI * Λ with hΛ'
  have hΛΛ' : Λ ≤ Λ' := le_mul_of_one_le_left hΛ0 (by linarith)
  have henergy : ∀ (n : Fin 2 → ℤ) (e : Vec 2),
      (∀ r : ℝ, X n ≤ r → energyNorm (translateCoeff n b).field (ellipse (shape s) 0 r)
        (fun x => e + (ψ n).gradAt e x) ≤ CE * Λ' ^ mE * vecLen e) ∧
      Tendsto (fun r : ℝ => r⁻¹ * oscNorm (ellipse (shape s) 0 r) ((ψ n).valAt e)) atTop
        (nhds 0) := by
    intro n
    have hg := (hcor n).growth
    rw [hsym] at hg
    refine hEn κ Λ' (X n) (shape s) (translateCoeff n b) (ψ n) hκ0 (hΛ1.trans hΛΛ') (hX1 n)
      (isShape_mono hq hΛΛ') (hcor n).isH1Loc (hcor n).equation hg
      (fun i hi => isGood_mono (hgood0 n i hi) hΛΛ') fun r hr φt η e => ?_
    exact (weak_bounds hs hB h1 h2 hBΛ hCI0 (hcor n) hr φt η e).1
  refine
    { isHomMatrix := hM
      one_le_X := fun n => by linarith [hX1 n]
      one_le_H := hH
      cell_good := hcell
      cube_good := fun n i hi => hgood n i (le_trans (by linarith [hX1 n]) hi)
      admissible := fun y r hr => ?_
      isH1Loc := hcor0.isH1Loc
      equation := hcor0.equation
      stream_isH1Loc := hσ.1
      stream := hσ.2
      weak := fun y r hr φt η e => ?_
      energy := fun y r hr e => ?_
      sublinear := fun y e => ?_
      regularity := fun y ϱ hϱ w hw => ?_ }
  · set n := nearest 1 y with hn
    have hr1 : 1 ≤ r := le_trans (by linarith [hX1 n]) hr
    obtain ⟨i, hi1, hi2, hi3⟩ := exists_admissible_cube hq hΛ1 hr1 y
    refine ⟨hr1, latticeCube n i, hgood n i ?_, hi3, ?_, ?_⟩
    · have h3 : r ≤ 8 * Λ * r := le_mul_of_one_le_left (by linarith) (by linarith)
      rw [zpow_natCast]
      linarith [hX1 n]
    · simpa [latticeCube] using hi1
    · simpa [latticeCube] using hi2
  · have h := weak_shifted hs hB h1 h2 hBΛ hCI0 hκ (hcor (nearest 1 y))
      (hstat _) hcor0.isH1Loc hr φt η e
    rw [hcκ]
    refine h.trans ?_
    have h4 : 0 ≤ 4 * X (nearest 1 y) / r :=
      div_nonneg (by linarith [hX1 (nearest 1 y)]) (by linarith [hX1 (nearest 1 y)])
    have h5 : 0 ≤ (4 * X (nearest 1 y) / r) ^ κ := Real.rpow_nonneg h4 _
    have he : 0 ≤ vecLen e := Real.sqrt_nonneg _
    have hη : 0 ≤ vecLen η := Real.sqrt_nonneg _
    have hr0 : 0 ≤ r := by linarith [hX1 (nearest 1 y)]
    have hN : 0 ≤ intNorm (ellipse (shape s) y r) φt.toFun +
        r * intNormVec (ellipse (shape s) y r) φt.grad :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr0 (Real.sqrt_nonneg _))
    gcongr
  · set n := nearest 1 y with hn
    have he : 0 ≤ vecLen e := Real.sqrt_nonneg _
    have h := energy_shifted (b := b) (K := CE * Λ' ^ mE * vecLen e) hq (hX1 n)
      (hstat n) hcor0.isH1Loc e (henergy n e).1 hr
    refine h.trans ?_
    have h3 : Λ ^ mE ≤ Λ ^ c.m := pow_le_pow_right₀ hΛ1 (by omega)
    calc 3 * (CE * Λ' ^ mE * vecLen e) = 3 * CE * (2 * CI) ^ mE * Λ ^ mE * vecLen e := by
          rw [hΛ', mul_pow]; ring
      _ ≤ c.C * Λ ^ c.m * vecLen e := by gcongr
  · have h0 := (henergy 0 e).2
    have hb := translateCoeff_zero b
    -- the correctors of `τ_0 b` may be replaced by those of `b`
    have h0' : Tendsto (fun r : ℝ => r⁻¹ * oscNorm (ellipse (shape s) 0 r) (φ.valAt e)) atTop
        (nhds 0) := by
      have hg := hcor0.growth
      rw [hsym] at hg
      refine (hEn κ Λ' (X 0) (shape s) b φ hκ0 (hΛ1.trans hΛΛ') (hX1 0)
        (isShape_mono hq hΛΛ') hcor0.isH1Loc hcor0.equation hg
        (fun i hi => isGood_mono (hb ▸ hgood0 0 i hi) hΛΛ')
        (fun r hr φt η e => (weak_bounds hs hB h1 h2 hBΛ hCI0 hcor0 hr φt η e).1) e).2
    refine sublinear_recentre hq (fun K hK => ?_) h0' y
    have h3 : ∀ i, MemLp (φ.val i) 2 (volume.restrict K) := fun i =>
      (hcor0.isH1Loc i).memL2 K hK (Set.subset_univ _)
    have h4 : φ.valAt e = fun x => e 0 * φ.val 0 x + e 1 * φ.val 1 x := by
      funext x
      simp only [Potential.valAt, Fin.sum_univ_two]
    rw [h4]
    exact ((h3 0).const_mul _).add ((h3 1).const_mul _)
  · obtain ⟨ξ, hξ⟩ := regularity_shifted hq hs (hcor (nearest 1 y)) hCI0 (hstat _)
      hcor0.isH1Loc hϱ w hw
    refine ⟨ξ, fun r hr hr' => (hξ r hr hr').trans ?_⟩
    have hr0 : 0 ≤ r := by linarith [hX1 (nearest 1 y)]
    have hϱ0 : 0 ≤ ϱ := by linarith [hX1 (nearest 1 y)]
    have h3 : 0 ≤ (r / ϱ) ^ (99 / 100 : ℝ) := Real.rpow_nonneg (div_nonneg hr0 hϱ0) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 h3)
      (energyNorm_nonneg _ _ _)

/-! ## The law -/

/-- The data of `p:data` for one field. -/
noncomputable def homData (s : Mat 2) (I : InputData) (G : Set (CoeffSpace 2))
    (S : CoeffSpace 2 → ℝ) : HomData :=
  ⟨s, I.Ω ∩ G, fun a => 4 * I.X a, fun a => 3 * max 1 (S a), I.phi, streamOf s I.phi⟩

/-- (D1)-(D8) from `p:input` with a symmetric matrix `s`, and an event `G` of full measure on which
the cubes are good. -/
theorem isHomLaw_homData (hSt : StreamFunction.Stmt) {c : Consts} {s : Mat 2}
    {B Λ Pi κ CI CE : ℝ} {mE mI : ℕ} {M MI : ℝ≥0∞ → ℝ} {Q : Measure (CoeffSpace 2)}
    {I : InputData} {G : Set (CoeffSpace 2)} {S : CoeffSpace 2 → ℝ}
    (hs : s.PosDef) (hB : 1 ≤ B) (h1 : opNorm s ≤ B) (h2 : opNorm s⁻¹ ≤ B) (hBΛ : B ^ 2 ≤ Λ)
    (hPi : 0 ≤ Pi) (hPiΛ : Pi ≤ Λ)
    (hκ0 : 0 < κ) (hcκ : c.κ = κ) (hCI : 1 ≤ CI) (hCE : 1 ≤ CE) (hm : mE + 1 ≤ c.m)
    (hmI : mI ≤ c.m) (hC1 : 16 * CI ≤ c.C) (hC2 : 3 * CE * (2 * CI) ^ mE ≤ c.C)
    (hEn : ∀ (κ Λ X : ℝ) (q : Mat 2) (a : CoeffSpace 2) (φ : Potential), 0 < κ → 1 ≤ Λ →
      1 ≤ X → IsShape q Λ →
      (∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) →
      (∀ e : Vec 2, IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x) →
      (∀ e : Vec 2, Tendsto (fun r : ℝ => r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse q 0 r) (φ.valAt e))
        atTop (nhds 0)) →
      (∀ i : ℤ, X ≤ (3 : ℝ) ^ i → IsGood c.γ Λ (latticeCube 0 i) a) →
      (∀ r : ℝ, X ≤ r → ∀ (ψ : H10Function (ellipse q 0 r)) (η e : Vec 2),
        |∫ x in ellipse q 0 r, ψ.toFun x * vecDot η (φ.gradAt e x)| ≤
          Λ * vecLen e * (X / r) ^ κ * r * vecLen η *
            (intNorm (ellipse q 0 r) ψ.toFun + r * intNormVec (ellipse q 0 r) ψ.grad)) →
        ∀ e : Vec 2,
          (∀ r : ℝ, X ≤ r →
            energyNorm a.field (ellipse q 0 r) (fun x => e + φ.gradAt e x) ≤
              CE * Λ ^ mE * vecLen e) ∧
          Tendsto (fun r : ℝ => r⁻¹ * oscNorm (ellipse q 0 r) (φ.valAt e)) atTop (nhds 0))
    (hprob : IsProbabilityMeasure Q) (hstat : IsStationaryLaw Q) (hunit : IsUnitRangeLaw Q)
    (hI : IsInput κ CI mI MI Pi Q S I) (habar : I.abar = s) (hS : Measurable S)
    (hGm : MeasurableSet G) (hGae : ∀ᵐ a ∂Q, a ∈ G)
    (hGinv : ∀ n : Fin 2 → ℤ, translateCoeff n ⁻¹' G = G)
    (hgood : ∀ a ∈ G, ∀ (n : Fin 2 → ℤ) (i : ℤ), S (translateCoeff n a) ≤ (3 : ℝ) ^ i →
      IsGood c.γ Λ (latticeCube n i) a)
    (hcell : ∀ a ∈ G, ∀ n : Fin 2 → ℤ,
      IsGood c.γ (Λ * (3 * max 1 (S (translateCoeff n a)))) (unitCell n) a)
    (hMI : ∀ p : ℝ≥0∞, 4 * max (MI p) 0 ≤ M p)
    (hMH : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ →
      eLpNorm (fun a => 3 * max 1 (S a)) p Q ≤ ENNReal.ofReal (M p)) :
    IsHomLaw c M Λ Q (homData s I G S) := by
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hΛ1 : 1 ≤ Λ := hB.trans (hBB.trans hBΛ)
  refine
    { isProbabilityMeasure := hprob
      isStationary := hstat
      isUnitRange := hunit
      measurableSet := hI.measurableSet.inter hGm
      ae_mem := hI.ae_mem.and hGae
      invariant := fun n => by
        change translateCoeff n ⁻¹' (I.Ω ∩ G) = I.Ω ∩ G
        rw [Set.preimage_inter, hI.invariant, hGinv]
      measurable_X := hI.measurable_X.const_mul 4
      measurable_H := (measurable_const.max hS).const_mul 3
      moment_X := fun p hp hp' => ?_
      moment_H := fun p hp hp' => hMH p hp hp'
      grad_stationary := fun a ha n i => hI.stationary a ha.1 n i
      isHomSample := fun a ha => ?_ }
  · change eLpNorm ((4 : ℝ) • I.X) p Q ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 4)]
    refine (mul_le_mul_right (hI.moment p hp hp') _).trans ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Pi ^ mI ≤ Λ ^ c.m :=
      (pow_le_pow_left₀ hPi hPiΛ _).trans (pow_le_pow_right₀ hΛ1 hmI)
    have h4 : 0 ≤ max (MI p) 0 := le_max_right _ _
    have h5 : 0 ≤ Λ ^ c.m := pow_nonneg (zero_le_one.trans hΛ1) _
    calc 4 * (MI p * Pi ^ mI) ≤ 4 * (max (MI p) 0 * Λ ^ c.m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (le_max_left _ _) h3 (pow_nonneg hPi _) h4
      _ = 4 * max (MI p) 0 * Λ ^ c.m := by ring
      _ ≤ M p * Λ ^ c.m := mul_le_mul_of_nonneg_right (hMI p) h5
  · have hmem : ∀ n, translateCoeff n a ∈ I.Ω := fun n => by
      have h := Set.ext_iff.1 (hI.invariant n) a
      exact h.2 ha.1
    have hGmem : ∀ n, translateCoeff n a ∈ G := fun n => by
      have h := Set.ext_iff.1 (hGinv n) a
      exact h.2 ha.2
    have hcor : ∀ n, IsCorrector κ CI s (I.X (translateCoeff n a))
        (I.phi (translateCoeff n a)) (translateCoeff n a) := fun n =>
      habar ▸ hI.isCorrector _ (hmem n)
    have hcor0 : IsCorrector κ CI s (I.X (translateCoeff 0 a)) (I.phi a) a := by
      rw [translateCoeff_zero]
      exact habar ▸ hI.isCorrector a ha.1
    have hsrc : ∀ (n : Fin 2 → ℤ) (i : ℤ), I.X (translateCoeff n a) ≤ (3 : ℝ) ^ i →
        S (translateCoeff n a) ≤ (3 : ℝ) ^ i := fun n i hi => (hI.source_le _).trans hi
    refine isHomSample_of (X := fun n => I.X (translateCoeff n a))
      (ψ := fun n => I.phi (translateCoeff n a)) hs hB h1 h2 hBΛ hκ0.le hcκ hCI hCE hm hC1
      hC2 hEn hκ0 hcor hcor0 (fun n i => hI.stationary a ha.1 n i)
      (fun n i hi => hgood a ha.2 n i (hsrc n i hi)) (fun n i hi => ?_)
      (fun n => ?_) (hcell a ha.2)
      (isStream_streamOf (exists_isStream hSt (habar ▸ hI.isCorrector a ha.1).isH1Loc
        (hI.isCorrector a ha.1).equation))
    · refine hgood _ (hGmem n) 0 i ?_
      rw [translateCoeff_zero]
      exact hsrc n i hi
    · change 1 ≤ 3 * max 1 (S (translateCoeff n a))
      linarith [le_max_left 1 (S (translateCoeff n a))]

end HDHC.Plane.P6
