import HDHCPlane.Statements.Kernel.AverageBounds
import HDHCPlane.Proofs.Kernel.AverageBounds.Tests
import HDHCPlane.Proofs.Kernel.AverageStationary
import HDHCPlane.Proofs.Kernel.BumpKernel
import HDHCPlane.Proofs.Kernel.GaussMixture
import HDHCPlane.Proofs.Cube.DualEllipse

/-!
# Lemma `l:avg` (iii), (iv): proof of `AverageBounds.Stmt`

For `s ≥ 𝒳(y)` the weak bound (D6) is used at radius `2 s` with the bump `β_s`; for `s < 𝒳(y)` the
duality on an ellipse at radius `𝒳(y)`; then the mixture formula and the moments of `μ_r`.
-/

open MeasureTheory

namespace HDHC.Plane

namespace P8

variable {q : Mat 2} {Λ s : ℝ}

theorem grad_comp_sub (f : Vec 2 → ℝ) (y x : Vec 2) :
    grad (fun z => f (z - y)) x = grad f (x - y) := by
  funext i
  simp only [grad, fderiv_comp_sub]

theorem intNorm_comp_sub_le {f : Vec 2 → ℝ} (hf : Integrable fun x => f x ^ 2) (y : Vec 2)
    (U : Set (Vec 2)) : intNorm U (fun x => f (x - y)) ≤ intNorm Set.univ f := by
  refine Real.sqrt_le_sqrt ?_
  rw [Measure.restrict_univ, ← integral_sub_right_eq_self (fun x => f x ^ 2) y]
  exact setIntegral_le_integral (hf.comp_sub_right y) (ae_of_all _ fun _ => sq_nonneg _)

theorem intNormVec_comp_sub_le {f : Vec 2 → Vec 2} (hf : Integrable fun x => vecNormSq (f x))
    (y : Vec 2) (U : Set (Vec 2)) :
    intNormVec U (fun x => f (x - y)) ≤ intNormVec Set.univ f := by
  refine Real.sqrt_le_sqrt ?_
  rw [Measure.restrict_univ, ← integral_sub_right_eq_self (fun x => vecNormSq (f x)) y]
  exact setIntegral_le_integral (hf.comp_sub_right y) (ae_of_all _ fun _ => vecNormSq_nonneg _)

theorem abs_apply_le_vecLen (e : Vec 2) (i : Fin 2) : |e i| ≤ vecLen e := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs, vecNormSq, vecDot, Fin.sum_univ_two, sq]
  fin_cases i
  · exact le_add_of_nonneg_right (mul_self_nonneg _)
  · exact le_add_of_nonneg_left (mul_self_nonneg _)

theorem vecLen_single (i : Fin 2) : vecLen (Pi.single i 1 : Vec 2) = 1 := by
  have h : vecNormSq (Pi.single i 1 : Vec 2) = 1 := by
    simp [vecNormSq, vecDot, Pi.single_apply]
  rw [vecLen, h, Real.sqrt_one]

theorem vecDot_single (i : Fin 2) (v : Vec 2) : vecDot (Pi.single i 1) v = v i := by
  simp [vecDot, Pi.single_apply]

/-- The operator norm of a `2 × 2` matrix is at most the sum of the entries' absolute values. -/
theorem opNorm_le_sum_abs (A : Mat 2) : opNorm A ≤ ∑ j, ∑ i, |A j i| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun x => ?_
  have hx : ∀ i, |x i| ≤ ‖x‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have e : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ ∑ j, |v j| := by
    intro v
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 ?_
    simp only [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  refine (e _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) A x) j = ∑ i, A j i * x i := by
    rw [Matrix.ofLp_toEuclideanCLM]
    rfl
  rw [h1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)

/-- The entries of `rot * heatGrad q r σ y` are the averages of the flux. -/
theorem rot_mul_heatGrad_apply {Λ r : ℝ} {q : Mat 2} {a : CoeffSpace 2} {sbar : Mat 2}
    {φ σ : Potential} (hq : IsShape q Λ) (hσ : HasGrowth q σ)
    (hstream : ∀ e : Vec 2, fluxError a.field sbar φ e =ᵐ[volume]
      fun x => matVecMul rot (σ.gradAt e x))
    (hr : 0 < r) (y : Vec 2) (j i : Fin 2) :
    Integrable (fun s => ∫ x, bump q s (x - y) * fluxError a.field sbar φ (Pi.single i 1) x j)
        (mixLaw r) ∧
      (rot * heatGrad q r σ y) j i =
        ∫ s, (∫ x, bump q s (x - y) * fluxError a.field sbar φ (Pi.single i 1) x j)
          ∂(mixLaw r) := by
  have hflux : ∀ s : ℝ, ∫ x, bump q s (x - y) * fluxError a.field sbar φ (Pi.single i 1) x j =
      ∫ x, bump q s (x - y) * matVecMul rot (σ.grad i x) j := by
    intro s
    refine integral_congr_ae ?_
    filter_upwards [hstream (Pi.single i 1)] with x hx
    rw [hx, gradAt_single]
  simp only [hflux]
  have h0 := heatGrad_eq_integral_grad hq hσ hr y 0 i
  have h1 := heatGrad_eq_integral_grad hq hσ hr y 1 i
  fin_cases j
  · have e : ∀ s : ℝ, ∫ x, bump q s (x - y) * matVecMul rot (σ.grad i x) 0 =
        -∫ x, bump q s (x - y) * σ.grad i x 1 := by
      intro s
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [matVecMul, rot]
    simp only [Fin.zero_eta, e]
    refine ⟨h1.1.neg, ?_⟩
    rw [integral_neg, ← h1.2]
    simp [Matrix.mul_apply, rot]
  · have e : ∀ s : ℝ, ∫ x, bump q s (x - y) * matVecMul rot (σ.grad i x) 1 =
        ∫ x, bump q s (x - y) * σ.grad i x 0 := by
      intro s
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [matVecMul, rot]
    simp only [Fin.mk_one, e]
    refine ⟨h0.1, ?_⟩
    rw [← h0.2]
    simp [Matrix.mul_apply, rot]

/-- What is used of the translated bump `β_s(· - y)`. -/
private structure BumpAt (Cb : ℝ) (q : Mat 2) (y : Vec 2) (s : ℝ) (ψ : Vec 2 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 ψ
  compact : HasCompactSupport ψ
  zero : ∀ x, x ∉ ellipse q y s → ψ x = 0
  mass : ∫ x, ψ x = 1
  norm : ∀ U : Set (Vec 2), intNorm U ψ ≤ Cb * s⁻¹
  normGrad : ∀ U : Set (Vec 2), intNormVec U (grad ψ) ≤ Cb * (s ^ 2)⁻¹

private theorem exists_bumpAt :
    ∃ Cb : ℝ, 1 ≤ Cb ∧ ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ (y : Vec 2) (s : ℝ), 0 < s →
      BumpAt Cb q y s fun x => bump q s (x - y) := by
  obtain ⟨Cb, hCb1, hCb⟩ := BumpKernel.proof
  refine ⟨Cb, hCb1, fun Λ q hsh y s hs => ?_⟩
  obtain ⟨hC2, -, -, hzero, hone, hL2, hL2g, -⟩ := hCb Λ q hsh s hs
  have hC1 : ContDiff ℝ 1 (bump q s) := hC2.of_le one_le_two
  have hψzero : ∀ x, x ∉ ellipse q y s → bump q s (x - y) = 0 := by
    intro x hx
    refine hzero _ fun h' => hx ?_
    simpa [ellipse] using h'
  have hcsb : HasCompactSupport (bump q s) := by
    refine HasCompactSupport.intro
      (P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) 0 s).isCompact_closure
      fun x hx => ?_
    exact hzero x fun h' => hx (subset_closure h')
  have hsqb : Integrable fun x => bump q s x ^ 2 := by
    have h3 : HasCompactSupport fun x => bump q s x ^ 2 := HasCompactSupport.intro hcsb
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero]
    exact (hC1.continuous.pow 2).integrable_of_hasCompactSupport h3
  have hsqg : Integrable fun x => vecNormSq (grad (bump q s) x) := by
    have hcont : Continuous fun x => vecNormSq (grad (bump q s) x) := by
      have h4 := continuous_grad_of_contDiff hC1
      unfold vecNormSq vecDot
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp h4).mul ((continuous_apply i).comp h4)
    have h3 : HasCompactSupport fun x => vecNormSq (grad (bump q s) x) :=
      HasCompactSupport.intro (hasCompactSupport_grad hcsb) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx]
        simp [vecNormSq, vecDot]
    exact hcont.integrable_of_hasCompactSupport h3
  have hgψ : grad (fun x => bump q s (x - y)) = fun x => grad (bump q s) (x - y) := by
    funext x
    exact grad_comp_sub _ _ _
  have h1 : ContDiff ℝ 1 (fun x => bump q s (x - y)) :=
    ContDiff.comp (g := bump q s) (f := fun x => x - y) hC1 (contDiff_id.sub contDiff_const)
  have h2 : HasCompactSupport (fun x => bump q s (x - y)) :=
    HasCompactSupport.comp_homeomorph (f := bump q s) hcsb (Homeomorph.subRight y)
  refine ⟨h1, h2, hψzero, ?_, fun U => (intNorm_comp_sub_le hsqb y U).trans hL2, fun U => ?_⟩
  · rw [integral_sub_right_eq_self (bump q s) y]
    exact hone
  · rw [hgψ]
    exact (intNormVec_comp_sub_le hsqg y U).trans hL2g

private theorem ellipse_mono {q : Mat 2} {y : Vec 2} {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) :
    ellipse q y r ⊆ ellipse q y R := fun _ hx =>
  lt_of_lt_of_le hx (pow_le_pow_left₀ hr h 2)

private theorem BumpAt.setIntegral {Cb s R : ℝ} {q : Mat 2} {y : Vec 2} {ψ : Vec 2 → ℝ}
    (h : BumpAt Cb q y s ψ) (hs : 0 ≤ s) (hR : s ≤ R) (F : Vec 2 → ℝ) :
    ∫ x in ellipse q y R, ψ x * F x = ∫ x, ψ x * F x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [h.zero x fun h' => hx (ellipse_mono hs hR h'), zero_mul]

/-- (D6) at radius `2 s`: the case `𝒳(y) ≤ s`. -/
private theorem bump_average_large (c : Consts) (hc : c.IsValid) {Cb : ℝ}
    (hCb : ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ (y : Vec 2) (s : ℝ), 0 < s →
      BumpAt Cb q y s fun x => bump q s (x - y))
    {Λ : ℝ} {sbar : Mat 2} {a : CoeffSpace 2} {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (h : IsHomSample c Λ sbar a φ σ X H) (y : Vec 2) {s : ℝ} (e : Vec 2) (j : Fin 2)
    (hs : 0 < s) (hXs : X (nearest 1 y) ≤ s) :
    |∫ x, bump (shape sbar) s (x - y) * φ.gradAt e x j| +
      |∫ x, bump (shape sbar) s (x - y) * fluxError a.field sbar φ e x j| ≤
        6 * Cb * c.C * Λ ^ (c.m + 2) * vecLen e * (X (nearest 1 y) / s) ^ c.κ := by
  set n := nearest 1 y with hn
  obtain ⟨q, hq⟩ : ∃ q, q = shape sbar := ⟨_, rfl⟩
  rw [← hq]
  have hsh : IsShape q Λ := hq ▸ h.isHomMatrix.isShape
  have hΛ1 : 1 ≤ Λ := h.isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hX1 : 1 ≤ X n := h.one_le_X n
  have hX0 : 0 ≤ X n := zero_le_one.trans hX1
  have hlen : 0 ≤ vecLen e := Real.sqrt_nonneg _
  have hC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have hψ := hCb Λ q hsh y s hs
  set ψ : Vec 2 → ℝ := fun x => bump q s (x - y)
  set R : ℝ := 2 * s with hR
  have hsR : s < R := by linarith
  have hsub : tsupport ψ ⊆ ellipse q y R := by
    have h1 : tsupport ψ ⊆ {x | gaugeSq q (x - y) ≤ s ^ 2} := by
      refine closure_minimal (fun x hx => ?_)
        (isClosed_le ((P7.continuous_gaugeSq q).comp (continuous_id.sub continuous_const))
          continuous_const)
      by_contra hcon
      exact hx (hψ.zero x fun h' => hcon (show gaugeSq q (x - y) ≤ s ^ 2 from le_of_lt h'))
    exact h1.trans fun x hx => lt_of_le_of_lt hx (pow_lt_pow_left₀ hsR hs.le two_ne_zero)
  have hEo : IsOpen (ellipse q y R) := P1.isOpen_ellipse q y R
  have hEb : Bornology.IsBounded (ellipse q y R) :=
    P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) y R
  obtain ⟨u, hu1, hu2⟩ := exists_H10_of_contDiff_one hEo hEb hψ.smooth hψ.compact hsub
  have hweak := h.weak
  rw [← hq] at hweak
  have hD := hweak y R (hXs.trans hsR.le) u (Pi.single j 1) e
  simp only [vecDot_single, hu1, hu2, vecLen_single, mul_one] at hD
  rw [hψ.setIntegral hs.le hsR.le (fun x => φ.gradAt e x j),
    hψ.setIntegral hs.le hsR.le (fun x => fluxError a.field sbar φ e x j)] at hD
  refine hD.trans ?_
  have hXR : (X n / R) ^ c.κ ≤ (X n / s) ^ c.κ :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hX0 hs hsR.le) hc.κ_pos.le
  have hnorm : intNorm (ellipse q y R) ψ + R * intNormVec (ellipse q y R) (grad ψ) ≤
      Cb * s⁻¹ + R * (Cb * (s ^ 2)⁻¹) :=
    add_le_add (hψ.norm _) (mul_le_mul_of_nonneg_left (hψ.normGrad _) (by positivity))
  have hRn : R * (intNorm (ellipse q y R) ψ + R * intNormVec (ellipse q y R) (grad ψ)) ≤
      6 * Cb := by
    refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans (le_of_eq ?_)
    rw [hR]
    field_simp
    ring
  have h0 : 0 ≤ intNorm (ellipse q y R) ψ + R * intNormVec (ellipse q y R) (grad ψ) :=
    add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  calc c.C * Λ ^ c.m * vecLen e * (X n / R) ^ c.κ * R *
        (intNorm (ellipse q y R) ψ + R * intNormVec (ellipse q y R) (grad ψ))
      = c.C * Λ ^ c.m * vecLen e * (X n / R) ^ c.κ *
        (R * (intNorm (ellipse q y R) ψ + R * intNormVec (ellipse q y R) (grad ψ))) := by ring
    _ ≤ c.C * Λ ^ (c.m + 2) * vecLen e * (X n / s) ^ c.κ * (6 * Cb) := by
      have hp : Λ ^ c.m ≤ Λ ^ (c.m + 2) := pow_le_pow_right₀ hΛ1 (by omega)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hp hC0) hlen) hXR (by positivity) (by positivity)) hRn
        (mul_nonneg (by positivity) h0) (by positivity)
    _ = 6 * Cb * c.C * Λ ^ (c.m + 2) * vecLen e * (X n / s) ^ c.κ := by ring

/-- Duality on the ellipse of radius `𝒳(y)`: the case `s < 𝒳(y)`. -/
private theorem bump_average_small (c : Consts) (hc : c.IsValid) {CD : ℝ} (hCD0 : 0 ≤ CD)
    (hCD : ∀ (Λ : ℝ) (q : Mat 2) (a : CoeffSpace 2) (y : Vec 2) (r : ℝ), 1 ≤ Λ → IsShape q Λ →
      IsAdmissible c.γ Λ q a y r →
      ∀ w : H1Function (ellipse q y (2 * r)), IsWeakSol a.field (ellipse q y (2 * r)) w.grad →
        ∀ (ψ : H1Function (Set.univ : Set (Vec 2))) (b : BlockVec 2),
          (∀ x, x ∉ ellipse q y r → ψ.toFun x = 0) →
          |∫ x in ellipse q y r, ψ.toFun x * blockVecDot b (solPair a.field w.grad x)| ≤
            CD * Λ ^ 2 * r * pairLen b *
              (intNorm Set.univ ψ.toFun + r * intNormVec Set.univ ψ.grad) *
              pairNorm a.field (ellipse q y (2 * r)) (solPair a.field w.grad))
    {Cb : ℝ} (hCb0 : 0 ≤ Cb)
    (hCb : ∀ (Λ : ℝ) (q : Mat 2), IsShape q Λ → ∀ (y : Vec 2) (s : ℝ), 0 < s →
      BumpAt Cb q y s fun x => bump q s (x - y))
    {Λ : ℝ} {sbar : Mat 2} {a : CoeffSpace 2} {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (h : IsHomSample c Λ sbar a φ σ X H) (y : Vec 2) {s : ℝ} (e : Vec 2) (j : Fin 2)
    (hs : 0 < s) (hsX : s < X (nearest 1 y)) :
    |∫ x, bump (shape sbar) s (x - y) * φ.gradAt e x j| +
      |∫ x, bump (shape sbar) s (x - y) * fluxError a.field sbar φ e x j| ≤
        (4 * CD * Cb * c.C + 2) * Λ ^ (c.m + 2) * vecLen e * (X (nearest 1 y) / s) ^ 2 := by
  set n := nearest 1 y with hn
  obtain ⟨q, hq⟩ : ∃ q, q = shape sbar := ⟨_, rfl⟩
  rw [← hq]
  have hsh : IsShape q Λ := hq ▸ h.isHomMatrix.isShape
  have hΛ1 : 1 ≤ Λ := h.isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hX1 : 1 ≤ X n := h.one_le_X n
  have hX0 : 0 ≤ X n := zero_le_one.trans hX1
  have hlen : 0 ≤ vecLen e := Real.sqrt_nonneg _
  have hC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have hψ := hCb Λ q hsh y s hs
  set ψ : Vec 2 → ℝ := fun x => bump q s (x - y)
  set R : ℝ := X n with hR
  have hR0 : 0 < R := hs.trans hsX
  set E := ellipse q y (2 * R) with hE
  have hEb : Bornology.IsBounded E :=
    P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) y _
  have hEm : MeasurableSet E := P1.measurableSet_ellipse _ _ _
  have hsE : s ≤ 2 * R := by linarith
  have hw : IsH1Loc Set.univ (fun x => vecDot e x + φ.valAt e x)
      (fun x => e + φ.gradAt e x) := by
    have := isH1Loc_add (isH1Loc_linear e) (isH1Loc_valAt h.isH1Loc e) 1 1
    simpa only [one_mul, one_smul] using this
  set w : H1Function E := toH1 hEb hw with hwdef
  have hsol : IsWeakSol a.field E w.grad :=
    P3.isWeakSol_mono (h.equation e) (Set.subset_univ _)
  obtain ⟨Ψ, hΨf, hΨg⟩ : ∃ Ψ : H1Function (Set.univ : Set (Vec 2)),
      Ψ.toFun = ψ ∧ Ψ.grad = grad ψ :=
    ⟨h1OfContDiff hψ.smooth hψ.compact, rfl, rfl⟩
  have hΨzero : ∀ x, x ∉ ellipse q y R → Ψ.toFun x = 0 := fun x hx => by
    rw [hΨf]
    exact hψ.zero x fun h' => hx (ellipse_mono hs.le hsX.le h')
  have hZ : pairNorm a.field E (solPair a.field w.grad) ≤ c.C * Λ ^ c.m * vecLen e := by
    have hen := h.energy
    rw [← hq] at hen
    have hwg : w.grad = fun x => e + φ.gradAt e x := rfl
    rw [hwg]
    exact hen y (2 * R) (by linarith) e
  have hdual : ∀ b : BlockVec 2, pairLen b = 1 →
      |∫ x, ψ x * blockVecDot b (solPair a.field w.grad x)| ≤
        2 * CD * Cb * c.C * Λ ^ (c.m + 2) * vecLen e * (R / s) ^ 2 := by
    intro b hb
    have hadm := h.admissible
    rw [← hq] at hadm
    have h1 := hCD Λ q a y R hΛ1 hsh (hadm y R le_rfl) w hsol Ψ b hΨzero
    have e1 : ∫ x in ellipse q y R, Ψ.toFun x * blockVecDot b (solPair a.field w.grad x) =
        ∫ x, ψ x * blockVecDot b (solPair a.field w.grad x) := by
      rw [hΨf]
      exact hψ.setIntegral hs.le hsX.le _
    rw [e1, hb, mul_one] at h1
    refine h1.trans ?_
    have hnorm : intNorm Set.univ Ψ.toFun + R * intNormVec Set.univ Ψ.grad ≤
        Cb * s⁻¹ + R * (Cb * (s ^ 2)⁻¹) := by
      rw [hΨf, hΨg]
      exact add_le_add (hψ.norm _) (mul_le_mul_of_nonneg_left (hψ.normGrad _) hR0.le)
    have hRn : R * (intNorm Set.univ Ψ.toFun + R * intNormVec Set.univ Ψ.grad) ≤
        2 * Cb * (R / s) ^ 2 := by
      refine (mul_le_mul_of_nonneg_left hnorm hR0.le).trans ?_
      have h2 : 1 ≤ R / s := by
        rw [one_le_div hs]
        exact hsX.le
      have h3 : R * (Cb * s⁻¹ + R * (Cb * (s ^ 2)⁻¹)) = Cb * (R / s + (R / s) ^ 2) := by
        field_simp
      have h4 : R / s ≤ (R / s) ^ 2 := le_self_pow₀ h2 two_ne_zero
      rw [h3, show 2 * Cb * (R / s) ^ 2 = Cb * ((R / s) ^ 2 + (R / s) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) hCb0
    have h0 : 0 ≤ intNorm Set.univ Ψ.toFun + R * intNormVec Set.univ Ψ.grad :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR0.le (Real.sqrt_nonneg _))
    calc CD * Λ ^ 2 * R * (intNorm Set.univ Ψ.toFun + R * intNormVec Set.univ Ψ.grad) *
          pairNorm a.field E (solPair a.field w.grad)
        = CD * Λ ^ 2 * (R * (intNorm Set.univ Ψ.toFun + R * intNormVec Set.univ Ψ.grad)) *
          pairNorm a.field E (solPair a.field w.grad) := by ring
      _ ≤ CD * Λ ^ 2 * (2 * Cb * (R / s) ^ 2) * (c.C * Λ ^ c.m * vecLen e) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRn (by positivity)) hZ (Real.sqrt_nonneg _)
          (by positivity)
      _ = _ := by ring
  -- integrability
  set big : Cube 2 := ⟨y, 2 * Λ * (2 * R) + 1⟩ with hbig
  have hbig0 : 0 < big.side := by
    change (0 : ℝ) < 2 * Λ * (2 * R) + 1
    positivity
  have hEbig : E ⊆ big.toSet :=
    ellipse_subset_cube hsh hΛ (by positivity) fun k => by
      rw [sub_self, abs_zero]
      linarith
  have hg2 : MemLp (fun x => e + φ.gradAt e x) 2 (volume.restrict E) :=
    memLp_restrict_of_isBounded hEb fun K hK => hw.gradMemL2 K hK (Set.subset_univ _)
  obtain ⟨hflux, -, -⟩ := P3.energy_of_subset_cube a big hbig0 hEm hEbig hg2
  have hψE : MemLp ψ 2 (volume.restrict E) :=
    (hψ.smooth.continuous.memLp_of_hasCompactSupport hψ.compact).restrict E
  have hprod : ∀ F : Vec 2 → ℝ, MemLp F 2 (volume.restrict E) →
      Integrable fun x => ψ x * F x := by
    intro F hF
    have h1 : IntegrableOn (fun x => ψ x * F x) E := hψE.integrable_mul hF
    refine h1.integrable_of_forall_notMem_eq_zero fun x hx => ?_
    rw [hψ.zero x fun h' => hx (ellipse_mono hs.le hsE h'), zero_mul]
  have hψint : Integrable ψ := hψ.smooth.continuous.integrable_of_hasCompactSupport hψ.compact
  have hψ1 : ∫ x, ψ x = 1 := hψ.mass
  have hsplit : ∀ (F G : Vec 2 → ℝ) (d : ℝ), Integrable (fun x => ψ x * G x) →
      (∀ᵐ x ∂volume, F x = G x - d) → ∫ x, ψ x * F x = (∫ x, ψ x * G x) - d := by
    intro F G d hG hFG
    have h1 : ∫ x, ψ x * F x = ∫ x, (ψ x * G x - ψ x * d) := by
      refine integral_congr_ae ?_
      filter_upwards [hFG] with x hx
      rw [hx, mul_sub]
    rw [h1, integral_sub hG (hψint.mul_const d), integral_mul_const, hψ1, one_mul]
  have hsq2 : 1 ≤ (R / s) ^ 2 := by
    refine one_le_pow₀ ?_
    rw [one_le_div hs]
    exact hsX.le
  have hpl : ∀ (b : BlockVec 2), pairLen b = 1 → ∀ (F G : Vec 2 → ℝ) (d : ℝ),
      (∀ x, G x = blockVecDot b (solPair a.field w.grad x)) →
      MemLp G 2 (volume.restrict E) → (∀ᵐ x ∂volume, F x = G x - d) →
      |d| ≤ Λ * vecLen e →
      |∫ x, ψ x * F x| ≤
        (2 * CD * Cb * c.C + 1) * Λ ^ (c.m + 2) * vecLen e * (R / s) ^ 2 := by
    intro b hb F G d hG hGm hFG hd
    rw [hsplit F G d (hprod G hGm) hFG]
    refine (abs_sub _ _).trans ?_
    have h1 := hdual b hb
    simp only [← hG] at h1
    have h2 : |d| ≤ 1 * Λ ^ (c.m + 2) * vecLen e * (R / s) ^ 2 := by
      refine hd.trans ?_
      rw [one_mul]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hsq2)
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hΛ1 (by omega)) hlen
    refine (add_le_add h1 h2).trans (le_of_eq (by ring))
  have hlen1 : pairLen ((Pi.single j 1, 0) : BlockVec 2) = 1 ∧
      pairLen ((0, Pi.single j 1) : BlockVec 2) = 1 := by
    constructor <;> simp [pairLen, vecNormSq, vecDot, Pi.single_apply]
  have hφj : |∫ x, ψ x * φ.gradAt e x j| ≤
      (2 * CD * Cb * c.C + 1) * Λ ^ (c.m + 2) * vecLen e * (R / s) ^ 2 := by
    refine hpl _ hlen1.1 (fun x => φ.gradAt e x j) (fun x => (e + φ.gradAt e x) j) (e j)
      (fun x => ?_) (hg2.eval j) (ae_of_all _ fun x => ?_) ?_
    · simp [blockVecDot, solPair, hwdef, toH1, vecDot, Pi.single_apply]
    · simp
    · exact (abs_apply_le_vecLen e j).trans (le_mul_of_one_le_left hlen hΛ1)
  have hfj : |∫ x, ψ x * fluxError a.field sbar φ e x j| ≤
      (2 * CD * Cb * c.C + 1) * Λ ^ (c.m + 2) * vecLen e * (R / s) ^ 2 := by
    refine hpl _ hlen1.2 (fun x => fluxError a.field sbar φ e x j)
      (fun x => matVecMul (a.field x) (e + φ.gradAt e x) j) (matVecMul sbar e j)
      (fun x => ?_) (hflux.eval j) (ae_of_all _ fun x => ?_) ?_
    · simp [blockVecDot, solPair, hwdef, toH1, vecDot, Pi.single_apply]
    · simp [fluxError]
    · refine (abs_apply_le_vecLen _ j).trans ?_
      rw [vecLen, vecLen, ← Real.sqrt_sq hΛ, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (vecNormSq_matVecMul_le_of_isHomMatrix h.isHomMatrix e)
  refine (add_le_add hφj hfj).trans ?_
  exact le_of_eq (by ring)

/-- The bounds of `l:avg` (iii) at one scale, with constants that depend on `γ` only. -/
private theorem bump_average_le (c : Consts) (hc : c.IsValid) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (Λ : ℝ) (sbar : Mat 2) (a : CoeffSpace 2) (φ σ : Potential) (X H : (Fin 2 → ℤ) → ℝ),
        IsHomSample c Λ sbar a φ σ X H → ∀ (y : Vec 2) (s : ℝ) (e : Vec 2) (j : Fin 2), 0 < s →
          (X (nearest 1 y) ≤ s →
            |∫ x, bump (shape sbar) s (x - y) * φ.gradAt e x j| +
              |∫ x, bump (shape sbar) s (x - y) * fluxError a.field sbar φ e x j| ≤
                K * Λ ^ (c.m + 2) * vecLen e * (X (nearest 1 y) / s) ^ c.κ) ∧
          (s < X (nearest 1 y) →
            |∫ x, bump (shape sbar) s (x - y) * φ.gradAt e x j| +
              |∫ x, bump (shape sbar) s (x - y) * fluxError a.field sbar φ e x j| ≤
                K * Λ ^ (c.m + 2) * vecLen e * (X (nearest 1 y) / s) ^ 2) := by
  obtain ⟨Cb, hCb1, hCb⟩ := exists_bumpAt
  obtain ⟨CD, hCD1, hCD⟩ := DualEllipse.proof c.γ hc.γ_nonneg hc.γ_lt_one
  have hC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have hCb0 : 0 ≤ Cb := zero_le_one.trans hCb1
  have hCD0 : 0 ≤ CD := zero_le_one.trans hCD1
  set A : ℝ := 6 * Cb * c.C with hA
  set B : ℝ := 4 * CD * Cb * c.C + 2 with hB
  have hB2 : 2 ≤ B := by
    have : 0 ≤ 4 * CD * Cb * c.C := by positivity
    linarith
  refine ⟨max A B, le_trans (le_trans one_le_two hB2) (le_max_right _ _), ?_⟩
  intro Λ sbar a φ σ X H h y s e j hs
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.isHomMatrix.one_le
  have hX0 : 0 ≤ X (nearest 1 y) := zero_le_one.trans (h.one_le_X _)
  have hlen : 0 ≤ vecLen e := Real.sqrt_nonneg _
  have hle : ∀ K t : ℝ, 0 ≤ t → K ≤ max A B →
      K * Λ ^ (c.m + 2) * vecLen e * t ≤ max A B * Λ ^ (c.m + 2) * vecLen e * t := by
    intro K t ht hK
    gcongr
  refine ⟨fun hXs => ?_, fun hsX => ?_⟩
  · exact (bump_average_large c hc hCb h y e j hs hXs).trans
      (hle A _ (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
  · exact (bump_average_small c hc hCD0 hCD hCb0 hCb h y e j hs hsX).trans
      (hle B _ (by positivity) (le_max_right _ _))

end P8

open P8 in
/-- S17 (iii), (iv). -/
theorem AverageBounds.proof : AverageBounds.Stmt := by
  intro c hc
  obtain ⟨K, hK1, hK⟩ := bump_average_le c hc
  obtain ⟨-, -, -, Cμ, hμ⟩ := GaussMixture.proof
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine ⟨c.m + 2, max K (8 * Cμ * K), le_trans hK1 (le_max_left _ _), ?_⟩
  intro Λ sbar a φ σ X H h y
  set n := nearest 1 y with hn
  set q := shape sbar with hq
  have hsh : IsShape q Λ := h.isHomMatrix.isShape
  have hΛ1 : 1 ≤ Λ := h.isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hX1 : 1 ≤ X n := h.one_le_X n
  have hX0 : 0 ≤ X n := zero_le_one.trans hX1
  refine ⟨fun s e j hs => ?_, fun r hr => ?_⟩
  · have h1 := hK Λ sbar a φ σ X H h y s e j hs
    have hle : ∀ t : ℝ, 0 ≤ t →
        K * Λ ^ (c.m + 2) * vecLen e * t ≤
          max K (8 * Cμ * K) * Λ ^ (c.m + 2) * vecLen e * t := by
      intro t ht
      have : 0 ≤ vecLen e := Real.sqrt_nonneg _
      gcongr
      exact le_max_left _ _
    exact ⟨fun hX => (h1.1 hX).trans (hle _ (Real.rpow_nonneg (by positivity) _)),
      fun hX => (h1.2 hX).trans (hle _ (by positivity))⟩
  · have hr0 : 0 < r := one_pos.trans_le hr
    have hgr := hasGrowth_of_isHomSample hc h
    have hCμ0 : 0 ≤ Cμ := by
      have h1 := (hμ 1 one_pos 0 le_rfl (by norm_num)).2
      simp only [Real.rpow_zero] at h1
      have : (0 : ℝ) ≤ ∫ _ : ℝ, (1 : ℝ) ∂(mixLaw 1) := integral_nonneg fun _ => zero_le_one
      linarith
    set L : ℝ := K * Λ ^ (c.m + 2) * X n ^ 2 with hL
    have hL0 : 0 ≤ L := by positivity
    have hκ := hc.κ_pos
    have hκ4 := hc.κ_le
    have hentry : ∀ j i : Fin 2,
        |heatGrad q r φ y j i| + |(rot * heatGrad q r σ y) j i| ≤ 2 * Cμ * L * r ^ (-c.κ) := by
      intro j i
      obtain ⟨iV, eV⟩ := heatGrad_eq_integral_grad hsh hgr.1 hr0 y j i
      obtain ⟨iW, eW⟩ := rot_mul_heatGrad_apply hsh hgr.2 h.stream hr0 y j i
      set F : ℝ → ℝ := fun s => ∫ x, bump q s (x - y) * φ.grad i x j with hF
      set G : ℝ → ℝ := fun s =>
        ∫ x, bump q s (x - y) * fluxError a.field sbar φ (Pi.single i 1) x j with hG
      obtain ⟨j1, b1⟩ := hμ r hr0 c.κ hκ.le (by linarith)
      obtain ⟨j2, b2⟩ := hμ r hr0 2 (by norm_num) (by norm_num)
      set M : ℝ → ℝ := fun s => r ^ (-c.κ) * (r / s) ^ c.κ + r ^ (-(2 : ℝ)) * (r / s) ^ (2 : ℝ)
        with hM
      have hMi : Integrable M (mixLaw r) := (j1.const_mul _).add (j2.const_mul _)
      have hae : ∀ᵐ s ∂(mixLaw r), |F s| + |G s| ≤ L * M s := by
        have h0 := (GaussMixture.proof.1 r hr0).2
        have hpos : ∀ᵐ s ∂(mixLaw r), 0 < s := by
          rw [ae_iff]
          simpa only [not_lt, Set.Iic_def] using h0
        filter_upwards [hpos] with s hs
        have eF : F s = ∫ x, bump q s (x - y) * φ.gradAt (Pi.single i 1) x j := by
          simp only [hF, gradAt_single]
        have h1 := hK Λ sbar a φ σ X H h y s (Pi.single i 1) j hs
        rw [← hq, ← eF, vecLen_single, mul_one] at h1
        have ms : ∀ t : ℝ, r ^ (-t) * (r / s) ^ t = s ^ (-t) := by
          intro t
          rw [Real.div_rpow hr0.le hs.le, Real.rpow_neg hr0.le, Real.rpow_neg hs.le]
          field_simp [(Real.rpow_pos_of_pos hr0 t).ne']
        have eM : M s = s ^ (-c.κ) + s ^ (-(2 : ℝ)) := by
          simp only [hM, ms]
        have n1 : 0 ≤ s ^ (-c.κ) := Real.rpow_nonneg hs.le _
        have n2 : 0 ≤ s ^ (-(2 : ℝ)) := Real.rpow_nonneg hs.le _
        have hbound : ∀ t : ℝ, t ≤ s ^ (-c.κ) + s ^ (-(2 : ℝ)) →
            K * Λ ^ (c.m + 2) * (X n ^ 2 * t) ≤ L * M s := by
          intro t ht
          have e1 : K * Λ ^ (c.m + 2) * (X n ^ 2 * t) = L * t := by
            rw [hL]
            ring
          rw [e1, eM]
          exact mul_le_mul_of_nonneg_left ht hL0
        rcases le_or_gt (X n) s with hXs | hXs
        · refine (h1.1 hXs).trans ?_
          have h2 : (X n / s) ^ c.κ ≤ X n ^ 2 * s ^ (-c.κ) := by
            rw [Real.div_rpow hX0 hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Real.rpow_nonneg hs.le _))
            rw [← Real.rpow_natCast (X n) 2]
            exact Real.rpow_le_rpow_of_exponent_le hX1 (by push_cast; linarith)
          exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
            (hbound _ (le_add_of_nonneg_right n2))
        · refine (h1.2 hXs).trans ?_
          have h2 : (X n / s) ^ 2 = X n ^ 2 * s ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg hs.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, div_pow, div_eq_mul_inv]
          rw [h2]
          exact hbound _ (le_add_of_nonneg_left n1)
      have hMle : ∫ s, M s ∂(mixLaw r) ≤ 2 * Cμ * r ^ (-c.κ) := by
        rw [hM, integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul,
          integral_const_mul]
        have h2 : r ^ (-(2 : ℝ)) ≤ r ^ (-c.κ) :=
          Real.rpow_le_rpow_of_exponent_le hr (by linarith)
        have n0 : 0 ≤ r ^ (-c.κ) := Real.rpow_nonneg hr0.le _
        have h3 := mul_le_mul_of_nonneg_left b1 n0
        have h4 : r ^ (-(2 : ℝ)) * ∫ s, (r / s) ^ (2 : ℝ) ∂(mixLaw r) ≤ r ^ (-c.κ) * Cμ := by
          have h5 : 0 ≤ ∫ s, (r / s) ^ (2 : ℝ) ∂(mixLaw r) := by
            refine integral_nonneg fun s => ?_
            change 0 ≤ (r / s) ^ (2 : ℝ)
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            positivity
          exact mul_le_mul h2 b2 h5 n0
        linarith
      have hV : |heatGrad q r φ y j i| ≤ ∫ s, |F s| ∂(mixLaw r) := by
        rw [eV]
        exact abs_integral_le_integral_abs
      have hW : |(rot * heatGrad q r σ y) j i| ≤ ∫ s, |G s| ∂(mixLaw r) := by
        rw [eW]
        exact abs_integral_le_integral_abs
      have iFa : Integrable (fun s => |F s|) (mixLaw r) := iV.abs
      have iGa : Integrable (fun s => |G s|) (mixLaw r) := iW.abs
      refine (add_le_add hV hW).trans ?_
      rw [← integral_add iFa iGa]
      have iFG : Integrable (fun s => |F s| + |G s|) (mixLaw r) := iFa.add iGa
      refine (integral_mono_ae iFG (hMi.const_mul L) hae).trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hMle hL0).trans (le_of_eq (by ring))
    have hsum : opNorm (heatGrad q r φ y) + opNorm (rot * heatGrad q r σ y) ≤
        8 * Cμ * L * r ^ (-c.κ) := by
      refine (add_le_add (opNorm_le_sum_abs _) (opNorm_le_sum_abs _)).trans ?_
      simp only [Fin.sum_univ_two]
      have h00 := hentry 0 0
      have h01 := hentry 0 1
      have h10 := hentry 1 0
      have h11 := hentry 1 1
      linarith
    refine hsum.trans ?_
    have e : 8 * Cμ * L * r ^ (-c.κ) =
        8 * Cμ * K * Λ ^ (c.m + 2) * X n ^ 2 * r ^ (-c.κ) := by
      rw [hL]
      ring
    rw [e]
    have : 0 ≤ r ^ (-c.κ) := Real.rpow_nonneg hr0.le _
    gcongr
    exact le_max_right _ _

end HDHC.Plane
