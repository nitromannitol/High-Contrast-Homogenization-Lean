import HDHCPlane.Statements.Boundary.InteriorTerm
import HDHCPlane.Proofs.Boundary.InteriorTerm.OneCell
import HDHCPlane.Proofs.Boundary.InteriorTerm.Sum
import HDHCPlane.Proofs.Cube.DualCube
import HDHCPlane.Proofs.Cube.GoodSymmetry
import HDHCPlane.Proofs.Closing.Iteration

/-!
# Lemma `l:int`: proof of `InteriorTerm.Stmt`

From `Growth.proof`, `Decay.proof` and `AverageMeasurable.proof`. On the cell `n` the scale is `s_n
= max 2 (t(n) - 1)`, so that `s_n ≤ t ≤ 2 s_n` there.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace HDHC.Plane

namespace P12

/-- A function with `|∇t| ≤ 1` changes by at most `1` between the centre of a unit cell and a point
of the cell. -/
theorem abs_sub_centre_le {t : Vec 2 → ℝ} (ht : ContDiff ℝ ∞ t) (hg : ∀ x i, |grad t x i| ≤ 1)
    {n : Fin 2 → ℤ} {x : Vec 2} (hx : x ∈ (unitCell n).toSet) : |t x - t (intVec n)| ≤ 1 := by
  have hb : ∀ y : Vec 2, ‖fderiv ℝ t y‖ ≤ 2 := by
    intro y
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    have e : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp
    have h : ∀ i : Fin 2, ‖v i * fderiv ℝ t y (Pi.single i 1)‖ ≤ ‖v‖ := by
      intro i
      rw [norm_mul]
      refine (mul_le_mul (norm_le_pi_norm v i) ?_ (norm_nonneg _) (norm_nonneg _)).trans
        (mul_one _).le
      exact hg y i
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact (norm_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans_eq (by ring))
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := t) (C := 2)
    (fun y _ => (ht.differentiable (by simp)) y) (fun y _ => hb y) convex_univ
    (mem_univ (intVec n)) (mem_univ x)
  have hx' : ‖x - intVec n‖ ≤ 1 / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_sub_lt_of_mem_cell hx i).le
  rw [← Real.norm_eq_abs]
  exact h.trans (by linarith)

end P12

open P12 in
theorem InteriorTerm.proof : InteriorTerm.Stmt := by
  have hG : Growth.Stmt := Growth.proof
  have hDecay : Decay.Stmt := Decay.proof
  have hA : AverageMeasurable.Stmt := AverageMeasurable.proof
  intro c hc
  obtain ⟨Cd, hCd1, hCd⟩ := DualCube.proof c.γ hc.γ_nonneg hc.γ_lt_one
  obtain ⟨md, hdec⟩ := hDecay c hc
  obtain ⟨K, hK0, hlay⟩ := exists_layer_bounds
  obtain ⟨Z, hZ0, hsum⟩ := sum_rpow_neg_le (p := 27 / 25) (by norm_num)
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd1
  refine ⟨10 + md, fun M C₀ => ?_⟩
  obtain ⟨C1, hC1, hdecM⟩ := hdec M
  set D₀ := max C₀ 0 with hD₀
  have hD0 : 0 ≤ D₀ := le_max_right _ _
  set k₀ := 20 * Cd * K * (1 + D₀) with hk₀
  have hk0 : 0 ≤ k₀ := by positivity
  set V := C1 * (64 + 2048 * max (M 20) 0 ^ 10) with hV
  have hV0 : 0 ≤ V := by
    have : 0 ≤ C1 := zero_le_one.trans hC1
    have : 0 ≤ max (M 20) 0 := le_max_right _ _
    positivity
  refine ⟨max 1 (2 * k₀ ^ 2 * V * Z), le_max_left _ _, ?_⟩
  intro Λ P D hD L t η p hodd hL5 hcut hp
  have hP := hD.isProbabilityMeasure
  obtain ⟨a₀, ha₀⟩ := hD.ae_mem.exists
  have hΛ1 : 1 ≤ Λ := (hD.isHomSample a₀ ha₀).isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hq : IsShape D.q Λ := (hD.isHomSample a₀ ha₀).isHomMatrix.isShape
  obtain ⟨M₀, hM₀⟩ := hodd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set s : (Fin 2 → ℤ) → ℝ := fun n => max 2 (t (intVec n) - 1) with hs
  have hs2 : ∀ n, 2 ≤ s n := fun n => le_max_left _ _
  have hs0 : ∀ n, 0 < s n := fun n => two_pos.trans_le (hs2 n)
  set W : CoeffSpace 2 → ℝ := fun a => ∑ n ∈ idx M₀,
    |D.H (translateCoeff n a)| * cellY D (s n) (intVec n) a ^ 2 with hW
  have hW0 : ∀ a, 0 ≤ W a := fun a =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have mterm : ∀ n : Fin 2 → ℤ, Measurable fun a =>
      |D.H (translateCoeff n a)| * cellY D (s n) (intVec n) a ^ 2 := fun n =>
    (continuous_abs.measurable.comp (hD.measurable_H.comp (measurable_translateCoeff n))).mul
      ((measurable_cellY hA hc hD (hs0 n) (intVec n)).pow_const 2)
  have hmW : Measurable W := Finset.measurable_sum _ fun n _ => mterm n
  set k := k₀ * Λ ^ 5 with hk
  have hk' : 0 ≤ k := mul_nonneg hk0 (pow_nonneg hΛ _)
  refine ⟨fun a => k * √2 * √(W a) / L, ((hmW.sqrt).const_mul _).div_const _,
    fun a => by positivity, ?_, ?_⟩
  · -- the second moment
    have hsq : ∀ a, (k * √2 * √(W a) / L) ^ 2 = 2 * k ^ 2 / L ^ 2 * W a := by
      intro a
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (hW0 a), Real.sq_sqrt zero_le_two]
      ring
    have hc0 : 0 ≤ 2 * k ^ 2 / (L : ℝ) ^ 2 := by positivity
    have count : ∀ n ∈ idx M₀, ∃ j, ((M₀ : ℝ) - |(n j : ℝ)| + 1) / 3 ≤ s n := by
      intro n _
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, ∀ i, |(n i : ℝ)| ≤ |(n j : ℝ)| := by
        rcases le_total |(n 0 : ℝ)| |(n 1 : ℝ)| with h | h
        · refine ⟨1, fun i => ?_⟩
          fin_cases i
          exacts [h, le_rfl]
        · refine ⟨0, fun i => ?_⟩
          fin_cases i
          exacts [le_rfl, h]
      refine ⟨j, ?_⟩
      have h1 : ‖intVec n‖ ≤ |(n j : ℝ)| := by
        refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
        exact hj i
      have h2 : (L : ℝ) / 2 - ‖intVec n‖ ≤ bdryDist L (intVec n) := le_max_right _ _
      have h3 := hcut.le_t (intVec n)
      have h4 : (L : ℝ) = 2 * M₀ + 1 := by exact_mod_cast hM₀
      have h5 : (M₀ : ℝ) - |(n j : ℝ)| ≤ t (intVec n) := by linarith
      have h6 : (2 : ℝ) ≤ s n := hs2 n
      have h7 : t (intVec n) - 1 ≤ s n := le_max_right _ _
      linarith
    have mom : ∀ n ∈ idx M₀,
        ∫⁻ a, ENNReal.ofReal
            (|D.H (translateCoeff n a)| * cellY D (s n) (intVec n) a ^ 2) ∂P ≤
          ENNReal.ofReal (V * Λ ^ md * s n ^ (-(27 / 25) : ℝ)) := by
      intro n _
      refine (lintegral_H_Y_le hA hc hD hq hΛ1 hC1 (m := md)
        (fun r y hr => hdecM Λ P D hD r y hr) (hs2 n) n (intVec n)).trans
          (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [hV]
      ring
    have s0 : ∀ n, 0 ≤ V * Λ ^ md * s n ^ (-(27 / 25) : ℝ) := fun n =>
      mul_nonneg (mul_nonneg hV0 (pow_nonneg hΛ _)) (Real.rpow_nonneg (hs0 n).le _)
    have hint : ∫⁻ a, ENNReal.ofReal (W a) ∂P ≤
        ENNReal.ofReal (V * Λ ^ md * (Z * L)) := by
      have e : ∀ a, ENNReal.ofReal (W a) = ∑ n ∈ idx M₀, ENNReal.ofReal
          (|D.H (translateCoeff n a)| * cellY D (s n) (intVec n) a ^ 2) := fun a =>
        ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      simp only [e]
      rw [lintegral_finsetSum _ fun n _ => (mterm n).ennreal_ofReal]
      refine (Finset.sum_le_sum mom).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => s0 n, ← Finset.mul_sum]
      refine ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hV0 (pow_nonneg hΛ _)))
      have h4 : (L : ℝ) = 2 * M₀ + 1 := by exact_mod_cast hM₀
      rw [h4]
      exact hsum M₀ s count
    simp only [hsq, ENNReal.ofReal_mul hc0]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hint _).trans ?_
    rw [← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 * k ^ 2 / L ^ 2 * (V * Λ ^ md * (Z * L))
        = 2 * k₀ ^ 2 * V * Z * Λ ^ (10 + md) / L := by
          rw [hk]
          field_simp
          ring
      _ ≤ max 1 (2 * k₀ ^ 2 * V * Z) * Λ ^ (10 + md) / L :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hΛ _)) hL0.le
  · -- the bound, for one sample
    intro a ha v hv
    have hsa := hD.isHomSample a ha
    obtain ⟨gφ, gσ⟩ := hasGrowth_of hG hc hsa
    change HasGrowth D.q (D.phi a) at gφ
    change HasGrowth D.q (D.sig a) at gσ
    set φ := (D.phi a).valAt p with hφ
    set σ := (D.sig a).valAt p with hσ
    have mφ : P7.Moderate φ := P7.moderate_valAt hq gφ p
    have mσ : P7.Moderate σ := P7.moderate_valAt hq gσ p
    let Q : Cube 2 := centeredCube 2 (L : ℝ)
    have hQs : 0 < Q.side := hL0
    have hUm : MeasurableSet Q.toSet := Q.measurableSet
    have hUb : Bornology.IsBounded Q.toSet := Q.isBounded
    have hfin := isFiniteMeasure_restrict_of_isBounded hUb
    set g := v.grad with hg
    have gm : MemLp g 2 (volume.restrict Q.toSet) := v.memLp_grad
    set B := (transposeCoeff a).field with hB
    set b : Vec 2 → Vec 2 := fun x => matVecMul (B x) (g x) with hb
    have bm : MemLp b 2 (volume.restrict Q.toSet) :=
      (P3.energy_of_subset_cube (transposeCoeff a) Q hQs hUm subset_rfl gm).1
    have sη : ContDiff ℝ ∞ η := hcut.contDiff_η
    have st : ContDiff ℝ ∞ t := hcut.contDiff_t
    have t0 : ∀ x, 0 < t x := fun x => two_pos.trans_le (hcut.two_le x)
    set f₁ := layerAverage D.q t φ with hf₁
    set f₂ := layerAverage D.q t σ with hf₂
    have s1 : ContDiff ℝ ∞ f₁ := contDiff_layerAverage hq mφ st t0
    have s2 : ContDiff ℝ ∞ f₂ := contDiff_layerAverage hq mσ st t0
    set F : Vec 2 → ℝ := fun x => η x * (vecDot (b x) (grad f₁ x) -
      vecDot (g x) (matVecMul rot (grad f₂ x))) with hF
    have iF : IntegrableOn F Q.toSet := by
      have cf : ∀ (f : Vec 2 → ℝ), ContDiff ℝ ∞ f → ∀ j : Fin 2,
          Continuous fun x => η x * grad f x j := fun f sf j =>
        sη.continuous.mul (contDiff_grad_apply sf j).continuous
      have i : ∀ (κ w : Vec 2 → ℝ), Continuous κ → MemLp w 2 (volume.restrict Q.toSet) →
          Integrable (fun x => κ x * w x) (volume.restrict Q.toSet) := fun κ w hκ hw =>
        (memLp_cont_mul hUb hUm hκ hw).integrable one_le_two
      have e : F = fun x => (η x * grad f₁ x 0 * b x 0 + η x * grad f₁ x 1 * b x 1) +
          (η x * grad f₂ x 1 * g x 0 - η x * grad f₂ x 0 * g x 1) := by
        funext x
        simp [hF, vecDot, matVecMul, rot, Fin.sum_univ_two]
        ring
      rw [IntegrableOn, e]
      exact ((i _ _ (cf f₁ s1 0) (bm.eval 0)).add (i _ _ (cf f₁ s1 1) (bm.eval 1))).add
        ((i _ _ (cf f₂ s2 1) (gm.eval 0)).sub (i _ _ (cf f₂ s2 0) (gm.eval 1)))
    have htg : ∀ x i, |grad t x i| ≤ 1 := fun x i =>
      (abs_apply_le_vecLen _ i).trans (hcut.grad_t_le x)
    have hth : ∀ x i j, |hess t x i j| ≤ D₀ := fun x i j =>
      (abs_apply_le_opNorm _ i j).trans ((hcut.hess_t_le x).trans (le_max_left _ _))
    have hηg : ∀ x i, |grad η x i| ≤ D₀ := by
      intro x i
      refine (abs_apply_le_vecLen _ i).trans (le_trans ?_ (le_max_left C₀ 0))
      have h := hcut.deriv_η_le x
      have : 0 ≤ opNorm (hess η x) := norm_nonneg _
      linarith
    have cell : ∀ n ∈ idx M₀, |∫ x in (unitCell n).toSet, F x| ≤
        k * (√|D.H (translateCoeff n a)| * cellY D (s n) (intVec n) a) *
          pairNorm B (unitCell n).toSet (solPair B g) := by
      intro n hn
      have hCQ : (unitCell n).toSet ⊆ Q.toSet := cell_subset hM₀ hn
      set H := D.H (translateCoeff n a) with hH
      have hH1 : 1 ≤ H := hsa.one_le_H n
      set Y := cellY D (s n) (intVec n) a with hY
      have hY0 : 0 ≤ Y := cellY_nonneg hq (hs0 n) _ _
      have hgood : IsGood c.γ (Λ * H) (unitCell n) (transposeCoeff a) :=
        (hsa.cell_good n).transpose
      let C : Cube 2 := unitCell n
      let w : H1Function C.toSet := P3.restrictH1 v C.isOpen hCQ
      have hwsol : IsWeakSol (transposeCoeff a).field C.toSet w.grad :=
        P3.isWeakSol_mono hv hCQ
      have hsn : 0 < √(s n ^ 2 / 2) := Real.sqrt_pos.2 (by have := hs0 n; positivity)
      have esn : √(s n ^ 2 / 2) ^ 2 = s n ^ 2 / 2 := Real.sq_sqrt (by positivity)
      have hτ : 0 < 14 * s n ^ 2 := by have := hs0 n; positivity
      have hYb : ∀ (u : Vec 2 → ℝ), P7.Moderate u →
          (∀ z j, |grad (heat D.q (√(s n ^ 2 / 2) ^ 2) u) z j| ≤
            devSum D (√(s n ^ 2 / 2)) z a) →
          ∀ j, ∫ z, gauss D.q (14 * s n ^ 2) (intVec n - z) *
            |grad (heat D.q (s n ^ 2 / 2) u) z j| ≤ Y := by
        intro u mu hle j
        rw [esn] at hle
        have m1 : P7.Moderate fun z => grad (heat D.q (s n ^ 2 / 2) u) z j :=
          moderate_grad_heat hq mu (by have := hs0 n; positivity) j
        refine integral_mono (P7.integrable_gauss_mul hq (moderate_abs m1) hτ _)
          (integrable_gauss_devSum hq gφ gσ ha hsn hτ _) fun z => ?_
        exact mul_le_mul_of_nonneg_left (hle z j) (P7.gauss_nonneg hq hτ _)
      have hlayer : ∀ (u : Vec 2 → ℝ), P7.Moderate u →
          (∀ j, ∫ z, gauss D.q (14 * s n ^ 2) (intVec n - z) *
            |grad (heat D.q (s n ^ 2 / 2) u) z j| ≤ Y) → ∀ x ∈ C.toSet,
          (∀ j, |grad (layerAverage D.q t u) x j| ≤ K * Λ ^ 2 * Y) ∧
            ∀ k' j, |grad (fun y => grad (layerAverage D.q t u) y j) x k'| ≤
              K * (1 + D₀) * Λ ^ 4 * Y := by
        intro u mu hub x hx
        have h1 := abs_le.1 (abs_sub_centre_le st htg hx)
        have h2 : s n ≤ t x := max_le (hcut.two_le x) (by linarith [h1.1])
        have h3 : t x ≤ 2 * s n := by
          have h4 : t (intVec n) - 1 ≤ s n := le_max_right _ _
          have h5 := hs2 n
          linarith [h1.2]
        exact hlay Λ D.q hq u mu t st hcut.two_le D₀ hD0 htg hth (s n) (hs2 n) x (intVec n)
          h2 h3 (gaugeSq_le_one_of_mem_cell hq hx).le Y hub
      have b1 := hlayer φ mφ (hYb φ mφ fun z j =>
        (abs_grad_heat_le_devSum hq gφ gσ ha hsn hp z j).1)
      have b2 := hlayer σ mσ (hYb σ mσ fun z j =>
        (abs_grad_heat_le_devSum hq gφ gσ ha hsn hp z j).2)
      have h := abs_integral_cell_two hCd hCd0 hD0 hK0 hY0 hΛ1 hgood (w := w) hwsol sη s1 s2
        hcut.η_nonneg hcut.η_le_one hηg (fun x hx => (b1 x hx).1) (fun x hx => (b1 x hx).2)
        (fun x hx => (b2 x hx).1) (fun x hx => (b2 x hx).2)
      refine h.trans (le_of_eq ?_)
      rw [abs_of_nonneg (zero_le_one.trans hH1), hk, hk₀]
      change 20 * Cd * K * (1 + D₀) * Λ ^ 5 * (√H * Y) * pairNorm B C.toSet (solPair B g) = _
      ring
    have r := abs_volumeAverage_le_of_cells hM₀ (transposeCoeff a) gm iF (subset_refl _) hk'
      (c := fun n => √|D.H (translateCoeff n a)| * cellY D (s n) (intVec n) a) cell
      (fun n hn hn' => absurd hn hn')
    have e2 : ellTwo L B D.q t η φ σ g = volumeAverage Q.toSet F := rfl
    have eW : ∑ n ∈ idx M₀,
        (√|D.H (translateCoeff n a)| * cellY D (s n) (intVec n) a) ^ 2 = W a := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    rw [e2]
    refine r.trans (le_of_eq ?_)
    rw [eW]

end HDHC.Plane
