import HCPoly.MainResults
import HDHCPlane.Proofs.Dictionary.ClosedSolution
import HDHCPlane.Proofs.Input.TheoremD.Facts
import HDHCPlane.Proofs.Input.TheoremD.TailMoments
import HDHCPlane.Statements.Input.TheoremD

/-!
# Proposition `p:input` for the original law

Target `HDHC.Plane.TheoremD.Stmt`. The input is `HCPoly.polynomial_homogenization`
(`HCPoly/MainResults.lean:347` of `HighContrastHomogenization`) in dimension two, read through the
dictionary of `Dictionary/Law.lean` and `Dictionary/Analysis.lean`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

private theorem theoremD_gradPhi_eq (g : Vec 2 → Vec 2 → Vec 2)
    (h : ∀ (c : ℝ) (e e' : Vec 2), g (c • e + e') =ᵐ[volume] fun x => c • g e x + g e' x)
    (e : Vec 2) :
    (fun x => ∑ i, e i • g (Pi.single i 1) x) =ᵐ[volume] g e := by
  have h0 : g 0 =ᵐ[volume] 0 := by
    have := h 1 0 0
    simp only [smul_zero, add_zero, one_smul] at this
    filter_upwards [this] with x hx
    simpa using hx
  have h1 := h (e 0) (Pi.single 0 1) (e 1 • Pi.single 1 1 + 0)
  have h2 := h (e 1) (Pi.single 1 1) 0
  have he : e 0 • (Pi.single 0 1 : Vec 2) + (e 1 • Pi.single 1 1 + 0) = e := by
    ext i; fin_cases i <;> simp
  rw [he] at h1
  filter_upwards [h0, h1, h2] with x a b c
  rw [b, c, a, Fin.sum_univ_two]; simp

private theorem theoremD_const_memLp (K : Set (Vec 2)) (hK : IsCompact K) (e : Vec 2) :
    MemLp (fun _ : Vec 2 => e) 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact memLp_const e

private theorem theoremD_affine_memLp (K : Set (Vec 2)) (hK : IsCompact K) (e : Vec 2) :
    MemLp (fun x : Vec 2 => vecDot e x) 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hc : Continuous fun x : Vec 2 => vecDot e x := by
    unfold vecDot; fun_prop
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable B
    ((ae_restrict_iff' hK.measurableSet).2 (Filter.Eventually.of_forall hB))

private theorem theoremD_ennreal_aux {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {N1 N2 : ℝ≥0∞}
    (h : ENNReal.ofReal r⁻¹ * N1 + ENNReal.ofReal r⁻¹ * N2 ≤ ENNReal.ofReal B) :
    ∃ n1 n2 : ℝ, 0 ≤ n1 ∧ 0 ≤ n2 ∧ N1 ≤ ENNReal.ofReal n1 ∧ N2 ≤ ENNReal.ofReal n2 ∧
      r⁻¹ * n1 + r⁻¹ * n2 ≤ B := by
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have h0 : ENNReal.ofReal r⁻¹ ≠ 0 := by simpa using hr
  have hf : ENNReal.ofReal r⁻¹ * N1 + ENNReal.ofReal r⁻¹ * N2 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hf
  have h3 : N1 ≠ ⊤ := fun h => h1 (by rw [h, ENNReal.mul_top h0])
  have h4 : N2 ≠ ⊤ := fun h => h2 (by rw [h, ENNReal.mul_top h0])
  refine ⟨N1.toReal, N2.toReal, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg,
    (ENNReal.ofReal_toReal h3).ge, (ENNReal.ofReal_toReal h4).ge, ?_⟩
  rw [← ENNReal.ofReal_toReal h3, ← ENNReal.ofReal_toReal h4, ← ENNReal.ofReal_mul hr'.le,
    ← ENNReal.ofReal_mul hr'.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff hB] at h
  exact h

private theorem theoremD_memLp_mat {μ : Measure (Vec 2)} (A : Mat 2) {g : Vec 2 → Vec 2}
    (hg : MemLp g 2 μ) :
    MemLp (fun x => matVecMul A (g x)) 2 μ := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).comp_memLp' hg
  simpa [matVecMul_eq_mulVec, Function.comp_def] using h

theorem TheoremD.proof : TheoremD.Stmt := by
  intro γ h0 h1
  obtain ⟨cd, C₀, hcd, _, hD⟩ := HCPoly.polynomial_homogenization 2 le_rfl
  obtain ⟨C, cSrc, κ, C₁, hC, hcS, hκ, hC₁, hD⟩ := hD γ ⟨h0, h1⟩
  refine ⟨min κ (1 / 4), max 1 (max C (C₁ (99 / 100))), ⌈C⌉₊, lt_min hκ (by norm_num),
    min_le_right _ _, le_max_left _ _, fun K hK1 => ?_⟩
  obtain ⟨M, hM⟩ := P1.theoremD_tailMoments γ cd C cSrc h0 h1 hcd hC hcS K hK1
  refine ⟨M, fun P E₀ Ψ S h => ?_⟩
  have hP := h.isProbabilityMeasure
  have hP' : IsProbabilityMeasure (P.map toHC) :=
    (Measure.isProbabilityMeasure_map_iff measurable_toHC.aemeasurable).2 hP
  obtain ⟨abar, Lpoly, X, Phi, gradPhi, hL1, hXm, hX1, hlin, hstat, hLp, htail, hpos, Ω, hΩm, hΩ1,
    hΩinv, _, h2a, h2b, h3, h45⟩ := hD (P.map toHC) E₀.toLib Ψ K (S ∘ ofHC) hP'
      (isStationaryLaw_map h.stationary) (isUnitRangeLaw_map h.unitRange)
      (coarseEllipticityDagger_map h.coarse)
  have hs : (symmPart abar).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j; simp [symmPart, Matrix.conjTranspose, add_comm]
    · have h5 : 0 < vecDot x (matVecMul (symmPart abar) x) := hpos x hx
      rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec] at h5
      simpa using h5
  set φ : CoeffSpace 2 → Potential := fun a =>
    ⟨fun i => Phi (Pi.single i 1) (toHC a), fun i => gradPhi (Pi.single i 1) (toHC a)⟩ with hφ
  have hgrad : ∀ a e, (φ a).gradAt e =ᵐ[volume] gradPhi e (toHC a) := fun a e =>
    theoremD_gradPhi_eq (fun e => gradPhi e (toHC a)) (fun c e e' => hlin c e e' (toHC a)) e
  have hcl : ∀ a, toHC a ∈ Ω → ∀ i, Homogenization.HighContrast.MemLiouvilleClass a.field (1 / 4)
      (fun x => vecDot (Pi.single i 1) x + Phi (Pi.single i 1) (toHC a) x + 0)
      (fun x => Pi.single i 1 + gradPhi (Pi.single i 1) (toHC a) x) := fun a ha i =>
    (h3 _ ha (1 / 4) ⟨by norm_num, by norm_num⟩).2 (Pi.single i 1) 0
  refine ⟨⟨abar, toHC ⁻¹' Ω, fun a => max (X (toHC a)) (S a), φ⟩, hs, measurable_toHC hΩm, ?_, ?_,
    (hXm.comp measurable_toHC).max h.coarse.measurable_S, fun a => le_max_right _ _, ?_, ?_, ?_⟩
  · have h5 : ∀ᵐ b ∂(P.map toHC), b ∈ Ω := by
      have h6 : (P.map toHC) Ω = 1 := by
        rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hΩ1
      exact (mem_ae_iff_prob_eq_one hΩm).2 h6
    exact ae_of_ae_map measurable_toHC.aemeasurable h5
  · intro n
    ext a
    exact Set.ext_iff.1 (hΩinv n) (toHC a)
  · refine hM P E₀ Ψ S h (fun a => X (toHC a)) Lpoly (hXm.comp measurable_toHC)
      (fun a => hX1 _) hL1 ?_ ?_
    · rw [← aspectRatio_toLib h.coarse.E₀_isSymm h.coarse.E₀_posDef]; exact hLp
    · intro t ht
      refine le_trans (le_of_eq ?_) (htail t ht)
      exact congrArg ENNReal.toReal (coeffEquiv.map_apply {b | C * Lpoly * t ≤ X b}).symm
  · intro a ha n i
    exact hstat n (Pi.single i 1) (toHC a)
  · intro a ha
    have hloc : ∀ i, IsH1Loc Set.univ ((φ a).val i) ((φ a).grad i) := by
      intro i
      have h6 := P1.theoremD_liouvilleL2 a _ _ (hcl a ha i)
      refine ⟨fun K hK _ => ?_, fun K hK _ => ?_, (h2a _ ha (Pi.single i 1)).1⟩
      · have h7 := (h6.memL2 K hK (Set.subset_univ _)).sub
          (theoremD_affine_memLp K hK (Pi.single i 1))
        refine h7.ae_eq (Filter.Eventually.of_forall fun x => ?_)
        simp [hφ]
      · have h7 := (h6.gradMemL2 K hK (Set.subset_univ _)).sub
          (theoremD_const_memLp K hK (Pi.single i 1))
        refine h7.ae_eq (Filter.Eventually.of_forall fun x => ?_)
        simp [hφ]
    have hE2 : ∀ (e : Vec 2) (r : ℝ), MemLp ((φ a).gradAt e) 2
        (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) := by
      intro e r
      obtain ⟨K, hK1, hK2⟩ := P1.theoremD_ellipseCompact _ r hs
      have h7 : MemLp ((φ a).gradAt e) 2 (volume.restrict K) := by
        have h8 : (φ a).gradAt e = fun x => ∑ i, e i • (φ a).grad i x := rfl
        rw [h8]
        exact memLp_finsetSum _ fun i _ =>
          ((hloc i).gradMemL2 K hK1 (Set.subset_univ _)).const_smul (e i)
      exact h7.mono_measure (Measure.restrict_mono_set _ hK2)
    refine ⟨(hX1 _).trans (le_max_left _ _), hloc, ?_, ?_, ?_, ?_⟩
    · intro e ψ hψ
      have h7 := isWeakSol_of_isWeakSolutionOn (h2a _ ha e).2 ψ hψ
      refine Eq.trans (integral_congr_ae ?_) h7
      filter_upwards [ae_restrict_of_ae (hgrad a e)] with x hx
      rw [hx]; rfl
    · intro e
      refine P1.theoremD_affineGrowth _ hs (fun i => (φ a).val i) e
        (fun i K hK => (hloc i).memL2 K hK (Set.subset_univ _))
        fun i => ?_
      refine BallGrowth.proof _ hs _ (fun K hK =>
        (P1.theoremD_liouvilleL2 a _ _ (hcl a ha i)).memL2 K hK (Set.subset_univ _)) ?_
      exact (hcl a ha i).2.2
    · -- (c)
      intro r hr ψ η e
      have hXr : X (toHC a) ≤ r := (le_max_left _ _).trans hr
      have hX0 : 0 < X (toHC a) := one_pos.trans_le (hX1 _)
      have hr0 : 0 < r := hX0.trans_le hXr
      have hb := h2b _ ha e r hXr
      have hB0 : 0 ≤ C * √(vecDot e (matVecMul (symmPart abar) e)) * (r / X (toHC a)) ^ (-κ) := by
        positivity
      have hsq : Homogenization.HighContrast.matSqrt (symmPart abar) = psdSqrt (symmPart abar) :=
        matSqrt_eq_psdSqrt hs.posSemidef
      set F1 : Vec 2 → Vec 2 := fun x => matVecMul (psdSqrt (symmPart abar)) (gradPhi e (toHC a) x)
        with hF1
      set F2 : Vec 2 → Vec 2 := fun x => matVecMul (psdSqrt (symmPart abar))⁻¹
        (matVecMul (a.field x - skewPart abar) (e + gradPhi e (toHC a) x) -
          matVecMul (symmPart abar) e) with hF2
      have hb' : ENNReal.ofReal r⁻¹ * Homogenization.HighContrast.negOneNorm
            (Homogenization.HighContrast.ellipsoid abar r) F1 +
          ENNReal.ofReal r⁻¹ * Homogenization.HighContrast.negOneNorm
            (Homogenization.HighContrast.ellipsoid abar r) F2 ≤
          ENNReal.ofReal (C * √(vecDot e (matVecMul (symmPart abar) e)) *
            (r / X (toHC a)) ^ (-κ)) := by
        have h12 : Homogenization.HighContrast.matSqrt (Homogenization.symmPart abar) =
          psdSqrt (symmPart abar) := hsq
        rw [h12] at hb
        exact hb
      obtain ⟨n1, n2, hn1, hn2, hN1, hN2, hn⟩ := theoremD_ennreal_aux hr0 hB0 hb'
      have hG : MemLp (gradPhi e (toHC a)) 2
          (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) :=
        (memLp_congr_ae (ae_restrict_of_ae (hgrad a e))).1 (hE2 e r)
      obtain ⟨K₀, hK1, hK2⟩ := P1.theoremD_ellipseCompact _ r hs
      have hcst : ∀ v : Vec 2, MemLp (fun _ : Vec 2 => v) 2
          (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) := fun v =>
        (theoremD_const_memLp K₀ hK1 v).mono_measure (Measure.restrict_mono_set _ hK2)
      have hmF1 : MemLp F1 2 (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) :=
        theoremD_memLp_mat _ hG
      have hmF2 : MemLp F2 2 (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) := by
        refine theoremD_memLp_mat _ (MemLp.sub ?_ (hcst _))
        have h13 := (P1.theoremD_boundedMul a abar r _ hs ((hcst e).add hG)).sub
          (theoremD_memLp_mat (skewPart abar) ((hcst e).add hG))
        refine h13.ae_eq (Filter.Eventually.of_forall fun x => ?_)
        simp [matVecMul_eq_mulVec, Matrix.sub_mulVec]
      have hp1 := WeakNormPairing.proof abar r n1 hs hr0 hn1 F1 hmF1 hN1 ψ η
      have hp2 := WeakNormPairing.proof abar r n2 hs hr0 hn2 F2 hmF2 hN2 ψ η
      have hi1 : ∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
          vecDot η (matVecMul (psdSqrt (symmPart abar)) ((φ a).gradAt e x)) =
          ∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x * vecDot η (F1 x) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (hgrad a e)] with x hx
        rw [hx]
      have hi2 : ∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
          vecDot η (matVecMul (psdSqrt (symmPart abar))⁻¹
            (matVecMul (a.field x - skewPart abar) (e + (φ a).gradAt e x) -
              matVecMul (symmPart abar) e)) =
          ∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x * vecDot η (F2 x) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (hgrad a e)] with x hx
        rw [hx]
      rw [hi1, hi2]
      have hXr' : max (X (toHC a)) (S a) ≤ r := hr
      have hpow : (r / X (toHC a)) ^ (-κ) ≤
          (max (X (toHC a)) (S a) / r) ^ min κ (1 / 4) := by
        have hm0 : 0 < max (X (toHC a)) (S a) := hX0.trans_le (le_max_left _ _)
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        calc (X (toHC a) / r) ^ κ ≤ (max (X (toHC a)) (S a) / r) ^ κ := by
              gcongr
              exact le_max_left _ _
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity)
              ((div_le_one hr0).2 hXr') (min_le_left _ _)
      have hCC : C ≤ max 1 (max C (C₁ (99 / 100))) := (le_max_left _ _).trans (le_max_right _ _)
      set V := √(volume (ellipse (shape (symmPart abar)) 0 r)).toReal
      set A := intNorm (ellipse (shape (symmPart abar)) 0 r) ψ.toFun
      set G := intNormVec (ellipse (shape (symmPart abar)) 0 r) ψ.grad
      have hV : 0 ≤ V := Real.sqrt_nonneg _
      have hA : 0 ≤ A := Real.sqrt_nonneg _
      have hG' : 0 ≤ G := Real.sqrt_nonneg _
      have hη : 0 ≤ vecLen η := Real.sqrt_nonneg _
      set T := √(vecDot e (matVecMul (symmPart abar) e))
      have hT : 0 ≤ T := Real.sqrt_nonneg _
      calc _ ≤ V * vecLen η * (r⁻¹ * A + G) * n1 + V * vecLen η * (r⁻¹ * A + G) * n2 :=
            add_le_add hp1 hp2
        _ = V * vecLen η * (A + r * G) * (r⁻¹ * n1 + r⁻¹ * n2) := by field_simp
        _ ≤ V * vecLen η * (A + r * G) * (C * T * (r / X (toHC a)) ^ (-κ)) := by gcongr
        _ ≤ V * vecLen η * (A + r * G) * (max 1 (max C (C₁ (99 / 100))) * T *
              (max (X (toHC a)) (S a) / r) ^ min κ (1 / 4)) := by gcongr
        _ = _ := by ring
    · -- (d)
      intro ϱ hϱ w hw
      have hXr : X (toHC a) ≤ ϱ := (le_max_left _ _).trans hϱ
      have hX0 : 0 < X (toHC a) := one_pos.trans_le (hX1 _)
      have hr0 : 0 < ϱ := hX0.trans_le hXr
      obtain ⟨h8, h9⟩ := ClosedSolution.proof a abar ϱ hs hr0 w hw
      obtain ⟨ξ, hξ⟩ := (h45 _ ha ϱ hXr w.toFun w.grad h8 h9).2 (99 / 100)
        ⟨by norm_num, by norm_num⟩
      refine ⟨ξ, fun r hr hrϱ => ?_⟩
      have hr1 : X (toHC a) ≤ r := (le_max_left _ _).trans hr
      have hrp : 0 < r := hX0.trans_le hr1
      have h10 := hξ r ⟨hr1, hrϱ⟩
      have hsub : ellipse (shape (symmPart abar)) 0 r ⊆ ellipse (shape (symmPart abar)) 0 ϱ :=
        fun x hx => lt_of_lt_of_le hx (pow_le_pow_left₀ hrp.le hrϱ 2)
      have hw2 : MemLp w.grad 2 (volume.restrict (ellipse (shape (symmPart abar)) 0 ϱ)) :=
        w.memLp_grad
      have hw3 : MemLp w.grad 2 (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) :=
        hw2.mono_measure (Measure.restrict_mono_set _ hsub)
      have hG : MemLp (gradPhi ξ (toHC a)) 2
          (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) :=
        (memLp_congr_ae (ae_restrict_of_ae (hgrad a ξ))).1 (hE2 ξ r)
      obtain ⟨K₀, hK1, hK2⟩ := P1.theoremD_ellipseCompact _ r hs
      have hcst : MemLp (fun _ : Vec 2 => ξ) 2
          (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) :=
        (theoremD_const_memLp K₀ hK1 ξ).mono_measure (Measure.restrict_mono_set _ hK2)
      have hL := EnergyNormEq.proof a abar r hs hrp (fun x => w.grad x - (ξ + gradPhi ξ (toHC a) x))
        (hw3.sub (hcst.add hG))
      have hR := EnergyNormEq.proof a abar ϱ hs hr0 w.grad hw2
      have h11 : ENNReal.ofReal (energyNorm a.field (ellipse (shape (symmPart abar)) 0 r)
          (fun x => w.grad x - (ξ + gradPhi ξ (toHC a) x))) ≤
          ENNReal.ofReal (C₁ (99 / 100) * (r / ϱ) ^ (99 / 100 : ℝ)) *
            ENNReal.ofReal (energyNorm a.field (ellipse (shape (symmPart abar)) 0 ϱ) w.grad) := by
        rw [← hL, ← hR]; exact h10
      have hc1 := hC₁ (99 / 100)
      rw [← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by unfold energyNorm; positivity)] at h11
      have h14 : energyNorm a.field (ellipse (shape (symmPart abar)) 0 r)
          (fun x => w.grad x - ξ - (φ a).gradAt ξ x) =
          energyNorm a.field (ellipse (shape (symmPart abar)) 0 r)
          (fun x => w.grad x - (ξ + gradPhi ξ (toHC a) x)) := by
        unfold energyNorm
        congr 1
        refine volumeAverage_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (hgrad a ξ)] with x hx
        rw [hx, sub_sub]
      rw [h14]
      refine h11.trans ?_
      have : C₁ (99 / 100) ≤ max 1 (max C (C₁ (99 / 100))) :=
        (le_max_right _ _).trans (le_max_right _ _)
      have h15 : 0 ≤ energyNorm a.field (ellipse (shape (symmPart abar)) 0 ϱ) w.grad :=
        Real.sqrt_nonneg _
      gcongr

end HDHC.Plane
