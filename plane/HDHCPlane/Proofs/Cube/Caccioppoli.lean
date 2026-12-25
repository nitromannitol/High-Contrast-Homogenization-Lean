import HDHC.Bridge.Descendants
import HDHCPlane.Proofs.Cube.Caccioppoli.Translate
import HDHCPlane.Proofs.Cube.GoodEllipticity
import HDHCPlane.Statements.Cube.Caccioppoli
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliDilationTransport
import Homogenization.Sobolev.Foundations.CubePoisson.AnalyticInput

/-!
# Lemma `l:cacc`, proof

Proof of `HDHC.Plane.Caccioppoli.Stmt`, from the interior part of `coarseCaccioppoliTheory` of
`CoarseGraining` with `s = t = (1+γ)/4`, after the translation of `Q` to the origin, and the bounds
of `l:ell`.
-/

open MeasureTheory Homogenization.Book.Ch02 Homogenization.Book.Ch03
open Homogenization (TriadicCube openCubeSet originCube translateSet)

namespace HDHC.Plane

open P2

theorem Caccioppoli.proof : Caccioppoli.Stmt := by
  intro γ hγ hγ1
  obtain ⟨C₀, hC₀, -, hint⟩ := (coarseCaccioppoliTheory 2).exists_constant
  set s := (1 + γ) / 4 with hs
  set σ := 1 - s - s with hσ
  set M : ℝ := ((1 - (3 : ℝ) ^ (-(s * 1))) / (1 - (3 : ℝ) ^ (-((s - γ / 2) * 1)))) ^
    ((2 : ℝ) / 1) with hM
  have hs0 : 0 < s := by rw [hs]; linarith
  have hσ0 : 0 < σ := by rw [hσ, hs]; linarith
  have hsγ : γ / 2 < s := by rw [hs]; linarith
  have hM0 : 0 ≤ M := by
    have h1 : (3 : ℝ) ^ (-(s * 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h2 : (3 : ℝ) ^ (-((s - γ / 2) * 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    exact Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  set c₁ := (C₀ / σ) ^ (2 + 4 * s / σ) * s ^ (-(2 * s / σ)) * (M * M) ^ (s / σ) * M with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨max 1 (√c₁), le_max_left _ _, ?_⟩
  intro Λ Q a hgood w hw c₀
  have hΛ : 0 < Λ := one_pos.trans_le hgood.one_le
  obtain ⟨i, hi⟩ := hgood.side_eq
  -- the cube at the origin and the translated field
  set z := Q.center with hz
  set Q₀ := originCube 2 i with hQ₀
  have hside : (Cube.ofLib Q₀).side = Q.side := hi.symm
  have hmove : (Cube.ofLib Q₀).affineImage z 1 = Q := by
    ext j
    · simp [Cube.affineImage, Cube.ofLib, hQ₀, originCube, hz]
    · simp [Cube.affineImage, hside]
  have hset : Q.toSet = translateSet z (openCubeSet Q₀) := by
    conv_lhs => rw [← hmove]
    rw [Cube.translate_toSet, Cube.toSet_ofLib]
  obtain ⟨A, hA⟩ := exists_coeffFamily (shiftCoeff z a)
  -- goodness gives the ellipticity constants
  have hell := ellipticity_le_of_form_bound hγ hΛ.le Q₀ (shiftCoeff z a).field A
    (fun R => by rw [hA R]) (fun Q' hd b => by
      have hd' := hd.affineImage z 1
      rw [hmove] at hd'
      have h := hgood.bound _ hd' b
      rw [← responseMatrix_shiftCoeff] at h
      simpa [Cube.affineImage, hside] using h) s hsγ
  obtain ⟨hup, hlow⟩ := hell.1 1 le_rfl
  rw [← hM] at hup hlow
  -- the translated solution
  let w' : Homogenization.H1Function (translateSet z (openCubeSet Q₀)) :=
    { toFun := w.toFun
      grad := w.grad
      memL2 := hset ▸ w.memL2
      gradMemL2 := hset ▸ w.gradMemL2
      hasWeakGradient := hset ▸ w.hasWeakGradient }
  let w₀ : H1Function (openCubeSet Q₀) :=
    H1Function.ofLib (Homogenization.H1Function.untranslate z w')
  have hw₀ : IsWeakSol (shiftCoeff z a).field (openCubeSet Q₀) w₀.grad :=
    isWeakSol_shift (hset ▸ hw)
  let v : CubeSolution Q₀ A := solutionOfIsWeakSol (U := cubeDomain Q₀) (A.coeffOn Q₀)
    (B := (shiftCoeff z a).field) (by rw [hA Q₀]) w₀ hw₀
  have hcacc := hint (Q := Q₀) (a := A) (s := s) (t := s) v hs0 hs0
    (by rw [hσ] at hσ0; linarith)
  -- the left side
  set Qm : Cube 2 := ⟨Q.center, Q.side / 9⟩ with hQm
  set Qm₀ : Cube 2 := ⟨0, Q.side / 9⟩ with hQm₀
  have h9 : (3 : ℝ) ^ (i - 2) = Q.side / 9 := by
    rw [hi, zpow_sub₀ three_ne_zero]
    norm_num
  have h3i : (0 : ℝ) < 3 ^ i := zpow_pos three_pos _
  have hcenter : Homogenization.cubeCenter Q₀ = 0 := by
    funext j
    simp [Homogenization.cubeCenter, hQ₀, originCube]
  have hcore : caccioppoliCoreSet Q₀ (Homogenization.cubeCenter Q₀) = Qm₀.toSet := by
    rw [hcenter]
    have hsc : Q₀.scale = i := rfl
    have h1 : openCubeAtScale (0 : Vec 2) (Q₀.scale - 2) = Qm₀.toSet := by
      ext x
      refine forall_congr' fun j => ?_
      have hr : Real.rpow (3 : ℝ) (((Q₀.scale - 2 : ℤ)) : ℝ) = Q.side / 9 := by
        rw [hsc, ← h9]
        exact Real.rpow_intCast _ _
      rw [hr]
      simp [hQm₀, abs_lt]
    rw [caccioppoliCoreSet, h1, Set.inter_eq_right]
    intro x hx
    rw [← Cube.toSet_ofLib]
    intro j
    have h2 := hx j
    have h3 : (Cube.ofLib Q₀).center j = 0 := by simp [Cube.ofLib, hQ₀, originCube]
    simp only [hQm₀, Pi.zero_apply, zero_sub, zero_add] at h2
    rw [h3, hside]
    have h4 : 0 < Q.side := hi ▸ h3i
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hQmset : Qm.toSet = translateSet z Qm₀.toSet := by
    rw [← Cube.translate_toSet]
    congr 1
    ext j <;> simp [Cube.affineImage, hQm, hQm₀, hz]
  set E : Vec 2 → ℝ := fun x => vecDot (w.grad x) (matVecMul (symmPart (a.field x)) (w.grad x))
    with hE
  have hleft : interiorCaccioppoliCoreEnergy Q₀ A (Homogenization.cubeCenter Q₀) v =
      volumeAverage Qm.toSet E := by
    rw [hQmset, volumeAverage_translateSet, interiorCaccioppoliCoreEnergy,
      localizedCoeffEnergyValue, hcore]
    refine HDHC.volumeAverage_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (shiftCoeff_field z a)] with x hx
    change vecDot (w.grad (x + z)) (matVecMul (symmPart ((A.coeffOn Q₀).toCoeffField x))
      (w.grad (x + z))) = E (x + z)
    rw [hA Q₀, hx]
  -- the right side
  set G : Vec 2 → ℝ := fun x => (w.toFun x - c₀) ^ 2 with hG
  have hQfin : volume (openCubeSet Q₀) ≠ ⊤ := by
    rw [← Cube.toSet_ofLib]
    exact (Cube.ofLib Q₀).volume_ne_top
  have hright : interiorCaccioppoliParentOscillationL2Sq Q₀ A v ≤ volumeAverage Q.toSet G := by
    have hmean : Homogenization.Book.Ch01.Legacy.normalizedAverage Q₀ v.toH1.toFun =
        volumeAverage (openCubeSet Q₀) w₀.toFun :=
      Homogenization.cubeAverage_eq_integralAverage_openCubeSet Q₀ _
    have h1 := integralAverage_sq_sub_le hQfin (f := w₀.toFun) w₀.memL2 c₀
    rw [hset, volumeAverage_translateSet]
    refine le_of_eq_of_le ?_ h1
    rw [interiorCaccioppoliParentOscillationL2Sq, hmean]
    rfl
  -- the prefactor
  have hL0 : 0 ≤ LambdaS Q₀ s A := LambdaSq_finite_nonneg Q₀ A hs0 le_rfl
  have hl0 : 0 ≤ (lambdaS Q₀ s A)⁻¹ := inv_nonneg.2 (lambdaSq_finite_nonneg Q₀ A hs0 le_rfl)
  have hL : LambdaS Q₀ s A ≤ M * Λ := hup
  have hl : (lambdaS Q₀ s A)⁻¹ ≤ M * Λ := hlow
  have hΘ : ThetaRatio Q₀ s s A ≤ M * M * Λ ^ 2 := by
    refine (mul_le_mul hL hl hl0 (by positivity)).trans (le_of_eq ?_)
    ring
  have hΘ0 : 0 ≤ ThetaRatio Q₀ s s A := mul_nonneg hL0 hl0
  have h3 : (3 : ℝ) ^ (-2 * ((Q₀.scale : ℤ) : ℝ)) = (Q.side⁻¹) ^ 2 := by
    have h4 : -2 * ((Q₀.scale : ℤ) : ℝ) = ((-(i * 2) : ℤ) : ℝ) := by
      change -2 * (i : ℝ) = _
      push_cast
      ring
    rw [h4, Real.rpow_intCast, zpow_neg, zpow_mul, hi, inv_pow]
    rfl
  have hpow : (M * M * Λ ^ 2) ^ (s / σ) * (M * Λ) =
      (M * M) ^ (s / σ) * M * Λ ^ ((2 : ℝ) / (1 - γ)) := by
    have h1 : (Λ ^ 2 : ℝ) ^ (s / σ) * Λ = Λ ^ ((2 : ℝ) / (1 - γ)) := by
      rw [← Real.rpow_natCast_mul hΛ.le, ← Real.rpow_add_one hΛ.ne']
      congr 1
      have h2 : (1 : ℝ) - γ ≠ 0 := by linarith
      have h3 : σ = (1 - γ) / 2 := by rw [hσ, hs]; ring
      rw [h3, hs]
      push_cast
      field_simp
      ring
    rw [Real.mul_rpow (by positivity) (by positivity), ← h1]
    ring
  have hpre : caccioppoliPrefactor C₀ Q₀ A s s ≤
      c₁ * Λ ^ ((2 : ℝ) / (1 - γ)) * (Q.side⁻¹) ^ 2 := by
    have h5 : caccioppoliPrefactor C₀ Q₀ A s s =
        (C₀ / σ) ^ (2 + 4 * s / σ) * s ^ (-(2 * s / σ)) * (ThetaRatio Q₀ s s A) ^ (s / σ) *
          LambdaS Q₀ s A * (Q.side⁻¹) ^ 2 := by
      rw [← h3]
      rfl
    have h6 : (ThetaRatio Q₀ s s A) ^ (s / σ) * LambdaS Q₀ s A ≤
        (M * M) ^ (s / σ) * M * Λ ^ ((2 : ℝ) / (1 - γ)) := by
      rw [← hpow]
      exact mul_le_mul (Real.rpow_le_rpow hΘ0 hΘ (by positivity)) hL hL0 (by positivity)
    rw [h5, hc₁]
    calc _ = (C₀ / σ) ^ (2 + 4 * s / σ) * s ^ (-(2 * s / σ)) *
          ((ThetaRatio Q₀ s s A) ^ (s / σ) * LambdaS Q₀ s A) * (Q.side⁻¹) ^ 2 := by ring
      _ ≤ (C₀ / σ) ^ (2 + 4 * s / σ) * s ^ (-(2 * s / σ)) *
          ((M * M) ^ (s / σ) * M * Λ ^ ((2 : ℝ) / (1 - γ))) * (Q.side⁻¹) ^ 2 := by
        gcongr
      _ = _ := by ring
  -- conclusion
  have hG0 : 0 ≤ volumeAverage Q.toSet G :=
    mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have hosc0 : 0 ≤ interiorCaccioppoliParentOscillationL2Sq Q₀ A v :=
    mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
  have hfinal : volumeAverage Qm.toSet E ≤
      c₁ * Λ ^ ((2 : ℝ) / (1 - γ)) * (Q.side⁻¹) ^ 2 * volumeAverage Q.toSet G := by
    rw [← hleft]
    exact hcacc.trans (mul_le_mul hpre hright hosc0 (by positivity))
  have hside0 : 0 < Q.side := hi ▸ h3i
  have hroot : √(Λ ^ ((2 : ℝ) / (1 - γ))) = Λ ^ (1 / (1 - γ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hΛ.le]
    congr 1
    ring
  change √(volumeAverage Qm.toSet E) ≤ _ * √(volumeAverage Q.toSet G)
  refine (Real.sqrt_le_sqrt hfinal).trans ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hc₁0, hroot,
    Real.sqrt_sq (by positivity)]
  gcongr
  exact le_max_right _ _

end HDHC.Plane
