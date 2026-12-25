import HDHC.Bridge.Cubes
import HDHCPlane.Proofs.Cube.PairBound.Solution
import Homogenization.Book.Ch02.MultiscaleEllipticity
import Homogenization.Sobolev.H1.Translation

/-!
# Translation by a real vector

Helper of `Caccioppoli.Stmt`: the field `x ↦ 𝐚(x + z)`, its family of coefficients on the triadic
cubes of `CoarseGraining`, its matrices `A(Q)`, its solutions, and the averages.
-/

open MeasureTheory Homogenization.Book.Ch02
open Homogenization (TriadicCube openCubeSet translateSet H1Function)

namespace HDHC.Plane.P2

variable {d : ℕ}

/-- `𝐚(· + z)` as a point of the coefficient space. -/
noncomputable def shiftCoeff (z : Vec d) (a : CoeffSpace d) : CoeffSpace d :=
  ⟨a.1.compMeasurePreserving (fun x : Vec d => x + z)
      (measurePreserving_add_right (volume : Measure (Vec d)) z), by
    intro R hR
    obtain ⟨lam, Lam, hlam, hle, hell⟩ :=
      a.2 (R + ‖z‖) (lt_of_lt_of_le hR (le_add_of_nonneg_right (norm_nonneg _)))
    refine ⟨lam, Lam, hlam, hle, ?_⟩
    filter_upwards [AEEqFun.coeFn_compMeasurePreserving a.1
        (measurePreserving_add_right (volume : Measure (Vec d)) z),
      (measurePreserving_add_right (volume : Measure (Vec d))
        z).quasiMeasurePreserving.tendsto_ae hell] with x hfield hx hxb
    rw [hfield]
    refine hx (mem_ball_zero_iff.2 ?_)
    have hxn : ‖x‖ < R := mem_ball_zero_iff.1 hxb
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith only [hxn])⟩

theorem shiftCoeff_field (z : Vec d) (a : CoeffSpace d) :
    (shiftCoeff z a).field =ᵐ[volume] fun x => a.field (x + z) :=
  AEEqFun.coeFn_compMeasurePreserving a.1
    (measurePreserving_add_right (volume : Measure (Vec d)) z)

theorem responseMatrix_shiftCoeff (z : Vec d) (a : CoeffSpace d) (Q : Cube d) :
    responseMatrix Q.toSet (shiftCoeff z a).field =
      responseMatrix (Q.affineImage z 1).toSet a.field := by
  rw [Cube.translate_toSet, responseMatrix_translateSet]
  exact responseMatrix_congr_ae (ae_restrict_of_ae (shiftCoeff_field z a))

/-- The family of restrictions of a field to the triadic cubes. -/
theorem exists_coeffFamily (b : CoeffSpace d) :
    ∃ A : TriadicCoeffFamily d, ∀ R, (A.coeffOn R).toCoeffField = b.field := by
  have h : ∀ R : TriadicCube d, ∃ A : CoeffOn (cubeDomain R), A.toCoeffField = b.field := by
    intro R
    obtain ⟨lam, Lam, h1, h2, h3⟩ := b.exists_elliptic (Cube.ofLib R)
    rw [Cube.toSet_ofLib] at h3
    exact ⟨b.coeffOn (cubeDomain R) h1 h2 h3, rfl⟩
  choose A hA using h
  refine ⟨⟨A, fun {Q R} _ => ?_⟩, hA⟩
  unfold CoeffOn.RestrictsTo
  rw [hA, hA]

/-- Averages over a translated set. -/
theorem volumeAverage_translateSet (z : Vec d) (U : Set (Vec d)) (f : Vec d → ℝ) :
    volumeAverage (translateSet z U) f = volumeAverage U fun x => f (x + z) := by
  rw [volumeAverage, volumeAverage, Homogenization.volume_translateSet_eq,
    ← Homogenization.setIntegral_comp_addRight_translateSet]

/-- A solution of `𝐚` in `z + V` gives the solution `w(· + z)` of `𝐚(· + z)` in `V`. -/
theorem isWeakSol_shift {z : Vec d} {V : Set (Vec d)} {a : CoeffSpace d} {g : Vec d → Vec d}
    (h : IsWeakSol a.field (translateSet z V) g) :
    IsWeakSol (shiftCoeff z a).field V fun x => g (x + z) := by
  intro φ hφ
  have htest : IsLocalTest (translateSet z V) fun x => φ (x - z) := by
    refine ⟨hφ.contDiff.comp (contDiff_id.sub contDiff_const),
      hφ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z), fun x hx => ?_⟩
    rw [Homogenization.mem_translateSet_iff_sub_mem]
    refine hφ.tsupport_subset ?_
    change x ∈ tsupport (φ ∘ Homeomorph.subRight z) at hx
    rwa [tsupport_comp_eq_preimage] at hx
  have h1 := h _ htest
  rw [← Homogenization.setIntegral_comp_addRight_translateSet] at h1
  refine (integral_congr_ae ?_).trans h1
  filter_upwards [ae_restrict_of_ae (shiftCoeff_field z a)] with x hx
  have hgrad : grad (fun y => φ (y - z)) (x + z) = grad φ x := by
    funext i
    have h2 : fderiv ℝ (fun y => φ (y - z)) (x + z) = fderiv ℝ φ x := by
      rw [fderiv_comp_sub, add_sub_cancel_right]
    exact congrFun (congrArg DFunLike.coe h2) _
  rw [hx, hgrad]

/-- The average of `f` minimizes the mean square distance from `f` to the constants. -/
theorem integralAverage_sq_sub_le {U : Set (Vec d)} (hU : volume U ≠ ⊤) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) (c : ℝ) :
    volumeAverage U (fun x => (f x - volumeAverage U f) ^ 2) ≤
      volumeAverage U fun x => (f x - c) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict U) := ⟨by
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  rcases eq_or_ne (volume U).toReal 0 with h0 | h0
  · simp [volumeAverage, h0]
  set m := volumeAverage U f with hm
  have hfm : ∫ x in U, f x = (volume U).toReal * m := by
    rw [hm, volumeAverage, mul_inv_cancel_left₀ h0]
  have hI : ∀ t : ℝ, ∫ x in U, (f x - t) ^ 2 =
      (∫ x in U, f x ^ 2) - 2 * t * ((volume U).toReal * m) + (volume U).toReal * t ^ 2 := by
    intro t
    have h1 : Integrable (fun x => f x ^ 2) (volume.restrict U) := hf.integrable_sq
    have h2 : Integrable (fun x => 2 * t * f x) (volume.restrict U) :=
      (hf.integrable one_le_two).const_mul _
    have h3 : (fun x => (f x - t) ^ 2) = fun x => f x ^ 2 - 2 * t * f x + t ^ 2 := by
      funext x
      ring
    have h4 := integral_add (h1.sub h2) (integrable_const (μ := volume.restrict U) (t ^ 2))
    simp only [Pi.sub_apply] at h4
    rw [h3, h4, integral_sub h1 h2, integral_const_mul, integral_const, hfm]
    simp [Measure.real]
  simp only [volumeAverage]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hI, hI]
  nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := volume U)) (sq_nonneg (m - c))]

end HDHC.Plane.P2
