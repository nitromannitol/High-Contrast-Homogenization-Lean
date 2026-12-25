import HCPoly.Setup.AnalyticCarriers
import HDHCPlane.Defs.Data
import HDHCPlane.Dictionary.Law

/-!
# Ellipsoids, norms and solutions of `HCPoly` in our terms

Dictionary T3 and item T5. Theorem D of AKL uses the closed ellipsoid `ellipsoid ā r` and norms with
values in `[0, ∞]`; the text uses the open `E_r` and real norms. The statements below are what the
proof of `TheoremD.Stmt` needs.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

noncomputable section

/-! ## Names that agree by definition -/

theorem grad_eq_smoothGrad {d : ℕ} (f : Vec d → ℝ) :
    grad f = Homogenization.HighContrast.smoothGrad f := rfl

theorem isLocalTest_iff {d : ℕ} (U : Set (Vec d)) (φ : Vec d → ℝ) :
    IsLocalTest U φ ↔ Homogenization.HighContrast.IsLocalTest U φ :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem matSqrt_eq_psdSqrt {A : Mat 2} (hA : A.PosSemidef) :
    Homogenization.HighContrast.matSqrt A = psdSqrt A :=
  Homogenization.HighContrast.matSqrt_eq hA (psdSqrt_posSemidef A) (psdSqrt_mul_self hA)

/-- The equation of `HCPoly` contains the convergence of its integrals, so it implies ours. -/
theorem isWeakSol_of_isWeakSolutionOn {A : CoeffField 2} {U : Set (Vec 2)} {g : Vec 2 → Vec 2}
    (h : Homogenization.HighContrast.IsWeakSolutionOn A U g) : IsWeakSol A U g := by
  intro φ hφ
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    (h φ ((isLocalTest_iff U φ).1 hφ)).2
  change vecDot (matVecMul (A x) (g x)) (grad φ x) = vecDot (grad φ x) (matVecMul (A x) (g x))
  simp only [vecDot, mul_comm]

/-! ## Statements -/

/-- (T5)(a): the closed ellipsoid of `HCPoly` contains `E_r` and is larger by a null set only. -/
def EllipsoidClosed.Stmt : Prop :=
  ∀ (abar : Mat 2) (r : ℝ), (symmPart abar).PosDef → 0 < r →
    ellipse (shape (symmPart abar)) 0 r ⊆ Homogenization.HighContrast.ellipsoid abar r ∧
    volume (Homogenization.HighContrast.ellipsoid abar r \
      ellipse (shape (symmPart abar)) 0 r) = 0

/-- (T5)(b), (c) and the missing glue of I5: a solution `w ∈ H¹(E_r)` in the open `E_r` belongs to
the coefficient space `H¹_𝐚` of the closed ellipsoid and solves the equation of `HCPoly` there. -/
def ClosedSolution.Stmt : Prop :=
  ∀ (a : CoeffSpace 2) (abar : Mat 2) (r : ℝ), (symmPart abar).PosDef → 0 < r →
    ∀ w : H1Function (ellipse (shape (symmPart abar)) 0 r),
      IsWeakSol a.field (ellipse (shape (symmPart abar)) 0 r) w.grad →
        Homogenization.HighContrast.MemH1a a.field (Homogenization.HighContrast.ellipsoid abar r)
          w.toFun w.grad ∧
        Homogenization.HighContrast.IsWeakSolutionOn a.field
          (Homogenization.HighContrast.ellipsoid abar r) w.grad

/-- The energy norm of `HCPoly` on the closed ellipsoid is ours on `E_r`, for a field in `L²(E_r)`.
-/
def EnergyNormEq.Stmt : Prop :=
  ∀ (a : CoeffSpace 2) (abar : Mat 2) (r : ℝ), (symmPart abar).PosDef → 0 < r →
    ∀ g : Vec 2 → Vec 2,
      MemLp g 2 (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) →
        Homogenization.HighContrast.weightedGradNorm a.field
            (Homogenization.HighContrast.ellipsoid abar r) g =
          ENNReal.ofReal (energyNorm a.field (ellipse (shape (symmPart abar)) 0 r) g)

/-- The norm `H̲^{-1}(E_r)` of `HCPoly`, tested with `ψ η`, `ψ ∈ H¹₀(E_r)` and `η` constant: `|∫ ψ η
· F| ≤ |E_r|^{1/2} |η| (r⁻¹ ‖ψ‖₂ + ‖∇ψ‖₂) ‖F‖_{H̲^{-1}(E_r)}`. -/
def WeakNormPairing.Stmt : Prop :=
  ∀ (abar : Mat 2) (r N : ℝ), (symmPart abar).PosDef → 0 < r → 0 ≤ N →
    ∀ F : Vec 2 → Vec 2,
      MemLp F 2 (volume.restrict (ellipse (shape (symmPart abar)) 0 r)) →
      Homogenization.HighContrast.negOneNorm (Homogenization.HighContrast.ellipsoid abar r) F ≤
        ENNReal.ofReal N →
      ∀ (ψ : H10Function (ellipse (shape (symmPart abar)) 0 r)) (η : Vec 2),
        |∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x * vecDot η (F x)| ≤
          √(volume (ellipse (shape (symmPart abar)) 0 r)).toReal * vecLen η *
            (r⁻¹ * intNorm (ellipse (shape (symmPart abar)) 0 r) ψ.toFun +
              intNormVec (ellipse (shape (symmPart abar)) 0 r) ψ.grad) * N

/-- The growth of the Liouville class of `HCPoly`, on Euclidean balls, gives (b) of `p:input` on the
ellipses: if `r^{-5/4} ‖f‖_{B_r} → 0` then `r^{-5/4} ‖f‖_{E_r} → 0`, for `f ∈ L²_loc`. -/
def BallGrowth.Stmt : Prop :=
  ∀ (s : Mat 2), s.PosDef → ∀ f : Vec 2 → ℝ,
    (∀ K : Set (Vec 2), IsCompact K → MemLp f 2 (volume.restrict K)) →
    Filter.Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (-(1 + 1 / 4) : ℝ)) *
        Homogenization.HighContrast.normalizedL2Norm
          (Homogenization.HighContrast.euclideanBall 2 r) f) Filter.atTop (nhds 0) →
      Filter.Tendsto (fun r : ℝ => r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse (shape s) 0 r) f)
        Filter.atTop (nhds 0)

end

end HDHC.Plane
