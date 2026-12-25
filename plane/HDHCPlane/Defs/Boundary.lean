import HDHCPlane.Defs.Kernel

/-!
# The boundary estimate: cut-off functions and the three parts of `ℓ(v)`

In the text the correctors are those of `𝐚ᵀ` and `v` is a solution for `𝐚`. Here the correctors `φ,
σ` are those of the sample `𝐚` and `v` is a solution for `B = 𝐚ᵀ`; this is the text with `𝐚` and
`𝐚ᵀ` exchanged.
-/

open MeasureTheory

namespace HDHC.Plane

noncomputable section

/-- The distance of `x` to `ℝ² ∖ Q_L`: `L/2 - |x|_∞` in `Q_L`, and `0` outside. The norm of `Vec 2`
is the maximum norm. -/
def bdryDist (L : ℕ) (x : Vec 2) : ℝ := max 0 (L / 2 - ‖x‖)

/-- The properties of the functions `t` and `η` that are used; `C` bounds their second derivatives.
That such functions exist is `Cutoffs.Stmt`. -/
structure IsCutoff (C : ℝ) (L : ℕ) (t η : Vec 2 → ℝ) : Prop where
  contDiff_t : ContDiff ℝ (⊤ : ℕ∞) t
  two_le : ∀ x, 2 ≤ t x
  grad_t_le : ∀ x, vecLen (grad t x) ≤ 1
  hess_t_le : ∀ x, opNorm (hess t x) ≤ C
  /-- `t = 2` where the distance is at most `3/2`. -/
  t_eq_two : ∀ x, bdryDist L x ≤ 3 / 2 → t x = 2
  /-- `t ≥ dist - 1/2`, used. -/
  le_t : ∀ x, bdryDist L x - 1 / 2 ≤ t x
  contDiff_η : ContDiff ℝ (⊤ : ℕ∞) η
  η_nonneg : ∀ x, 0 ≤ η x
  η_le_one : ∀ x, η x ≤ 1
  η_eq_one : ∀ x, 3 / 2 ≤ bdryDist L x → η x = 1
  η_eq_zero : ∀ x, bdryDist L x ≤ 1 / 2 → η x = 0
  deriv_η_le : ∀ x, vecLen (grad η x) + opNorm (hess η x) ≤ C

/-- `f_1(x) = (φ_p * g_{t(x)²})(x)`, and `f_2` with `σ_p`. -/
def layerAverage (q : Mat 2) (t : Vec 2 → ℝ) (f : Vec 2 → ℝ) (x : Vec 2) : ℝ :=
  heat q (t x ^ 2) f x

/-- `ℓ_1 = ⨍_{Q_L} (1 - η) (s̄ p · ∇v - p · B ∇v)`. -/
def ellOne (L : ℕ) (B : CoeffField 2) (sbar : Mat 2) (η : Vec 2 → ℝ) (p : Vec 2)
    (dv : Vec 2 → Vec 2) : ℝ :=
  volumeAverage (centeredCube 2 L).toSet fun x =>
    (1 - η x) * (vecDot (matVecMul sbar p) (dv x) - vecDot p (matVecMul (B x) (dv x)))

/-- `ℓ_2 = ⨍_{Q_L} η (B ∇v · ∇f_1 - ∇v · R ∇f_2)`. -/
def ellTwo (L : ℕ) (B : CoeffField 2) (q : Mat 2) (t η : Vec 2 → ℝ) (φ σ : Vec 2 → ℝ)
    (dv : Vec 2 → Vec 2) : ℝ :=
  volumeAverage (centeredCube 2 L).toSet fun x =>
    η x * (vecDot (matVecMul (B x) (dv x)) (grad (layerAverage q t φ) x) -
      vecDot (dv x) (matVecMul rot (grad (layerAverage q t σ) x)))

/-- `ℓ_3 = -⨍_{Q_L} (φ - φ * g_4) B ∇v · ∇η + ⨍_{Q_L} (σ - σ * g_4) ∇v · R ∇η`. -/
def ellThree (L : ℕ) (B : CoeffField 2) (q : Mat 2) (η : Vec 2 → ℝ) (φ σ : Vec 2 → ℝ)
    (dv : Vec 2 → Vec 2) : ℝ :=
  -volumeAverage (centeredCube 2 L).toSet (fun x =>
      (φ x - heat q 4 φ x) * vecDot (matVecMul (B x) (dv x)) (grad η x)) +
    volumeAverage (centeredCube 2 L).toSet fun x =>
      (σ x - heat q 4 σ x) * vecDot (dv x) (matVecMul rot (grad η x))

end

end HDHC.Plane
