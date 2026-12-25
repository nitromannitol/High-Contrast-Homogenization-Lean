import HDHCPlane.Defs.Ellipse
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# The input from homogenization, as predicates

Nothing here refers to `HCPoly`. Each predicate has a part for one sample and a part for the law,
and is stated for one field. The statements for `𝐚ᵀ` are the same predicates for `transposeCoeff 𝐚`
and for the law of the transposed field.

The functions `φ_e` are linear in `e` by construction: a `Potential` has the two functions
`φ_{e_1}`, `φ_{e_2}` with their gradients, and `φ_e = e_1 φ_{e_1} + e_2 φ_{e_2}`.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

noncomputable section

/-! ## Families of functions that are linear in the slope -/

/-- Functions `f_{e_1}, f_{e_2}` on the plane with candidates for their gradients. -/
structure Potential where
  val : Fin 2 → Vec 2 → ℝ
  grad : Fin 2 → Vec 2 → Vec 2

namespace Potential

/-- `f_e = e_1 f_{e_1} + e_2 f_{e_2}`. -/
def valAt (φ : Potential) (e : Vec 2) (x : Vec 2) : ℝ := ∑ i, e i * φ.val i x

/-- `∇f_e = e_1 ∇f_{e_1} + e_2 ∇f_{e_2}`. -/
def gradAt (φ : Potential) (e : Vec 2) (x : Vec 2) : Vec 2 := ∑ i, e i • φ.grad i x

end Potential

/-- `W_e = 𝐚 (e + ∇φ_e) - s̄ e`. -/
def fluxError (A : CoeffField 2) (sbar : Mat 2) (φ : Potential) (e : Vec 2) (x : Vec 2) : Vec 2 :=
  matVecMul (A x) (e + φ.gradAt e x) - matVecMul sbar e

/-- `Z_e = (e + ∇φ_e, 𝐚 (e + ∇φ_e))`. -/
def corrPair (A : CoeffField 2) (φ : Potential) (e : Vec 2) : Vec 2 → BlockVec 2 :=
  solPair A fun x => e + φ.gradAt e x

/-! ## Proposition `p:input` -/

/-- (b), (c) and (d) of `p:input`, for one sample `𝐚`, with the matrix `ā = s̄ + k̄`, the radius
`𝒳₀` and the correctors `φ_e`. The ellipses are those of `s̄` about the origin. In (c) the test
field is `ψ η` with `ψ ∈ H¹₀(E_r)` and a constant vector `η`; every field in `H¹₀(E_r; ℝ²)` is the
sum of two of these. -/
structure IsCorrector (κ C : ℝ) (abar : Mat 2) (X : ℝ) (φ : Potential) (a : CoeffSpace 2) :
    Prop where
  one_le : 1 ≤ X
  /-- (b): `φ_e ∈ H¹_loc(ℝ²)`. -/
  isH1Loc : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)
  /-- (b): `-div 𝐚 (e + ∇φ_e) = 0` in `ℝ²`. -/
  equation : ∀ e : Vec 2, IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x
  /-- (b): `r^{-5/4} ‖φ_e‖_{E_r} → 0`. -/
  growth : ∀ e : Vec 2, Filter.Tendsto
    (fun r : ℝ => r ^ (-(5 / 4) : ℝ) * l2Norm (ellipse (shape (symmPart abar)) 0 r) (φ.valAt e))
    Filter.atTop (nhds 0)
  /-- (c). -/
  weak : ∀ r : ℝ, X ≤ r → ∀ (ψ : H10Function (ellipse (shape (symmPart abar)) 0 r)) (η e : Vec 2),
    |∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
        vecDot η (matVecMul (psdSqrt (symmPart abar)) (φ.gradAt e x))| +
      |∫ x in ellipse (shape (symmPart abar)) 0 r, ψ.toFun x *
        vecDot η (matVecMul (psdSqrt (symmPart abar))⁻¹
          (matVecMul (a.field x - skewPart abar) (e + φ.gradAt e x) -
            matVecMul (symmPart abar) e))| ≤
      C * √(vecDot e (matVecMul (symmPart abar) e)) * (X / r) ^ κ *
        √(volume (ellipse (shape (symmPart abar)) 0 r)).toReal * vecLen η *
        (intNorm (ellipse (shape (symmPart abar)) 0 r) ψ.toFun +
          r * intNormVec (ellipse (shape (symmPart abar)) 0 r) ψ.grad)
  /-- (d), with one slope `ξ` for all radii. -/
  regularity : ∀ ϱ : ℝ, X ≤ ϱ → ∀ w : H1Function (ellipse (shape (symmPart abar)) 0 ϱ),
    IsWeakSol a.field (ellipse (shape (symmPart abar)) 0 ϱ) w.grad →
      ∃ ξ : Vec 2, ∀ r : ℝ, X ≤ r → r ≤ ϱ →
        energyNorm a.field (ellipse (shape (symmPart abar)) 0 r)
            (fun x => w.grad x - ξ - φ.gradAt ξ x) ≤
          C * (r / ϱ) ^ (99 / 100 : ℝ) *
            energyNorm a.field (ellipse (shape (symmPart abar)) 0 ϱ) w.grad

/-- The random objects of `p:input`. -/
structure InputData where
  abar : Mat 2
  Ω : Set (CoeffSpace 2)
  X : CoeffSpace 2 → ℝ
  phi : CoeffSpace 2 → Potential

/-- Proposition `p:input` for the law `P`. The source scale is `S` and the reference contrast is
`Pi`. The moments of `𝒳₀` are written as norms: `𝔼 𝒳₀^a ≤ (M_a Π^m)^a` for every finite `a ≥ 1`;
since `𝒳₀ ≥ 1`, this covers `0 < a < 1`. -/
structure IsInput (κ C : ℝ) (m : ℕ) (M : ℝ≥0∞ → ℝ) (Pi : ℝ) (P : Measure (CoeffSpace 2))
    (S : CoeffSpace 2 → ℝ) (I : InputData) : Prop where
  /-- `s̄` is symmetric (by definition) and positive definite. -/
  posDef : (symmPart I.abar).PosDef
  measurableSet : MeasurableSet I.Ω
  ae_mem : ∀ᵐ a ∂P, a ∈ I.Ω
  invariant : ∀ n : Fin 2 → ℤ, translateCoeff n ⁻¹' I.Ω = I.Ω
  measurable_X : Measurable I.X
  source_le : ∀ a, S a ≤ I.X a
  /-- (a). -/
  moment : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → eLpNorm I.X p P ≤ ENNReal.ofReal (M p * Pi ^ m)
  /-- (b): the gradients are stationary. -/
  stationary : ∀ a ∈ I.Ω, ∀ (n : Fin 2 → ℤ) (i : Fin 2),
    (I.phi (translateCoeff n a)).grad i =ᵐ[volume] fun x => (I.phi a).grad i (x + intVec n)
  isCorrector : ∀ a ∈ I.Ω, IsCorrector κ C I.abar (I.X a) (I.phi a) a

/-! ## Proposition `p:data` -/

/-- The constants of (D1)-(D8): `γ`, `κ(γ)`, the power `m(γ)` of `Λ`, and `C(γ)`. -/
structure Consts where
  γ : ℝ
  κ : ℝ
  m : ℕ
  C : ℝ

/-- The ranges of the constants. -/
structure Consts.IsValid (c : Consts) : Prop where
  γ_nonneg : 0 ≤ c.γ
  γ_lt_one : c.γ < 1
  κ_pos : 0 < c.κ
  κ_le : c.κ ≤ 1 / 4
  one_le_C : 1 ≤ c.C

/-- `s̄` is symmetric, `Λ⁻¹ I ≤ s̄ ≤ Λ I`, `I ≤ 𝐪 ≤ Λ I`. -/
structure IsHomMatrix (Λ : ℝ) (sbar : Mat 2) : Prop where
  one_le : 1 ≤ Λ
  isSymm : sbar.transpose = sbar
  ge : ∀ x : Vec 2, Λ⁻¹ * vecNormSq x ≤ vecDot x (matVecMul sbar x)
  le : ∀ x : Vec 2, vecDot x (matVecMul sbar x) ≤ Λ * vecNormSq x
  isShape : IsShape (shape sbar) Λ

/-- (D4)-(D8), for one sample `𝐚`, with the correctors `φ_e`, the stream functions `σ_e` (`W_e = R
∇σ_e`), and the numbers `𝒳(n)` and `H_n`, `n ∈ ℤ²`. For a real point `y`, `𝒳(y) = X (nearest 1 y)`.
In (D6) the test field is `ψ η`, `ψ ∈ H¹₀(E_r(y))`. -/
structure IsHomSample (c : Consts) (Λ : ℝ) (sbar : Mat 2) (a : CoeffSpace 2) (φ σ : Potential)
    (X H : (Fin 2 → ℤ) → ℝ) : Prop where
  isHomMatrix : IsHomMatrix Λ sbar
  one_le_X : ∀ n, 1 ≤ X n
  one_le_H : ∀ n, 1 ≤ H n
  /-- (D4): `n + Q_1` is `Λ H_n`-good. -/
  cell_good : ∀ n : Fin 2 → ℤ, IsGood c.γ (Λ * H n) (unitCell n) a
  /-- (D4): `n + Q_{3^i}` is `Λ`-good if `3^i ≥ 𝒳(n)`. -/
  cube_good : ∀ (n : Fin 2 → ℤ) (i : ℤ), X n ≤ (3 : ℝ) ^ i → IsGood c.γ Λ (latticeCube n i) a
  /-- (D4): every `r ≥ 𝒳(y)` is admissible at `y`. -/
  admissible : ∀ (y : Vec 2) (r : ℝ), X (nearest 1 y) ≤ r →
    IsAdmissible c.γ Λ (shape sbar) a y r
  /-- (D5): `φ_e ∈ H¹_loc`. -/
  isH1Loc : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)
  /-- (D5): `div W_e = 0`, that is, `div 𝐚 (e + ∇φ_e) = 0`. -/
  equation : ∀ e : Vec 2, IsWeakSol a.field Set.univ fun x => e + φ.gradAt e x
  /-- `σ_e ∈ H¹_loc`. -/
  stream_isH1Loc : ∀ i, IsH1Loc Set.univ (σ.val i) (σ.grad i)
  /-- `W_e = R ∇σ_e`. -/
  stream : ∀ e : Vec 2,
    fluxError a.field sbar φ e =ᵐ[volume] fun x => matVecMul rot (σ.gradAt e x)
  /-- (D6). -/
  weak : ∀ (y : Vec 2) (r : ℝ), X (nearest 1 y) ≤ r →
    ∀ (ψ : H10Function (ellipse (shape sbar) y r)) (η e : Vec 2),
      |∫ x in ellipse (shape sbar) y r, ψ.toFun x * vecDot η (φ.gradAt e x)| +
        |∫ x in ellipse (shape sbar) y r, ψ.toFun x *
          vecDot η (fluxError a.field sbar φ e x)| ≤
        c.C * Λ ^ c.m * vecLen e * (X (nearest 1 y) / r) ^ c.κ * r * vecLen η *
          (intNorm (ellipse (shape sbar) y r) ψ.toFun +
            r * intNormVec (ellipse (shape sbar) y r) ψ.grad)
  /-- (D7), the energy. -/
  energy : ∀ (y : Vec 2) (r : ℝ), X (nearest 1 y) ≤ r → ∀ e : Vec 2,
    pairNorm a.field (ellipse (shape sbar) y r) (corrPair a.field φ e) ≤
      c.C * Λ ^ c.m * vecLen e
  /-- (D7), sublinearity. -/
  sublinear : ∀ y e : Vec 2, Filter.Tendsto
    (fun r : ℝ => r⁻¹ * oscNorm (ellipse (shape sbar) y r) (φ.valAt e)) Filter.atTop (nhds 0)
  /-- (D8), with one slope `ξ` for all radii. -/
  regularity : ∀ (y : Vec 2) (ϱ : ℝ), 4 * X (nearest 1 y) ≤ ϱ →
    ∀ w : H1Function (ellipse (shape sbar) y ϱ),
      IsWeakSol a.field (ellipse (shape sbar) y ϱ) w.grad →
        ∃ ξ : Vec 2, ∀ r : ℝ, X (nearest 1 y) ≤ r → r ≤ ϱ / 4 →
          energyNorm a.field (ellipse (shape sbar) y r)
              (fun x => w.grad x - ξ - φ.gradAt ξ x) ≤
            c.C * (r / ϱ) ^ (99 / 100 : ℝ) *
              energyNorm a.field (ellipse (shape sbar) y ϱ) w.grad

/-- The random objects of `p:data` for one field: `s̄`, `Ω₀`, `𝒳 = 𝒳(0)`, `H = H_0`, the correctors
and their stream functions. By (D3), `𝒳(n) = 𝒳 ∘ τ_n` and `H_n = H ∘ τ_n`. -/
structure HomData where
  sbar : Mat 2
  Ω : Set (CoeffSpace 2)
  X : CoeffSpace 2 → ℝ
  H : CoeffSpace 2 → ℝ
  phi : CoeffSpace 2 → Potential
  sig : CoeffSpace 2 → Potential

/-- `𝒳(y)` for a real point `y`. -/
def HomData.XAt (D : HomData) (y : Vec 2) (a : CoeffSpace 2) : ℝ :=
  D.X (translateCoeff (nearest 1 y) a)

/-- (D1)-(D8), for the law `P` of the field. The numbers `M p` are the constants `C(a, γ, K)` of
(D3), the only place where `K` enters. The moments are written as norms: `𝔼 𝒳^a ≤ (M_a Λ^m)^a` for
every finite `a ≥ 1`; since `𝒳, H ≥ 1`, this covers `0 < a < 1`. -/
structure IsHomLaw (c : Consts) (M : ℝ≥0∞ → ℝ) (Λ : ℝ) (P : Measure (CoeffSpace 2))
    (D : HomData) : Prop where
  /-- (D1). -/
  isProbabilityMeasure : IsProbabilityMeasure P
  isStationary : IsStationaryLaw P
  isUnitRange : IsUnitRangeLaw P
  measurableSet : MeasurableSet D.Ω
  ae_mem : ∀ᵐ a ∂P, a ∈ D.Ω
  invariant : ∀ n : Fin 2 → ℤ, translateCoeff n ⁻¹' D.Ω = D.Ω
  /-- (D3). -/
  measurable_X : Measurable D.X
  measurable_H : Measurable D.H
  moment_X : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → eLpNorm D.X p P ≤ ENNReal.ofReal (M p * Λ ^ c.m)
  moment_H : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → eLpNorm D.H p P ≤ ENNReal.ofReal (M p)
  /-- (D5): `V_e` for `τ_n 𝐚` is `V_e(· + n)`. The same for `W_e` follows. -/
  grad_stationary : ∀ a ∈ D.Ω, ∀ (n : Fin 2 → ℤ) (i : Fin 2),
    (D.phi (translateCoeff n a)).grad i =ᵐ[volume] fun x => (D.phi a).grad i (x + intVec n)
  /-- (D2), (D4)-(D8) for every sample in `Ω₀`. -/
  isHomSample : ∀ a ∈ D.Ω, IsHomSample c Λ D.sbar a (D.phi a) (D.sig a)
    (fun n => D.X (translateCoeff n a)) fun n => D.H (translateCoeff n a)

end

end HDHC.Plane
