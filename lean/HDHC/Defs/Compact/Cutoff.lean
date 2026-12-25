module

public import HDHC.Defs.Cell.Boundary
public import HDHC.Defs.Compact.Fields

/-!
# The compatible correction for a smooth cutoff

All means are taken with one fixed bump `χ`. A mean of length matrix `L` is `kernelMean χ L`; the
first mean of a chain may be the identity, so the inner mean of a difference is an `Option`.
Integrals over an `ε`-square are written as integrals over the unit cell, in which the coordinate
normal to the face is replaced by zero. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-! ## Differences of means and their potentials, C9 -/

/-- The gradient, as a vector. -/
def vecGrad (f : Vec d → ℝ) (x : Vec d) : Vec d := fun i => fderiv ℝ f x (Pi.single i 1)

/-- The mean `P_L`, or the identity for `none`. -/
def optMean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (χ : Vec d → ℝ) :
    Option (Mat d) → (Vec d → V) → Vec d → V
  | none, g => g
  | some L, g => kernelMean χ L g

/-- `(I - P') P g`, `P` the inner mean and `P' = P_{L'}`. -/
def meanDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (χ : Vec d → ℝ)
    (o : Option (Mat d)) (L' : Mat d) (g : Vec d → V) (x : Vec d) : V :=
  optMean χ o g x - kernelMean χ L' (optMean χ o g) x

/-- `D = P (J - K' F)`. -/
def driftField (χ : Vec d → ℝ) (o : Option (Mat d)) (K' : Mat d) (F J : Vec d → Vec d) :
    Vec d → Vec d := optMean χ o fun x => J x - K' *ᵥ F x

/-- `σ_{ij}(x) = ∫ ρ'(y) ∫_0^1 (y_j D_i - y_i D_j)(x - s y) ds dy`, (7.11), `ρ'` the kernel of
`P_{L'}`. -/
def skewPotential (χ : Vec d → ℝ) (L' : Mat d) (D : Vec d → Vec d) (x : Vec d) : Mat d :=
  Matrix.of fun i j => ∫ y, (L'.det⁻¹ * χ (L'⁻¹ *ᵥ y)) *
    ∫ s in (0 : ℝ)..1, (y j * D (x - s • y) i - y i * D (x - s • y) j)

/-- `B = φ K'∇θ + σ ∇θ`, (7.12), for the difference `(I - P') P`. -/
def cutField (χ : Vec d → ℝ) (o : Option (Mat d)) (L' K' : Mat d) (θ Φ : Vec d → ℝ)
    (F J : Vec d → Vec d) (x : Vec d) : Vec d :=
  meanDiff χ o L' Φ x • (K' *ᵥ vecGrad θ x) +
    skewPotential χ L' (driftField χ o K' F J) x *ᵥ vecGrad θ x

/-- One signed term `ς (I - P_{outer}) P_{inner}` with its skew matrix. -/
structure MeanTerm (d : ℕ) where
  sign : ℝ
  inner : Option (Mat d)
  outer : Mat d
  skew : Mat d

/-- The terms of `I - P_m` for the means `P_i = P_{L i}`, `i ≤ m`: first `I - P_0`, with skew matrix
zero, then `P_i - P_{i+1} = (I - P_{i+1}) P_i - (I - P_i) P_{i+1}` for `i < m`, with the skew
matrices `K i true` and `K i false`. (The text has `P_0 = I` and counts the means from one.) -/
def chainTerm {m : ℕ} (L : Fin (m + 1) → Mat d) (K : Fin m → Bool → Mat d) :
    Option (Fin m × Bool) → MeanTerm d
  | none => ⟨1, none, L 0, 0⟩
  | some (i, true) => ⟨1, some (L i.castSucc), L i.succ, K i true⟩
  | some (i, false) => ⟨-1, some (L i.succ), L i.castSucc, K i false⟩

/-! ## Integrals over faces and transfers -/

/-- The point of the `ε`-square of the terminal `a` with the coordinates `t ∈ [-1/2, 1/2]^d`; the
coordinate `t_{a.dir}` is not used. It is relative to the center of the cell. -/
def squarePoint (a : Terminal d n) (t : Vec d) : Vec d :=
  a.point + mesh n • Function.update t a.dir 0

/-- `face(V)`: the integral of `V · n_C` over each `ε`-square of the boundary of the cell `z`. -/
def faceFlux (V : Vec d → Vec d) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  contactArea d n * ∫ t in closedCell d, vecDot (V (intVec z + squarePoint a t)) a.normal

/-- The path from the cell `z` to the cell `w` changes the coordinates one after the other, in their
order. The number is `1` if it goes from `u` to `u + e_j`, `-1` if it goes from `u + e_j` to `u`,
and `0` otherwise. -/
def pathCrossing (z w u : Fin d → ℤ) (j : Fin d) : ℝ :=
  if (∀ i < j, u i = w i) ∧ ∀ i > j, u i = z i then
    if z j ≤ u j ∧ u j < w j then 1 else if w j ≤ u j ∧ u j < z j then -1 else 0
  else 0

/-- The current that moves the amount `q z w` from the cell `z` to the cell `w`, for all `z`, `w`,
with constant density on the faces crossed by the paths. -/
def transferCurrent (q : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (u : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  -(a.sign * contactArea d n *
    ∑' z, ∑' w, pathCrossing z w (glue u a).1 a.dir * q z w)

/-! ## The correction, C10 -/

/-- The data of C10: the bumps `ρ` and `χ`, the cutoff `θ`, the load `(a, c)`, the voltage `v`, the
currents `H`, and the chain of means. -/
structure CutData (d n m : ℕ) where
  ρ : Vec d → ℝ
  χ : Vec d → ℝ
  θ : Vec d → ℝ
  a : Vec d
  c : Vec d
  v : Contact d n → ℝ
  H : (Fin d → ℤ) → Terminal d n → ℝ
  L : Fin (m + 1) → Mat d
  K : Fin m → Bool → Mat d

namespace CutData

variable {m : ℕ} (X : CutData d n m)

/-- `θ̄ = ρ * θ`. -/
def θbar : Vec d → ℝ := kernelMean X.ρ 1 X.θ

/-- `Φ = 𝓟φ`, `v = a · x + φ`. -/
def Φ : Vec d → ℝ := potential X.a X.v

/-- `F = ∇Φ`. -/
def F : Vec d → Vec d := vecGrad X.Φ

/-- `J`, (7.5). -/
def J : Vec d → Vec d := fluxField X.ρ X.c X.H

/-- `PΦ` for the last mean `P` of the chain. -/
def meanPot : Vec d → ℝ := kernelMean X.χ (X.L (Fin.last m)) X.Φ

/-- `PJ` for the last mean `P` of the chain. -/
def meanFlux : Vec d → Vec d := kernelMean X.χ (X.L (Fin.last m)) X.J

/-- `φ_{i,ς}`. -/
def termPot (k : Option (Fin m × Bool)) : Vec d → ℝ :=
  let T := chainTerm X.L X.K k
  meanDiff X.χ T.inner T.outer X.Φ

/-- `B_{i,ς}`. -/
def termField (k : Option (Fin m × Bool)) : Vec d → Vec d :=
  let T := chainTerm X.L X.K k
  cutField X.χ T.inner T.outer T.skew X.θ X.Φ X.F X.J

/-- `τ`: the amount `∫_{C_w} J_z · ∇θ` goes from `z` to `w`. -/
def shift : (Fin d → ℤ) → Terminal d n → ℝ :=
  transferCurrent fun z w => ∫ y in closedCell d,
    vecDot (cellFlux X.ρ X.c (X.H z) z (intVec w + y)) (vecGrad X.θ (intVec w + y))

/-- The current `h = θ̄ (H - H⁰) + τ + Σ ς face(B_{i,ς}) - face(θ PJ)`. -/
def current (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  X.θbar (intVec z + a.point) * (X.H z a - flatCurrent X.c a) + X.shift z a +
    ∑ k, (chainTerm X.L X.K k).sign * faceFlux (X.termField k) z a -
    faceFlux (fun y => X.θ y • X.meanFlux y) z a

/-- The voltage `y = θ̄ (φ - G)`. Closing (a) is `G = c₀`, closing (b) is `G = PΦ`. -/
def voltage (G : Vec d → ℝ) (y : Contact d n) : ℝ :=
  X.θbar y.point * (X.v y - vecDot X.a y.point - G y.point)

/-- `v(z) = a · z + Φ(z)`. -/
def cellValue (z : Fin d → ℤ) : ℝ := vecDot X.a (intVec z) + X.Φ (intVec z)

/-- `ε(x) = θ̄(x) - θ(z) - ∇θ(z) · (x - z)`. -/
def taylorError (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  X.θbar (intVec z + a.point) - X.θ (intVec z) - vecDot (vecGrad X.θ (intVec z)) a.point

/-- The residual voltage `r_C` for the closing (a). -/
def residualConst (c₀ : ℝ) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  (X.Φ (intVec z) - c₀) * X.taylorError z a

/-- The residual voltage `r_C` for the closing (b). -/
def residualMean (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  (X.Φ (intVec z) - X.meanPot (intVec z)) * X.taylorError z a -
    (X.θbar (intVec z + a.point) * (X.meanPot (intVec z + a.point) - X.meanPot (intVec z)) -
      X.θ (intVec z) * vecDot (vecGrad X.meanPot (intVec z)) a.point)

/-- The hypotheses of C10. -/
structure IsAdmissible : Prop where
  bump_ρ : IsBump X.ρ
  bump_χ : IsBump X.χ
  contDiff : ContDiff ℝ ∞ X.θ
  hasCompactSupport : HasCompactSupport X.θ
  isCurrentField : IsCurrentField X.H
  posDef : ∀ i, (X.L i).PosDef
  isSkew : ∀ i e, IsSkewMat (X.K i e)

end CutData

/-- The data of C10 for the minimizing pair `X_U` of the load `b`, in one sample. -/
def minCut {m : ℕ} {S : Type*} (F : Level d n S) (ρ χ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (L : Fin (m + 1) → Mat d) (K : Fin m → Bool → Mat d)
    (x : Sample d S) : CutData d n m :=
  ⟨ρ, χ, θ, b.1, b.2, u₁ x + u₂ x, pairCurrent F (u₁ x) (u₂ x) x, L, K⟩

/-- `|θ| + w |∇θ| + w² |∇²θ| ≲ Θ`: a smooth function with derivatives of order at most two on the
isotropic scale `w`. -/
structure IsSmoothAt (w Θ : ℝ) (θ : Vec d → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  deriv_le : ∀ k ≤ 2, ∀ (j : Fin k → Fin d) x, |coordDeriv (w • 1) j θ x| ≤ Θ

/-! ## Centered prices, C11 -/

/-- `r^c = r - ω (Σ r) / (2d)`, a current of total zero. -/
def centerCurrent (r : Terminal d n → ℝ) : Terminal d n → ℝ :=
  fun a => r a - contactArea d n * (∑ b, r b) / (2 * d)

/-- `Q_U^c(ℓ, r) = Q_U(ℓ, r^c)`. -/
def centeredPrice (U : ℝ) (A : CellMap d n) (ℓ r : Terminal d n → ℝ) : ℝ :=
  unitPrice U A ℓ (centerCurrent r)

end

end HDHC
