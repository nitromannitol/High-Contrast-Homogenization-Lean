module

public import HDHC.Defs.Compact.Minimum
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The minimizing pair, its two continuous fields, and the interfaces FLAT, GAIN and TAIL
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-! ## Kernels -/

/-- `𝔎_m`, D9: smooth signed kernels supported in the unit ball, with derivatives of order at most
`m` bounded by one. -/
def IsKernel (m : ℕ) (χ : Vec d → ℝ) : Prop := IsCutoff 1 0 m χ

/-- An even probability density in `C_c^∞(B(0,1))`. The two fixed densities `χ₀` and `ρ` of D9 are
quantified before all constants. -/
structure IsBump (χ : Vec d → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  support : tsupport χ ⊆ ellipsoid 0 1
  nonneg : ∀ x, 0 ≤ χ x
  even : ∀ x, χ (-x) = χ x
  integral : ∫ x, χ x = 1

/-- `P^χ_L g (x) = ∫ (det L)⁻¹ χ(L⁻¹ (x - y)) g(y) dy`. -/
def kernelMean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (χ : Vec d → ℝ) (L : Mat d)
    (g : Vec d → V) (x : Vec d) : V :=
  ∫ y, (L.det⁻¹ * χ (L⁻¹ *ᵥ (x - y))) • g y

/-! ## The minimizing pair -/

/-- The two solutions `u_+`, `u_-` whose sum is the voltage of `X_U` for the load `b`, (6.20). -/
structure IsMinimizer [MeasurableSpace S] (V : CellEnv d S) (F : Level d n S) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) : Prop where
  forward : (F.bareEnv V).IsSolution F.U (splitSlope F.T F.Km b.1 b.2 1) u₁
  adjoint : (F.bareEnv V).transpose.IsSolution F.U (splitSlope F.T F.Km b.1 b.2 (-1)) u₂

/-- The current `H = Λ_U u_+ - Λ_U^T u_-` of `X_U`. -/
def pairCurrent (F : Level d n S) (u₁ u₂ : Contact d n → ℝ) (x : Sample d S) (z : Fin d → ℤ) :
    Terminal d n → ℝ :=
  √F.U • (F.field x z *ᵥ cellVolt u₁ z - (F.field x z)ᵀ *ᵥ cellVolt u₂ z)

/-- `Φ = 𝓟φ`, where `a · x + φ` is the voltage `v`. -/
def potential (a : Vec d) (v : Contact d n → ℝ) : Vec d → ℝ :=
  interp fun y => v y - vecDot a y.point

/-- `F = ∇Φ`; it is used almost everywhere only. -/
def gradField (a : Vec d) (v : Contact d n → ℝ) (x : Vec d) : Vec d :=
  fun i => fderiv ℝ (potential a v) x (Pi.single i 1)

/-- `J_z` of (7.5) for the current `H` of the cell `z` and the flat current of `c`. -/
def cellFlux (ρ : Vec d → ℝ) (c : Vec d) (H : Terminal d n → ℝ) (z : Fin d → ℤ)
    (x : Vec d) : Vec d :=
  ∑ y, ((H y - flatCurrent c y) * ∫ t in (0 : ℝ)..1, ρ (x - intVec z - t • y.point)) • y.point

/-- `J = Σ_z J_z`. -/
def fluxField (ρ : Vec d → ℝ) (c : Vec d) (H : (Fin d → ℤ) → Terminal d n → ℝ)
    (x : Vec d) : Vec d :=
  ∑' z, cellFlux ρ c (H z) z x

/-- The field `F` of `X_U` for the load `b`, as a function of the sample. -/
def minGrad (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) :
    Vec d → Vec d := gradField b.1 (u₁ x + u₂ x)

/-- The field `J` of `X_U` for the load `b`, as a function of the sample. -/
def minFlux (F : Level d n S) (ρ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → Vec d :=
  fluxField ρ b.2 (pairCurrent F (u₁ x) (u₂ x) x)

/-! ## The interfaces -/

/-- The second moment `𝔼 |X|²` of a random vector. -/
def meanNormSq [MeasurableSpace S] (V : CellEnv d S) (X : Sample d S → Vec d) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (vecNormSq (X x)) ∂V.law

/-- `FLAT(s)`, D11, for the class constant `c`: isotropic means at the length `U^s`, with their
derivatives of order at most `d + 2`, are bounded up to a loss. -/
def HasFlat (d : ℕ) (𝔟 : CompactBase) (s c : ℝ) : Prop :=
  ∀ χ₀ ρ : Vec d → ℝ, IsBump χ₀ → IsBump ρ → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ k ≤ d + 2, ∀ (j : Fin k → Fin d) (x : Vec d),
      let L : Mat d := (F.U ^ s) • 1
      meanNormSq V (fun s' => coordDeriv L j (kernelMean χ₀ L (minGrad b u₁ u₂ s')) x) +
          meanNormSq V (fun s' => coordDeriv L j (kernelMean χ₀ L (minFlux F ρ b u₁ u₂ s')) x) ≤
        lossFactor K F.U C δ

/-- `GAIN(β, m₀, e; η, g)`, D11, for all `c` and `E ≥ E₀(e, c)`: means at the level `W = U^{1-η}`
are smaller than the root mean square by the power `U^{-g}`. It is proved for `d ≥ 4` in `LongGain`
(C19b), and for `d = 3` in Appendix C. -/
def HasGain (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) (β e : ℝ) (m₀ : ℕ) (η g : ℝ) : Prop :=
  ∀ χ₀ ρ : Vec d → ℝ, IsBump χ₀ → IsBump ρ → ∀ c E : ℝ, 1 ≤ c → E₀ e c ≤ E → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F W : Level d n S, IsLevel V c F → IsLevel V c W →
    IsReduction V 𝔟.compare W F → W.U = F.U ^ (1 - η) →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ k ≤ m₀ + d + 2, ∀ (j : Fin k → Fin d) (x : Vec d),
      let L := W.L β e E K
      meanNormSq V (fun s' => W.A *ᵥ coordDeriv L j (kernelMean χ₀ L (minGrad b u₁ u₂ s')) x) ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ (1 - 2 * g)) ∧
      meanNormSq V (fun s' => W.A⁻¹ *ᵥ coordDeriv L j (kernelMean χ₀ L
          fun y => minFlux F ρ b u₁ u₂ s' y - W.Km *ᵥ minGrad b u₁ u₂ s' y) x) ≤
        ENNReal.ofReal ((2 * K) ^ C * F.U ^ (1 - 2 * g) / W.U)

/-- `TAIL(ζ)`, D11, for the class constant `c` and the derivative order `h`: means over long
ellipsoids decay like `l^{-1-ζ}`, uniformly in `l`. The power `a` of the weight of any cell `z` may
be inserted, uniformly in `x` and `z`; `a = 0` is the bound without weights. -/
def HasTail (d : ℕ) (𝔟 : CompactBase) (h : ℕ) (ζ c : ℝ) : Prop :=
  ∀ ρ : Vec d → ℝ, IsBump ρ → ∀ M₁ a : ℝ, 0 ≤ M₁ → 0 ≤ a → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
    ∀ b u₁ u₂, F.form b = 1 → IsMinimizer V F b u₁ u₂ →
    ∀ (A : Mat d) (l : ℝ) (χ : Vec d → ℝ), A.PosDef →
      opNorm A + opNorm A⁻¹ ≤ (2 * K * F.U) ^ M₁ → 1 ≤ l → HasRadiusGE (l • A) 1 →
      IsKernel (h + 1) χ → ∀ (x : Vec d) (z : Fin d → ℤ),
        ∫⁻ s', ENNReal.ofReal (V.weight (s' z) ^ a *
            (vecNormSq (kernelMean χ (l • A) (minGrad b u₁ u₂ s') x) +
              vecNormSq (kernelMean χ (l • A) (minFlux F ρ b u₁ u₂ s') x))) ∂V.law ≤
          ENNReal.ofReal ((2 * K * F.U) ^ C * l ^ (-1 - ζ))

end

end HDHC
