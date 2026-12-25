module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.Exterior.Class

/-!
# The trial on a cube: ramps, strips, bands and costs

* A pair on the cells of a cube is given by a voltage `f z a` and a current `h z a` on each cell;
  the voltage of a cell matters only up to a constant.
* The strip of a level is the part of the trial that contains the cutoff `ξ_U`. All its terms are
  `CutData` of C10 with `ξ_U` in place of `θ`; for the top level `ξ = θ - 1`.
* A band is the difference `P_l - P_{2l}` of two means, returned to the trial by a ramp.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-! ## Ramps and strips, X4 and X5 -/

/-- The points of the cube of `L^d` cells whose distance to every face is at least `a`. -/
def innerBox (z₀ : Fin d → ℤ) (L : ℕ) (a : ℝ) : Set (Vec d) :=
  {y | ∀ i, z₀ i - 1 / 2 + a ≤ y i ∧ y i ≤ z₀ i + L - 1 / 2 - a}

/-- A ramp `r_a` of the cube, X4: zero at distance less than `a` from the boundary and outside the
cube, one at distance at least `2a`. The derivatives of order `k` are at most `M k a^{-k}`; the
bound is written at every scale `t ≤ a`. If the cube is small, `r_a` is zero. -/
structure IsRamp (z₀ : Fin d → ℤ) (L : ℕ) (a : ℝ) (M : ℕ → ℝ) (r : Vec d → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ r
  nonneg : ∀ y, 0 ≤ r y
  le_one : ∀ y, r y ≤ 1
  eq_zero : ∀ y ∉ innerBox z₀ L a, r y = 0
  eq_one : ∀ y ∈ innerBox z₀ L (2 * a), r y = 1
  deriv_le : ∀ t : ℝ, 0 ≤ t → t ≤ a → ∀ (k : ℕ) (j : Fin k → Fin d) y,
    |coordDeriv (t • 1) j r y| ≤ M k

/-- A multiplier `ξ` of a strip of width `w`, X5: it is zero at distance at least `4w` from the
boundary, its gradient is zero at distance less than `w`, and the derivatives of order `k` are at
most `M k w^{-k}`. The case of the top level is `ξ = r_w - 1`. -/
structure IsStrip (z₀ : Fin d → ℤ) (L : ℕ) (w : ℝ) (M : ℕ → ℝ) (ξ : Vec d → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ξ
  eq_zero : ∀ y ∈ innerBox z₀ L (4 * w), ξ y = 0
  grad_eq_zero : ∀ y ∉ innerBox z₀ L w, vecGrad ξ y = 0
  deriv_le : ∀ (k : ℕ) (j : Fin k → Fin d) y, |coordDeriv (w • 1) j ξ y| ≤ M k

/-! ## The terms of a strip -/

namespace CutData

variable {m : ℕ} (X : CutData d n m)

/-- The same data with another cutoff. -/
def withCutoff (ξ : Vec d → ℝ) : CutData d n m := { X with θ := ξ }

/-- The voltage `ξ̄ (v_U - P^U Φ_U)` of the terms with index `U`, with `v_U = a · (x - z) + φ`. -/
def stripVolt (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  X.θbar (intVec z + a.point) *
    (X.v (glue z a) - vecDot X.a (intVec z) - X.meanPot (intVec z + a.point))

/-- The current `ξ̄ H + τ + Σ ς face(B_{i,ς}) - face(ξ P^U J)` of the terms with index `U`. -/
def stripCurrent (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  X.θbar (intVec z + a.point) * X.H z a + X.shift z a +
    ∑ k, (chainTerm X.L X.K k).sign * faceFlux (X.termField k) z a -
    faceFlux (fun y => X.θ y • X.meanFlux y) z a

/-- The voltage `Σ ς φ_{i,ς}(z) ∇θ(z) · (x - z)` of the terms of the first slope. -/
def slopeVolt (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  ∑ k, (chainTerm X.L X.K k).sign * X.termPot k (intVec z) *
    cellFlatVolt (vecGrad X.θ (intVec z)) a

/-- The current `Σ ς face(B_{i,ς})` of the terms of the first slope. -/
def slopeCurrent (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  ∑ k, (chainTerm X.L X.K k).sign * faceFlux (X.termField k) z a

end CutData

/-- The two lists of means of one level: `L_{Z_i}` for `i ≤ N₁`, and then the ellipsoids of
`2^j S_W A_W`, `W = Z_{N₁}`. -/
def stripMean (E K : ℝ) (N₁ : ℕ) (G : ℕ → Level d n S) {m : ℕ} (i : Fin (m + 1)) : Mat d :=
  if (i : ℕ) ≤ N₁ then (G i).L Exterior.bet (1 / 4) E K
  else (2 ^ ((i : ℕ) - N₁) * (G N₁).radius Exterior.bet (1 / 4) E K) • (G N₁).A

/-- The skew matrices of the two lists: `K_{Z_i}`, and then `K_W`. -/
def stripSkew (N₁ : ℕ) (G : ℕ → Level d n S) {m : ℕ} (i : Fin m) (_ : Bool) : Mat d :=
  (G (min i N₁)).Km

/-- The levels of the two lists of a level `F`: `1 = Z_0`, …, `Z_{N₁} = W = U^{1-η₉}`, successive
reductions with ratio at most `U^{1/N₁}`, and the last length `n_* = 2^i₀ S_W`, which is comparable
to `S_U U^{s₀/2}`. The existence is `exists_isStripChain`, from `ChainExistence`. -/
structure IsStripChain [MeasurableSpace S] (𝔟 : CompactBase) (V : CellEnv d S) (c E K : ℝ) (N₁ : ℕ)
    (F : Level d n S) (G : ℕ → Level d n S) (i₀ : ℕ) : Prop where
  level : ∀ i ≤ N₁, IsLevel V c (G i)
  start : (G 0).U = 1
  step : ∀ i < N₁, IsReduction V 𝔟.compare (G i) (G (i + 1)) ∧
    (G (i + 1)).U ≤ F.U ^ (1 / (N₁ : ℝ)) * (G i).U
  reduction : IsReduction V 𝔟.compare (G N₁) F
  top : (G N₁).U = F.U ^ (1 - Exterior.eta)
  le_last : F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2) ≤
    2 ^ i₀ * (G N₁).radius Exterior.bet (1 / 4) E K
  last_le : 2 ^ i₀ * (G N₁).radius Exterior.bet (1 / 4) E K ≤
    2 * (F.radius Exterior.bet (1 / 4) E K * F.U ^ (Exterior.sig / 2))

/-- The data of C10 for the pair `X_U`, the two lists and the cutoff `θ`, in one sample. -/
def stripCut (F : Level d n S) (ρ χ θ : Vec d → ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (E K : ℝ) (N₁ : ℕ) (G : ℕ → Level d n S) (i₀ : ℕ)
    (x : Sample d S) : CutData d n (N₁ + i₀) :=
  minCut F ρ χ θ b u₁ u₂ (stripMean E K N₁ G) (stripSkew N₁ G) x

/-! ## Bands, E30a -/

/-- `(P_l - P_{2l}) Φ`, the means over the ellipsoids of `l A` and `2l A`. -/
def bandPot (χ : Vec d → ℝ) (A : Mat d) (l : ℝ) (Φ : Vec d → ℝ) (y : Vec d) : ℝ :=
  kernelMean χ (l • A) Φ y - kernelMean χ ((2 * l) • A) Φ y

/-- `s = K' (P_l - P_{2l}) Φ + σ_+ - σ_-`, with the tensors (7.11) of `(I - P_{2l}) P_l` and of
`(I - P_l) P_{2l}` for the same skew matrix `K'`. Its row divergence is `(P_l - P_{2l}) J`. -/
def bandTensor (χ : Vec d → ℝ) (A : Mat d) (l : ℝ) (K' : Mat d) (Φ : Vec d → ℝ) (J : Vec d → Vec d)
    (y : Vec d) : Mat d :=
  bandPot χ A l Φ y • K' +
    skewPotential χ ((2 * l) • A) (driftField χ (some (l • A)) K' (vecGrad Φ) J) y -
    skewPotential χ (l • A) (driftField χ (some ((2 * l) • A)) K' (vecGrad Φ) J) y

/-- The row divergence of a field of matrices. -/
def rowDiv (s : Vec d → Mat d) (y : Vec d) : Vec d := fun i => divergence (fun y' => s y' i) y

/-- The voltage `r f` of a band with the multiplier `r`. -/
def bandVolt (r f : Vec d → ℝ) (y : Contact d n) : ℝ := r y.point * f y.point

/-- The current `face div(r s)` of a band with the multiplier `r`. -/
def bandCurrent (r : Vec d → ℝ) (s : Vec d → Mat d) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  faceFlux (rowDiv fun y => r y • s y) z a

/-- The potential of the band for the pair `X_U` in one sample. -/
def minBandPot (χ : Vec d → ℝ) (A : Mat d) (l : ℝ) (b : BlockVec d)
    (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → ℝ :=
  bandPot χ A l (potential b.1 (u₁ x + u₂ x))

/-- The tensor of the band for the pair `X_U` in one sample. -/
def minBandTensor (F : Level d n S) (ρ χ : Vec d → ℝ) (A : Mat d) (l : ℝ) (K' : Mat d)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : Vec d → Mat d :=
  bandTensor χ A l K' (potential b.1 (u₁ x + u₂ x)) (minFlux F ρ b u₁ u₂ x)

/-! ## Costs, X6 -/

/-- `𝔼 Σ_{C ⊂ Q} Q_U^c(f_C, h_C) ≤ B` for a random pair on the cells of the cube `Q`, in a form that
does not need the measurability of the price: a measurable function with mean at most `B` is almost
surely at least the sum. -/
def HasCost [MeasurableSpace S] (V : CellEnv d S) (F : Level d n S) (z₀ : Fin d → ℤ) (L : ℕ)
    (f h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) (B : ℝ≥0∞) : Prop :=
  ∃ g : Sample d S → ℝ≥0∞, Measurable g ∧ ∫⁻ x, g x ∂V.law ≤ B ∧
    ∀ᵐ x ∂V.law, ∑ z ∈ cubeCells z₀ L,
      ENNReal.ofReal (centeredPrice F.U (F.field x z) (f x z) (h x z)) ≤ g x

/-- A random correction on the cube `Q`, X3: supported in the cells of `Q`. Then its voltage and its
current are zero at the exterior terminals. -/
structure IsCubeCorrection [MeasurableSpace S] (V : CellEnv d S) (z₀ : Fin d → ℤ) (L : ℕ)
    (y : Sample d S → Contact d n → ℝ) (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) :
    Prop where
  measurable_volt : ∀ y', Measurable fun x => y x y'
  measurable_current : ∀ z a, Measurable fun x => h x z a
  isCorrection : ∀ᵐ x ∂V.law, IsCorrection (cubeCells z₀ L : Set (Fin d → ℤ)) (y x) (h x)

end

end HDHC
