module

public import HDHC.Defs.Walk.Pairs
public import HDHC.Defs.Network.Class

/-!
# Cell environments, levels, reductions and shapes

* A sample is an array of cell data. A network at a level is a function of the data of one cell.
* `Level` bundles the number `U`, the network `Λ_U` and the mean matrices `T_U`, `K_U` of (6.20).
  `IsLevel` says that the network is in the class `𝔑(U; c)` and that the matrices are the mean
  matrices. Nothing is chosen: `Level` is always quantified over, and `MeanPrice` with Lemma 6.2
  gives existence and uniqueness of the matrices.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

/-- The parameters that are fixed before everything else in place of `γ`: the exponents `C_H(a)` of
the moments of the weights, and the constant of the comparison (4.3). -/
structure CompactBase where
  moment : ℝ → ℝ
  compare : ℝ

/-- The law of the array and the weight `H_C` as a function of the data of one cell. -/
structure CellEnv (d : ℕ) (S : Type*) [MeasurableSpace S] where
  law : Measure (Sample d S)
  weight : S → ℝ

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- `Env(K)`, D2: a stationary probability law of range two, and a weight `H ≥ 1` with the moments
N2. -/
structure IsCellEnv (𝔟 : CompactBase) (K : ℝ) (V : CellEnv d S) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure V.law
  stationary : ∀ a, V.law.map (shiftSample a) = V.law
  rangeDependent : IsRangeDependent (latticeNear d 2) V.law
  measurable_weight : Measurable V.weight
  one_le_weight : ∀ᵐ x ∂V.law, ∀ z, 1 ≤ V.weight (x z)
  moment : ∀ a : ℝ, 1 ≤ a →
    ∫⁻ x, ENNReal.ofReal (V.weight (x 0)) ^ a ∂V.law ≤ ENNReal.ofReal ((2 * K) ^ 𝔟.moment a)

/-- A level: the number `U`, the network `Λ_U` and the matrices `T_U`, `K_U`. -/
structure Level (d n : ℕ) (S : Type*) where
  U : ℝ
  net : S → CellMap d n
  T : Mat d
  Km : Mat d

namespace Level

variable (F : Level d n S)

/-- The environment of `𝖠 = Λ_U / √U` with a given mass and rate bound. -/
def walkEnv (V : CellEnv d S) (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) : WalkEnv d n S where
  law := V.law
  map := fun s => (√F.U)⁻¹ • F.net s
  weight := V.weight
  mass := m
  rateBound := κ₀

/-- The same environment for statements that contain neither the mass nor the clock. -/
def bareEnv (V : CellEnv d S) : WalkEnv d n S := F.walkEnv V 0 0

/-- The field `𝖠` of a sample. -/
def field (x : Sample d S) : (Fin d → ℤ) → CellMap d n := fun z => (√F.U)⁻¹ • F.net (x z)

/-- `M_U = √U T_U`, (6.21). -/
def M : Mat d := √F.U • F.T

/-- `A_U = M_U^{1/2}`, (6.21). -/
def A : Mat d := psdSqrt F.M

/-- `𝒢_U(b) = G_U(b) / √U`, (6.21). -/
def form (b : BlockVec d) : ℝ := meanForm F.T F.Km b.1 b.2 / √F.U

/-- `S_U = (2K)^E U^{β + e} ‖M_U‖^{-e}`, D5; (7.1) is `e = 1/4`. -/
def radius (β e E K : ℝ) : ℝ := (2 * K) ^ E * F.U ^ (β + e) * opNorm F.M ^ (-e)

/-- `L_U = S_U A_U`. -/
def L (β e E K : ℝ) : Mat d := F.radius β e E K • F.A

end Level

/-- `Λ_U ∈ 𝔑(U; c)`, D3, together with the statement that `T`, `K` are the mean matrices. The bound
for the rates is qualitative; no constant depends on it. -/
structure IsLevel (V : CellEnv d S) (c : ℝ) (F : Level d n S) : Prop where
  one_le : 1 ≤ F.U
  measurable_net : ∀ a b, Measurable fun s => F.net s a b
  inClass : ∀ᵐ x ∂V.law, ∀ z, InClass (√F.U) (c * V.weight (x z) ^ c) (F.net (x z))
  rate_bounded : ∃ κ : ℝ, ∀ᵐ x ∂V.law, ∀ z a, F.net (x z) a a ≤ κ
  isMeanMatrix : (F.bareEnv V).IsMeanMatrix F.U F.T F.Km

/-- `Λ_Z` is a reduction of `Λ_U`: `Z ≤ U`, and the comparison (4.3) holds on almost every cell with
the constant `κ`. The case of the same level and the same network is allowed. -/
structure IsReduction (V : CellEnv d S) (κ : ℝ) (G F : Level d n S) : Prop where
  le : G.U ≤ F.U
  energy_le : ∀ᵐ x ∂V.law, ∀ z, ∀ f : Terminal d n → ℝ,
    energy (G.net (x z)) f ≤ κ * √(F.U / G.U) * energy (F.net (x z)) f ∧
    energy (F.net (x z)) f ≤ κ * √(F.U / G.U) * energy (G.net (x z)) f
  pairing_le : ∀ᵐ x ∂V.law, ∀ z, ∀ v f : Terminal d n → ℝ,
    |pairing (G.net (x z)) v f + pairing (F.net (x z)) f v| ≤
      κ * √(√(F.U / G.U)) * √(energy (F.net (x z)) v * energy (G.net (x z)) f)
  price_le : ∀ᵐ x ∂V.law, ∀ z, ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
    price (G.net (x z)) f h ≤ κ * √(F.U / G.U) * price (F.net (x z)) f h ∧
    price (F.net (x z)) f h ≤ κ * √(F.U / G.U) * price (G.net (x z)) f h

/-- `G` is reached from `F` by `N` successive reductions with all members in `𝔑(·; c)`. Trivial
reductions are allowed, so this means depth at most `N`. -/
def IsChainBelow (V : CellEnv d S) (κ c : ℝ) : ℕ → Level d n S → Level d n S → Prop
  | 0, F, G => G = F
  | N + 1, F, G => ∃ F', IsLevel V c F' ∧ IsReduction V κ F' F ∧ IsChainBelow V κ c N F' G

/-- The class constants of chains, D3 and N3: from every level in `𝔑(U; c)` there is a chain through
any `N` given decreasing levels, with members in `𝔑(·; c_N)`; `c_N ≥ c` is nondecreasing in `N`,
`c_0 = c`. The existence of such a function is the statement `ChainExistence`. -/
structure IsChainConst (d : ℕ) (𝔟 : CompactBase) (cN : ℝ → ℕ → ℝ) : Prop where
  zero : ∀ c, 1 ≤ c → cN c 0 = c
  mono : ∀ c, 1 ≤ c → Monotone (cN c)
  chain : ∀ (c : ℝ) (N : ℕ), 1 ≤ c → ∀ (n : ℕ) (S : Type) [MeasurableSpace S]
    [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ), 1 ≤ n → 1 < K → IsCellEnv 𝔟 K V →
    ∀ F : Level d n S, IsLevel V c F → ∀ Z : ℕ → ℝ, Z 0 = F.U → Antitone Z → (∀ j, 1 ≤ Z j) →
      ∃ G : ℕ → Level d n S, G 0 = F ∧ (∀ j ≤ N, (G j).U = Z j ∧ IsLevel V (cN c N) (G j)) ∧
        ∀ j < N, IsReduction V 𝔟.compare (G (j + 1)) (G j)

/-- The shortest radius of the ellipsoid `L B(0,1)` is at least `ρ`. -/
def HasRadiusGE (L : Mat d) (ρ : ℝ) : Prop :=
  ∀ w : Vec d, ρ ^ 2 * vecNormSq w ≤ vecNormSq (L *ᵥ w)

/-- `β ∈ (1/2, 4]` and `e ∈ [1/4, 1/2]`. -/
structure IsShape (β e : ℝ) : Prop where
  half_lt : 1 / 2 < β
  le_four : β ≤ 4
  quarter_le : 1 / 4 ≤ e
  le_half : e ≤ 1 / 2

/-- The numbers `E₀(e, c)` of D5 and C1a: for `E ≥ E₀(e, c)` the shape axioms 1-5 hold. The function
`E₀` is nondecreasing in `c`. It is quantified over in all statements; its existence is
`ShapeAxioms`. The radius `10 d U^β`, and not only `10 d √U`, is needed for the length `S_U U^{-3Δ}`
of the induction step. Item 6 of C1a is an identity, `Level.radius_sub` and `Level.radius_add` in
`SanityCarrier.lean`. -/
structure IsThreshold (d : ℕ) (𝔟 : CompactBase) (E₀ : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ e c, 0 ≤ E₀ e c
  mono : ∀ e c c', 1 ≤ c → c ≤ c' → E₀ e c ≤ E₀ e c'
  one_level : ∀ (β e c E : ℝ), IsShape β e → 1 ≤ c → E₀ e c ≤ E →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F : Level d n S, IsLevel V c F →
      F.U ^ β ≤ F.radius β e E K ∧ HasRadiusGE (F.L β e E K) (10 * d * F.U ^ β) ∧
      F.U ^ (2 * β + 1 / 2) ≤ F.radius β e E K ^ 2 * √(opNorm F.M)
  two_levels : ∀ (e c : ℝ) (N : ℕ), 1 / 4 ≤ e → e ≤ 1 / 2 → 1 ≤ c → ∃ C : ℝ, 0 ≤ C ∧
    ∀ β E : ℝ, IsShape β e → E₀ e c ≤ E →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (K : ℝ),
    1 ≤ n → 1 < K → IsCellEnv 𝔟 K V → ∀ F G : Level d n S, IsLevel V c F →
      IsChainBelow V 𝔟.compare c N F G →
      (2 * K) ^ (-C) * (G.U / F.U) ^ (β + e) ≤ G.radius β e E K / F.radius β e E K ∧
      G.radius β e E K / F.radius β e E K ≤ (2 * K) ^ C * (G.U / F.U) ^ β ∧
      opNorm (F.A⁻¹ * G.A) ≤ (2 * K) ^ C ∧
      opNorm ((F.L β e E K)⁻¹ * G.L β e E K) ≤ (2 * K) ^ C * (G.radius β e E K / F.radius β e E K) ∧
      opNorm (G.A⁻¹ * F.A) ≤ (2 * K) ^ C * √(F.U / G.U) ∧
      opNorm (F.L β e E K) ≤ (2 * K) ^ (C + E) * F.U ^ (β + 1 / 2)

end

end HDHC
