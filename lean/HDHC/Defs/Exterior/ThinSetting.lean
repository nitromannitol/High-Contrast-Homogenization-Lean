module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Exterior.NodalClass
public import HDHC.Defs.Three.Tests
public import HDHC.Defs.Walk.Variance

/-!
# The setting of Proposition 9.1

Setup of Part C; setup of Sections 10 and 11.

The numbers on which the constants of Sections 10 and 11 depend are collected in `ThinConst`, and
the objects of the setup in `ThinData`. The structures contain only the hypotheses of `ThinVariance`
and a choice of the eigenvectors of `M_U`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

namespace Exterior

/-- `τ = α / 1000`. -/
def tau : ℝ := alp / 1000

/-- `x` cut off at `-M` and `M`. -/
def clip (M x : ℝ) : ℝ := max (-M) (min M x)

end Exterior

/-- The numbers of [std] in Sections 10 and 11. -/
structure ThinConst where
  𝔟 : CompactBase
  E₀ : ℝ → ℝ → ℝ
  m₀ : ℕ
  γ : ℝ
  a₀ : ℕ
  b : ℕ
  c₄ : ℝ
  c : ℝ
  c₁ : ℝ
  E : ℝ
  s : WalkConst

/-- The conditions on these numbers, among them the closed proposition of Section 7. -/
structure ThinConst.IsValid (q : ThinConst) : Prop where
  compare : 2000 ≤ q.𝔟.compare
  threshold : IsThreshold 4 q.𝔟 q.E₀
  two_le : 2 ≤ q.m₀
  compact : CompactBound 4 q.𝔟 q.E₀ Exterior.bet (1 / 4) q.m₀
  gamma_nonneg : 0 ≤ q.γ
  gamma_lt_one : q.γ < 1
  scales : IsNodeScales 4 q.γ q.a₀ q.b
  one_le_c₄ : 1 ≤ q.c₄
  one_le_c : 1 ≤ q.c
  one_le_c₁ : 1 ≤ q.c₁
  radius : q.E₀ (1 / 4) q.c ≤ q.E

/-- The level `Λ_U = F`, a reduction `W`, the level one `G`, the mass, the test of length `l` about
`x₀`, the time `t`, the orientation, the load `b₁`, the slope `p`, and eigenvectors `e i` of `M_U`
with the eigenvalues `eig i`. The first one is the direction `v`. -/
structure ThinData (n : ℕ) (S : Type) [MeasurableSpace S] where
  V : CellEnv 4 S
  K : ℝ
  F : Level 4 n S
  W : Level 4 n S
  G : Level 4 n S
  m : Sample 4 S → Contact 4 n → ℝ
  κ₀ : ℝ
  l : ℝ
  χ : Vec 4 → ℝ
  x₀ : Vec 4
  t : ℝ
  side : Bool
  b₁ : BlockVec 4
  p : Vec 4
  e : Fin 4 → Vec 4
  eig : Fin 4 → ℝ

/-- The hypotheses of Proposition 9.1. -/
structure IsThinSetting {n : ℕ} {S : Type} [MeasurableSpace S] (q : ThinConst)
    (D : ThinData n S) : Prop where
  mesh : 1 ≤ n
  one_lt : 1 < D.K
  level : IsPairLevel q.𝔟 q.s D.K q.c q.c₁ D.V D.F D.G D.m D.κ₀
  lower : IsLevel D.V q.c D.W
  reduction : IsReduction D.V q.𝔟.compare D.W D.F
  lower_eq : D.W.U = D.F.U ^ (1 - Exterior.eta)
  thin : LevelClass.thin 4 q.γ q.b q.c₄ n S D.V D.K D.F
  norm_lt : D.F.U ^ (1 - Exterior.the) < opNorm D.F.M
  kernel : IsKernel (q.m₀ + 6) D.χ
  radius_le : D.W.radius Exterior.bet (1 / 4) q.E D.K ≤ D.l
  length_le : D.l ≤ 2 * D.F.U ^ (1 / 2 + Exterior.sig)
  le_time : D.F.U ^ (2 + Exterior.alp) ≤ D.t
  time_le : D.t ≤ 2 * D.F.U ^ (2 + Exterior.alp)
  form_le : D.W.sideForm D.side D.b₁ ≤ 1
  slope_le : vecNormSq (D.F.A *ᵥ D.p) ≤ D.F.U
  orthonormal : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0
  eigenvector : ∀ i, D.F.M *ᵥ D.e i = D.eig i • D.e i
  eig_le : ∀ i, D.eig i ≤ D.eig 0

/-! ## The energy of a solution with a bounded datum -/

/-- `e_z` of (6.11) for a solution `u = R_t f₀`: `E_{C_z}(u) + μ s_z² + μ Σ_{P_z} m (u² + f₀²)`,
where `s_z` is a bound for `|f₀|` near `z`. This is the form in `ChangeEstimateDatum`. -/
def datumEnergy {d n : ℕ} (t : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m u f₀ : Contact d n → ℝ)
    (s : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) : ℝ :=
  cellE A z u + t⁻¹ * s z ^ 2 + t⁻¹ * faceSum z fun x => m x * (u x ^ 2 + f₀ x ^ 2)

namespace ThinData

variable {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The environment in the orientation of the observation. -/
def env : WalkEnv 4 n S := D.F.sideEnv D.V D.m D.κ₀ D.side

/-- The slopes `a_C = ψ(z_C) b₁.1` and the vectors `c_C = ψ(z_C) b₁.2` of the data. -/
def slopes (z : Fin 4 → ℤ) : Vec 4 := sampleWeight D.χ (D.l • D.W.A) D.x₀ z • D.b₁.1

@[inherit_doc slopes]
def loads (z : Fin 4 → ℤ) : Vec 4 := sampleWeight D.χ (D.l • D.W.A) D.x₀ z • D.b₁.2

/-- `F_b = 𝓕(u_t)`. -/
def observed (x : Sample 4 S) : ℝ :=
  D.env.observe D.F.U D.p D.t (.flux D.slopes D.loads) x

/-! ### Geometry -/

/-- `n_t = √(t / U)`. -/
def timeLength : ℝ := √(D.t / D.F.U)

/-- `x₀ + r 𝓑`, where `𝓑 = n_t A_U B(0, 1)`. -/
def region (r : ℝ) : Set (Vec 4) := ellipsoid D.x₀ ((r * D.timeLength) • D.F.A)

/-- `V_t = n_t⁴ det A_U`. -/
def vol : ℝ := (D.timeLength • D.F.A).det

/-- `V₀ = l⁴ det A_W`. -/
def testVol : ℝ := (D.l • D.W.A).det

/-- The cells at distance at most `ρ` from `x₀`, in the maximum norm. -/
def ball (ρ : ℝ) : Set (Fin 4 → ℤ) := {z | ‖intVec z - D.x₀‖ ≤ ρ}

/-- The near set: the cells with center in `𝓝 = x₀ + U^τ 𝓑`. -/
def nearCells : Set (Fin 4 → ℤ) := {z | intVec z ∈ D.region (D.F.U ^ Exterior.tau)}

/-- The far set: the other cells at distance at most `2 U^15`. -/
def farCells : Set (Fin 4 → ℤ) := D.ball (2 * D.F.U ^ 15) \ D.nearCells

/-! ### The datum -/

/-- `D_f = 2 U^{2τ} √t`. -/
def datumBound : ℝ := 2 * D.F.U ^ (2 * Exterior.tau) * √D.t

open Classical in
/-- `f₀(x) = p · (x - x₀)` on `x₀ + 2 U^{2τ} 𝓑`, and zero outside. -/
def datum (x : Contact 4 n) : ℝ :=
  if x.point ∈ D.region (2 * D.F.U ^ (2 * Exterior.tau)) then vecDot D.p (x.point - D.x₀) else 0

open Classical in
/-- The bound for `|f₀|` near `z`: `D_f` if `f₀` is not zero at distance at most `k`, else zero.
The paper has the supremum of `|f₀|`; Section 10 estimates it by `D_f`. -/
def datumSize (k : ℕ) (z : Fin 4 → ℤ) : ℝ :=
  if ∃ x : Contact 4 n, x.1 ∈ latticeBox k z ∧ D.datum x ≠ 0 then D.datumBound else 0

/-- `u = R_t f₀`. -/
def volt (x : Sample 4 S) : Contact 4 n → ℝ := (D.env.walk D.t x).resolvent D.datum

/-- `F₀ = 𝓕(u)`. -/
def value (x : Sample 4 S) : ℝ :=
  Observation.fluxValue D.F.U (D.env.field x) D.slopes D.loads (D.volt x)

/-- `d_z`, (6.2). -/
def cost (x : Sample 4 S) (z : Fin 4 → ℤ) : ℝ :=
  (Observation.flux D.slopes D.loads).cost D.κ₀ D.F.U D.t (D.env.field x) (D.m x) z

/-- `e_z`, (6.11), with the enlargement `k`. -/
def energy (k : ℕ) (x : Sample 4 S) (z : Fin 4 → ℤ) : ℝ :=
  datumEnergy D.t (D.env.field x) (D.m x) (D.volt x) D.datum (D.datumSize k) z

/-- The maximum of the weights over the cells at distance at most `U^16` from `x₀`. All enlargements
of the regions in Section 11 are inside. -/
def maxWeight (x : Sample 4 S) : ℝ≥0∞ :=
  max 1 (⨆ z ∈ D.ball (D.F.U ^ 16), ENNReal.ofReal (D.V.weight (x z)))

end ThinData

end

end HDHC
