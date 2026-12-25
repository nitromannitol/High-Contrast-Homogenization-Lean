module

public import HDHC.Defs.Walk.Environment
public import HDHC.Defs.Walk.Observation

/-!
# Stationary pairs and the mean price
-/

@[expose] public section

open MeasureTheory Matrix Filter Topology
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

/-- `j_C(h) = Σ_x (x - z_C) h(x)`. -/
def cellMoment (h : Terminal d n → ℝ) : Vec d := fun i => ∑ a, a.point i * h a

/-- `g_C(v) = Σ_x ω_x n_C(x) v(x)`. -/
def cellSlope (v : Terminal d n → ℝ) : Vec d := fun i => ∑ a, contactArea d n * a.normal i * v a

/-- The class `𝒮_U` of D6.6: a random voltage `u` and random currents `h`, stationary together with
the environment, square integrable, with `Σ_{C ∋ x} h_C(x) = 0`, and with slope `p` in the sense of
approximation by `p · x + ψ_n`, `ψ_n` stationary. The class does not depend on the level. -/
structure IsStationaryPair (Q : Measure (Sample d S)) (p : Vec d) (u : Sample d S → Contact d n → ℝ)
    (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) : Prop where
  measurable_volt : ∀ y, Measurable fun x => u x y
  measurable_current : ∀ z a, Measurable fun x => h x z a
  volt_diff : HasStationaryDiff Q u
  current_stationary : IsStationaryCurrent Q h
  volt_sq : ∀ a b, MemLp (fun x => cellVolt (u x) 0 a - cellVolt (u x) 0 b) 2 Q
  current_sq : ∀ a, MemLp (fun x => h x 0 a) 2 Q
  isCurrentField : ∀ᵐ x ∂Q, IsCurrentField (h x)
  approx : ∃ ψ : ℕ → Sample d S → Contact d n → ℝ, (∀ k y, MemLp (fun x => ψ k x y) 2 Q) ∧
    (∀ k, IsStationaryFun Q (ψ k)) ∧ ∀ a b : Terminal d n,
      Tendsto (fun k => ∫⁻ x, ENNReal.ofReal ((cellVolt (u x) 0 a - cellVolt (u x) 0 b -
        (vecDot p (a.point - b.point) + cellVolt (ψ k x) 0 a - cellVolt (ψ k x) 0 b)) ^ 2) ∂Q)
        atTop (𝓝 0)

namespace WalkEnv

variable (E : WalkEnv d n S)

/-- The physical currents `√U 𝖠_C u`. -/
def physCurrent (U : ℝ) (u : Sample d S → Contact d n → ℝ) :
    Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
  fun x z => √U • (E.field x z *ᵥ cellVolt (u x) z)

/-- `u` is a solution with slope `p`: `u` with its physical currents is in `𝒮_U`. Then `𝖠u = 0`. -/
def IsSolution (U : ℝ) (p : Vec d) (u : Sample d S → Contact d n → ℝ) : Prop :=
  IsStationaryPair E.law p u (E.physCurrent U u)

/-- The hypothesis of (6.20): in both orientations there are solutions for every slope, with
`|p|² ≤ (2K)^c U 𝒟(u)`. For `d ≥ 3` it holds by Lemma 6.2. -/
def HasSolutions (K U c : ℝ) : Prop :=
  ∀ E' ∈ ({E, E.transpose} : Set (WalkEnv d n S)), ∀ p, ∃ u, E'.IsSolution U p u ∧
    ENNReal.ofReal (vecNormSq p) ≤ ENNReal.ofReal ((2 * K) ^ c * U) * E'.meanEnergy u

/-- `𝔼 𝒬_U(u, h)` for the physical map `√U 𝖠` of the cell `C_0`. -/
def meanPrice (U : ℝ) (u : Sample d S → Contact d n → ℝ)
    (h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (√U * unitPrice U (E.field x 0) (cellVolt (u x) 0) (h x 0)) ∂E.law

/-- The matrices `T_U`, `K_U` of (6.20): the solution of slope `p` has the mean current `(T + K) p`,
the one of the transposed environment `(T - K) p`, and `p · T p = √U 𝒟(u)`. -/
structure IsMeanMatrix (U : ℝ) (T Km : Mat d) : Prop where
  posDef : T.PosDef
  skew : Kmᵀ = -Km
  current : ∀ p u, E.IsSolution U p u →
    ∫ x, cellMoment (E.physCurrent U u x 0) ∂E.law = (T + Km) *ᵥ p
  current_transpose : ∀ p u, E.transpose.IsSolution U p u →
    ∫ x, cellMoment (E.transpose.physCurrent U u x 0) ∂E.law = (T - Km) *ᵥ p
  energy : ∀ E' ∈ ({E, E.transpose} : Set (WalkEnv d n S)), ∀ p u, E'.IsSolution U p u →
    ENNReal.ofReal (p ⬝ᵥ T *ᵥ p) = ENNReal.ofReal (√U) * E'.meanEnergy u

end WalkEnv

/-- `G_U(p, q) = p · T p + (q - K p) · T⁻¹ (q - K p)`. -/
def meanForm (T Km : Mat d) (p q : Vec d) : ℝ :=
  p ⬝ᵥ T *ᵥ p + (q - Km *ᵥ p) ⬝ᵥ T⁻¹ *ᵥ (q - Km *ᵥ p)

/-- The slopes `p_± = ½ (p ± T⁻¹ (q - K p))`, with the sign `σ = ±1`. -/
def splitSlope (T Km : Mat d) (p q : Vec d) (σ : ℝ) : Vec d :=
  (1 / 2 : ℝ) • (p + σ • (T⁻¹ *ᵥ (q - Km *ᵥ p)))

end

end HDHC
