module

public import HDHC.Defs.Walk.Environment

/-!
# Stationary integration by parts
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- (5.11)-ibp: for a stationary `ψ` and stationary currents, all square integrable on the terminals
of `C_0`; and the case of the currents `𝖠_C v`, where the differences of `v` are stationary and
square integrable. In particular the mean of `Σ_{P_0} 𝖠v` is zero (`ψ = 1`). -/
def StationaryParts.Stmt : Prop :=
  ∀ (d : ℕ) (s : WalkConst), 1 ≤ d →
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv d n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → ∀ ψ : Sample d S → Contact d n → ℝ,
      (∀ y, MemLp (fun x => ψ x y) 2 E.law) → IsStationaryFun E.law ψ →
      (∀ h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ, IsStationaryCurrent E.law h →
        (∀ a, MemLp (fun x => h x 0 a) 2 E.law) →
        Integrable (fun x => faceSum 0 fun y => ψ x y * glueSum (h x) y) E.law ∧
        Integrable (fun x => h x 0 ⬝ᵥ cellVolt (ψ x) 0) E.law ∧
        ∫ x, faceSum 0 (fun y => ψ x y * glueSum (h x) y) ∂E.law =
          ∫ x, h x 0 ⬝ᵥ cellVolt (ψ x) 0 ∂E.law) ∧
      ∀ v : Sample d S → Contact d n → ℝ, HasStationaryDiff E.law v →
        (∀ a b, MemLp (fun x => cellVolt (v x) 0 a - cellVolt (v x) 0 b) 2 E.law) →
        Integrable (fun x => faceSum 0 fun y => ψ x y * (globalNet (E.field x)).op (v x) y) E.law ∧
        ∫ x, faceSum 0 (fun y => ψ x y * (globalNet (E.field x)).op (v x) y) ∂E.law =
          ∫ x, (E.map (x 0) *ᵥ cellVolt (v x) 0) ⬝ᵥ cellVolt (ψ x) 0 ∂E.law

end HDHC
