module

public import HDHC.Defs.Compact.Cutoff

/-!
# The trial of the induction step

The trial is the correction of C10 with closing (b), for the means of a chain of levels, plus one
correction for each load that is left. The loads are indexed by `Option (Fin m × Bool)`: `some p`
is the signed term `p` of the chain, `none` is the last load `-θ (PF, PJ)`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-- The first list of C20a with `N₁` steps below `Λ_U`: `Z_0 = 1`, `Z_{N₁} = W = U^{1-η}`,
successive reductions with ratio at most `U^{1/N₁}`, all in the class `c`. -/
structure IsFirstList [MeasurableSpace S] (𝔟 : CompactBase) (V : CellEnv d S) (c η : ℝ)
    (N₁ : ℕ) (F : Level d n S) (G : ℕ → Level d n S) : Prop where
  level : ∀ i ≤ N₁, IsLevel V c (G i)
  first : (G 0).U = 1
  step : ∀ i < N₁, IsReduction V 𝔟.compare (G i) (G (i + 1)) ∧
    (G (i + 1)).U ≤ F.U ^ (1 / (N₁ : ℝ)) * (G i).U
  last : IsReduction V 𝔟.compare (G N₁) F
  last_U : (G N₁).U = F.U ^ (1 - η)

/-- The data of C10 for `X_U` and the means of the first list, in one sample. Both terms of the
difference `i` have the skew matrix `K_{Z_i}`. -/
def listCut (F : Level d n S) (β e E K : ℝ) (N₁ : ℕ) (G : ℕ → Level d n S) (ρ χ θ : Vec d → ℝ)
    (b : BlockVec d) (u₁ u₂ : Sample d S → Contact d n → ℝ) (x : Sample d S) : CutData d n N₁ :=
  minCut F ρ χ θ b u₁ u₂ (fun i => (G i).L β e E K) (fun i _ => (G i).Km) x

namespace CutData

variable {m : ℕ} (X : CutData d n m)

/-- The loads that are left: `ς (φ_{i,ς} ∇θ, B_{i,ς})`, and `-θ (PF, PJ)` for `none`. -/
def load : Option (Fin m × Bool) → Vec d → BlockVec d
  | none, y => -X.θ y • (vecGrad X.meanPot y, X.meanFlux y)
  | some p, y => (chainTerm X.L X.K (some p)).sign •
      (X.termPot (some p) y • vecGrad X.θ y, X.termField (some p) y)

/-- The terms at flat price on the cell `z`, up to the power of the weight: the term `I - P_0`, the
errors of the face integrals, and a Lipschitz constant `R` of the residual voltage. -/
def cellError (z : Fin d → ℤ) (R : ℝ) : ℝ :=
  X.termPot none (intVec z) ^ 2 * vecNormSq (vecGrad X.θ (intVec z)) +
    currentNormSq (fun a : Terminal d n => faceFlux (X.termField none) z a) +
    ∑ p, currentNormSq (fun a : Terminal d n => faceFlux (X.termField (some p)) z a -
      flatCurrent (X.termField (some p) (intVec z)) a) +
    currentNormSq (fun a : Terminal d n => faceFlux (fun y => X.θ y • X.meanFlux y) z a -
      flatCurrent (X.θ (intVec z) • X.meanFlux (intVec z)) a) + R ^ 2

/-- The centered price of `(θ̄ (v - v(z)), θ̄ H)`. -/
def firstPrice (U : ℝ) (A : CellMap d n) (z : Fin d → ℤ) : ℝ :=
  centeredPrice U A (fun a => X.θbar (intVec z + a.point) * (X.v (glue z a) - X.cellValue z))
    fun a => X.θbar (intVec z + a.point) * X.H z a

/-- The centered price of the local terms of C10. -/
def localPrice (U : ℝ) (A : CellMap d n) (z : Fin d → ℤ) : ℝ :=
  centeredPrice U A
    (fun a => (X.θ (intVec z) - X.θbar (intVec z + a.point)) * cellFlatVolt X.a a)
    fun a => (X.θ (intVec z) - X.θbar (intVec z + a.point)) * flatCurrent X.c a + X.shift z a

end CutData

end

end HDHC
