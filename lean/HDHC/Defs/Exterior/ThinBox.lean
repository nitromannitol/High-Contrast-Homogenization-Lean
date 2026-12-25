module

public import HDHC.Defs.Exterior.ThinSetting

/-!
# Boxes, equilibrium functions and exit laws for Section 10
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-! ## Sets of cells and their terminals -/

/-- The terminals of the cells of `B`. -/
def contactsOf (n : ℕ) (B : Set (Fin d → ℤ)) : Set (Contact d n) :=
  {x | ∃ z ∈ B, ∃ a, glue z a = x}

/-- The terminals that lie in two cells of `B`. -/
def innerContacts (n : ℕ) (B : Set (Fin d → ℤ)) : Set (Contact d n) :=
  {x | ∀ z a, glue z a = x → z ∈ B}

/-- `H(w, B) = Σ_{C ∈ B} E_C(w) + μ Σ m w²`, over the terminals of the cells of `B`. A terminal in
two cells of `B` is counted twice in the last sum. -/
def regionEnergy (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (μ : ℝ) (w : Contact d n → ℝ)
    (B : Set (Fin d → ℤ)) : ℝ :=
  ∑' z : B, (cellE A z w + μ * ∑ a, m (glue z.1 a) * w (glue z.1 a) ^ 2)

/-- `(𝖠 + μ m) w = 0` at the terminals in `N`. -/
def SolvesOn (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (μ : ℝ) (w : Contact d n → ℝ)
    (N : Set (Contact d n)) : Prop :=
  ∀ x ∈ N, (globalNet A).op w x + μ * m x * w x = 0

/-! ## The price of a plate -/

/-- The equilibrium function `𝔥` for `𝖠ᵀ`: one at the terminals of `N₁(B₁)`, zero at the terminals
not lying in two cells of `B₂`, and `𝖠ᵀ 𝔥 = 0` at the others. -/
structure IsEquilibrium (A : (Fin d → ℤ) → CellMap d n) (B₁ B₂ : Set (Fin d → ℤ))
    (𝔥 : Contact d n → ℝ) : Prop where
  one : ∀ x ∈ contactsOf n (latticeNbhd 1 B₁), 𝔥 x = 1
  zero : ∀ x ∉ innerContacts n B₂, 𝔥 x = 0
  harmonic : ∀ x ∈ innerContacts n B₂, x ∉ contactsOf n (latticeNbhd 1 B₁) →
    (globalNet fun z => (A z)ᵀ).op 𝔥 x = 0

/-- The charge `ν` on the zero plate: the negative part of `𝖠ᵀ 𝔥`. -/
def outerCharge (A : (Fin d → ℤ) → CellMap d n) (𝔥 : Contact d n → ℝ) (x : Contact d n) : ℝ :=
  max 0 (-(globalNet fun z => (A z)ᵀ).op 𝔥 x)

/-! ## Exit laws -/

/-- `p x i` is the probability that the chain with the rates of `𝖠` and the killing rate `μ m`,
started at `x`, leaves the terminals that lie in two cells of `B` at the exit `i`. The exits are the
other terminals of the cells of `B`. -/
def IsExitLaw (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (μ : ℝ) (B : Set (Fin d → ℤ))
    (p : Contact d n → Contact d n → ℝ) : Prop :=
  ∀ i ∈ contactsOf n B \ innerContacts n B,
    (∀ x ∉ innerContacts n B, p x i = if x = i then 1 else 0) ∧
      SolvesOn A m μ (fun x => p x i) (innerContacts n B)

/-- A probability vector. -/
def IsProbVector {ι : Type*} [Fintype ι] (a : ι → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1

/-- `D(a | b) = Σ_i a_i log(a_i / b_i)`. It is used only if `b_i = 0` implies `a_i = 0`. -/
def relEntropy {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ := ∑ i, a i * Real.log (a i / b i)

/-! ## Robin cells -/

/-- The cell maps in the cells of `B` are `Λ_C / √R` for the Robin maps of coefficients with the
bound (2.1) at the level `R`; `Mm z` gives the means of the extension over the descendants. The
coefficient of the cell `z` is written in the cell at the origin. -/
def IsRobinArray (γ R : ℝ) (B : Set (Fin d → ℤ)) (α : (Fin d → ℤ) → CoeffSpace d)
    (H : (Fin d → ℤ) → ℝ) (Mm : (Fin d → ℤ) → Matrix (InnerNode d 1 n) (Terminal d n) ℝ)
    (A : (Fin d → ℤ) → CellMap d n) : Prop :=
  ∀ z ∈ B, HasDescendantBound γ (√R) (H z) (unitCell 0) (α z) ∧
    IsCellRobinMap (α z).field 0 (√R • A z) ∧ IsInnerMean (α z).field (Mm z)

/-! ## The boxes of Section 10 -/

namespace ThinData

variable {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- `𝖡_j(y)`, with `r = U^{9/20}` and `g = r²`. -/
def box (j : ℝ) (y : Vec 4) : Set (Fin 4 → ℤ) :=
  {z | |vecDot (D.e 0) (intVec z - y)| ≤ 4 * j * D.F.U ^ (9 / 10 : ℝ) ∧
    ∀ i, i ≠ 0 → |vecDot (D.e i) (intVec z - y)| ≤ 4 * j * D.F.U ^ (9 / 20 : ℝ)}

/-! ### Costs and energies near a cell -/

/-- The maximum of the weights at distance at most `ρ` from `z`. -/
def boxWeight (ρ : ℕ) (x : Sample 4 S) (z : Fin 4 → ℤ) : ℝ≥0∞ :=
  max 1 ((latticeBox ρ z).sup fun z' => ENNReal.ofReal (D.V.weight (x z')))

/-- `H_*^w d_z^+`: the sum of the costs at distance at most `ρ` from `z`, with the power `w` of the
maximum of the weights there. -/
def nearCost (ρ : ℕ) (w : ℝ) (x : Sample 4 S) (z : Fin 4 → ℤ) : ℝ≥0∞ :=
  D.boxWeight ρ x z ^ w * ∑ z' ∈ latticeBox ρ z, ENNReal.ofReal (D.cost x z')

/-- `H_*^w e_z^+`, with the enlargement `ρ` also for the datum. -/
def nearEnergy (ρ : ℕ) (w : ℝ) (x : Sample 4 S) (z : Fin 4 → ℤ) : ℝ≥0∞ :=
  D.boxWeight ρ x z ^ w * ∑ z' ∈ latticeBox ρ z, ENNReal.ofReal (D.energy ρ x z')

end ThinData

/-- The conclusion of E39-E40 for one setting. `J y x z` depends on the cells of `𝖡₇(y)` only and is
covariant under integer shifts; its sum over `𝖡₁(y)` is `r U^{6κ}`-tame, uniformly in `y`; and
`E_{C_z}(u) ≤ D_f² J y x z` in `𝖡₁(y)` if all terminals of `𝖡₆(y)` are in `x₀ + 2 U^{2τ} 𝓑`. The
function does not depend on `x₀`, which is why the last clause is for every setting `D'` that
differs from `D` in the point `x₀` only. -/
def HasLocalEnergy {S : Type} [MeasurableSpace S] (prof : ℝ → ℝ → ℝ) (D : ThinData n S) : Prop :=
  ∃ J : Vec 4 → Sample 4 S → (Fin 4 → ℤ) → ℝ≥0∞, (∀ y z, Measurable fun x => J y x z) ∧
    (∀ y x x', (∀ z ∈ D.box 7 y, x z = x' z) → ∀ z, J y x z = J y x' z) ∧
    (∀ (y : Vec 4) (k : Fin 4 → ℤ) x z,
      J (y + intVec k) x (z + k) = J y (shiftSample k x) z) ∧
    (∀ y, HasLossProfile prof D.K D.F.U (fun x => ∑' z : D.box 1 y, J y x z)
      (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law) ∧
    ∀ x₀ : Vec 4, let D' : ThinData n S := { D with x₀ := x₀ }
      ∀ᵐ x ∂D.V.law, ∀ y : Vec 4,
        (∀ c ∈ contactsOf n (D.box 6 y), c.point ∈ D'.region (2 * D.F.U ^ (2 * Exterior.tau))) →
        ∀ z ∈ D.box 1 y, ENNReal.ofReal (cellE (D.env.field x) z (D'.volt x)) ≤
          ENNReal.ofReal (D.datumBound ^ 2) * J y x z

end

end HDHC
