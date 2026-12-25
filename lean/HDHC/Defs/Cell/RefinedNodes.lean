module

public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Network.Class
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Networks with interior nodes

Part D. Used for `d = 4` only; everything is defined for every `d`.

* All objects live on the cell centered at the origin. For the cell `C_z` they are applied to the
  translated field `translateCoeff z a`, so the rule is the same in every cell by construction.
* The scales are `r_j = 3^{-a j}` and `h_j = 3^{-b j}`. A node of depth `j`, `1 ≤ j ≤ N`, is a
  descendant of the cell of side `h_j`. The set `𝒫_k` of the paper is given by `depth ≤ k`.
* Elimination is a predicate: `IsElimination T Λ`. That a network has exactly one elimination, and
  a Borel one, is `Elimination.Stmt`.
-/

@[expose] public section

open Matrix

namespace HDHC

noncomputable section

/-- The conditions on the integers `a`, `b` of (3.8), in the form in which the text chooses them.
They give `h_j ≤ r_j / (100 d)` and `Σ_j 2^j (r_j^{(1-γ)/2} + r_j⁻¹ h_j^{1-γ}) ≤ 2`. -/
structure IsNodeScales (d : ℕ) (γ : ℝ) (a b : ℕ) : Prop where
  one_le : 1 ≤ a
  layer : 4 ≤ (3 : ℝ) ^ ((a : ℝ) * (1 - γ) / 2)
  node : 4 ≤ (3 : ℝ) ^ ((b : ℝ) * (1 - γ) - a)
  separated : 100 * (d : ℝ) * 3 ^ a ≤ 3 ^ b

/-- `k(l) = max(1, ⌈log₂ l⌉)`. -/
def nodeDepth (l : ℝ) : ℕ := max 1 ⌈Real.logb 2 l⌉₊

/-- The largest depth `n'` of the nodes for a network at level `U`, when the first level below `R`
is `V`: `k(√V)` if `V < R` and `k(√U)` if `V = R`. -/
def refinedDepth (R V U : ℝ) : ℕ := if V < R then nodeDepth (√V) else nodeDepth (√U)

/-- The nodes of depth `1, …, N`: `gen + 1` is the depth `j`, and `idx` is the place of the cube of
side `3^{-b j}` in the cell. Nodes of different depth are different. -/
@[ext] structure InnerNode (d b N : ℕ) where
  gen : Fin N
  idx : Fin d → Fin (3 ^ (b * (gen + 1)))
  deriving DecidableEq, Fintype

namespace InnerNode

variable {d b N : ℕ}

/-- The number `j` of a node with the cube of side `h_j`. -/
def depth (p : InnerNode d b N) : ℕ := p.gen + 1

/-- The position of a node, relative to the center of the cell. -/
def point (p : InnerNode d b N) : Vec d := fun i =>
  -(1 / 2) + ((p.idx i : ℕ) + 1 / 2) * mesh (b * p.depth)

/-- The cube of a node, for the cell centered at the origin. -/
def cube (p : InnerNode d b N) : Cube d := ⟨p.point, mesh (b * p.depth)⟩

/-- A node as a node of a larger system. -/
def castLE {N' : ℕ} (h : N ≤ N') (p : InnerNode d b N) : InnerNode d b N' :=
  ⟨Fin.castLE h p.gen, p.idx⟩

end InnerNode

/-- The terminals of a cell together with the nodes of depth at most `N`. -/
abbrev RefinedVertex (d n b N : ℕ) := Terminal d n ⊕ InnerNode d b N

/-- The position of a terminal or node. -/
def RefinedVertex.point {d n b N : ℕ} : RefinedVertex d n b N → Vec d :=
  Sum.elim Terminal.point InnerNode.point

/-- Maps on the terminals and nodes of a cell. -/
abbrev RefinedMap (d n b N : ℕ) := Matrix (RefinedVertex d n b N) (RefinedVertex d n b N) ℝ

/-! ## Elimination -/

section Elimination

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `fh` extends `f` and `𝒯 fh = 0` at the nodes. On components of the network without a terminal
`fh` is not determined; it does not enter in `Elim(𝒯)`. -/
structure IsNodeExtension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (f : X → V) (fh : X ⊕ Y → V) : Prop where
  eq_terminal : ∀ x, fh (Sum.inl x) = f x
  eq_zero : ∀ y, ∑ q, T (Sum.inr y) q • fh q = 0

/-- `Λ = Elim(𝒯)`: every voltage has an extension with `Λ f = 𝒯 fh` at the terminals. -/
def IsElimination (T : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (Λ : Matrix X X ℝ) : Prop :=
  ∀ f : X → ℝ, ∃ fh : X ⊕ Y → ℝ, IsNodeExtension T f fh ∧
    ∀ x, (Λ *ᵥ f) x = (T *ᵥ fh) (Sum.inl x)

end Elimination

/-! ## Products with Lipschitz functions -/

/-- `|ℓ| ≤ 1` and `[ℓ] ≤ 1` on the closed cell. -/
structure IsMultiplier {d : ℕ} (ℓ : Vec d → ℝ) : Prop where
  abs_le : ∀ x ∈ closedCell d, |ℓ x| ≤ 1
  lipschitz : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d, |ℓ x - ℓ y| ≤ eucDist x y

/-- (4.4): `|⟨ℓ f, 𝒯 f⟩| + |⟨ℓ f, 𝒯ᵀ f⟩| ≤ M E_𝒯(f)` for all `f` that vanish at the nodes of depth
at most `k`, and all `ℓ` with `|ℓ| ≤ 1`, `[ℓ] ≤ 1`. -/
def HasNodeBound {d n b N : ℕ} (k : ℕ) (M : ℝ) (T : RefinedMap d n b N) : Prop :=
  ∀ f : RefinedVertex d n b N → ℝ, (∀ p, p.depth ≤ k → f (Sum.inr p) = 0) →
    ∀ ℓ : Vec d → ℝ, IsMultiplier ℓ →
      |pairing T (fun q => ℓ q.point * f q) f| + |pairing Tᵀ (fun q => ℓ q.point * f q) f| ≤
        M * energy T f

/-- The second item of P4.1 for a map `Λ` at level `U`, `l = √U`: `𝒯` is a network on the terminals
and the nodes of depth at most `N`, `N ≥ k(l)`, with `Elim(𝒯) = l Λ` and (4.4). -/
structure IsNodeNetwork {d n b N : ℕ} (l M : ℝ) (T : RefinedMap d n b N) (Λ : CellMap d n) :
    Prop where
  depth_le : nodeDepth l ≤ N
  isNetwork : IsNetwork T
  isElimination : IsElimination T (l • Λ)
  bound : HasNodeBound (nodeDepth l) M T

/-! ## The comparison of two levels -/

/-- (4.3) for the maps `Λ_U`, `Λ_W` at the levels `U ≤ W`, with one constant `κ`. -/
structure IsCompared {X : Type*} [Fintype X] (κ U W : ℝ) (ΛU ΛW : Matrix X X ℝ) : Prop where
  energy_le : ∀ f : X → ℝ, energy ΛU f ≤ κ * √(W / U) * energy ΛW f ∧
    energy ΛW f ≤ κ * √(W / U) * energy ΛU f
  pairing_le : ∀ z f : X → ℝ, |pairing ΛU z f + pairing ΛW f z| ≤
    κ * √(√(W / U)) * √(energy ΛW z * energy ΛU f)
  price_le : ∀ f h : X → ℝ, IsZeroTotal h →
    price ΛU f h ≤ κ * √(W / U) * price ΛW f h ∧ price ΛW f h ≤ κ * √(W / U) * price ΛU f h

/-- Items 1 and 2 of P4.1(i)-(ii) for one level `U`, reached from the level `W`: the class with the
constant `B`, (4.3) with the constant `κ`, and a network with nodes with the constant `M` in (4.4).
-/
structure IsRefinedLevel {d n b N : ℕ} (κ B M U W : ℝ) (T : RefinedMap d n b N)
    (Λ ΛW : CellMap d n) : Prop where
  inClass : InClass (√U) B Λ
  nodes : IsNodeNetwork (√U) M T Λ
  compared : IsCompared κ U W Λ ΛW

/-! ## Means of the forward extension -/

/-- `Mm` is the matrix of `f ↦ (F_D)_D`, `D` the cubes of the nodes, `F` the forward extension of
`f` in the cell at the origin: every `f` has a forward extension with these means. -/
def IsInnerMean {d n b N : ℕ} (a : CoeffField d) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) :
    Prop :=
  ∀ f : Terminal d n → ℝ, ∃ (u : H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet)
    (g : Vec d → ℝ), IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹)
      a f u g ∧ ∀ p : InnerNode d b N, volumeAverage p.cube.toSet u.toFun = (Mm *ᵥ f) p

/-- The means `Z_D` of a vector voltage. -/
def nodeMean {d n b N m : ℕ} (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ)
    (v : Terminal d n → Volt m) (p : InnerNode d b N) : Volt m := ∑ x, Mm p x • v x

end

end HDHC
