module

public import HDHC.Defs.Cell.RefinedNodes
public import HDHC.Defs.Network.Reduction

/-!
# The linear conditions behind networks with interior nodes

Proposition `c:p4.1i`, Steps 1 and 2, where (4.5), (4.6) are replaced by (4.5a), (4.5b). Only the
proof of P4.1(i)-(ii) uses these definitions, not the statement of its result.

The unknowns are the network `T` of the parent at level `V`, `l = √V`, and the networks `T_i` of its
children at the levels `U_i`, `l_i = √U_i`. They all have the nodes of depth at most `N = k(l)`.
-/

@[expose] public section

namespace HDHC

noncomputable section

/-- A test: a voltage with a centered part `fc` and a part `fh` that vanishes on `𝒫_k`, the gradient
`G` of `Ψ_c`, the multipliers `ℓ_α` of `Ψ_h` and the number `δ`. -/
structure NodeTest (d n b N mc mh : ℕ) where
  fc : RefinedVertex d n b N → Volt mc
  fh : RefinedVertex d n b N → Volt mh
  G : Vec d → Volt mc → Volt mc
  ℓ : Fin mh → Vec d → ℝ
  δ : ℝ

/-- The restriction to the terminals. -/
def onTerminals {d n b N : ℕ} {V : Type*} (f : RefinedVertex d n b N → V) : Terminal d n → V :=
  fun x => f (Sum.inl x)

namespace NodeTest

variable {d n b N mc mh : ℕ}

/-- (t1) and (t2) at level `(l, k)`, with `κ = (B l)⁻¹`. -/
structure IsAdmissible (κ : ℝ) (k : ℕ) (D : NodeTest d n b N mc mh) : Prop where
  mean : areaMean (onTerminals D.fc) = 0
  nonneg : 0 ≤ D.δ
  isTest : IsTestFunction κ (1 / 4) D.δ D.G
  eq_zero : ∀ p : InnerNode d b N, p.depth ≤ k → D.fh (Sum.inr p) = 0
  isMultiplier : ∀ α, IsMultiplier (D.ℓ α)

/-- The voltage `(ℓ_α f_h,α)_α`, that is `B ∇Ψ_h(·, f_h)`. -/
def product (D : NodeTest d n b N mc mh) (q : RefinedVertex d n b N) : Volt mh :=
  WithLp.toLp 2 fun α => D.ℓ α q.point * D.fh q α

/-- `E_T(f) + ⟨w, T f_c⟩ + ⟨∇Ψ(·, f), T f⟩`, linear in `T`. In (4.5a) `w = ẑ`, in (4.5b) `w = y`. -/
def load (B : ℝ) (D : NodeTest d n b N mc mh) (w : RefinedVertex d n b N → Volt mc)
    (T : RefinedMap d n b N) : ℝ :=
  pairing T (fun q => D.fc q + w q + D.G q.point (D.fc q)) D.fc +
    pairing T (fun q => D.fh q + B⁻¹ • D.product q) D.fh

/-- `32 E_T(y) + t ⟨g_c, T y⟩`: the part of (4.5b) that is linear in the network of the parent. -/
def parentLoad (t : ℝ) (D : NodeTest d n b N mc mh) (y : RefinedVertex d n b N → Volt mc)
    (T : RefinedMap d n b N) : ℝ :=
  32 * energy T y + t * pairing T D.fc y

/-- `δ² - B⁻¹ ‖f_c‖²_ω`. -/
def defect (B : ℝ) (D : NodeTest d n b N mc mh) : ℝ :=
  D.δ ^ 2 - B⁻¹ * areaNormSq (onTerminals D.fc)

end NodeTest

variable {d n b N : ℕ}

/-- `Σ_D |ẑ(p_D) - Z_D|²`, over all nodes, `Z` the forward extension of `z = ẑ` on the terminals. -/
def nodeDeviation {m : ℕ} (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ)
    (zh : RefinedVertex d n b N → Volt m) : ℝ :=
  ∑ p : InnerNode d b N, ‖zh (Sum.inr p) - nodeMean Mm (onTerminals zh) p‖ ^ 2

/-- `A(z, ẑ) = E_P(z) + h_N^{-2} Σ_D |ẑ(p_D) - Z_D|²`. -/
def nodeEnergy {m : ℕ} (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ)
    (zh : RefinedVertex d n b N → Volt m) : ℝ :=
  energy P (onTerminals zh) + (mesh (b * N) ^ 2)⁻¹ * nodeDeviation Mm zh

/-- The part `C₀ A(z, ẑ) + t ⟨f_c, P z⟩` of (4.5a). -/
def parentBias {mc mh : ℕ} (C₀ t : ℝ) (P : CellMap d n)
    (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) (D : NodeTest d n b N mc mh)
    (zh : RefinedVertex d n b N → Volt mc) : ℝ :=
  C₀ * nodeEnergy P Mm zh + t * pairing P (onTerminals D.fc) (onTerminals zh)

/-- (4.5a) and (4.5b): `T` is the network of the parent at the scale `l`, reached from `P` at the
scale `ρ`, and `T_i` are those of the children at the scales `l_i`. -/
structure IsNodeSystem {ι : Type*} (C₀ B ρ l : ℝ) (li : ι → ℝ) (P : CellMap d n)
    (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) (T : RefinedMap d n b N)
    (Tc : ι → RefinedMap d n b N) : Prop where
  parent : ∀ (mc mh : ℕ) (D : NodeTest d n b N mc mh) (zh : RefinedVertex d n b N → Volt mc),
    D.IsAdmissible (B * l)⁻¹ N → areaMean (onTerminals zh) = 0 →
      0 ≤ D.load B zh T + (parentBias C₀ (l / ρ) P Mm D zh + D.defect B)
  child : ∀ (i : ι) (mc mh : ℕ) (D : NodeTest d n b N mc mh)
    (y : RefinedVertex d n b N → Volt mc), D.IsAdmissible (B * li i)⁻¹ (nodeDepth (li i)) →
      areaMean (onTerminals y) = 0 →
        0 ≤ D.load B y (Tc i) + D.parentLoad (li i / l) y T + D.defect B

/-- The data of a separating combination, (4.7): one test with `ẑ` for the parent, one test with
`y_i` for each child, and both forms of `(c:coeff)` are nonpositive on the network of every
permutation (in the text: on every cycle). -/
structure NodeObstruction (d n b N : ℕ) (ι : Type*) where
  mc : ℕ
  mh : ℕ
  D : NodeTest d n b N mc mh
  zh : RefinedVertex d n b N → Volt mc
  mci : ι → ℕ
  mhi : ι → ℕ
  Di : ∀ i, NodeTest d n b N (mci i) (mhi i)
  yi : ∀ i, RefinedVertex d n b N → Volt (mci i)

namespace NodeObstruction

variable {ι : Type*} [Fintype ι]

/-- The properties of the data of a separating combination, without (4.7). -/
structure IsObstruction (B l : ℝ) (li : ι → ℝ) (O : NodeObstruction d n b N ι) : Prop where
  parent : O.D.IsAdmissible (B * l)⁻¹ N
  parent_mean : areaMean (onTerminals O.zh) = 0
  child : ∀ i, (O.Di i).IsAdmissible (B * li i)⁻¹ (nodeDepth (li i))
  child_mean : ∀ i, areaMean (onTerminals (O.yi i)) = 0
  parent_load : ∀ σ : Equiv.Perm (RefinedVertex d n b N),
    O.D.load B O.zh (permNetwork σ) +
      ∑ i, (O.Di i).parentLoad (li i / l) (O.yi i) (permNetwork σ) ≤ 0
  child_load : ∀ i, ∀ σ : Equiv.Perm (RefinedVertex d n b N),
    (O.Di i).load B (O.yi i) (permNetwork σ) ≤ 0

/-- `M² = A(z, ẑ) + δ_*²`, `δ_*² = δ_T² + Σ_i δ_i²`. -/
def size (P : CellMap d n) (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ)
    (O : NodeObstruction d n b N ι) : ℝ :=
  nodeEnergy P Mm O.zh + (O.D.δ ^ 2 + ∑ i, (O.Di i).δ ^ 2)

end NodeObstruction

/-- The hypothesis (3.9) on voltage gradients `u_0, …, u_N`: `u_j` has the Lipschitz constant `L`
in the voltage and `β 2^j (M + |a|)` in space, and at a node of depth `j` the difference `u_j -
u_{j-1}` is at most `β 2^j (|a - ζ(p)| + h_j M)`. In (3.10) `ζ(p)` is the mean `Z_D`. -/
structure IsLayeredTest {m : ℕ} (β L M : ℝ) (ζ : InnerNode d b N → Volt m)
    (u : ℕ → Vec d → Volt m → Volt m) : Prop where
  isTest : ∀ j ≤ N, IsTestFunction (β * 2 ^ j) L M (u j)
  node : ∀ (p : InnerNode d b N) (a : Volt m), ‖u p.depth p.point a - u (p.depth - 1) p.point a‖ ≤
    β * 2 ^ p.depth * (‖a - ζ p‖ + mesh (b * p.depth) * M)

end

end HDHC
