module

public import HDHC.Defs.Network.Basic

/-!
# The price of a pair, and the bounds of a cell map

A pair consists of a voltage `f` and a current `h` on the terminals. The dual energy is a supremum
of real numbers. It is finite, and attained, if the network is irreducible and the current has
total zero (`PriceAttained.Stmt`); outside this domain the real supremum has no meaning, and every
statement assumes both.
-/

@[expose] public section

open Matrix

namespace HDHC

noncomputable section

section Price

variable {X : Type*} [Fintype X]

/-- The current has total zero. -/
def IsZeroTotal (h : X → ℝ) : Prop := ∑ x, h x = 0

/-- The symmetric part `S` of `Λ`. -/
def symPart (Λ : Matrix X X ℝ) : Matrix X X ℝ := (1 / 2 : ℝ) • (Λ + Λᵀ)

/-- The skew part `𝖪 = Λ - S`. -/
def antiPart (Λ : Matrix X X ℝ) : Matrix X X ℝ := (1 / 2 : ℝ) • (Λ - Λᵀ)

/-- `‖k‖²_{S⁻¹} = sup_f (2 ⟨k, f⟩ - S(f))`, for a current `k` of total zero. -/
def dualEnergy (Λ : Matrix X X ℝ) (k : X → ℝ) : ℝ :=
  ⨆ f : X → ℝ, 2 * (k ⬝ᵥ f) - energy Λ f

/-- The price `𝒬_Λ(f, h) = S(f) + ‖h - 𝖪 f‖²_{S⁻¹}` of (2.2). -/
def price (Λ : Matrix X X ℝ) (f h : X → ℝ) : ℝ :=
  energy Λ f + dualEnergy Λ (h - antiPart Λ *ᵥ f)

/-- The pairing `𝒥((f, h), (v, k)) = ⟨f, k⟩ + ⟨h, v⟩` of (2.2). -/
def pairPairing (f h v k : X → ℝ) : ℝ := f ⬝ᵥ k + h ⬝ᵥ v

/-- The commutator `[𝖠, ℓ] v = 𝖠 (ℓ v) - ℓ 𝖠 v`. -/
def commutator (A : Matrix X X ℝ) (ℓ v : X → ℝ) : X → ℝ := A *ᵥ (ℓ * v) - ℓ * (A *ᵥ v)

end Price

section Cell

variable {d n : ℕ}

/-- The flat current `ω_x q · n` on the terminals of a cell, D2.9. It is the same in every cell and
has total zero. -/
def flatCurrent (q : Vec d) (x : Terminal d n) : ℝ := contactArea d n * vecDot q x.normal

/-- The voltage `a · (x - z_C)`, relative to the center of the cell. (The name `cellVolt` belongs to
the restriction of a voltage to one cell, `Defs/Walk/Space.lean`.) -/
def cellFlatVolt (a : Vec d) (x : Terminal d n) : ℝ := vecDot a x.point

/-- The four bounds (4.2) for a map `𝖠` at level `U`, with the constant `c` in front of `‖ℓ‖²_∞
E(v)` and the constant `M` at all other places. The number `b` is any bound for the Lipschitz
constant `[ℓ]`, and `s` any bound for `‖ℓ‖_∞`. -/
structure HasCellBounds (U c M : ℝ) (A : CellMap d n) : Prop where
  mean : ∀ v : Terminal d n → ℝ,
    areaNormSq (fun x => v x - areaMean v) ≤ M * U * energy A v
  voltage : ∀ (ℓ : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
    price A ℓ 0 ≤ M * b ^ 2
  product : ∀ (ℓ v : Terminal d n → ℝ) (b s : ℝ), 0 ≤ b → HasLipBound ℓ b → (∀ x, |ℓ x| ≤ s) →
    energy A (ℓ * v) ≤ c * s ^ 2 * energy A v + M * b ^ 2 * (U * energy A v + areaNormSq v)
  comm : ∀ (ℓ v w : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
    |commutator A ℓ v ⬝ᵥ w| ≤ M * b * (√(U * energy A v * energy A w) +
      √(areaNormSq v) * √(energy A w) + √(areaNormSq w) * √(energy A v))

/-- A regular cell map at level `U` with weight `H` and structure constant `c`: -/
structure IsRegularCellMap (U c H : ℝ) (A : CellMap d n) : Prop where
  isNetwork : IsNetwork A
  isIrreducible : IsIrreducible A
  bounds : HasCellBounds U c (c * H ^ c) A

end Cell

end

end HDHC
