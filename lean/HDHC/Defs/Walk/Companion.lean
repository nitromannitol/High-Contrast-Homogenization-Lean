module

public import HDHC.Defs.Network.Price

/-!
# Companions of a cell map

The bound (c4) is a predicate of its own, `HasVoltageBound`: the plates (5.2) and the speed mass
(5.4) need only this bound, also for maps that are not companions. The bound (c3) on commutators is
required for the map **and** for its transpose; without this the transpose of a companion need not
be a companion of the transpose. -/

@[expose] public section

open Matrix

namespace HDHC

variable {d n : ℕ}

/-- (c4): the price of a pure voltage, `𝒬_B(ℓ, 0) ≤ M [ℓ]²`. -/
def HasVoltageBound (M : ℝ) (B : CellMap d n) : Prop :=
  ∀ (ℓ : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b → price B ℓ 0 ≤ M * b ^ 2

/-- A plate map: an irreducible network with the bound (c4). -/
structure IsPlateMap (M : ℝ) (B : CellMap d n) : Prop where
  isNetwork : IsNetwork B
  isIrreducible : IsIrreducible B
  voltage : HasVoltageBound M B

/-- `𝖭(v) = U E_C(v) + ‖v‖²_ω`, `E_C` the energy of the cell map `A`. -/
noncomputable def localNormSq (U : ℝ) (A : CellMap d n) (v : Terminal d n → ℝ) : ℝ :=
  U * energy A v + areaNormSq v

/-- (c3): `|⟨[B, ℓ] v, w⟩| ≤ M [ℓ] 𝖭(v)^{1/2} (E_B(w)^{1/2} + ‖w‖_ω)`. -/
def HasCompanionComm (U M : ℝ) (A B : CellMap d n) : Prop :=
  ∀ (ℓ v w : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
    |commutator B ℓ v ⬝ᵥ w| ≤
      M * b * √(localNormSq U A v) * (√(energy B w) + √(areaNormSq w))

/-- `B` is a companion of the cell map `A` at level `U`, with the weight `H` and the constant `c`.
The bound (c3) is required for `B` and for `Bᵀ`; the node has the sum of the two left sides, which
only changes `c`. -/
structure IsCompanion (U c H : ℝ) (A B : CellMap d n) : Prop extends
    IsPlateMap (c * H ^ c) B where
  price_le : ∀ v k : Terminal d n → ℝ, IsZeroTotal k → price B v k ≤ c * √U * price A v k
  product : ∀ (ℓ v : Terminal d n → ℝ) (b s : ℝ), 0 ≤ b → HasLipBound ℓ b → (∀ x, |ℓ x| ≤ s) →
    energy B (ℓ * v) ≤ c * H ^ c * (s + b) ^ 2 * localNormSq U A v
  comm : HasCompanionComm U (c * H ^ c) A B
  comm_transpose : HasCompanionComm U (c * H ^ c) A Bᵀ

/-! ## Stability under transposition -/

section Transpose

variable {X : Type*} [Fintype X]

theorem energy_transpose (Λ : Matrix X X ℝ) (f : X → ℝ) : energy Λᵀ f = energy Λ f :=
  pairing_transpose Λ f f

theorem dualEnergy_transpose (Λ : Matrix X X ℝ) (k : X → ℝ) :
    dualEnergy Λᵀ k = dualEnergy Λ k := by
  simp only [dualEnergy, energy_transpose]

theorem dualEnergy_neg (Λ : Matrix X X ℝ) (k : X → ℝ) : dualEnergy Λ (-k) = dualEnergy Λ k := by
  refine (Equiv.neg (X → ℝ)).iSup_congr fun f => ?_
  simp [energy, pairing_eq_dotProduct, mulVec_neg]

/-- `𝒬_{Λᵀ}(f, h) = 𝒬_Λ(f, -h)`; no hypothesis is needed. -/
theorem price_transpose (Λ : Matrix X X ℝ) (f h : X → ℝ) :
    price Λᵀ f h = price Λ f (-h) := by
  have h1 : antiPart Λᵀ = -antiPart Λ := by
    simp only [antiPart, transpose_transpose, ← smul_neg, neg_sub]
  have h2 : h - antiPart Λᵀ *ᵥ f = -(-h - antiPart Λ *ᵥ f) := by
    rw [h1, neg_mulVec]; abel
  rw [price, price, energy_transpose, dualEnergy_transpose, h2, dualEnergy_neg]

theorem IsIrreducible.transpose {Λ : Matrix X X ℝ} (h : IsIrreducible Λ) : IsIrreducible Λᵀ :=
  fun f hf => h f (by rwa [energy_transpose] at hf)

end Transpose

theorem HasVoltageBound.transpose {M : ℝ} {B : CellMap d n} (h : HasVoltageBound M B) :
    HasVoltageBound M Bᵀ := fun ℓ b hb hℓ => by
  rw [price_transpose, neg_zero]
  exact h ℓ b hb hℓ

theorem IsPlateMap.transpose {M : ℝ} {B : CellMap d n} (h : IsPlateMap M B) : IsPlateMap M Bᵀ :=
  ⟨h.isNetwork.transpose, h.isIrreducible.transpose, h.voltage.transpose⟩

theorem HasCompanionComm.transpose {U M : ℝ} {A B : CellMap d n} (h : HasCompanionComm U M A B) :
    HasCompanionComm U M Aᵀ B := fun ℓ v w b hb hℓ => by
  rw [localNormSq, energy_transpose]
  exact h ℓ v w b hb hℓ

/-- The transpose of a companion is a companion of the transpose. -/
theorem IsCompanion.transpose {U c H : ℝ} {A B : CellMap d n} (h : IsCompanion U c H A B) :
    IsCompanion U c H Aᵀ Bᵀ where
  toIsPlateMap := h.toIsPlateMap.transpose
  price_le v k hk := by
    rw [price_transpose, price_transpose]
    exact h.price_le v (-k) (by simpa [IsZeroTotal] using hk)
  product ℓ v b s hb hℓ hs := by
    rw [localNormSq, energy_transpose, energy_transpose]
    exact h.product ℓ v b s hb hℓ hs
  comm := fun ℓ v w b hb hℓ => by
    have := h.comm_transpose ℓ v w b hb hℓ
    rwa [localNormSq, energy_transpose]
  comm_transpose := by
    rw [transpose_transpose]
    exact h.comm.transpose

end HDHC
