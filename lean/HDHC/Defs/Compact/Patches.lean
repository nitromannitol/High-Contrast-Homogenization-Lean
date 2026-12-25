module

public import HDHC.Defs.Compact.Decay
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Patches, families of corrections for smooth loads, and costs

A smooth field of loads is a function `b : ℝ^d → ℝ^{2d}`. Sums over multi-indices `|α| ≤ h` are
written as sums over the lists of `k ≤ h` directions; each `α` then occurs at most `h!` times. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

noncomputable section

variable {d n : ℕ} {S : Type*}

/-- The number `ϱ(d) = 1 / (4 √d)`. -/
def patchMesh (d : ℕ) : ℝ := (4 * √d)⁻¹

/-- The centers `x_k = ϱ L k` of the patches. -/
def patchCenter (L : Mat d) (k : Fin d → ℤ) : Vec d := patchMesh d • (L *ᵥ intVec k)

/-- The patches `D_k = x_k + 2 L B(0,1)`. -/
def patch (L : Mat d) (k : Fin d → ℤ) : Set (Vec d) := ellipsoid (patchCenter L k) ((2 : ℝ) • L)

/-- The cells `Cells(x_k + Γ L B(0,1))`. -/
def patchCells (L : Mat d) (Γ : ℝ) (k : Fin d → ℤ) : Set (Fin d → ℤ) :=
  cellsMeeting (ellipsoid (patchCenter L k) (Γ • L))

/-- `Σ_{|α| ≤ h} ∫_{D_k} 𝒢(∂_L^α b) dx`. -/
def patchIntegral (form : BlockVec d → ℝ) (L : Mat d) (h : ℕ) (b : Vec d → BlockVec d)
    (k : Fin d → ℤ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (h + 1), ∑ j : Fin i → Fin d,
    ∫⁻ x in patch L k, ENNReal.ofReal (form (coordDeriv L j b x))

/-- The loads `C_c^h(ℝ^d; ℝ^{2d})`. -/
structure IsLoadField (h : ℕ) (b : Vec d → BlockVec d) : Prop where
  contDiff : ContDiff ℝ h b
  hasCompactSupport : HasCompactSupport b

/-- The voltages `Y_k(b)` and currents `J_k(b)` of the corrections of all patches, as functions of
the index, the load and the sample. -/
structure LoadFamily (d n : ℕ) (S : Type*) where
  volt : (Fin d → ℤ) → (Vec d → BlockVec d) → Sample d S → Contact d n → ℝ
  current : (Fin d → ℤ) → (Vec d → BlockVec d) → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ
  bump : (Fin d → ℤ) → Vec d → ℝ

namespace LoadFamily

variable (Y : LoadFamily d n S)

/-- The voltage of `𝖸(b) = Σ_k 𝖸_k(b)`; at each terminal the sum is finite. -/
def sumVolt (b : Vec d → BlockVec d) (x : Sample d S) (y : Contact d n) : ℝ := ∑' k, Y.volt k b x y

/-- The current of `𝖸(b)`. -/
def sumCurrent (b : Vec d → BlockVec d) (x : Sample d S) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  ∑' k, Y.current k b x z a

end LoadFamily

/-- The properties of the family `𝖸` of C2 that do not involve a price: the partition of unity
`χ_k`, the supports, linearity in `b`, measurability in the sample, and a bound by the `C^h` norm of
`b`, with a number that depends on the sample. By linearity the last one is continuity in `b`. The
field `congr_sample` is the locality C2.4: `𝖸_k(b)` is a function of the networks `net (x z)` in the
cells of the region of the patch `k`; here `net` is the map of one cell of the level of the family.
AC17 uses it to compare two samples. -/
structure IsLoadFamily [MeasurableSpace S] (Q : Measure (Sample d S)) (net : S → CellMap d n)
    (L : Mat d) (Γ : ℝ) (h : ℕ) (Y : LoadFamily d n S) : Prop where
  contDiff_bump : ∀ k, ContDiff ℝ ∞ (Y.bump k)
  support_bump : ∀ k, tsupport (Y.bump k) ⊆ ellipsoid (patchCenter L k) L
  nonneg_bump : ∀ k y, 0 ≤ Y.bump k y
  sum_bump : ∀ x, ∑' k, Y.bump k x = 1
  isCorrection : ∀ᵐ x ∂Q, ∀ k b, IsLoadField h b →
    IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x)
  eq_zero : ∀ᵐ x ∂Q, ∀ k b, IsLoadField h b → Disjoint (patch L k) (tsupport b) →
    Y.volt k b x = 0 ∧ Y.current k b x = 0
  linear : ∀ᵐ x ∂Q, ∀ k b b' (t : ℝ), IsLoadField h b → IsLoadField h b' →
    Y.volt k (b + t • b') x = Y.volt k b x + t • Y.volt k b' x ∧
      Y.current k (b + t • b') x = Y.current k b x + t • Y.current k b' x
  congr_sample : ∀ k b, IsLoadField h b → ∀ x x' : Sample d S,
    (∀ z ∈ patchCells L Γ k, net (x z) = net (x' z)) →
      Y.volt k b x = Y.volt k b x' ∧ Y.current k b x = Y.current k b x'
  measurable_volt : ∀ k b, IsLoadField h b → ∀ y, Measurable fun x => Y.volt k b x y
  measurable_current : ∀ k b, IsLoadField h b → ∀ z a, Measurable fun x => Y.current k b x z a
  bound : ∀ k, ∀ᵐ x ∂Q, ∃ c : ℝ, ∀ b (M : ℝ), IsLoadField h b →
    (∀ i ≤ h, ∀ y, ‖iteratedFDeriv ℝ i b y‖ ≤ M) →
    (∀ y, |Y.volt k b x y| ≤ c * M) ∧ ∀ z a, |Y.current k b x z a| ≤ c * M

/-- The bumps are at most one. -/
theorem IsLoadFamily.bump_le_one [MeasurableSpace S] {Q : Measure (Sample d S)}
    {net : S → CellMap d n} {L : Mat d} {Γ : ℝ} {h : ℕ} {Y : LoadFamily d n S}
    (hY : IsLoadFamily Q net L Γ h Y) (k : Fin d → ℤ) (y : Vec d) : Y.bump k y ≤ 1 := by
  have hs : Summable fun k => Y.bump k y := by
    by_contra hn
    have := hY.sum_bump y
    rw [tsum_eq_zero_of_not_summable hn] at this
    exact zero_ne_one this
  rw [← hY.sum_bump y]
  exact hs.le_tsum k fun j _ => hY.nonneg_bump j y

/-- The cost `Σ_C H_C^a Q_U(Flat_C(b(z_C)) + Y_C) + t⁻¹ Σ_z H^a_{C_z} ∫_{P_z} y² dm` of C3a. -/
def massCost [MeasurableSpace S] (V : CellEnv d S) (F : Level d n S) (m : Contact d n → ℝ)
    (t a : ℝ) (x : Sample d S) (b : Vec d → BlockVec d) (y : Contact d n → ℝ)
    (h : (Fin d → ℤ) → Terminal d n → ℝ) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (V.weight (x z) ^ a) *
    (loadPrice F x b y h z + ENNReal.ofReal (t⁻¹ * faceSum z fun y' => m y' * y y' ^ 2))

/-- The bounds of C2 and C3a for a cost, with the random variables `Z_k`: for almost every sample
and all loads at once, for the sum and on each patch. -/
def HasLoadBound [MeasurableSpace S] (Q : Measure (Sample d S)) (form : BlockVec d → ℝ) (L : Mat d)
    (h : ℕ) (Y : LoadFamily d n S) (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞)
    (cost : Sample d S → (Vec d → BlockVec d) → (Contact d n → ℝ) →
      ((Fin d → ℤ) → Terminal d n → ℝ) → ℝ≥0∞) : Prop :=
  ∀ᵐ x ∂Q, ∀ b, IsLoadField h b →
    cost x b (Y.sumVolt b x) (Y.sumCurrent b x) ≤ ∑' k, Z k x * patchIntegral form L h b k ∧
    ∀ k, cost x (fun y => Y.bump k y • b y) (Y.volt k b x) (Y.current k b x) ≤
      Z k x * patchIntegral form L h b k

/-- The variables `Z_k` are measurable, at least one, and one-tame with the profile `prof`. -/
structure IsTameFamily [MeasurableSpace S] (Q : Measure (Sample d S)) (prof : ℝ → ℝ → ℝ) (K T : ℝ)
    (Z : (Fin d → ℤ) → Sample d S → ℝ≥0∞) : Prop where
  measurable : ∀ k, Measurable (Z k)
  one_le : ∀ k x, 1 ≤ Z k x
  tame : ∀ k, HasLossProfile prof K T (Z k) 1 Q

end

end HDHC
