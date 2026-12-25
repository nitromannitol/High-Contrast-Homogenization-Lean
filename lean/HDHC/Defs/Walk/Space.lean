module

public import HDHC.Defs.Coefficient
public import HDHC.Defs.Walk.Chain
public import HDHC.Defs.Walk.Companion
public import HDHC.Defs.Walk.Record
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Pi.Interval

/-!
# The network of all cells

Every terminal of the joined network lies on exactly one positive coordinate face. So the set `𝒳` of
all terminals is the type `Contact d n`: a cell `z` and a place on a positive face. `P_z` is the set
of the contacts with first component `z`. The terminal `a` of the cell `z` is the contact `glue z
a`. Everything here is for one fixed sample. -/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

noncomputable section

/-! ## Terminals of the whole space -/

/-- A place on the positive faces of a cell: a direction and a square of the face. -/
abbrev FacePlace (d n : ℕ) := Σ i : Fin d, ({j : Fin d // j ≠ i} → Fin (3 ^ n))

/-- The terminals `𝒳` of the whole space. -/
abbrev Contact (d n : ℕ) := (Fin d → ℤ) × FacePlace d n

variable {d n : ℕ}

/-- The terminal `a` of the cell `z` as a contact. A terminal on a negative face belongs to a
positive face of the neighbor. -/
def glue (z : Fin d → ℤ) (a : Terminal d n) : Contact d n :=
  (if a.positive then z else z - Pi.single a.dir 1, ⟨a.dir, a.idx⟩)

/-- The position in `ℝ^d`. -/
def Contact.point (x : Contact d n) : Vec d :=
  intVec x.1 + (⟨x.2.1, true, x.2.2⟩ : Terminal d n).point

theorem glue_point (z : Fin d → ℤ) (a : Terminal d n) :
    (glue z a).point = intVec z + a.point := by
  obtain ⟨i, p, s⟩ := a
  cases p
  · have h := Terminal.point_sub_normal (⟨i, true, s⟩ : Terminal d n)
    have h2 : (⟨i, true, s⟩ : Terminal d n).opposite = ⟨i, false, s⟩ := rfl
    rw [h2] at h
    simp only [Contact.point, glue, ← h]
    funext j
    by_cases hj : j = i
    · subst hj; simp [intVec, Terminal.normal, Terminal.sign]; ring
    · simp [intVec, Terminal.normal, Terminal.sign, hj]
  · simp [Contact.point, glue]

/-- The restriction of a voltage to the terminals of one cell. -/
def cellVolt (v : Contact d n → ℝ) (z : Fin d → ℤ) : Terminal d n → ℝ := fun a => v (glue z a)

/-- `Σ_{C ∋ x} f_C(x)`: the sum over the two cells of a terminal. -/
def glueSum (f : (Fin d → ℤ) → Terminal d n → ℝ) (x : Contact d n) : ℝ :=
  ∑' z, ∑ a, if glue z a = x then f z a else 0

/-- The sum over `P_z`. -/
def faceSum (z : Fin d → ℤ) (f : Contact d n → ℝ) : ℝ := ∑ s : FacePlace d n, f (z, s)

/-- The cells at distance at most `k` from `z`, as a finite set. -/
def latticeBox (k : ℕ) (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun i => z i - k) fun i => z i + k

/-- The maximum norm of an integer vector. -/
def latticeSize (z : Fin d → ℤ) : ℕ := Finset.univ.sup fun i => (z i).natAbs

/-- The mean of `v` over `𝒯_B = ⋃_{z ∈ B} P_z` with the area weights. -/
def boxMean (B : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) : ℝ :=
  (d * (B.card : ℝ))⁻¹ * ∑ z ∈ B, faceSum z fun x => contactArea d n * v x

/-! ## Network fields -/

/-- The joined network of a field of cell maps, with the cells as labels. -/
def globalNet (A : (Fin d → ℤ) → CellMap d n) : RateNetwork (Fin d → ℤ) (Contact d n) where
  rate z x y := ∑ a, ∑ b, if glue z a = x ∧ glue z b = y ∧ a ≠ b then (-A z a b).toNNReal else 0

/-- A network field, D5.1: level `U`, structure constant `c`, rate bound `κ₀`, weights `H`. -/
structure IsNetworkField (U c κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ) :
    Prop where
  one_le_U : 1 ≤ U
  one_le_H : ∀ z, 1 ≤ H z
  regular : ∀ z, IsRegularCellMap U c (H z) (A z)
  rate_le : ∀ z a, A z a a ≤ κ₀ * contactArea d n

/-- The energy `E_{C_z}(v)` of one cell. -/
def cellE (A : (Fin d → ℤ) → CellMap d n) (z : Fin d → ℤ) (v : Contact d n → ℝ) : ℝ :=
  energy (A z) (cellVolt v z)

/-- `H_{B,k} ≤ h` for `B = {z}`: a bound for the weights of the cells at distance at most `k`. We
use bounds and not the maximum; the statements hold for every bound `h`, in particular the maximum.
-/
def WeightBound (H : (Fin d → ℤ) → ℝ) (k : ℕ) (z : Fin d → ℤ) (h : ℝ) : Prop :=
  ∀ z' ∈ latticeBox k z, H z' ≤ h

/-- The walk of D5.6 for a field of cell maps and a mass. The clock rate is `2 κ₀`, which is
admissible because a terminal lies in two cells and `m ≥ ω`. -/
def fieldWalk (κ₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (t : ℝ) :
    KilledWalk (Fin d → ℤ) (Contact d n) := ⟨globalNet A, m, 2 * κ₀, t⟩

/-! ## Plates and masses -/

/-- `h` is the plate voltage `h_{z,L}`: one at maximum distance at most `10 d` from the center of
the cell `z`, zero at distance at least `100 d`, and `L`-harmonic at all other terminals. The norm
of `Vec d` is the maximum norm. -/
structure IsPlate (L : RateNetwork (Fin d → ℤ) (Contact d n)) (z : Fin d → ℤ)
    (h : Contact d n → ℝ) : Prop where
  one : ∀ x, ‖x.point - intVec z‖ ≤ 10 * d → h x = 1
  zero : ∀ x, 100 * d ≤ ‖x.point - intVec z‖ → h x = 0
  harmonic : ∀ x, 10 * d < ‖x.point - intVec z‖ → ‖x.point - intVec z‖ < 100 * d → L.op h x = 0

/-- A speed mass, D5.5. Existence of the plates is part of (M2). -/
structure IsSpeedMass (c : ℝ) (k : ℕ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
    (m : Contact d n → ℝ) : Prop where
  area_le : ∀ x, contactArea d n ≤ m x
  mass_le : ∀ z h, WeightBound H k z h → faceSum z m ≤ c * h ^ c
  plates : ∃ h : (Fin d → ℤ) → Contact d n → ℝ, (∀ z, IsPlate (globalNet A) z (h z)) ∧
    ∀ x, ∑' z, ENNReal.ofReal (2 * (globalNet A).gamma (h z) x) ≤ ENNReal.ofReal (m x)
  plates_transpose : ∃ h : (Fin d → ℤ) → Contact d n → ℝ,
    (∀ z, IsPlate (globalNet fun z => (A z)ᵀ) z (h z)) ∧
    ∀ x, ∑' z, ENNReal.ofReal (2 * (globalNet fun z => (A z)ᵀ).gamma (h z) x) ≤
      ENNReal.ofReal (m x)

/-- The data of the masses of D5.5: for each index `α < N` and each center `z` a field of cell maps
`B α z`, its plate, the plate of the transposed field, and the additional local terms `m⁰_C`. -/
structure MassData (d n N : ℕ) where
  map : Fin N → (Fin d → ℤ) → (Fin d → ℤ) → CellMap d n
  plate : Fin N → (Fin d → ℤ) → Contact d n → ℝ
  plateT : Fin N → (Fin d → ℤ) → Contact d n → ℝ
  base : (Fin d → ℤ) → Terminal d n → ℝ

namespace MassData

variable {N : ℕ}

/-- `m = ω + m⁰ + 2 Σ_z Σ_α (Γ_L(h_{z,L}) + Γ_{L^T}(h_{z,L^T}))`, `L = Σ_C B_C^{α,z}`. -/
def mass (D : MassData d n N) (x : Contact d n) : ℝ :=
  contactArea d n + glueSum D.base x +
    2 * ∑' z, ∑ α, ((globalNet (D.map α z)).gamma (D.plate α z) x +
      (globalNet fun z' => (D.map α z z')ᵀ).gamma (D.plateT α z) x)

/-- A plate mass, D5.5: the data for which `D.mass` is a speed mass, node (5.4). The maps are plate
maps only (irreducible, with the voltage bound (c4)); they need not be companions. For every center
one of them is the actual field `A` on the cells of the plate, and `m⁰` has bounded total mass. -/
structure IsPlateMass (D : MassData d n N) (c : ℝ) (A : (Fin d → ℤ) → CellMap d n)
    (H : (Fin d → ℤ) → ℝ) : Prop where
  plateMap : ∀ α z z', IsPlateMap (c * H z' ^ c) (D.map α z z')
  plate : ∀ α z, IsPlate (globalNet (D.map α z)) z (D.plate α z)
  plateT : ∀ α z, IsPlate (globalNet fun z' => (D.map α z z')ᵀ) z (D.plateT α z)
  actual : ∀ z, ∃ α, ∀ z' ∈ latticeBox (100 * d + 1) z, D.map α z z' = A z'
  base_nonneg : ∀ z a, 0 ≤ D.base z a
  base_sum_le : ∀ z, ∑ a, D.base z a ≤ c * H z ^ c

/-- An admissible mass, D5.5: a plate mass in which all maps are companions of the actual ones, and
`m⁰` satisfies the stronger inequality. This is needed for (5.6) and (5.7). -/
structure IsAdmissible (D : MassData d n N) (U c : ℝ) (A : (Fin d → ℤ) → CellMap d n)
    (H : (Fin d → ℤ) → ℝ) : Prop extends D.IsPlateMass c A H where
  companion : ∀ α z z', IsCompanion U c (H z') (A z') (D.map α z z')
  base_le : ∀ (z : Fin d → ℤ) (v : Terminal d n → ℝ),
    ∑ a, D.base z a * v a ^ 2 ≤ c * H z ^ c * localNormSq U (A z) v

end MassData

end

end HDHC
