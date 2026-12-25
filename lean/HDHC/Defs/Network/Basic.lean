module

public import HDHC.Defs.Linear
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.DeriveFintype

/-!
# Contact networks on the boundary of a cell: carriers

* A terminal of a cell is a face and a square of that face. The type `Terminal d n` does not depend
  on the cell: positions are relative to the center of the cell. So "the same function in every
  translated cell" is one function.
* A map `Λ` on a finite set `X` is a matrix `Matrix X X ℝ`, and `Λ f` is `Λ *ᵥ f`. For `x ≠ y` the
  rate `j(x, y)` is `- Λ x y`. The property of being a network is the predicate `IsNetwork`.
* `pairing Λ g f` is `⟨g, Λ f⟩`, for voltages with values in `ℝ` or in `ℝ^m`.
-/

@[expose] public section

open Matrix

namespace HDHC

noncomputable section

/-! ## Terminals -/

/-- The terminals of a unit cell at mesh `ε = 3^{-n}`: the face normal to the coordinate direction
`dir`, on the positive side if `positive` is true, and the square of that face with the index
`idx`. -/
@[ext] structure Terminal (d n : ℕ) where
  dir : Fin d
  positive : Bool
  idx : {j : Fin d // j ≠ dir} → Fin (3 ^ n)
  deriving DecidableEq, Fintype

/-- The mesh `ε = 3^{-n}`. -/
def mesh (n : ℕ) : ℝ := ((3 : ℝ) ^ n)⁻¹

/-- The area `ω_x = ε^{d-1}` of the square of a terminal; it is the same for all terminals. -/
def contactArea (d n : ℕ) : ℝ := mesh n ^ (d - 1)

namespace Terminal

variable {d n : ℕ}

/-- `1` on a positive face and `-1` on a negative face. -/
def sign (x : Terminal d n) : ℝ := if x.positive then 1 else -1

/-- The center of the square, relative to the center of the cell. The position of the terminal `x`
of the cell `C_z` in `ℝ^d` is `intVec z + x.point`. -/
def point (x : Terminal d n) : Vec d := fun j =>
  if h : j = x.dir then x.sign / 2 else -(1 / 2) + ((x.idx ⟨j, h⟩ : ℕ) + 1 / 2) * mesh n

/-- The outer unit normal of the cell at a terminal. -/
def normal (x : Terminal d n) : Vec d := Pi.single x.dir x.sign

/-- The terminal at the same place of the opposite face. The terminal `x` of the cell `C_z`, on a
positive face, is the terminal `x.opposite` of the neighbor `C_{z + e_i}`, `i = x.dir`. -/
def opposite (x : Terminal d n) : Terminal d n := ⟨x.dir, !x.positive, x.idx⟩

theorem opposite_opposite (x : Terminal d n) : x.opposite.opposite = x := by
  simp [opposite]

/-- The two names of a shared terminal give the same point of `ℝ^d`. -/
theorem point_sub_normal (x : Terminal d n) : x.point - x.normal = x.opposite.point := by
  funext j
  by_cases h : j = x.dir
  · subst h
    cases hp : x.positive <;> simp [point, normal, opposite, sign, hp] <;> norm_num
  · simp [point, normal, opposite, h]

end Terminal

/-- The Euclidean distance on `ℝ^d`; the Mathlib distance of `Vec d` is the maximum distance. -/
def eucDist {d : ℕ} (x y : Vec d) : ℝ := √(vecNormSq (x - y))

/-- The closed unit cell `Q̄`, centered at the origin. -/
def closedCell (d : ℕ) : Set (Vec d) := {x | ∀ i, |x i| ≤ 1 / 2}

/-! ## Networks on a finite set -/

section Network

variable {X : Type*} [Fintype X]

/-- A network: the rates `- Λ x y`, `x ≠ y`, are nonnegative, `Λ` vanishes on constants, and so does
its transpose (balance). -/
structure IsNetwork (Λ : Matrix X X ℝ) : Prop where
  offDiag_nonpos : ∀ x y, x ≠ y → Λ x y ≤ 0
  row_sum : ∀ x, ∑ y, Λ x y = 0
  col_sum : ∀ y, ∑ x, Λ x y = 0

theorem IsNetwork.transpose {Λ : Matrix X X ℝ} (h : IsNetwork Λ) : IsNetwork Λᵀ :=
  ⟨fun x y hxy => h.offDiag_nonpos y x hxy.symm, h.col_sum, h.row_sum⟩

theorem IsNetwork.smul {Λ : Matrix X X ℝ} (h : IsNetwork Λ) {s : ℝ} (hs : 0 ≤ s) :
    IsNetwork (s • Λ) where
  offDiag_nonpos x y hxy := mul_nonpos_of_nonneg_of_nonpos hs (h.offDiag_nonpos x y hxy)
  row_sum x := by simp [← Finset.mul_sum, h.row_sum x]
  col_sum y := by simp [← Finset.mul_sum, h.col_sum y]

end Network

section Pairing

variable {X : Type*} [Fintype X] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `⟨g, Λ f⟩`: the sum over the set and, for vector voltages, over the components. -/
def pairing (Λ : Matrix X X ℝ) (g f : X → V) : ℝ := ∑ x, ∑ y, Λ x y * inner ℝ (g x) (f y)

/-- The energy `S(f) = ⟨f, Λ f⟩`. It is also written `E_Λ(f)`. -/
def energy (Λ : Matrix X X ℝ) (f : X → V) : ℝ := pairing Λ f f

theorem pairing_eq_dotProduct (Λ : Matrix X X ℝ) (g f : X → ℝ) :
    pairing Λ g f = g ⬝ᵥ (Λ *ᵥ f) := by
  simp only [pairing, dotProduct, mulVec, Finset.mul_sum, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem pairing_transpose (Λ : Matrix X X ℝ) (g f : X → V) :
    pairing Λᵀ g f = pairing Λ f g := by
  simp only [pairing, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    rw [real_inner_comm]

/-- The network is irreducible: only constant voltages have zero energy. -/
def IsIrreducible (Λ : Matrix X X ℝ) : Prop :=
  ∀ f : X → ℝ, energy Λ f = 0 → ∀ x y, f x = f y

end Pairing

/-! ## Cell maps -/

/-- A map on the voltages of the terminals of one cell. The map of the cell `C_z` in a field of
cells is a value of this type, with the terminals in coordinates relative to `z`. -/
abbrev CellMap (d n : ℕ) := Matrix (Terminal d n) (Terminal d n) ℝ

section Area

variable {d n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The area mean `f̄ = (2d)⁻¹ Σ ω_x f(x)`. -/
def areaMean (f : Terminal d n → V) : V := (2 * (d : ℝ))⁻¹ • ∑ x, contactArea d n • f x

/-- The area norm `‖f‖²_ω = Σ ω_x |f(x)|²`. -/
def areaNormSq (f : Terminal d n → V) : ℝ := ∑ x, contactArea d n * ‖f x‖ ^ 2

/-- The norm of currents `‖h‖²_{ω⁻¹} = Σ |h(x)|² / ω_x`. -/
def currentNormSq (h : Terminal d n → V) : ℝ := ∑ x, ‖h x‖ ^ 2 / contactArea d n

end Area

/-- `[ℓ] ≤ b`: a function on the terminals of a cell has Lipschitz constant at most `b` for the
Euclidean distance. -/
def HasLipBound {d n : ℕ} (ℓ : Terminal d n → ℝ) (b : ℝ) : Prop :=
  ∀ x y, |ℓ x - ℓ y| ≤ b * eucDist x.point y.point

end

end HDHC
