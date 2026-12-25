module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Defs

/-!
# Arrays of cell data, adaptive procedures and their records

Nodes D5.8 (E2), D6.4 and Part D.

* The randomness is a law `Q` on arrays `x : ∀ i, S i` of cell data, and a private seed with a law
  `ν` on a space `Ξ`. The seed is independent of the array: the probability space is
  `Ξ × ∀ i, S i` with the measure `ν.prod Q`. The law `Q` need **not** be a product measure.
* Finite-range dependence is a property of `Q`, relative to a relation "`i` is near `j`". It
  follows from (P2) for cell data that are functions of the field in the cells
  (`HDHC/Defs/Walk/SanityRecord.lean`).
* A procedure reads coordinates one after the other. The next coordinate depends on the seed and on
  the data read before.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace HDHC

noncomputable section

/-! ## Finite-range dependence -/

section Range

variable {I : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)]

/-- The part of an array on a set of indices. -/
def restrictTo (A : Set I) (x : ∀ i, S i) : ∀ i : A, S i := fun i => x i

/-- (E2) of D5.8 in general form: the parts of the array on two sets `A`, `B`, finite or infinite,
are independent if no index of `A` is near an index of `B`. -/
def IsRangeDependent (near : I → I → Prop) (Q : Measure (∀ i, S i)) : Prop :=
  ∀ A B : Set I, (∀ a ∈ A, ∀ b ∈ B, ¬ near a b) →
    IndepFun (restrictTo (S := S) A) (restrictTo (S := S) B) Q

end Range

/-- Two cells have distance less than `g` in the maximum norm of `ℤ^d`. `g`-dependence in Part D is
`IsRangeDependent (latticeNear d g)`; an environment has `g = 2`. -/
def latticeNear (d g : ℕ) (z z' : Fin d → ℤ) : Prop := ∀ i, |z i - z' i| < g

/-- `N_k(B)`: the cells at distance at most `k` from `B` in the maximum norm. -/
def latticeNbhd {d : ℕ} (k : ℕ) (B : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {z | ∃ z' ∈ B, ∀ i, |z i - z' i| ≤ k}

/-! ## Procedures -/

/-- What was read in `n` steps: the indices and their data, in order. -/
abbrev ReadData {I : Type*} (S : I → Type*) (n : ℕ) := Fin n → Σ i, S i

/-- The record `W = (ξ, n, x₁, …, x_n)` of D6.4, with the indices. -/
abbrev Record (Ξ : Type*) {I : Type*} (S : I → Type*) := Ξ × Σ n, ReadData S n

/-- The query set of a record. -/
def Record.queried {Ξ I : Type*} {S : I → Type*} (w : Record Ξ S) : Set I :=
  Set.range fun k => (w.2.2 k).1

theorem Record.finite_queried {Ξ I : Type*} {S : I → Type*} (w : Record Ξ S) :
    w.queried.Finite := Set.finite_range _

/-- An adaptive procedure, D6.4: the next query is a function of the seed and of the data read
before; `none` means that the procedure stops. -/
structure Procedure (Ξ : Type*) [MeasurableSpace Ξ] {I : Type*} (S : I → Type*)
    [∀ i, MeasurableSpace (S i)] where
  query : (n : ℕ) → Ξ → ReadData S n → Option I
  measurableSet_query : ∀ (n : ℕ) (i : I),
    MeasurableSet {p : Ξ × ReadData S n | query n p.1 p.2 = some i}

namespace Procedure

variable {Ξ : Type*} [MeasurableSpace Ξ] {I : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)]

/-- The data read in the first `n` steps, or `none` if the procedure stopped before. -/
def history (P : Procedure Ξ S) (ξ : Ξ) (x : ∀ i, S i) : (n : ℕ) → Option (ReadData S n)
  | 0 => some Fin.elim0
  | n + 1 => (P.history ξ x n).bind fun h =>
      (P.query n ξ h).map fun i => Fin.snoc (α := fun _ => Σ i, S i) h ⟨i, x i⟩

/-- The procedure stops for this seed and this array. -/
def Stops (P : Procedure Ξ S) (ξ : Ξ) (x : ∀ i, S i) : Prop :=
  ∃ n, P.history ξ x (n + 1) = none

/-- The record of the procedure. If the procedure does not stop, the record contains only the seed;
this happens with probability zero in all statements. -/
def record (P : Procedure Ξ S) (ξ : Ξ) (x : ∀ i, S i) : Record Ξ S :=
  (ξ, (P.history ξ x (sInf {n | P.history ξ x (n + 1) = none})).elim ⟨0, Fin.elim0⟩
    fun h => ⟨_, h⟩)

/-- The record as a function on the probability space. -/
def recordMap (P : Procedure Ξ S) (p : Ξ × ∀ i, S i) : Record Ξ S := P.record p.1 p.2

/-- The procedure stops almost surely. -/
def StopsAE (P : Procedure Ξ S) (ν : Measure Ξ) (Q : Measure (∀ i, S i)) : Prop :=
  ∀ᵐ p ∂ν.prod Q, P.Stops p.1 p.2

end Procedure

end

end HDHC
