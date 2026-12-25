import HDHCPlane.Defs.Kernel

/-!
# Local solutions and their averages

The projection of an affine function on the solutions in a cube, the cubes `P_k`, `U_k`, the
truncated kernel, and the matrices `G(y)`, `F(y)`.
-/

open MeasureTheory

namespace HDHC.Plane

noncomputable section

/-- `u`, with weak gradient `du`, is the orthogonal projection of `ψ₀` in `L²(U)` on the closure
`𝒜_U(𝐚)` of the set of solutions `w ∈ H¹(U)`: it belongs to the closure and is at least as close to
`ψ₀` as every solution in `H¹(U)`. That `u` is in `H¹_loc(U)` and is a solution is part of the
predicate; `LocalProjection.Stmt` says that such a `u` exists. -/
structure IsLocalProjection (U : Set (Vec 2)) (a : CoeffSpace 2) (ψ₀ u : Vec 2 → ℝ)
    (du : Vec 2 → Vec 2) : Prop where
  memL2 : MemLp u 2 (volume.restrict U)
  isH1Loc : IsH1Loc U u du
  isWeakSol : IsWeakSol a.field U du
  mem_closure : ∀ ε : ℝ, 0 < ε → ∃ w : H1Function U, IsWeakSol a.field U w.grad ∧
    intNorm U (fun x => u x - w.toFun x) < ε
  minimal : ∀ w : H1Function U, IsWeakSol a.field U w.grad →
    intNorm U (fun x => ψ₀ x - u x) ≤ intNorm U fun x => ψ₀ x - w.toFun x

/-- `U_k = T k + Q_{3T}`. -/
def localCube (T : ℝ) (k : Fin 2 → ℤ) : Cube 2 := ⟨T • intVec k, 3 * T⟩

/-- The side `T` of `P_k` belongs to the radius `ϱ`: it is a power of three in `[72 Λ ϱ, 216 Λ ϱ)`. -/
def IsLocalSide (Λ ϱ T : ℝ) : Prop :=
  (∃ i : ℤ, T = (3 : ℝ) ^ i) ∧ 72 * Λ * ϱ ≤ T ∧ T < 216 * Λ * ϱ

/-- The functions `u_{e_1}^k, u_{e_2}^k` for the cube `U_k`: the projections of the functions `e_i ·
(x - T k)`. -/
def IsLocalPair (T : ℝ) (k : Fin 2 → ℤ) (a : CoeffSpace 2) (u : Potential) : Prop :=
  ∀ i, IsLocalProjection (localCube T k).toSet a (fun x => x i - T * k i) (u.val i) (u.grad i)

/-- `K_{r,ϱ} = ∫_{(0, ϱ/4]} β_s μ_r(ds)`. -/
def truncKernel (q : Mat 2) (r ϱ : ℝ) (x : Vec 2) : ℝ :=
  ∫ s in Set.Ioc 0 (ϱ / 4), bump q s x ∂(mixLaw r)

/-- `G(y)`, with columns `∫ K_{r,ϱ}(x - y) ∇u_{e_i}(x) dx`. Here `u` is the pair of local functions
of the cube `U_k` with `y ∈ P_k`. -/
def localG (q : Mat 2) (r ϱ : ℝ) (u : Potential) (y : Vec 2) : Mat 2 :=
  Matrix.of fun j i => ∫ x, truncKernel q r ϱ (x - y) * u.grad i x j

/-- `F(y)`, with columns `∫ K_{r,ϱ}(x - y) 𝐚 ∇u_{e_i}(x) dx`. -/
def localF (A : CoeffField 2) (q : Mat 2) (r ϱ : ℝ) (u : Potential) (y : Vec 2) : Mat 2 :=
  Matrix.of fun j i => ∫ x, truncKernel q r ϱ (x - y) * matVecMul (A x) (u.grad i x) j

/-- `ω(y) = max_i T⁻¹ ‖φ_{e_i} - ⨍_{U_k} φ_{e_i}‖_{U_k}` for `y ∈ P_k`. -/
def localOsc (T : ℝ) (φ : Potential) (y : Vec 2) : ℝ :=
  max (T⁻¹ * oscNorm (localCube T (nearest T y)).toSet (φ.val 0))
    (T⁻¹ * oscNorm (localCube T (nearest T y)).toSet (φ.val 1))

end

end HDHC.Plane
