import HDHC.Defs.FoundationMaps

/-!
# Norms, solutions and good cubes

* `⨍_U f` is `volumeAverage U f`. Norms are real numbers, square roots of averages. They are used
  for functions that are square integrable on the bounded set `U`, so no Bochner integral below has
  the value zero for lack of integrability.
* A solution is a pair of a function and its weak gradient. The equation is tested with smooth
  functions of compact support, as in the text.
* All fields are points of `CoeffSpace d`: they are bounded and elliptic on every bounded set.
-/

open MeasureTheory

namespace HDHC.Plane

noncomputable section

variable {d : ℕ}

/-! ## Lengths and norms -/

/-- The Euclidean length `|x|`. (The norm of `Vec d` in Mathlib is the maximum norm.) -/
def vecLen (x : Vec d) : ℝ := √(vecNormSq x)

/-- The Euclidean length of a load or pair `(p, q) ∈ ℝ^{2d}`. -/
def pairLen (b : BlockVec d) : ℝ := √(vecNormSq b.1 + vecNormSq b.2)

/-- The classical gradient of a differentiable function. -/
def grad (f : Vec d → ℝ) (x : Vec d) : Vec d := fun i => (fderiv ℝ f x) (Pi.single i 1)

/-- The matrix of second derivatives, `(∇² f)_{ij} = ∂_i ∂_j f`, of a function in `C²`. -/
def hess (f : Vec d → ℝ) (x : Vec d) : Mat d := Matrix.of fun i j => grad (fun z => grad f z j) x i

/-- `‖f‖_U = (⨍_U f²)^{1/2}`. -/
def l2Norm (U : Set (Vec d)) (f : Vec d → ℝ) : ℝ := √(volumeAverage U fun x => f x ^ 2)

/-- `‖g‖_U = (⨍_U |g|²)^{1/2}` for a vector field. -/
def l2NormVec (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ :=
  √(volumeAverage U fun x => vecNormSq (g x))

/-- `‖f - ⨍_U f‖_U`. -/
def oscNorm (U : Set (Vec d)) (f : Vec d → ℝ) : ℝ := l2Norm U fun x => f x - volumeAverage U f

/-- `(∫_U f²)^{1/2}`, not normalized. For a function that vanishes off `U` this is `‖f‖₂`. -/
def intNorm (U : Set (Vec d)) (f : Vec d → ℝ) : ℝ := √(∫ x in U, f x ^ 2)

/-- `(∫_U |g|²)^{1/2}`, not normalized. -/
def intNormVec (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ := √(∫ x in U, vecNormSq (g x))

/-- `‖s^{1/2} g‖_U = (⨍_U g · s g)^{1/2}`, `s` the symmetric part of the field `A`. -/
def energyNorm (A : CoeffField d) (U : Set (Vec d)) (g : Vec d → Vec d) : ℝ :=
  √(volumeAverage U fun x => vecDot (g x) (matVecMul (symmPart (A x)) (g x)))

/-- The pair `(g, A g)`; for `g = ∇w` this is `Z_w = (∇w, 𝐚 ∇w)`. -/
def solPair (A : CoeffField d) (g : Vec d → Vec d) (x : Vec d) : BlockVec d :=
  (g x, matVecMul (A x) (g x))

/-- `⟨Z⟩_U = (⨍_U |Z|²_𝐚)^{1/2}`. -/
def pairNorm (A : CoeffField d) (U : Set (Vec d)) (Z : Vec d → BlockVec d) : ℝ :=
  √(volumeAverage U fun x => pairEnergy (A x) (Z x))

/-! ## Sobolev functions and solutions -/

/-- `u ∈ H¹_loc(U)`, `U` open, with weak gradient `g`: both are square integrable on every compact
subset of `U`. -/
structure IsH1Loc (U : Set (Vec d)) (u : Vec d → ℝ) (g : Vec d → Vec d) : Prop where
  memL2 : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → MemLp u 2 (volume.restrict K)
  gradMemL2 : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → MemLp g 2 (volume.restrict K)
  hasWeakGradient : ∀ i : Fin d, HasWeakPartialDerivOn U i u fun x => g x i

/-- `-div (A g) = 0` in the open set `U`: `∫_U A g · ∇φ = 0` for every `φ ∈ C_c^∞(U)`. It is used
for `g` square integrable on compact subsets of `U` and `A` a point of `CoeffSpace d`, so the
integrals converge. -/
def IsWeakSol (A : CoeffField d) (U : Set (Vec d)) (g : Vec d → Vec d) : Prop :=
  ∀ φ : Vec d → ℝ, IsLocalTest U φ →
    ∫ x in U, vecDot (matVecMul (A x) (g x)) (grad φ x) = 0

/-! ## Good cubes -/

/-- The cube `Q`, of side `h = 3^i` with `i ∈ ℤ` and any center, is `Λ`-good for the field `𝐚`:
`A(Q'; 𝐚) ≤ Λ (h / ℓ')^γ I` for every triadic descendant `Q'` of `Q`, of side `ℓ'`. -/
structure IsGood (γ Λ : ℝ) (Q : Cube d) (a : CoeffSpace d) : Prop where
  side_eq : ∃ i : ℤ, Q.side = (3 : ℝ) ^ i
  one_le : 1 ≤ Λ
  bound : ∀ Q' : Cube d, IsTriadicDescendant Q Q' → ∀ b : BlockVec d,
    blockForm (responseMatrix Q'.toSet a.field) b ≤
      Λ * (Q.side / Q'.side) ^ γ * (vecNormSq b.1 + vecNormSq b.2)

/-- The cube `n + Q_{3^i}`. -/
def latticeCube (n : Fin d → ℤ) (i : ℤ) : Cube d := ⟨intVec n, (3 : ℝ) ^ i⟩

/-- The point `k ∈ ℤ^d` with `y ∈ T k + T [-1/2, 1/2)^d`. For `T = 1` it is the `n`: `y ∈ n + [-1/2,
1/2)^d`. -/
def nearest (T : ℝ) (y : Vec d) : Fin d → ℤ := fun i => ⌊y i / T + 1 / 2⌋

end

end HDHC.Plane
