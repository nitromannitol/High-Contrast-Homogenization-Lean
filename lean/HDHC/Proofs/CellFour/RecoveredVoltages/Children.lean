module

public import HDHC.Proofs.CellFour.RecoveredVoltages.Gradient
import HDHC.Defs.Network.Facts
import HDHC.Proofs.CellFour.NodeCubes.Points
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The minimizers: the children and the dependence on the position

Helper for `RecoveredVoltages.Stmt`. The voltages of a child at zero are compared with their values
at one node `p₀`; this gives the spatial bound of the parent with the `ℓ²` norm of these values.
-/

@[expose] public section

namespace HDHC

namespace RecoveredVoltages

variable {d n b N : ℕ} {ι : Type} [Fintype ι] (O : NodeObstruction d n b N ι) (B l : ℝ)
  (li : ι → ℝ) (cw : ∀ i, ℕ → Vec d → Volt (O.mci i) → Pair (O.mci i) (O.mhi i))

/-- The data of Steps 3 to 6. -/
structure Setup : Prop where
  one_le_d : 1 ≤ d
  le_B : 1200 * (d : ℝ) ≤ B
  one_le_l : 1 ≤ l
  li_mem : ∀ i, 1 ≤ li i ∧ li i ≤ l
  obstruction : O.IsObstruction B l li
  child : ∀ i, IsChild B (li i) (nodeDepth (li i)) (O.Di i) (O.yi i) (cw i)
  le_two_pow : l ≤ 2 ^ N
  two_pow_le : (2 : ℝ) ^ N ≤ 2 * l
  one_le_N : 1 ≤ N
  depth_le : ∀ i, nodeDepth (li i) ≤ N
  li_le : ∀ i, li i ≤ 2 ^ nodeDepth (li i)

/-- The properties of the minimizers `w_j(x, ·)` of the parent. -/
structure IsMin (w : closedCell d × ℕ → Space O → Space O) : Prop where
  lip : ∀ y a a', ‖w y a - w y a'‖ ≤ 2 * ‖a - a'‖
  dep : ∀ x y a, ‖w x a - w y a‖ ≤
    2 * ‖grad O B l li cw x.2 x.1 (w y a) - grad O B l li cw y.2 y.1 (w y a)‖
  val : ∀ j (v : RefinedVertex d n b N) (hv : v.point ∈ closedCell d),
    grad O B l li cw j v.point (source O v) = grad O B l li cw N v.point (source O v) →
      w (⟨v.point, hv⟩, j) (mk (O.zh v) 0 0) = source O v

/-- The values `|w_{i,N}(x, 0)|` of the children. -/
noncomputable def childZero (x : Vec d) : Reals ι := WithLp.toLp 2 fun i => ‖cw i N x 0‖

variable {O B l li cw}

theorem Setup.four_le_B (S : Setup O B l li cw) : 4 ≤ B := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast S.one_le_d
  linarith [S.le_B]

theorem Setup.B_pos (S : Setup O B l li cw) : 0 < B := by linarith [S.four_le_B]

theorem Setup.tau_le (S : Setup O B l li cw) : 8 * (d : ℝ) / B ≤ 1 / 100 := by
  rw [div_le_iff₀ S.B_pos]
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  linarith [S.le_B]

theorem Setup.dist_le (S : Setup O B l li cw) {x y : Vec d} (hx : x ∈ closedCell d)
    (hy : y ∈ closedCell d) : eucDist x y ≤ d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast S.one_le_d
  exact (eucDist_le_of_mem hx hy).trans (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)

/-- A child varies little over the cell. -/
theorem Setup.child_sub (S : Setup O B l li cw) (i : ι) (j : ℕ) {x y : Vec d}
    (hx : x ∈ closedCell d) (hy : y ∈ closedCell d) :
    ‖cw i j y 0 - cw i j x 0‖ ≤ 8 * d / B * ((O.Di i).δ + ‖cw i j x 0‖) := by
  have hB0 := S.B_pos
  have hBi : 0 ≤ B⁻¹ := inv_nonneg.2 hB0.le
  refine ((S.child i).spatial j y hy _ hx 0).trans (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (S.obstruction.child i).nonneg (norm_nonneg _)))
  have h1 : (li i)⁻¹ + (if nodeDepth (li i) ≤ j then (1 : ℝ) else 0) ≤ 2 := by
    have := inv_le_one_of_one_le₀ (S.li_mem i).1
    split_ifs <;> linarith
  have h2 : (0 : ℝ) ≤ (li i)⁻¹ + (if nodeDepth (li i) ≤ j then (1 : ℝ) else 0) := by
    have := inv_nonneg.2 (show 0 ≤ li i by linarith [(S.li_mem i).1])
    split_ifs <;> linarith
  have h3 := S.dist_le hy hx
  have h4 := eucDist_nonneg y x
  calc 2 * eucDist y x * B⁻¹ * _ ≤ 2 * d * B⁻¹ * 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hBi) h1 h2 (by positivity)
    _ ≤ 8 * d / B := by
        have e : 2 * (d : ℝ) * B⁻¹ * 2 = 4 * d / B := by ring
        rw [e]
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        exact div_le_div_of_nonneg_right (by linarith) hB0.le

/-- The levels `j < N` of a child at zero. -/
theorem Setup.child_level (S : Setup O B l li cw) (i : ι) (j : ℕ) {x : Vec d}
    (hx : x ∈ closedCell d) : ‖cw i j x 0‖ ≤ 2 * ‖cw i N x 0‖ := by
  by_cases h : nodeDepth (li i) ≤ j
  · rw [(S.child i).same j N (iff_of_true h (S.depth_le i)) _ hx]
    linarith [norm_nonneg (cw i N x 0)]
  · have h1 := (S.child i).diff j N (not_le.1 h) (S.depth_le i) _ hx 0
    have h2 : 2 * B⁻¹ ≤ 1 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) S.four_le_B
      linarith
    have h3 := mul_le_mul h2 (norm_pair_snd_le (cw i N x 0)) (norm_nonneg _) zero_le_one
    have h4 := norm_le_insert' (cw i j x 0) (cw i N x 0)
    linarith

/-- The dependence of the parent on the position. -/
theorem Setup.parent_sub (S : Setup O B l li cw) {w : closedCell d × ℕ → Space O → Space O}
    (hw : IsMin O B l li cw w) {M : ℝ} (hM : 0 ≤ M)
    (hδ : O.D.δ ^ 2 + ∑ i, (O.Di i).δ ^ 2 ≤ M ^ 2) {p : Vec d} (hp : p ∈ closedCell d) (j : ℕ)
    (x y : closedCell d) (a : Space O) :
    ‖w (x, j) a - w (y, j) a‖ ≤
      2 * (2 ^ j * eucDist x.1 y.1 / (B * l) *
        (2 * M + 4 * ‖childZero O cw p‖ + ‖w (y, j) a‖)) := by
  refine (hw.dep (x, j) (y, j) a).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hW : ∀ i, ∀ y ∈ closedCell d, ‖cw i j y 0‖ ≤ 2 * (2 * ‖cw i N p 0‖) + (O.Di i).δ := by
    intro i y hy
    have h1 := S.child_sub i j hp hy
    have h2 := S.child_level i j hp
    have hδi := (S.obstruction.child i).nonneg
    have h3 := mul_le_mul_of_nonneg_right S.tau_le (add_nonneg hδi (norm_nonneg (cw i j p 0)))
    linarith [norm_le_insert' (cw i j y 0) (cw i j p 0), norm_nonneg (cw i N p 0)]
  have := grad_spatial O B l li cw S.B_pos S.obstruction S.one_le_l S.li_mem S.child j
    (fun h => S.le_two_pow.trans (pow_le_pow_right₀ one_le_two h))
    (fun i h => (S.li_le i).trans (pow_le_pow_right₀ one_le_two h)) hM hδ
    (fun i => 2 * ‖cw i N p 0‖) hW x.2 y.2 (w (y, j) a)
  have e : (WithLp.toLp 2 fun i => 2 * ‖cw i N p 0‖ : Reals ι) = (2 : ℝ) • childZero O cw p := by
    rw [childZero, ← WithLp.toLp_smul]; rfl
  rw [e, norm_smul, Real.norm_of_nonneg zero_le_two] at this
  have e' : 2 * M + 4 * ‖childZero O cw p‖ + ‖w (y, j) a‖ =
      2 * M + 2 * (2 * ‖childZero O cw p‖) + ‖w (y, j) a‖ := by ring
  rw [e']; exact this

/-- The blocks of the children in `F`: `√32 ≥ 5`. -/
theorem norm_yi_le (v : RefinedVertex d n b N) :
    ‖(WithLp.toLp 2 fun i => ‖O.yi i v‖ : Reals ι)‖ ≤ ‖source O v‖ / 5 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 := norm_sq_blocks (source O v)
  have h2 : ∀ i, ‖bi (source O v) i‖ ^ 2 = 32 * ‖O.yi i v‖ ^ 2 := by
    intro i
    rw [source, bi_mk, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  simp only [h2, ← Finset.mul_sum] at h1
  rw [norm_sq_reals, div_pow]
  have h3 : (0 : ℝ) ≤ ∑ i, ‖O.yi i v‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖bc (source O v)‖, sq_nonneg ‖bh (source O v)‖]

theorem norm_mk_zero (z : Volt O.mc) : ‖(mk z 0 0 : Space O)‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_blocks]
  simp

/-- Minkowski for four nonnegative bounds. -/
theorem norm_reals_le₄ {W p q r s : ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h0 : ∀ i, 0 ≤ W i) (h : ∀ i, W i ≤ a * p i + a * q i + 2 * r i + 2 * s i) :
    ‖(WithLp.toLp 2 W : Reals ι)‖ ≤ a * ‖(WithLp.toLp 2 p : Reals ι)‖ +
      a * ‖(WithLp.toLp 2 q : Reals ι)‖ + 2 * ‖(WithLp.toLp 2 r : Reals ι)‖ +
      2 * ‖(WithLp.toLp 2 s : Reals ι)‖ := by
  have e : (WithLp.toLp 2 fun i => a * p i + a * q i + 2 * r i + 2 * s i : Reals ι) =
      a • WithLp.toLp 2 p + a • WithLp.toLp 2 q + (2 : ℝ) • WithLp.toLp 2 r +
        (2 : ℝ) • WithLp.toLp 2 s := by
    simp only [← WithLp.toLp_smul, ← WithLp.toLp_add, Pi.add_def, Pi.smul_def, smul_eq_mul]
  refine (norm_reals_le h0 h).trans ?_
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;>
    rw [norm_smul, Real.norm_of_nonneg (by first | exact ha | norm_num)]

end RecoveredVoltages

end HDHC
