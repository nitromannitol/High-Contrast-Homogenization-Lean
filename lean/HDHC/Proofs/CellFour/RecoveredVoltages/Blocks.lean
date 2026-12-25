module

public import HDHC.Defs.Network.Class
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The voltages with blocks `(T_c, T_h, (i))`

Helper for `RecoveredVoltages.Stmt`: the values of `F = (f_c, f_h, (√32 y_i))`, and the same space
with real entries for the norms of the blocks.
-/

@[expose] public section

namespace HDHC

namespace RecoveredVoltages

noncomputable section

variable {ι : Type} [Fintype ι] {mc mh : ℕ} {mci : ι → ℕ}

/-- The voltages with one block `c`, one block `h` and the blocks `i`. -/
abbrev Blocks (mc mh : ℕ) {ι : Type} [Fintype ι] (mci : ι → ℕ) :=
  WithLp 2 (Volt mc × WithLp 2 (Volt mh × PiLp 2 (fun i : ι => Volt (mci i))))

/-- The voltage with the given blocks. -/
def mk (c : Volt mc) (h : Volt mh) (f : ∀ i, Volt (mci i)) : Blocks mc mh mci :=
  WithLp.toLp 2 (c, WithLp.toLp 2 (h, WithLp.toLp 2 f))

/-- The block `c`. -/
def bc (a : Blocks mc mh mci) : Volt mc := a.fst

/-- The block `h`. -/
def bh (a : Blocks mc mh mci) : Volt mh := a.snd.fst

/-- The block `i`. -/
def bi (a : Blocks mc mh mci) (i : ι) : Volt (mci i) := a.snd.snd i

@[simp] theorem bc_mk (c : Volt mc) (h : Volt mh) (f : ∀ i, Volt (mci i)) : bc (mk c h f) = c := rfl

@[simp] theorem bh_mk (c : Volt mc) (h : Volt mh) (f : ∀ i, Volt (mci i)) : bh (mk c h f) = h := rfl

@[simp] theorem bi_mk (c : Volt mc) (h : Volt mh) (f : ∀ i, Volt (mci i)) (i : ι) :
    bi (mk c h f) i = f i := rfl

@[simp] theorem bc_add (a b : Blocks mc mh mci) : bc (a + b) = bc a + bc b := rfl

@[simp] theorem bh_add (a b : Blocks mc mh mci) : bh (a + b) = bh a + bh b := rfl

@[simp] theorem bi_add (a b : Blocks mc mh mci) (i : ι) : bi (a + b) i = bi a i + bi b i := rfl

@[simp] theorem bc_sub (a b : Blocks mc mh mci) : bc (a - b) = bc a - bc b := rfl

@[simp] theorem bh_sub (a b : Blocks mc mh mci) : bh (a - b) = bh a - bh b := rfl

@[simp] theorem bi_sub (a b : Blocks mc mh mci) (i : ι) : bi (a - b) i = bi a i - bi b i := rfl

theorem inner_blocks (a b : Blocks mc mh mci) :
    inner ℝ a b = inner ℝ (bc a) (bc b) + inner ℝ (bh a) (bh b) +
      ∑ i, inner ℝ (bi a i) (bi b i) := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply, ← add_assoc]
  rfl

theorem norm_sq_blocks (a : Blocks mc mh mci) :
    ‖a‖ ^ 2 = ‖bc a‖ ^ 2 + ‖bh a‖ ^ 2 + ∑ i, ‖bi a i‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 a
  have h2 := WithLp.prod_norm_sq_eq_of_L2 a.snd
  have h3 := PiLp.norm_sq_eq_of_L2 _ a.snd.snd
  rw [h1, h2, h3, ← add_assoc]
  rfl

theorem norm_bc_le (a : Blocks mc mh mci) : ‖bc a‖ ≤ ‖a‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_blocks]
  have : (0 : ℝ) ≤ ∑ i, ‖bi a i‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖bh a‖]

theorem norm_bh_le (a : Blocks mc mh mci) : ‖bh a‖ ≤ ‖a‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_blocks]
  have : (0 : ℝ) ≤ ∑ i, ‖bi a i‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖bc a‖]

theorem norm_bi_le (a : Blocks mc mh mci) (i : ι) : ‖bi a i‖ ≤ ‖a‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_blocks]
  have : ‖bi a i‖ ^ 2 ≤ ∑ j, ‖bi a j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖bi a j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [sq_nonneg ‖bc a‖, sq_nonneg ‖bh a‖]

/-! ## Vectors of real numbers, one for each block -/

/-- A vector of the block `i` entries. -/
abbrev Reals (ι : Type) [Fintype ι] := PiLp 2 (fun _ : ι => ℝ)

/-- `(r_c, r_h, (r_i))`. -/
abbrev ofReals (c h : ℝ) (r : ι → ℝ) :
    WithLp 2 (ℝ × WithLp 2 (ℝ × Reals ι)) :=
  WithLp.toLp 2 (c, WithLp.toLp 2 (h, WithLp.toLp 2 r))

theorem norm_sq_ofReals (c h : ℝ) (r : ι → ℝ) :
    ‖ofReals c h r‖ ^ 2 = c ^ 2 + h ^ 2 + ‖(WithLp.toLp 2 r : Reals ι)‖ ^ 2 := by
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (ofReals c h r)
  have h2 := WithLp.prod_norm_sq_eq_of_L2 (ofReals c h r).snd
  rw [h1, h2, ← add_assoc]
  change ‖c‖ ^ 2 + ‖h‖ ^ 2 + _ = _
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem norm_sq_reals (r : ι → ℝ) : ‖(WithLp.toLp 2 r : Reals ι)‖ ^ 2 = ∑ i, r i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

/-- A voltage is at most the vector of bounds of its blocks. -/
theorem norm_le_ofReals (a : Blocks mc mh mci) {c h : ℝ} {r : ι → ℝ} (hc : ‖bc a‖ ≤ c)
    (hh : ‖bh a‖ ≤ h) (hr : ∀ i, ‖bi a i‖ ≤ r i) : ‖a‖ ≤ ‖ofReals c h r‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_blocks, norm_sq_ofReals, norm_sq_reals r]
  refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun i _ => ?_)
  · exact pow_le_pow_left₀ (norm_nonneg _) hc 2
  · exact pow_le_pow_left₀ (norm_nonneg _) hh 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (hr i) 2

theorem norm_ofReals_norm (a : Blocks mc mh mci) :
    ‖ofReals ‖bc a‖ ‖bh a‖ fun i => ‖bi a i‖‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_blocks, norm_sq_ofReals, norm_sq_reals fun i => ‖bi a i‖]

/-- Monotonicity of the norm in nonnegative entries. -/
theorem norm_reals_le {r s : ι → ℝ} (h0 : ∀ i, 0 ≤ r i) (h : ∀ i, r i ≤ s i) :
    ‖(WithLp.toLp 2 r : Reals ι)‖ ≤ ‖(WithLp.toLp 2 s : Reals ι)‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_reals, norm_sq_reals]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (h i) 2

/-- The norm with the blocks `δ + ‖w_c‖`, `‖w_h‖`, `2 δ_i + 2 W_i + ‖w_i‖` (Minkowski). -/
theorem norm_ofReals_spatial (w : Blocks mc mh mci) {δ M : ℝ} {δi W : ι → ℝ}
    (hM : 0 ≤ M) (hδM : δ ^ 2 + ∑ i, δi i ^ 2 ≤ M ^ 2) :
    ‖ofReals (δ + ‖bc w‖) ‖bh w‖ fun i => 2 * δi i + 2 * W i + ‖bi w i‖‖ ≤
      2 * M + 2 * ‖(WithLp.toLp 2 W : Reals ι)‖ + ‖w‖ := by
  have e : ofReals (δ + ‖bc w‖) ‖bh w‖ (fun i => 2 * δi i + 2 * W i + ‖bi w i‖) =
      ofReals δ 0 (fun i => 2 * δi i) + ofReals 0 0 (fun i => 2 * W i) +
        ofReals ‖bc w‖ ‖bh w‖ (fun i => ‖bi w i‖) := by
    simp only [ofReals, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add, Pi.add_def]
  have h1 : ‖ofReals δ 0 fun i => 2 * δi i‖ ≤ 2 * M := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_ofReals, norm_sq_reals]
    simp only [mul_pow, ← Finset.mul_sum]
    nlinarith [sq_nonneg δ]
  have h2 : ‖ofReals 0 0 fun i => 2 * W i‖ = 2 * ‖(WithLp.toLp 2 W : Reals ι)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_sq_ofReals, mul_pow 2 ‖_‖, norm_sq_reals, norm_sq_reals]
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [h2, norm_ofReals_norm]
  linarith

end

end RecoveredVoltages

end HDHC
