module

public import HDHC.Defs.Walk.Chain
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The energy identity for square integrable functions

Helpers for `AdjointSolution`, with the uniqueness argument: the mass has no lower bound, so only `v
∈ ℓ²(m)`, the rate bound `𝖠(x, x) ≤ κ m_x` and balance are used. For such `v` the energy is finite
and `Σ_x v 𝖠v = E(v)`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace AdjointSolution

variable {ι V : Type*}

/-- `‖v‖²_m` as a real sum, when it is finite and the mass is not negative. -/
theorem massNormSq_eq_ofReal {m v : V → ℝ} (hm : ∀ x, 0 ≤ m x) (hv : massNormSq m v < ∞) :
    Summable (fun x => m x * v x ^ 2) ∧
      massNormSq m v = ENNReal.ofReal (∑' x, m x * v x ^ 2) := by
  have h0 : ∀ x, 0 ≤ m x * v x ^ 2 := fun x => mul_nonneg (hm x) (sq_nonneg _)
  have hs : Summable (fun x => m x * v x ^ 2) := by
    refine (ENNReal.summable_toReal hv.ne).congr fun x => ?_
    exact ENNReal.toReal_ofReal (h0 x)
  exact ⟨hs, (ENNReal.ofReal_tsum_of_nonneg h0 hs).symm⟩

/-- The rows of the operator of a regular network are finite sums. -/
theorem summable_op {L : RateNetwork ι V} (hL : L.IsRegular) (v : V → ℝ) (x : V) :
    Summable fun e : ι × V => (L.rate e.1 x e.2 : ℝ) * (v x - v e.2) := by
  refine summable_of_hasFiniteSupport ((hL.finite_out x).subset fun e he => ?_)
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at he
  exact fun h => he.1 (by simp [h])

theorem op_sub {L : RateNetwork ι V} (hL : L.IsRegular) (u v : V → ℝ) (x : V) :
    L.op (fun y => u y - v y) x = L.op u x - L.op v x := by
  rw [RateNetwork.op, RateNetwork.op, RateNetwork.op,
    ← (summable_op hL u x).tsum_sub (summable_op hL v x)]
  exact tsum_congr fun e => by ring

theorem op_const_mul (L : RateNetwork ι V) (a : ℝ) (v : V → ℝ) (x : V) :
    L.op (fun y => a * v y) x = a * L.op v x := by
  rw [RateNetwork.op, RateNetwork.op, ← tsum_mul_left]
  exact tsum_congr fun e => by ring

/-- For `v ∈ ℓ²(m)` on an admissible walk the energy is finite and equals `Σ_x v(x) 𝖠v(x)`, a
convergent sum. -/
theorem energy_of_massNormSq {W : KilledWalk ι V} (hW : W.IsAdmissible) {v : V → ℝ}
    (hv : massNormSq W.mass v < ∞) :
    W.net.energySum v < ∞ ∧
      HasSum (fun x => v x * W.net.op v x) (W.net.energySum v).toReal := by
  set j : V × (ι × V) → ℝ := fun q => (W.net.rate q.2.1 q.1 q.2.2 : ℝ) with hj
  set a : V × (ι × V) → ℝ := fun q => j q * v q.1 ^ 2 with ha
  set b : V × (ι × V) → ℝ := fun q => j q * v q.2.2 ^ 2 with hb
  set d : V × (ι × V) → ℝ := fun q => j q * (v q.1 * v q.2.2) with hd
  have hj0 : ∀ q, 0 ≤ j q := fun q => NNReal.coe_nonneg _
  have ha0 : ∀ q, 0 ≤ a q := fun q => mul_nonneg (hj0 q) (sq_nonneg _)
  have hb0 : ∀ q, 0 ≤ b q := fun q => mul_nonneg (hj0 q) (sq_nonneg _)
  have hofj : ∀ (q : V × (ι × V)) (r : ℝ),
      ENNReal.ofReal (j q * r) = (W.net.rate q.2.1 q.1 q.2.2 : ℝ≥0∞) * ENNReal.ofReal r :=
    fun q r => by rw [ENNReal.ofReal_mul (hj0 q), hj, ENNReal.ofReal_coe_nnreal]
  have hsumA : ∑' q, ENNReal.ofReal (a q) =
      ∑' x, W.net.totalRate x * ENNReal.ofReal (v x ^ 2) := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun x => ?_
    rw [RateNetwork.totalRate, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun e => hofj (x, e) _
  have hsumB : ∑' q, ENNReal.ofReal (b q) =
      ∑' x, W.net.totalRate x * ENNReal.ofReal (v x ^ 2) := by
    simp only [hb, hofj]
    rw [ENNReal.tsum_prod']
    simp only [ENNReal.tsum_prod']
    rw [ENNReal.tsum_comm]
    conv_lhs => arg 1; ext c; rw [ENNReal.tsum_comm]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [hW.regular.balance y, RateNetwork.totalRate, ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun c => ?_
    rw [← ENNReal.tsum_mul_right]
    rfl
  have hfin : ∑' x, W.net.totalRate x * ENNReal.ofReal (v x ^ 2) < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun x =>
      ENNReal.ofReal W.clock * ENNReal.ofReal (W.mass x * v x ^ 2)) fun x => ?_) ?_
    · rw [ENNReal.ofReal_mul (hW.mass_pos x).le, ← mul_assoc,
        ← ENNReal.ofReal_mul hW.clock_pos.le]
      exact mul_le_mul_left (hW.rate_le x) _
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv
  have hsa : Summable a :=
    (ENNReal.summable_toReal (hsumA ▸ hfin).ne).congr fun q => ENNReal.toReal_ofReal (ha0 q)
  have hsb : Summable b :=
    (ENNReal.summable_toReal (hsumB ▸ hfin).ne).congr fun q => ENNReal.toReal_ofReal (hb0 q)
  have hsd : Summable d := by
    refine Summable.of_norm_bounded (hsa.add hsb) fun q => ?_
    have h1 : |v q.1 * v q.2.2| ≤ v q.1 ^ 2 + v q.2.2 ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith only [sq_nonneg (v q.1 + v q.2.2), sq_nonneg (v q.1 - v q.2.2),
        sq_nonneg (v q.1), sq_nonneg (v q.2.2)]
    rw [Real.norm_eq_abs, hd, abs_mul, abs_of_nonneg (hj0 q)]
    simp only [ha, hb, ← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (hj0 q)
  have hab : ∑' q, a q = ∑' q, b q := by
    have h := congrArg ENNReal.toReal (hsumA.trans hsumB.symm)
    rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsa, ← ENNReal.ofReal_tsum_of_nonneg hb0 hsb,
      ENNReal.toReal_ofReal (tsum_nonneg ha0), ENNReal.toReal_ofReal (tsum_nonneg hb0)] at h
    exact h
  set e : V × (ι × V) → ℝ := fun q => 1 / 2 * j q * (v q.1 - v q.2.2) ^ 2 with he
  have he0 : ∀ q, 0 ≤ e q := fun q =>
    mul_nonneg (mul_nonneg (by norm_num) (hj0 q)) (sq_nonneg _)
  have hee : e = fun q => (1 / 2 * a q - d q) + 1 / 2 * b q := by
    funext q; simp only [he, ha, hb, hd]; ring
  have hse : Summable e := by
    rw [hee]; exact ((hsa.mul_left _).sub hsd).add (hsb.mul_left _)
  have hf : HasSum (fun q => a q - d q) (∑' q, e q) := by
    have h : ∑' q, e q = ∑' q, a q - ∑' q, d q := by
      rw [hee, ((hsa.mul_left _).sub hsd).tsum_add (hsb.mul_left _),
        (hsa.mul_left _).tsum_sub hsd, tsum_mul_left, tsum_mul_left, ← hab]
      ring
    rw [h]
    exact hsa.hasSum.sub hsd.hasSum
  have hE : W.net.energySum v = ENNReal.ofReal (∑' q, e q) := by
    rw [ENNReal.ofReal_tsum_of_nonneg he0 hse, RateNetwork.energySum]
    simp only [RateNetwork.cellEnergy, ENNReal.tsum_prod']
    rw [ENNReal.tsum_comm]
  refine ⟨hE ▸ ENNReal.ofReal_lt_top, ?_⟩
  rw [hE, ENNReal.toReal_ofReal (tsum_nonneg he0)]
  refine hf.prod_fiberwise fun x => ?_
  have hterm : ∀ y : ι × V, a (x, y) - d (x, y) =
      v x * ((W.net.rate y.1 x y.2 : ℝ) * (v x - v y.2)) := fun y => by
    simp only [ha, hd, hj]; ring
  simp only [hterm]
  exact (summable_op hW.regular v x).hasSum.mul_left (v x)

/-- The energy identity of a solution of `(𝖠 + μ m) v = g` in `ℓ²(m)`, `μ = 1/t`. -/
theorem energy_identity {W : KilledWalk ι V} (hW : W.IsAdmissible) {v g : V → ℝ}
    (hv : massNormSq W.mass v < ∞)
    (heq : ∀ x, W.net.op v x + 1 / W.time * W.mass x * v x = g x) :
    W.net.energySum v + ENNReal.ofReal (1 / W.time) * massNormSq W.mass v =
      ENNReal.ofReal (∑' x, g x * v x) := by
  obtain ⟨hfin, hsum⟩ := energy_of_massNormSq hW hv
  obtain ⟨hsm, hm⟩ := massNormSq_eq_ofReal (fun x => (hW.mass_pos x).le) hv
  have ht : 0 ≤ 1 / W.time := (one_div_pos.2 hW.time_pos).le
  have htot := hsum.add (hsm.hasSum.mul_left (1 / W.time))
  have h : ∑' x, g x * v x =
      (W.net.energySum v).toReal + 1 / W.time * ∑' x, W.mass x * v x ^ 2 := by
    rw [← htot.tsum_eq]
    exact tsum_congr fun x => by rw [← heq x]; ring
  rw [h, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (mul_nonneg ht (tsum_nonneg fun x => mul_nonneg (hW.mass_pos x).le (sq_nonneg _))),
    ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_mul ht, hm]

end AdjointSolution

end HDHC
