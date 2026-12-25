module

public import HDHC.Statements.Walk.AdjointSolution
public import HDHC.Statements.Walk.WalkResolvent
public import HDHC.Statements.Walk.WalkInvariance
public import HDHC.Proofs.Walk.AdjointSolution.Energy
public import HDHC.Defs.Walk.SanityChain
public import Mathlib.Tactic.LinearCombination

/-!
# The solution of the massive equation with a source of finite support

Target `AdjointSolution.Stmt`. Uniqueness in `ℓ²(m)` is proved. From other packets the statements
`WalkResolvent` and `WalkInvariance` are used.
-/

public section

open scoped ENNReal NNReal

namespace HDHC

namespace AdjointSolution

variable {ι V : Type*} {W : KilledWalk ι V}

/-- A bounded function has a finite resolvent. -/
theorem lresolvent_le_of_le (hW : W.IsAdmissible) {f : V → ℝ≥0∞} {M : ℝ≥0∞} (hf : ∀ y, f y ≤ M)
    (x : V) : W.lresolvent f x ≤ M := by
  refine (ENNReal.tsum_le_tsum (g := fun l => W.pathWeight x l * M) fun l =>
    mul_le_mul_right (hf _) _).trans ?_
  rw [ENNReal.tsum_mul_right, KilledWalk.tsum_pathWeight hW, one_mul]

/-- `|R_t f| ≤ R_t |f|`. -/
theorem abs_resolvent_le (hW : W.IsAdmissible) {f : V → ℝ} {x : V}
    (hfin : W.lresolvent (fun y => ENNReal.ofReal |f y|) x < ∞) :
    |W.resolvent f x| ≤ (W.lresolvent (fun y => ENNReal.ofReal |f y|) x).toReal := by
  have htop : ∀ l, W.pathWeight x l ≠ ∞ := fun l =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum l).trans_eq (KilledWalk.tsum_pathWeight hW x))
  have hterm : ∀ l, (W.pathWeight x l *
        ENNReal.ofReal |f (WalkPath.endpoint x l)|).toReal =
      ‖(W.pathWeight x l).toReal * f (WalkPath.endpoint x l)‖ := fun l => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
  have hs : Summable fun l => ‖(W.pathWeight x l).toReal * f (WalkPath.endpoint x l)‖ :=
    (ENNReal.summable_toReal hfin.ne).congr hterm
  refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
  rw [KilledWalk.lresolvent, KilledWalk.lexpect, ENNReal.tsum_toReal_eq fun l =>
    ENNReal.mul_ne_top (htop l) ENNReal.ofReal_ne_top]
  exact tsum_congr fun l => (hterm l).symm

/-- **(6.1)-w (a).** -/
theorem proof_of (hR : WalkResolvent.Stmt) (hI : WalkInvariance.Stmt) : AdjointSolution.Stmt := by
  intro ι V _ _ W hW g hg w
  set f : V → ℝ := fun y => g y / W.mass y with hf
  have hfsupp : f.support.Finite := hg.subset fun y hy => by
    simp only [Function.mem_support, hf, ne_eq, div_eq_zero_iff, not_or] at hy ⊢
    exact hy.1
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ y, |f y| ≤ M := by
    refine ⟨∑ y ∈ hfsupp.toFinset, |f y|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y => ?_⟩
    by_cases hy : f y = 0
    · rw [hy, abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact Finset.single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _)
        (hfsupp.mem_toFinset.2 hy)
  have hle : ∀ x, W.lresolvent (fun y => ENNReal.ofReal |f y|) x ≤ ENNReal.ofReal M :=
    lresolvent_le_of_le hW fun y => ENNReal.ofReal_le_ofReal (hM y)
  have hfin : ∀ x, W.lresolvent (fun y => ENNReal.ofReal |f y|) x < ∞ := fun x =>
    (hle x).trans_lt ENNReal.ofReal_lt_top
  have ht := hW.time_pos
  have hw : ∀ x, |w x| = W.time * |W.resolvent f x| := fun x => by
    change |W.time * W.resolvent f x| = _
    rw [abs_mul, abs_of_pos ht]
  have hbound : ∀ x, |w x| ≤ W.time * M := fun x => by
    rw [hw]
    refine mul_le_mul_of_nonneg_left ((abs_resolvent_le hW (hfin x)).trans ?_) ht.le
    exact ENNReal.toReal_le_of_le_ofReal hM0 (hle x)
  have heq : ∀ x, W.net.op w x + 1 / W.time * W.mass x * w x = g x := fun x => by
    have h := (hR ι V W hW).1 f hfin x
    have hop : W.net.op w x = W.time * W.net.op (W.resolvent f) x :=
      AdjointSolution.op_const_mul _ _ _ _
    have hm : W.mass x * f x = g x := by
      simp only [hf]; exact mul_div_cancel₀ _ (hW.mass_pos x).ne'
    have ht1 : W.time * (1 / W.time) = 1 := mul_one_div_cancel ht.ne'
    calc W.net.op w x + 1 / W.time * W.mass x * w x
        = W.time * (W.net.op (W.resolvent f) x +
            1 / W.time * W.mass x * W.resolvent f x) := by
          rw [hop]; change _ + _ * (W.time * W.resolvent f x) = _; ring
      _ = W.time * (1 / W.time) * (W.mass x * f x) := by rw [h]; ring
      _ = g x := by rw [ht1, one_mul, hm]
  have h1 : ∑' x, ENNReal.ofReal (W.mass x * |w x|) < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun x => ENNReal.ofReal W.time *
      (ENNReal.ofReal (W.mass x) * W.lresolvent (fun y => ENNReal.ofReal |f y|) x))
      fun x => ?_) ?_
    · rw [mul_left_comm, hw, ENNReal.ofReal_mul (hW.mass_pos x).le, ENNReal.ofReal_mul ht.le]
      refine mul_le_mul_right (mul_le_mul_right ?_ _) _
      exact ENNReal.ofReal_le_of_le_toReal (abs_resolvent_le hW (hfin x))
    · rw [ENNReal.tsum_mul_left, (hI ι V W hW).1]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [tsum_eq_sum (s := hfsupp.toFinset) fun y hy => ?_]
      · exact ENNReal.sum_lt_top.2 fun _ _ =>
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      · have : f y = 0 := by simpa using hy
        rw [this, abs_zero, ENNReal.ofReal_zero, mul_zero]
  have h2 : massNormSq W.mass w < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun x =>
      ENNReal.ofReal (W.time * M) * ENNReal.ofReal (W.mass x * |w x|)) fun x => ?_) ?_
    · rw [← ENNReal.ofReal_mul (mul_nonneg ht.le hM0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : w x ^ 2 ≤ W.time * M * |w x| := by
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (hbound x) (abs_nonneg _)
      exact (mul_le_mul_of_nonneg_left h3 (hW.mass_pos x).le).trans_eq (by ring)
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1
  refine ⟨heq, ⟨_, hbound⟩, h1, h2, fun v hv hveq => ?_,
    AdjointSolution.energy_identity hW h2 heq⟩
  set u : V → ℝ := fun x => v x - w x with hu
  have hu2 : massNormSq W.mass u < ∞ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun x =>
      2 * ENNReal.ofReal (W.mass x * v x ^ 2) + 2 * ENNReal.ofReal (W.mass x * w x ^ 2))
      fun x => ?_) ?_
    · have h0 := (hW.mass_pos x).le
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (mul_nonneg zero_le_two (mul_nonneg h0 (sq_nonneg _)))
          (mul_nonneg zero_le_two (mul_nonneg h0 (sq_nonneg _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : u x ^ 2 ≤ 2 * v x ^ 2 + 2 * w x ^ 2 := by
        simp only [hu]
        nlinarith only [sq_nonneg (v x + w x)]
      exact (mul_le_mul_of_nonneg_left h3 h0).trans_eq (by ring)
    · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      exact ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hv, ENNReal.mul_lt_top ENNReal.ofNat_lt_top h2⟩
  have hueq : ∀ x, W.net.op u x + 1 / W.time * W.mass x * u x = (fun _ => (0 : ℝ)) x := fun x => by
    have hop : W.net.op u x = W.net.op v x - W.net.op w x := AdjointSolution.op_sub hW.regular v w x
    rw [hop]
    simp only [hu]
    linear_combination hveq x - heq x
  have hid := AdjointSolution.energy_identity hW hu2 hueq
  simp only [zero_mul, tsum_zero, ENNReal.ofReal_zero, add_eq_zero, mul_eq_zero] at hid
  have h0 : massNormSq W.mass u = 0 :=
    hid.2.resolve_left (ENNReal.ofReal_pos.2 (one_div_pos.2 ht)).ne'
  funext x
  have hx := ENNReal.tsum_eq_zero.1 h0 x
  rw [ENNReal.ofReal_eq_zero] at hx
  have h3 : u x ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hx (hW.mass_pos x)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

end AdjointSolution

end HDHC
