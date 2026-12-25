module

public import HDHC.Statements.Walk.WalkVariance
public import HDHC.Proofs.Walk.WalkResolvent.FirstStep

/-!
# The conditional variance of the displacement: proof

Target `HDHC.WalkVariance.Stmt` (the pointwise identity in the proof). The equations of `u = R_t f`
and `R_t f²` (`WalkW2.op_resolvent`), with `𝖠(u²) = 2 u 𝖠u - 2 Γ(u)`.
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*} {W : KilledWalk ι V}

/-- `𝖠(u²) = 2 u 𝖠u - 2 Γ(u)`. -/
theorem op_sq (hW : W.IsAdmissible) (u : V → ℝ) (x : V) :
    W.net.op (fun y => u y ^ 2) x = 2 * u x * W.net.op u x - 2 * W.net.gamma u x := by
  have h : W.net.gamma u x =
      1 / 2 * ∑' e : ι × V, (W.net.rate e.1 x e.2 : ℝ) * (u x - u e.2) ^ 2 := rfl
  rw [h, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul, RateNetwork.op, RateNetwork.op,
    ← tsum_mul_left, ← ((summable_rate_mul hW x _).mul_left _).tsum_sub
      (summable_rate_mul hW x _)]
  exact tsum_congr fun e => by ring

theorem op_sub (hW : W.IsAdmissible) (u v : V → ℝ) (x : V) :
    W.net.op (fun y => u y - v y) x = W.net.op u x - W.net.op v x := by
  rw [RateNetwork.op, RateNetwork.op, RateNetwork.op,
    ← (summable_rate_mul hW x _).tsum_sub (summable_rate_mul hW x _)]
  exact tsum_congr fun e => by ring

end HDHC.WalkW2

namespace HDHC

open WalkW2 in
theorem WalkVariance.proof : WalkVariance.Stmt := by
  intro ι V _ _ W hW f hf u v
  have h1 : ∀ x, W.lresolvent (fun _ => (1 : ℝ≥0∞)) x ≤ 1 := fun x =>
    lresolvent_le_const hW (fun _ => le_rfl) x
  have hfabs : ∀ x, W.lresolvent (fun y => ENNReal.ofReal |f y|) x < ∞ := fun x => by
    have hle : ∀ y, ENNReal.ofReal |f y| ≤ 1 + ENNReal.ofReal (f y ^ 2) := fun y => by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith only [sq_nonneg (|f y| - 1), sq_abs (f y), abs_nonneg (f y)]
    refine lt_of_le_of_lt (b := W.lresolvent (fun _ => 1) x +
      W.lresolvent (fun y => ENNReal.ofReal (f y ^ 2)) x) ?_
      (ENNReal.add_lt_top.2 ⟨(h1 x).trans_lt ENNReal.one_lt_top, hf x⟩)
    simp only [KilledWalk.lresolvent, KilledWalk.lexpect, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun l => mul_le_mul_right (hle _) _
  have hsq : ∀ x, W.lresolvent (fun y => ENNReal.ofReal |f y ^ 2|) x < ∞ := fun x => by
    simpa only [abs_sq] using hf x
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have eu := op_resolvent hW f x (hfabs x)
    have es := op_resolvent hW (fun y => f y ^ 2) x (hsq x)
    have ev : W.net.op v x = W.net.op (W.resolvent fun y => f y ^ 2) x -
        (2 * u x * W.net.op u x - 2 * W.net.gamma u x) := by
      rw [← op_sq hW u x, ← op_sub hW]
    rw [ev]
    simp only [v, u] at eu es ⊢
    linear_combination es - 2 * W.resolvent f x * eu
  · -- the second moment about `c = f x`
    set c := f x with hc
    have iF : W.Integrable x fun l => f (WalkPath.endpoint x l) := hfabs x
    have iS : W.Integrable x fun l => f (WalkPath.endpoint x l) ^ 2 := hsq x
    have iC : ∀ a : ℝ, W.Integrable x fun _ => a := fun a => by
      rw [KilledWalk.Integrable, KilledWalk.lexpect, ENNReal.tsum_mul_right,
        KilledWalk.tsum_pathWeight hW, one_mul]
      exact ENNReal.ofReal_lt_top
    have iM : W.Integrable x fun l => 2 * c * f (WalkPath.endpoint x l) := by
      have h : ∀ l : List (WalkStep ι V), ENNReal.ofReal |2 * c * f (WalkPath.endpoint x l)| =
          ENNReal.ofReal |2 * c| * ENNReal.ofReal |f (WalkPath.endpoint x l)| := fun l => by
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      rw [KilledWalk.Integrable, KilledWalk.lexpect]
      simp only [h, mul_left_comm _ (ENNReal.ofReal |2 * c|)]
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top iF
    have iD : W.Integrable x fun l =>
        f (WalkPath.endpoint x l) ^ 2 - 2 * c * f (WalkPath.endpoint x l) := by
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => ?_)
        ((ENNReal.add_lt_top.2 ⟨iS, iM⟩).trans_eq' (ENNReal.tsum_add).symm)
      rw [← mul_add]
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
    have hexp : (fun l : List (WalkStep ι V) => (f (WalkPath.endpoint x l) - c) ^ 2) = fun l =>
        (f (WalkPath.endpoint x l) ^ 2 - 2 * c * f (WalkPath.endpoint x l)) + c ^ 2 :=
      funext fun l => by ring
    have hE : W.expect x (fun l => (f (WalkPath.endpoint x l) - c) ^ 2) =
        v x + (u x - c) ^ 2 := by
      have eS : W.expect x (fun l => f (WalkPath.endpoint x l) ^ 2) =
          W.resolvent (fun y => f y ^ 2) x := rfl
      have eF : W.expect x (fun l => f (WalkPath.endpoint x l)) = W.resolvent f x := rfl
      rw [hexp, expect_add hW x iD (iC _), expect_sub hW x iS iM, expect_const_mul,
        expect_const hW, eS, eF]
      simp only [v, u]
      ring
    have hfin :
        W.lexpect x (fun l => ENNReal.ofReal ((f (WalkPath.endpoint x l) - c) ^ 2)) < ∞ := by
      have i : W.Integrable x fun l => (f (WalkPath.endpoint x l) - c) ^ 2 := by
        rw [hexp]
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => ?_)
          ((ENNReal.add_lt_top.2 ⟨iD, iC (c ^ 2)⟩).trans_eq' (ENNReal.tsum_add).symm)
        rw [← mul_add]
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      simpa only [KilledWalk.Integrable, abs_sq] using i
    rw [← hE, expect_eq_toReal hW x fun _ => sq_nonneg _, ENNReal.ofReal_toReal (ne_of_lt hfin)]

end HDHC
