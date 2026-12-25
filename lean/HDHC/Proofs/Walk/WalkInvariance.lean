module

public import HDHC.Statements.Walk.WalkInvariance
public import HDHC.Proofs.Walk.WalkInvariance.Lifetimes

/-!
# Invariance of the mass and reversal of paths: proof

Target `HDHC.WalkInvariance.Stmt`. Everything follows from the reversal of one path, `m_x w_x(l) =
m_y w^T_y(l^T)` (`WalkW2.mass_mul_pathWeight`).
-/

public section

open scoped ENNReal NNReal

namespace HDHC.WalkW2

variable {ι V : Type*} {W : KilledWalk ι V}

/-- The path measure with the starting mass `m` is mapped to that of the reversed walk. -/
theorem tsum_mass_lexpect_reverse (hW : W.IsAdmissible)
    (Φ : V → List (WalkStep ι V) → ℝ≥0∞) :
    ∑' x, ENNReal.ofReal (W.mass x) * W.lexpect x (Φ x) =
      ∑' x, ENNReal.ofReal (W.mass x) *
        W.transpose.lexpect x fun l => Φ (WalkPath.endpoint x l) (WalkPath.reverse x l) := by
  simp only [KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod' (f := fun p : V × List (WalkStep ι V) =>
      ENNReal.ofReal (W.mass p.1) * (W.pathWeight p.1 p.2 * Φ p.1 p.2)),
    ← ENNReal.tsum_prod' (f := fun p : V × List (WalkStep ι V) => ENNReal.ofReal (W.mass p.1) *
      (W.transpose.pathWeight p.1 p.2 *
        Φ (WalkPath.endpoint p.1 p.2) (WalkPath.reverse p.1 p.2))),
    ← revEquiv.tsum_eq]
  refine tsum_congr fun p => ?_
  have h := mass_mul_pathWeight (isAdmissible_transpose hW) p.1 p.2
  change ENNReal.ofReal (W.mass p.1) * _ = ENNReal.ofReal (W.mass (WalkPath.endpoint p.1 p.2)) *
    W.pathWeight _ _ at h
  change ENNReal.ofReal (W.mass (WalkPath.endpoint p.1 p.2)) *
    (W.pathWeight (WalkPath.endpoint p.1 p.2) (WalkPath.reverse p.1 p.2) * _) = _
  rw [← mul_assoc, ← h, mul_assoc]
  rfl

/-- The mass is invariant under `R_t`. -/
theorem tsum_mass_lresolvent (hW : W.IsAdmissible) (g : V → ℝ≥0∞) :
    ∑' x, ENNReal.ofReal (W.mass x) * W.lresolvent g x =
      ∑' x, ENNReal.ofReal (W.mass x) * g x := by
  refine (tsum_mass_lexpect_reverse hW fun x l => g (WalkPath.endpoint x l)).trans
    (tsum_congr fun x => ?_)
  simp only [endpoint_reverse, KilledWalk.lexpect, ENNReal.tsum_mul_right,
    KilledWalk.tsum_pathWeight (isAdmissible_transpose hW), one_mul]

/-- The same reversal for `q` successive lifetimes. -/
theorem tsum_mass_lexpectLifetimes_reverse (hW : W.IsAdmissible) (q : ℕ)
    (Φ : V → List (WalkStep ι V) → ℝ≥0∞) :
    ∑' x, ENNReal.ofReal (W.mass x) * W.lexpectLifetimes q x (Φ x) =
      ∑' x, ENNReal.ofReal (W.mass x) *
        W.transpose.lexpectLifetimes q x fun l =>
          Φ (WalkPath.endpoint x l) (WalkPath.reverse x l) := by
  induction q generalizing Φ with
  | zero => simp only [lexpectLifetimes_zero, WalkPath.endpoint, WalkPath.reverse]
  | succ q ih =>
    simp only [lexpectLifetimes_succ W]
    rw [tsum_mass_lexpect_reverse hW fun x l =>
      W.lexpectLifetimes q (WalkPath.endpoint x l) fun l' => Φ x (l ++ l')]
    simp only [endpoint_reverse]
    have swap : ∀ y, (W.transpose.lexpect y fun l => W.lexpectLifetimes q y fun l' =>
          Φ (WalkPath.endpoint y l) (WalkPath.reverse y l ++ l')) =
        W.lexpectLifetimes q y fun l' => W.transpose.lexpect y fun l =>
          Φ (WalkPath.endpoint y l) (WalkPath.reverse y l ++ l') := fun y => by
      simp only [KilledWalk.lexpect, KilledWalk.lexpectLifetimes, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun L => tsum_congr fun l => by ring
    simp only [swap]
    rw [ih fun y l' => W.transpose.lexpect y fun l =>
      Φ (WalkPath.endpoint y l) (WalkPath.reverse y l ++ l')]
    refine tsum_congr fun x => ?_
    rw [lexpectLifetimes_succ' W.transpose]
    simp only [endpoint_append, reverse_append]

/-- Duality of `R_t` and the resolvent of the reversed walk, for nonnegative functions. -/
theorem tsum_mass_lresolvent_mul (hW : W.IsAdmissible) (g g' : V → ℝ≥0∞) :
    ∑' x, ENNReal.ofReal (W.mass x) * (W.lresolvent g x * g' x) =
      ∑' x, ENNReal.ofReal (W.mass x) * (g x * W.transpose.lresolvent g' x) := by
  have h := tsum_mass_lexpect_reverse hW fun x l => g (WalkPath.endpoint x l) * g' x
  simp only [endpoint_reverse] at h
  refine Eq.trans (tsum_congr fun x => ?_) (h.trans (tsum_congr fun x => ?_))
  · rw [KilledWalk.lresolvent]
    simp only [KilledWalk.lexpect, ← mul_assoc, ENNReal.tsum_mul_right]
  · rw [KilledWalk.lresolvent]
    simp only [KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun l => by ring

/-- Duality for real functions, with absolute convergence as hypothesis. -/
theorem tsum_mass_resolvent_mul (hW : W.IsAdmissible) (g g' : V → ℝ)
    (hfin : ∑' x, ENNReal.ofReal (W.mass x) *
      (ENNReal.ofReal |g x| * W.transpose.lresolvent (fun y => ENNReal.ofReal |g' y|) x) < ∞) :
    Summable (fun x => W.mass x * (W.resolvent g x * g' x)) ∧
      Summable (fun x => W.mass x * (g x * W.transpose.resolvent g' x)) ∧
      ∑' x, W.mass x * (W.resolvent g x * g' x) =
        ∑' x, W.mass x * (g x * W.transpose.resolvent g' x) := by
  have hT := isAdmissible_transpose hW
  have hm : ∀ x, 0 ≤ W.mass x := fun x => (hW.mass_pos x).le
  have hfin' : ∑' x, ENNReal.ofReal (W.mass x) *
      (W.lresolvent (fun y => ENNReal.ofReal |g y|) x * ENNReal.ofReal |g' x|) < ∞ := by
    rw [tsum_mass_lresolvent_mul hW]
    exact hfin
  -- the double series over starts and paths
  set f : V × List (WalkStep ι V) → ℝ := fun p =>
    W.mass p.1 * ((W.pathWeight p.1 p.2).toReal * g (WalkPath.endpoint p.1 p.2)) * g' p.1 with hf
  set f' : V × List (WalkStep ι V) → ℝ := fun p =>
    W.mass p.1 * g p.1 *
      ((W.transpose.pathWeight p.1 p.2).toReal * g' (WalkPath.endpoint p.1 p.2)) with hf'
  have hff : ∀ p, f' (revEquiv p) = f p := fun p => by
    have h := congrArg ENNReal.toReal (mass_mul_pathWeight hW p.1 p.2)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm _),
      ENNReal.toReal_ofReal (hm _)] at h
    simp only [hf, hf', revEquiv, Equiv.coe_fn_mk, endpoint_reverse]
    calc _ = (W.mass (WalkPath.endpoint p.1 p.2) *
            (W.transpose.pathWeight (WalkPath.endpoint p.1 p.2)
              (WalkPath.reverse p.1 p.2)).toReal) *
            (g (WalkPath.endpoint p.1 p.2) * g' p.1) := by ring
      _ = W.mass p.1 * (W.pathWeight p.1 p.2).toReal *
            (g (WalkPath.endpoint p.1 p.2) * g' p.1) := by rw [h]
      _ = _ := by ring
  have hsf : Summable f := by
    refine Summable.of_enorm (ne_of_lt (lt_of_eq_of_lt ?_ hfin'))
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun x => ?_
    rw [KilledWalk.lresolvent, KilledWalk.lexpect, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [hf]
    rw [enorm_mul, enorm_mul, enorm_toReal_mul hW, Real.enorm_of_nonneg (hm _),
      Real.enorm_eq_ofReal_abs, mul_assoc]
  have hsf' : Summable f' := by
    rw [← revEquiv.summable_iff]
    exact hsf.congr fun p => (hff p).symm
  have e1 : ∀ x, W.mass x * (W.resolvent g x * g' x) = ∑' l, f (x, l) := fun x => by
    simp only [hf, KilledWalk.resolvent, KilledWalk.expect]
    rw [tsum_mul_right, tsum_mul_left, mul_assoc]
  have e2 : ∀ x, W.mass x * (g x * W.transpose.resolvent g' x) = ∑' l, f' (x, l) := fun x => by
    simp only [hf', KilledWalk.resolvent, KilledWalk.expect]
    rw [tsum_mul_left, mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · simp only [e1]
    exact hsf.prod
  · simp only [e2]
    exact hsf'.prod
  · simp only [e1, e2]
    rw [← hsf.tsum_prod, ← hsf'.tsum_prod, ← revEquiv.tsum_eq f']
    exact tsum_congr fun p => (hff p).symm

end HDHC.WalkW2

namespace HDHC

open WalkW2 in
theorem WalkInvariance.proof : WalkInvariance.Stmt := by
  intro ι V _ _ W hW
  refine ⟨tsum_mass_lresolvent hW, fun g => ?_, tsum_mass_lexpect_reverse hW,
    tsum_mass_lexpectLifetimes_reverse hW, tsum_mass_lresolvent_mul hW,
    tsum_mass_resolvent_mul hW⟩
  simp only [lexpect_occupation hW, mul_left_comm (ENNReal.ofReal (W.mass _))]
  rw [ENNReal.tsum_mul_left, tsum_mass_lresolvent hW]

end HDHC
