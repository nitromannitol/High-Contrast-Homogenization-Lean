module

public import HDHC.Proofs.Exterior.FaceLoads.Box
public import HDHC.Proofs.Compact.ListGeometry
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Ramps at the faces of a cube

Helper of `FaceLoads.Stmt` (the ramps `r_a` of X4): the ramp `r_a` is `0` within `a` of the faces
and outside the cube, `1` at distance at least `2a`, and its derivatives in linear coordinates `L w`
with `|L| ≤ a` are bounded by constants that depend on `d` and the order only.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.X3

noncomputable section

variable {d : ℕ} {z₀ : Fin d → ℤ} {L : ℕ}

/-! ## Uniform bounds for derivatives -/

/-- `f` is smooth and its derivatives of order at most `k` are bounded by `B`. -/
def DerivBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (f : E → ℝ)
    (B : ℝ) : Prop := ContDiff ℝ ∞ f ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

theorem DerivBound.mul {f g : E → ℝ} {A B : ℝ} (hf : DerivBound k f A) (hg : DerivBound k g B)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : DerivBound k (fun x => f x * g x) (2 ^ k * A * B) := by
  refine ⟨hf.1.mul hg.1, fun j hj x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (N := ∞) hf.1 hg.1 x (by exact_mod_cast le_top)).trans ?_
  have h1 : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (j - i) g x‖ ≤ (j.choose i : ℝ) * (A * B) := by
    intro i hi
    have hi' : i ≤ k := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hj
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 i hi' x)
      (hg.2 (j - i) ((Nat.sub_le _ _).trans hj) x) (norm_nonneg _) hA) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (mul_nonneg hA hB)

theorem DerivBound.prod {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ i ∈ s, DerivBound k (f i) A) :
    DerivBound k (fun x => ∏ i ∈ s, f i x) ((2 ^ k * A) ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    refine ⟨contDiff_const, fun j _ x => ?_⟩
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      simp
    · rw [iteratedFDeriv_const_of_ne h.ne']
      simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) hA (pow_nonneg (by positivity) _)
    have e : (2 : ℝ) ^ k * A * (2 ^ k * A) ^ s.card = (2 ^ k * A) ^ (insert a s).card := by
      rw [Finset.card_insert_of_notMem ha, pow_succ']
    rw [e] at h1
    simpa only [Finset.prod_insert ha] using h1

end

/-! ## The step -/

/-- A smooth step, `0` up to `1` and `1` from `2` on. -/
def rampStep (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem contDiff_rampStep : ContDiff ℝ ∞ rampStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem rampStep_nonneg (t : ℝ) : 0 ≤ rampStep t := Real.smoothTransition.nonneg _

theorem rampStep_le_one (t : ℝ) : rampStep t ≤ 1 := Real.smoothTransition.le_one _

theorem rampStep_of_le {t : ℝ} (h : t ≤ 1) : rampStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem rampStep_of_ge {t : ℝ} (h : 2 ≤ t) : rampStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem exists_bound_rampStep_one (j : ℕ) : ∃ B : ℝ, ∀ t, ‖iteratedFDeriv ℝ j rampStep t‖ ≤ B := by
  rcases Nat.eq_zero_or_pos j with h | hj
  · subst h
    refine ⟨1, fun t => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (rampStep_nonneg t)]
    exact rampStep_le_one t
  have hc : Continuous fun t => ‖iteratedFDeriv ℝ j rampStep t‖ :=
    (contDiff_rampStep.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have hout : ∀ (c t : ℝ), rampStep =ᶠ[nhds t] (fun _ => c) →
      iteratedFDeriv ℝ j rampStep t = 0 := by
    intro c t h
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_const_of_ne hj.ne']
    rfl
  refine ⟨max B 0, fun t => ?_⟩
  by_cases h1 : t < 1
  · rw [hout 0 t ((eventually_lt_nhds h1).mono fun s hs => rampStep_of_le hs.le), norm_zero]
    exact le_max_right _ _
  by_cases h2 : 2 < t
  · rw [hout 1 t ((eventually_gt_nhds h2).mono fun s hs => rampStep_of_ge hs.le), norm_zero]
    exact le_max_right _ _
  have h3 := hB t ⟨not_lt.1 h1, not_lt.1 h2⟩
  rw [norm_norm] at h3
  exact h3.trans (le_max_left _ _)

theorem exists_bound_rampStep (k : ℕ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ j ≤ k, ∀ t, ‖iteratedFDeriv ℝ j rampStep t‖ ≤ B := by
  choose B hB using exists_bound_rampStep_one
  refine ⟨1 + ∑ j ∈ Finset.range (k + 1), |B j|, ?_, fun j hj t => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h1 : |B j| ≤ ∑ i ∈ Finset.range (k + 1), |B i| :=
    Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  linarith [hB j t, le_abs_self (B j)]

/-! ## The ramp -/

/-- The ramp `r_a` of the cube. -/
def ramp (z₀ : Fin d → ℤ) (L : ℕ) (a : ℝ) (y : Vec d) : ℝ :=
  ∏ p : Fin d × Bool, rampStep (faceCoord z₀ L y p / a)

theorem contDiff_faceCoord (p : Fin d × Bool) : ContDiff ℝ ∞ fun y => faceCoord z₀ L y p := by
  unfold faceCoord
  split
  · exact (contDiff_apply ℝ ℝ p.1).sub contDiff_const
  · exact contDiff_const.sub (contDiff_apply ℝ ℝ p.1)

theorem contDiff_ramp (a : ℝ) : ContDiff ℝ ∞ (ramp z₀ L a) :=
  contDiff_prod fun p _ => contDiff_rampStep.comp ((contDiff_faceCoord p).div_const a)

theorem ramp_nonneg (a : ℝ) (y : Vec d) : 0 ≤ ramp z₀ L a y :=
  Finset.prod_nonneg fun _ _ => rampStep_nonneg _

theorem ramp_le_one (a : ℝ) (y : Vec d) : ramp z₀ L a y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => rampStep_nonneg _) fun _ _ => rampStep_le_one _

theorem mem_innerBox_of_ramp_ne_zero {a : ℝ} (ha : 0 < a) {y : Vec d} (h : ramp z₀ L a y ≠ 0) :
    y ∈ innerBox z₀ L a := by
  intro p
  have h1 := Finset.prod_ne_zero_iff.1 h p (Finset.mem_univ p)
  by_contra hc
  exact h1 (rampStep_of_le ((div_le_one ha).2 (not_le.1 hc).le))

theorem ramp_eq_one {a : ℝ} (ha : 0 < a) {y : Vec d} (h : y ∈ innerBox z₀ L (2 * a)) :
    ramp z₀ L a y = 1 :=
  Finset.prod_eq_one fun p _ => rampStep_of_ge ((le_div_iff₀ ha).2 (h p))

/-- A difference of ramps, or `1 - r_a`, lives near the boundary. -/
theorem mem_collar_of_ramp_ne_one {a : ℝ} (ha : 0 < a) {y : Vec d} (h : ramp z₀ L a y ≠ 1) :
    y ∈ collar z₀ L (2 * a) := by
  by_contra hc
  exact h (ramp_eq_one ha fun p => (not_le.1 fun hp => hc ⟨p, hp⟩).le)

/-- The derivatives of a ramp in the coordinates `x + M w`, `|M| ≤ a`. -/
theorem exists_derivBound_ramp (d k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (z₀ : Fin d → ℤ) (L : ℕ) (a : ℝ) (x : Vec d) (M : Mat d), 0 < a → opNorm M ≤ a →
      DerivBound k (fun w => ramp z₀ L a (x + M *ᵥ w)) C := by
  obtain ⟨B, hB1, hB⟩ := exists_bound_rampStep k
  set Bs : ℝ := B * (1 + √d) ^ k with hBs
  have hs : (1 : ℝ) ≤ 1 + √d := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hBs1 : 1 ≤ Bs := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hs)
  refine ⟨(2 ^ k * Bs) ^ (2 * d), one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ one_le_two) hBs1), fun z₀ L a x M ha hM => ?_⟩
  have hfac : ∀ p : Fin d × Bool,
      DerivBound k (fun w => rampStep (faceCoord z₀ L (x + M *ᵥ w) p / a)) Bs := by
    intro p
    set σ : ℝ := if p.2 then 1 else -1 with hσ
    have hσ1 : |σ| = 1 := by
      rw [hσ]
      split <;> simp
    set ℓ₀ : Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) p.1).comp
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)) with hℓ₀
    set ℓ : Vec d →L[ℝ] ℝ := (σ / a) • ℓ₀ with hℓ
    set c : ℝ := faceCoord z₀ L x p / a with hc
    have e : (fun w => rampStep (faceCoord z₀ L (x + M *ᵥ w) p / a)) =
        (fun s => rampStep (c + s)) ∘ ℓ := by
      funext w
      have h1 : faceCoord z₀ L (x + M *ᵥ w) p = faceCoord z₀ L x p + σ * (M *ᵥ w) p.1 := by
        simp only [faceCoord, hσ, Pi.add_apply]
        split <;> ring
      have h2 : ℓ w = σ / a * (M *ᵥ w) p.1 := rfl
      rw [Function.comp_apply, h1, hc, h2]
      congr 1
      ring
    have hℓn : ‖ℓ‖ ≤ 1 + √d := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      have h2 : ℓ w = σ / a * (M *ᵥ w) p.1 := rfl
      have h3 : |(M *ᵥ w) p.1| ≤ a * (√d * ‖w‖) := by
        have h4 : CompactK2.eLen w ≤ √d * ‖w‖ := by
          have h5 : CompactK2.eLen w ^ 2 ≤ (√d * ‖w‖) ^ 2 := by
            rw [← CompactK2.vecNormSq_eq_eLen_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
            refine HDHC.vecNormSq_le_of_abs_le fun i => ?_
            exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm w i)
          exact (sq_le_sq₀ (CompactK2.eLen_nonneg _) (by positivity)).1 h5
        refine (CompactK2.abs_apply_le_eLen _ _).trans ((CompactK5.eLen_mulVec_le M w).trans ?_)
        exact mul_le_mul hM h4 (CompactK2.eLen_nonneg _) ha.le
      rw [h2, Real.norm_eq_abs, abs_mul, abs_div, hσ1, abs_of_pos ha]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
      rw [one_div, inv_mul_cancel_left₀ ha.ne']
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hcd : ContDiff ℝ ∞ fun s => rampStep (c + s) :=
      contDiff_rampStep.comp (contDiff_const.add contDiff_id)
    rw [e]
    refine ⟨hcd.comp ℓ.contDiff, fun j hj w => ?_⟩
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right ℓ hcd w (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, iteratedFDeriv_comp_add_left, hBs]
    exact mul_le_mul (hB j hj _) ((pow_le_pow_left₀ (norm_nonneg _) hℓn j).trans
      (pow_le_pow_right₀ hs hj)) (by positivity) (by linarith)
  have h := DerivBound.prod (Finset.univ : Finset (Fin d × Bool))
    (zero_le_one.trans hBs1) fun p _ => hfac p
  have e : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  rw [e] at h
  exact h

end

end HDHC.X3
