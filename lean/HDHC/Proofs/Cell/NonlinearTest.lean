module

public import HDHC.Statements.Cell.NonlinearTest
public import HDHC.Statements.Cell.PatchTests
public import HDHC.Proofs.Cell.NonlinearTest.Calculus
public import HDHC.Proofs.Cell.NonlinearTest.Families
public import HDHC.Proofs.Cell.PatchTests.Network
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# `NonlinearTest`, `(3.10)_0`: one nonlinear test of the current

Target `HDHC.NonlinearTest.Stmt`, from the statements `PatchTests`, `RobinNetwork`, `CellContacts`
as hypotheses.
-/

public section

open Matrix

namespace HDHC

open PatchTestsAux NonlinearTestAux

namespace NonlinearTestAux

variable {d n m : ℕ}

/-- The bumps separate the terminals. -/
private theorem bumpPsi_position (z : Fin d → ℤ) (x0 x : Terminal d n) :
    bumpPsi z n x0 ((unitCell z).position x) = if x = x0 then 1 else 0 := by
  have hm := mesh_pos n
  unfold bumpPsi
  split_ifs with h
  · subst h
    rw [sub_self, smul_zero]
    exact (bump d).one_of_mem_closedBall (Metric.mem_closedBall_self (bump d).rIn_pos.le)
  refine (bump d).zero_of_le_dist ?_
  change 1 / 4 ≤ _
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le),
    le_inv_mul_iff₀ hm]
  have hsep : ∃ i, mesh n / 2 ≤ |x.point i - x0.point i| := by
    have h1 : mesh n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hidx : ∀ (a b : ℕ), a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - b| := fun a b hab => by
      rcases lt_or_gt_of_ne hab with h' | h'
      · have h'' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h'
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h'' : (b : ℝ) + 1 ≤ a := by exact_mod_cast h'
        rw [abs_of_nonneg (by linarith)]; linarith
    obtain ⟨i0, p0, idx0⟩ := x0
    obtain ⟨i, p, idx⟩ := x
    by_cases hi : i = i0
    · subst hi
      by_cases hp : p = p0
      · subst hp
        have hne : idx ≠ idx0 := fun e => h (by rw [e])
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
        refine ⟨j.1, ?_⟩
        simp only [Terminal.point, j.2, dite_false]
        have e : ∀ a b : ℝ, -(1 / 2) + (a + 1 / 2) * mesh n -
            (-(1 / 2) + (b + 1 / 2) * mesh n) = (a - b) * mesh n := fun a b => by ring
        rw [e, abs_mul, abs_of_pos hm]
        have h2 := hidx (idx j : ℕ) (idx0 j : ℕ) fun e => hj (Fin.ext e)
        have h3 := mul_le_mul_of_nonneg_right h2 hm.le
        linarith
      · refine ⟨i, ?_⟩
        simp only [Terminal.point, dite_true, Terminal.sign]
        cases p <;> cases p0 <;> simp_all <;> norm_num <;> linarith
    · refine ⟨i, ?_⟩
      simp only [Terminal.point, dite_true, hi, dite_false, Terminal.sign]
      set t : ℕ := (idx0 ⟨i, hi⟩ : ℕ) with ht
      have h2 : ((t : ℝ) + 1) * mesh n ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right ?_ hm.le).trans_eq (pow_mul_mesh n)
        exact_mod_cast (idx0 ⟨i, hi⟩).isLt
      have h3 : 0 ≤ (t : ℝ) * mesh n := mul_nonneg (Nat.cast_nonneg _) hm.le
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
  obtain ⟨i, hi⟩ := hsep
  have h2 := norm_le_pi_norm ((unitCell z).position x - (unitCell z).position x0) i
  rw [Pi.sub_apply, Real.norm_eq_abs, position_apply, position_apply,
    add_sub_add_left_eq_sub] at h2
  linarith

/-- The bound of `PatchTests` for functions whose gradients are at most `B (M + |a|)`. -/
private theorem scaled_bound {Λ : CellMap d n} (hΛ : IsNetwork Λ) {ι : Type} [Fintype ι]
    (ψ : ι → Terminal d n → ℝ) (v : Terminal d n → Volt m) {M B Q : ℝ} (hB : 0 ≤ B)
    (f : ι → Volt m → ℝ) (G : ι → Volt m → Volt m) (hf : ∀ i a, HasGradientAt (f i) (G i a) a)
    (hG : ∀ i a, ‖G i a‖ ≤ B * (M + ‖a‖))
    (hP : ∀ φ : ι → Volt m → ℝ, (∀ i s t, |φ i s - φ i t| ≤ (M + ‖s‖ + ‖t‖) * ‖s - t‖) →
      ∑ i, |pairing Λ (ψ i) (fun x => φ i (v x))| ≤ Q) :
    ∑ i, |pairing Λ (ψ i) (fun x => f i (v x))| ≤ B * Q := by
  have h := fun i => abs_sub_le_of_gradient_growth (hf i) hB (hG i)
  rcases hB.eq_or_lt with h0 | h0
  · have hc : ∀ i, pairing Λ (ψ i) (fun x => f i (v x)) = 0 := fun i => by
      have e : (fun x => f i (v x)) = fun _ : Terminal d n => f i 0 := by
        funext x
        have h1 := h i (v x) 0
        rw [← h0, zero_mul, zero_mul, abs_nonpos_iff, sub_eq_zero] at h1
        exact h1
      rw [e]; exact pairing_const_right hΛ _ _
    simp [hc, ← h0]
  have key := hP (fun i a => f i a / B) fun i s t => by
    rw [← sub_div, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    exact (h i s t).trans_eq (by ring)
  have e : ∀ i, pairing Λ (ψ i) (fun x => f i (v x)) =
      B * pairing Λ (ψ i) (fun x => f i (v x) / B) := fun i => by
    simp only [pairing, Finset.mul_sum, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    field_simp
  simp only [e, abs_mul, abs_of_pos h0, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left key h0.le

/-- The decomposition of a function on the boundary into the levels of the grids:
`I_n Φ = Φ(η₀) + Σ_{k ≤ n} Σ_η λ_η^k φ_η^k`. -/
private theorem telescope (F : Vec d → ℝ) (η₀ : BVertex d 0) (prev : ℕ → Vec d → ℝ)
    (h0 : ∀ p, prev 0 p = F (vpos η₀.1))
    (hs : ∀ k p, prev (k + 1) p = ∑ η : BVertex d k, lam η.1 p * F (vpos η.1)) (n : ℕ)
    {p : Vec d} (hp : OnBoundary p) :
    prev (n + 1) p = F (vpos η₀.1) + ∑ k ∈ Finset.range (n + 1),
      ∑ η : BVertex d k, lam η.1 p * (F (vpos η.1) - prev k (vpos η.1)) := by
  have rep : ∀ k, ∑ η : BVertex d k, lam η.1 p * prev k (vpos η.1) = prev k p := by
    intro k
    cases k with
    | zero => simp only [h0, ← Finset.sum_mul, sum_lam 0 hp, one_mul]
    | succ j =>
      simp only [hs, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η' _ => ?_
      rw [← sum_lam_lam (Nat.le_succ j) η'.1 hp, Finset.sum_mul]
      exact Finset.sum_congr rfl fun η _ => by ring
  have step : ∀ k, prev (k + 1) p = prev k p +
      ∑ η : BVertex d k, lam η.1 p * (F (vpos η.1) - prev k (vpos η.1)) := fun k => by
    simp only [mul_sub, Finset.sum_sub_distrib, rep, ← hs]
    ring
  induction n with
  | zero => rw [step 0, h0, Finset.sum_range_one]
  | succ j ih => rw [step (j + 1), ih, Finset.sum_range_succ _ (j + 1), add_assoc]

end NonlinearTestAux

/-- `(3.10)_0` from Lemma 3.1 and R1. -/
theorem NonlinearTest.proof_of (hPT : PatchTests.Stmt) (hNet : RobinNetwork.Stmt)
    (hC : CellContacts.Stmt) : NonlinearTest.Stmt := by
  intro d hd γ hγ0 hγ1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨κ, N, hκ, hfam⟩ := exists_families d
  obtain ⟨c, hc, hPT⟩ := hPT d hd γ hγ0 hγ1 κ hκ N
  set q : ℝ := (3 : ℝ) ^ (-((1 - γ) / 2)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set C : ℝ := 3 * d * c * ((1 - q)⁻¹ + 1) with hCdef
  refine ⟨max c C, hc.trans (le_max_left _ _), ?_⟩
  intro ρ H hρ hH z a hB n hn Λ hΛ m v M L β u hv0 hEM hL hβ hu
  obtain ⟨hΛn, hΛi⟩ := robin_isNetwork hNet hC a z hΛ
  have hρ0 : 0 < ρ := by linarith
  have hPn : IsNetwork (ρ • Λ) := hΛn.smul hρ0.le
  set E := energy (ρ • Λ) v with hEdef
  have hE0 : 0 ≤ E := hPn.energy_nonneg v
  set U : Terminal d n → Volt m := fun x => u x.point (v x) with hU
  rcases hE0.eq_or_lt with hzero | hpos
  · -- zero energy: the voltage vanishes
    have h1 : energy Λ v = 0 := by
      have h := hzero
      rw [hEdef, energy_smul] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hρ0.ne'
    rw [energy_eq_sum_components] at h1
    have h2 : ∀ j : Fin m, energy Λ (fun x => v x j) = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hΛn.energy_nonneg _).1 h1 j (Finset.mem_univ j)
    have h3 : ∀ x, v x = 0 := fun x => by
      refine PiLp.ext fun j => ?_
      have hc' : (fun x' => v x' j) = fun _ => v x j := funext fun x' => hΛi _ (h2 j) x' x
      have h4 := areaMean_component v j
      rw [hc', areaMean_const (by omega), hv0] at h4
      simpa using h4
    have h5 : pairing (ρ • Λ) U v = 0 := by
      simp [pairing, h3]
    rw [h5, abs_zero, ← hzero, Real.sqrt_zero, mul_zero, mul_zero, add_zero]
  have hsE : 0 < √E := Real.sqrt_pos.2 hpos
  have hM : 0 < M := hsE.trans_le hEM
  obtain ⟨Φ, hΦ⟩ := hu.isGradient
  have hcell : ∀ x : Terminal d n, ∀ b, HasGradientAt (Φ x.point) (u x.point b) b := fun x b =>
    hΦ _ x.point_mem b
  -- Taylor expansion at the initial point of every jump
  set D : ℝ := ∑ x, ∑ y, Λ x y * Φ x.point (v y) with hD
  have hrow : ∀ (x : Terminal d n) (s : ℝ), ∑ y, Λ x y * s = 0 := fun x s => by
    rw [← Finset.sum_mul, hΛn.row_sum, zero_mul]
  have hTay : |pairing Λ U v - D| ≤ L * energy Λ v := by
    have e1 : pairing Λ U v = ∑ x, ∑ y, -Λ x y * inner ℝ (U x) (v x - v y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [inner_sub_right, neg_mul, mul_sub, Finset.sum_neg_distrib,
        Finset.sum_sub_distrib, hrow]
      ring
    have e2 : D = ∑ x, ∑ y, -Λ x y * (Φ x.point (v x) - Φ x.point (v y)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [neg_mul, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib, hrow]
      ring
    have e3 : L * energy Λ v = ∑ x, ∑ y, -Λ x y * (L / 2 * ‖v x - v y‖ ^ 2) := by
      rw [hΛn.energy_eq]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e1, e2, e3, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have hj : 0 ≤ -Λ x y := neg_nonneg.2 (hΛn.offDiag_nonpos x y hxy)
    rw [← mul_sub, abs_mul, abs_of_nonneg hj]
    refine mul_le_mul_of_nonneg_left ?_ hj
    have h := abs_taylor_le (hcell x) (L := L) (fun b b' => hu.lipschitz _ x.point_mem b b')
      (v x) (v y)
    rw [norm_sub_rev (v y), ← neg_sub (v x) (v y), inner_neg_right] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    simp only [hU]
    ring
  -- the interpolation on the grids
  set η₀ : BVertex d 0 := ⟨fun _ => 0, ⟨0, .inl (by simp)⟩⟩ with hη₀
  set prev : ℕ → Vec d → Volt m → ℝ := fun k p b => match k with
    | 0 => Φ (vpos η₀.1) b
    | j + 1 => ∑ η : BVertex d j, lam η.1 p * Φ (vpos η.1) b with hprev
  set gprev : ℕ → Vec d → Volt m → Volt m := fun k p b => match k with
    | 0 => u (vpos η₀.1) b
    | j + 1 => ∑ η : BVertex d j, lam η.1 p • u (vpos η.1) b with hgprev
  have hgp : ∀ k p b, HasGradientAt (prev k p) (gprev k p b) b := fun k p b => by
    cases k with
    | zero => exact hΦ _ (vpos_mem _) b
    | succ j =>
      rw [hasGradientAt_iff_hasFDerivAt]
      simp only [hgprev, map_sum, map_smul]
      exact HasFDerivAt.fun_sum fun η _ => (hΦ _ (vpos_mem _) b).hasFDerivAt.const_mul _
  -- the gradient of one level and of the residual
  have hgrad : ∀ (k : ℕ) (p : Vec d), OnBoundary p → ∀ r : ℝ, 0 ≤ r →
      (∀ η : BVertex d k, lam η.1 p ≠ 0 → eucDist p (vpos η.1) ≤ r) → ∀ b,
      ‖u p b - gprev (k + 1) p b‖ ≤ β * r * (M + ‖b‖) := by
    intro k p hp r hr hnear b
    have e : u p b - gprev (k + 1) p b =
        ∑ η : BVertex d k, lam η.1 p • (u p b - u (vpos η.1) b) := by
      simp only [hgprev, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_lam k hp,
        one_smul]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ η : BVertex d k, lam η.1 p * (β * r * (M + ‖b‖)) = β * r * (M + ‖b‖) := by
      rw [← Finset.sum_mul, sum_lam k hp, one_mul]
    refine le_trans (Finset.sum_le_sum fun η _ => ?_) h1.le
    rw [norm_smul, Real.norm_of_nonneg (lam_nonneg _ _)]
    by_cases h : lam η.1 p = 0
    · simp [h]
    refine mul_le_mul_of_nonneg_left ?_ (lam_nonneg _ _)
    exact (hu.spatial p hp.1 _ (vpos_mem _) b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hnear η h) hβ) (by positivity))
  have hnear : ∀ (k : ℕ) (p : Vec d) (η : BVertex d k), lam η.1 p ≠ 0 →
      eucDist p (vpos η.1) ≤ d * mesh k := fun k p η h =>
    (eucDist_lt fun i => abs_lt_of_lam_ne_zero h i).le
  set φk : ∀ k, BVertex d k → Volt m → ℝ := fun k η b =>
    Φ (vpos η.1) b - prev k (vpos η.1) b with hφk
  set res : Terminal d n → Volt m → ℝ := fun x b =>
    Φ x.point b - prev (n + 1) x.point b with hres
  have hGk : ∀ (k : ℕ) (η : BVertex d k) (b : Volt m),
      ‖u (vpos η.1) b - gprev k (vpos η.1) b‖ ≤ β * (3 * d * mesh k) * (M + ‖b‖) := by
    intro k η b
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    cases k with
    | zero =>
      refine (hu.spatial _ (vpos_mem _) _ (vpos_mem _) b).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ hβ) (by positivity))
      have h1 := eucDist_le_of_mem (vpos_mem η.1) (vpos_mem η₀.1)
      have h2 : √(d : ℝ) ≤ d := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      have h3 : mesh 0 = 1 := by simp [mesh]
      rw [h3]; linarith
    | succ j =>
      have e : 3 * (d : ℝ) * mesh (j + 1) = d * mesh j := by
        simp only [mesh, pow_succ, mul_inv]; ring
      rw [e]
      exact hgrad j _ (onBoundary_vpos η) _ (mul_nonneg (by positivity) (mesh_pos j).le)
        (fun η' h => hnear j _ η' h) b
  have hGr : ∀ (x : Terminal d n) (b : Volt m),
      ‖u x.point b - gprev (n + 1) x.point b‖ ≤ β * (3 * d * mesh n) * (M + ‖b‖) := by
    intro x b
    have h0 : 0 ≤ (d : ℝ) * mesh n := mul_nonneg (by positivity) (mesh_pos n).le
    refine (hgrad n _ (onBoundary_point x) _ h0 (fun η h => hnear n _ η h) b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hβ) (by positivity))
  -- the decomposition of `D`
  have hdec : D = (∑ k ∈ Finset.range (n + 1), ∑ η : BVertex d k,
        pairing Λ (fun x => hatPsi z k η ((unitCell z).position x)) (fun x => φk k η (v x))) +
      ∑ x0 : Terminal d n,
        pairing Λ (fun x => bumpPsi z n x0 ((unitCell z).position x)) (fun x => res x0 (v x)) := by
    have hat_at : ∀ (k : ℕ) (η : BVertex d k) (x : Terminal d n),
        hatPsi z k η ((unitCell z).position x) = lam η.1 x.point := fun k η x => by
      rw [hatPsi, position_eq, add_sub_cancel_left]
    have split : ∀ (x : Terminal d n) (b : Volt m), Φ x.point b = Φ (vpos η₀.1) b +
        (∑ k ∈ Finset.range (n + 1), ∑ η : BVertex d k,
          hatPsi z k η ((unitCell z).position x) * φk k η b) +
        ∑ x0 : Terminal d n, bumpPsi z n x0 ((unitCell z).position x) * res x0 b := by
      intro x b
      have h1 := telescope (fun p => Φ p b) η₀ (fun k p => prev k p b) (fun _ => rfl)
        (fun _ _ => rfl) n (onBoundary_point x)
      have h2 : ∑ x0 : Terminal d n, bumpPsi z n x0 ((unitCell z).position x) * res x0 b =
          res x b := by
        simp only [bumpPsi_position, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      simp only [hat_at, hφk]
      rw [h2, ← h1]
      simp only [hres]
      ring
    have e : ∀ (ψ : Terminal d n → ℝ) (f : Volt m → ℝ),
        pairing Λ ψ (fun x => f (v x)) = ∑ x, ∑ y, Λ x y * (ψ x * f (v y)) := fun ψ f => by
      simp only [pairing, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have h0 : ∑ x, ∑ y, Λ x y * Φ (vpos η₀.1) (v y) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul, hΛn.col_sum, zero_mul]
    have swap : ∀ {I : Type} (s : Finset I) (F : I → Terminal d n → Terminal d n → ℝ),
        ∑ x, ∑ y, ∑ i ∈ s, F i x y = ∑ i ∈ s, ∑ x, ∑ y, F i x y := fun s F => by
      refine Eq.trans (Finset.sum_congr rfl fun x _ => Finset.sum_comm) ?_
      exact Finset.sum_comm
    simp only [e, hD]
    conv_lhs =>
      enter [2, x, 2, y]
      rw [split x (v y), mul_add, mul_add]
      simp only [Finset.mul_sum]
    simp only [Finset.sum_add_distrib, h0, zero_add]
    congr 1
    · rw [swap (Finset.range (n + 1))]
      exact Finset.sum_congr rfl fun k _ => swap Finset.univ _
    · exact swap Finset.univ _
  -- `PatchTests` on every level
  set X : ℝ := c * H ^ c * (M * √E) with hX
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
    (mul_nonneg hM.le hsE.le)
  have hr : ∀ k : ℕ, 3 * d * mesh k * (c * H ^ c * mesh k ^ (-((1 + γ) / 2)) * (M * √E)) =
      3 * d * X * q ^ k := fun k => by
    have h1 : mesh k * mesh k ^ (-((1 + γ) / 2)) = q ^ k := by
      have hm := mesh_pos k
      have e : mesh k = (3 : ℝ) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; rfl
      conv_lhs => lhs; rw [← Real.rpow_one (mesh k)]
      rw [← Real.rpow_add hm, hq, e, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [← h1, hX]; ring
  have level : ∀ (k : ℕ), k ≤ n → ∀ (ι : Type) [Fintype ι] (ψ : ι → Vec d → ℝ) (y : ι → Vec d),
      IsPatchFamily (unitCell z) κ N (mesh k) ψ y → ∀ (f : ι → Volt m → ℝ)
        (G : ι → Volt m → Volt m), (∀ i b, HasGradientAt (f i) (G i b) b) →
        (∀ i b, ‖G i b‖ ≤ β * (3 * d * mesh k) * (M + ‖b‖)) →
        ∑ i, |pairing Λ (fun x => ψ i ((unitCell z).position x)) (fun x => f i (v x))| ≤
          β * (3 * d * X * q ^ k) := by
    intro k hk ι _ ψ y hf f G hfG hG
    have hEM2 : energy (ρ • Λ) v ≤ M ^ 2 := by
      rw [← hEdef, ← Real.sq_sqrt hE0]
      exact pow_le_pow_left₀ hsE.le hEM 2
    have h := scaled_bound hΛn (fun i x => ψ i ((unitCell z).position x)) v (M := M)
      (B := β * (3 * d * mesh k)) (mul_nonneg hβ (mul_nonneg (by positivity) (mesh_pos k).le))
      f G hfG hG (fun φ hφ => hPT ρ H hρ hH z a hB n k hn hk Λ hΛ ι ψ y hf m v M φ hv0 hM
        hEM2 hφ)
    refine h.trans_eq ?_
    rw [mul_assoc, hr]
  have hDle : |D| ≤ β * (3 * d * X * ((1 - q)⁻¹ + 1)) := by
    have T1 : ∀ k ∈ Finset.range (n + 1), |∑ η : BVertex d k,
        pairing Λ (fun x => hatPsi z k η ((unitCell z).position x)) (fun x => φk k η (v x))| ≤
          β * (3 * d * X * q ^ k) := fun k hk => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact level k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) _ _ _ ((hfam z).1 k) (φk k)
        (fun η b => u (vpos η.1) b - gprev k (vpos η.1) b)
        (fun η b => (hΦ _ (vpos_mem _) b).hasFDerivAt.sub (hgp k _ b).hasFDerivAt |>
          fun h => by
            rw [hasGradientAt_iff_hasFDerivAt, map_sub]
            exact h) (hGk k)
    have T2 : |∑ x0 : Terminal d n, pairing Λ
          (fun x => bumpPsi z n x0 ((unitCell z).position x)) (fun x => res x0 (v x))| ≤
        β * (3 * d * X * q ^ n) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact level n le_rfl _ _ _ ((hfam z).2 n) res
        (fun x b => u x.point b - gprev (n + 1) x.point b)
        (fun x b => (hcell x b).hasFDerivAt.sub (hgp (n + 1) _ b).hasFDerivAt |>
          fun h => by
            rw [hasGradientAt_iff_hasFDerivAt, map_sub]
            exact h) hGr
    have S : ∑ k ∈ Finset.range (n + 1), q ^ k ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq0.le hq1]
      exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun i _ => pow_nonneg hq0.le _
    have hK : 0 ≤ β * (3 * d * X) := mul_nonneg hβ (mul_nonneg (by positivity) hX0)
    rw [hdec]
    refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum T1)) T2).trans ?_)
    have h1 : ∑ k ∈ Finset.range (n + 1), β * (3 * d * X * q ^ k) =
        β * (3 * d * X) * ∑ k ∈ Finset.range (n + 1), q ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left S hK
    have h3 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0.le hq1.le : q ^ n ≤ 1) hK
    linear_combination h2 + h3
  -- assembly
  have hfin : |pairing (ρ • Λ) U v| ≤ L * E + ρ * |D| := by
    have h1 : |pairing Λ U v| ≤ L * energy Λ v + |D| := by
      have h2 := abs_sub_abs_le_abs_sub (pairing Λ U v) D
      linarith
    rw [pairing_smul, abs_mul, abs_of_pos hρ0, hEdef, energy_smul]
    exact (mul_le_mul_of_nonneg_left h1 hρ0.le).trans_eq (by ring)
  refine hfin.trans (add_le_add le_rfl ?_)
  have hc'1 : c ≤ max c C := le_max_left _ _
  have key : C * H ^ c ≤ max c C * H ^ (max c C) :=
    mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hH hc'1)
      (Real.rpow_nonneg (by linarith) _) (le_trans (by linarith) hc'1)
  have hrest : 0 ≤ ρ * β * M * √E :=
    mul_nonneg (mul_nonneg (mul_nonneg hρ0.le hβ) hM.le) hsE.le
  calc ρ * |D| ≤ ρ * (β * (3 * d * X * ((1 - q)⁻¹ + 1))) :=
        mul_le_mul_of_nonneg_left hDle hρ0.le
    _ = C * H ^ c * (ρ * β * M * √E) := by rw [hX, hCdef]; ring
    _ ≤ max c C * H ^ (max c C) * (ρ * β * M * √E) := mul_le_mul_of_nonneg_right key hrest
    _ = max c C * H ^ (max c C) * ρ * β * M * √E := by ring

end HDHC
