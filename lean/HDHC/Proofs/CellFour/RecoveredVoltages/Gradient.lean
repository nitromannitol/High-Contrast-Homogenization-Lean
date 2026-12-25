module

public import HDHC.Proofs.CellFour.RecoveredVoltages.Blocks
public import HDHC.Proofs.CellFour.RecoveredVoltages.Child
public import HDHC.Proofs.CellFour.RecoveredChild.Blocks
import HDHC.Defs.Network.Facts
import HDHC.Proofs.CellFour.NodeCubes.Points
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The combined voltage gradient (4.9)

Helper for `RecoveredVoltages.Stmt`: `∇Ψ_j(x, a)` with the blocks `∇Ψ_c(x, a_c)`, the h-test of the
parent if `N ≤ j`, and `(t_i/√32) wc_ij(x, a_i/√32)`.
-/

@[expose] public section

namespace HDHC

namespace RecoveredVoltages

open RecoveredChild (mulV norm_mulV_le mulV_sub mulV_sub_left hasGradientAt_mulV)

noncomputable section

/-- `1/√32`. -/
def c32 : ℝ := (√32)⁻¹

theorem c32_nonneg : 0 ≤ c32 := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem five_le_sqrt : (5 : ℝ) ≤ √32 := Real.le_sqrt_of_sq_le (by norm_num)

theorem c32_le : c32 ≤ 1 / 5 := by
  rw [one_div]; exact inv_anti₀ (by norm_num) five_le_sqrt

theorem c32_mul_sqrt : c32 * √32 = 1 := inv_mul_cancel₀ (by positivity)

theorem c32_smul_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (v : V) : c32 • (√32 : ℝ) • v = v :=
  by rw [smul_smul, c32_mul_sqrt, one_smul]

variable {d n b N : ℕ} {ι : Type} [Fintype ι] (O : NodeObstruction d n b N ι) (B l : ℝ)
  (li : ι → ℝ) (cw : ∀ i, ℕ → Vec d → Volt (O.mci i) → Pair (O.mci i) (O.mhi i))

/-- The space of the values of `F`. -/
abbrev Space := Blocks O.mc O.mh O.mci

/-- `F = (f_c, f_h, (√32 y_i))`. -/
def source (v : RefinedVertex d n b N) : Space O :=
  mk (O.D.fc v) (O.D.fh v) fun i => (√32 : ℝ) • O.yi i v

/-- `∇Ψ_j(x, a)`. -/
def grad (j : ℕ) (x : Vec d) (a : Space O) : Space O :=
  mk (O.D.G x (bc a)) (if N ≤ j then B⁻¹ • mulV (fun α => O.D.ℓ α x) (bh a) else 0)
    fun i => (li i / l * c32) • (cw i j x (c32 • bi a i)).fst

/-- `Ψ_j(x, a)`, from potentials `Φ` of `∇Ψ_c` and `φ_i` of the voltages of the children. -/
def potential (Φ : Vec d → Volt O.mc → ℝ) (φ : ∀ i, ℕ → Vec d → Volt (O.mci i) → ℝ) (j : ℕ)
    (x : Vec d) (a : Space O) : ℝ :=
  Φ x (bc a) + (if N ≤ j then B⁻¹ * (1 / 2 * ∑ α, O.D.ℓ α x * (bh a) α ^ 2) else 0) +
    ∑ i, li i / l * φ i j x (c32 • bi a i)

private def bcL : Space O →L[ℝ] Volt O.mc := LinearMap.toContinuousLinearMap
  { toFun := bc, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private def bhL : Space O →L[ℝ] Volt O.mh := LinearMap.toContinuousLinearMap
  { toFun := bh, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private def biL (i : ι) : Space O →L[ℝ] Volt (O.mci i) := LinearMap.toContinuousLinearMap
  { toFun := fun a => bi a i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem hasGradientAt_potential {Φ : Vec d → Volt O.mc → ℝ}
    {φ : ∀ i, ℕ → Vec d → Volt (O.mci i) → ℝ} {x : Vec d} {j : ℕ}
    (hΦ : ∀ a, HasGradientAt (Φ x) (O.D.G x a) a)
    (hφ : ∀ i q, HasGradientAt (φ i j x) (cw i j x q).fst q) (a : Space O) :
    HasGradientAt (potential O B l li Φ φ j x) (grad O B l li cw j x a) a := by
  have h1 : HasFDerivAt (fun a : Space O => Φ x (bc a))
      ((InnerProductSpace.toDual ℝ _ (O.D.G x (bc a))).comp (bcL O)) a :=
    (hΦ (bc a)).hasFDerivAt.comp a (bcL O).hasFDerivAt
  have h2 : HasFDerivAt (fun a : Space O =>
        if N ≤ j then B⁻¹ * (1 / 2 * ∑ α, O.D.ℓ α x * (bh a) α ^ 2) else 0)
      ((InnerProductSpace.toDual ℝ _
        (if N ≤ j then B⁻¹ • mulV (fun α => O.D.ℓ α x) (bh a) else 0)).comp (bhL O)) a := by
    by_cases h : N ≤ j
    · simp only [h, ite_true]
      have := ((hasGradientAt_mulV (fun α => O.D.ℓ α x) (bh a)).hasFDerivAt.comp a
        (bhL O).hasFDerivAt).const_mul B⁻¹
      refine this.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, inner_smul_left, smul_eq_mul]
      rfl
    · simp only [h, ite_false, map_zero, ContinuousLinearMap.zero_comp]
      exact hasFDerivAt_const _ _
  have h3 : ∀ i, HasFDerivAt (fun a : Space O => li i / l * φ i j x (c32 • bi a i))
      ((li i / l) • ((InnerProductSpace.toDual ℝ _ (cw i j x (c32 • bi a i)).fst).comp
        (c32 • biL O i))) a := fun i =>
    ((hφ i (c32 • bi a i)).hasFDerivAt.comp a (c32 • biL O i).hasFDerivAt).const_mul (li i / l)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((h1.add h2).add (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h3 i)).congr_fderiv
    (ContinuousLinearMap.ext fun w => ?_)
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, inner_blocks, grad,
    bc_mk, bh_mk, bi_mk]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  change li i / l * inner ℝ (cw i j x (c32 • bi a i)).fst (c32 • bi w i) = _
  rw [real_inner_smul_right, real_inner_smul_left, mul_assoc]

/-- The Lipschitz constant in the voltage is `1/4`. -/
theorem grad_lipschitz (hB : 4 ≤ B) (hO : O.IsObstruction B l li) (hl : 1 ≤ l)
    (hli : ∀ i, 1 ≤ li i ∧ li i ≤ l)
    (hc : ∀ i, IsChild B (li i) (nodeDepth (li i)) (O.Di i) (O.yi i) (cw i)) (j : ℕ) {x : Vec d}
    (hx : x ∈ closedCell d) (a a' : Space O) :
    ‖grad O B l li cw j x a - grad O B l li cw j x a'‖ ≤ 1 / 4 * ‖a - a'‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_blocks, norm_sq_blocks (a - a'), mul_add, mul_add, Finset.mul_sum]
  have hB4 : B⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hB
  have hBi : 0 ≤ B⁻¹ := inv_nonneg.2 (by linarith)
  have sq : ∀ {s t : ℝ}, 0 ≤ s → s ≤ 1 / 4 * t → s ^ 2 ≤ (1 / 4) ^ 2 * t ^ 2 := fun hs h => by
    rw [← mul_pow]; exact pow_le_pow_left₀ hs h 2
  refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun i _ => ?_)
  · exact sq (norm_nonneg _) (hO.parent.isTest.lipschitz x hx _ _)
  · refine sq (norm_nonneg _) ?_
    simp only [grad, bh_sub, bh_mk]
    split_ifs
    · rw [← smul_sub, mulV_sub, norm_smul, Real.norm_of_nonneg hBi]
      have := norm_mulV_le zero_le_one
        (fun α => (hO.parent.isMultiplier α).abs_le x hx) (bh a - bh a')
      rw [one_mul] at this
      exact mul_le_mul hB4 this (norm_nonneg _) (by norm_num)
    · rw [sub_self, norm_zero]; positivity
  · refine sq (norm_nonneg _) ?_
    have ht0 : 0 ≤ li i / l := div_nonneg (by linarith [(hli i).1]) (by linarith)
    have ht1 : li i / l ≤ 1 := (div_le_one (by linarith)).2 (hli i).2
    simp only [grad, bi_sub, bi_mk]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 c32_nonneg)]
    have h1 : ‖(cw i j x (c32 • bi a i)).fst - (cw i j x (c32 • bi a' i)).fst‖ ≤
        2 * (c32 * ‖bi a i - bi a' i‖) := by
      rw [← WithLp.sub_fst]
      refine (norm_pair_fst_le _).trans (((hc i).lip j x hx _ _).trans_eq ?_)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg c32_nonneg]
    have h2 : li i / l * c32 ≤ 1 / 5 := by
      have := mul_le_mul ht1 c32_le c32_nonneg zero_le_one
      rwa [one_mul] at this
    calc _ ≤ 1 / 5 * (2 * (1 / 5 * ‖bi a i - bi a' i‖)) := by
          refine mul_le_mul h2 (h1.trans ?_) (norm_nonneg _) (by norm_num)
          gcongr
          exact c32_le
      _ ≤ 1 / 4 * ‖bi a i - bi a' i‖ := by
          linarith [norm_nonneg (bi a i - bi a' i)]

/-- The dependence on the position (4.10, first line), with `W i` a bound of the voltage of the
child `i` at zero. -/
theorem grad_spatial (hB : 0 < B) (hO : O.IsObstruction B l li) (hl : 1 ≤ l)
    (hli : ∀ i, 1 ≤ li i ∧ li i ≤ l)
    (hc : ∀ i, IsChild B (li i) (nodeDepth (li i)) (O.Di i) (O.yi i) (cw i)) (j : ℕ)
    (hNj : N ≤ j → l ≤ 2 ^ j) (hkj : ∀ i, nodeDepth (li i) ≤ j → li i ≤ 2 ^ j) {M : ℝ}
    (hM : 0 ≤ M) (hδ : O.D.δ ^ 2 + ∑ i, (O.Di i).δ ^ 2 ≤ M ^ 2) (W : ι → ℝ)
    (hW : ∀ i, ∀ y ∈ closedCell d, ‖cw i j y 0‖ ≤ 2 * W i + (O.Di i).δ) {x y : Vec d}
    (hx : x ∈ closedCell d) (hy : y ∈ closedCell d) (a : Space O) :
    ‖grad O B l li cw j x a - grad O B l li cw j y a‖ ≤
      2 ^ j * eucDist x y / (B * l) * (2 * M + 2 * ‖(WithLp.toLp 2 W : Reals ι)‖ + ‖a‖) := by
  have hl0 : 0 < l := by linarith
  have hD := eucDist_nonneg x y
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ j * eucDist x y / (B * l) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rw [← hs]
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hδ0 := hO.parent.nonneg
  refine le_trans (norm_le_ofReals _ (c := s * (O.D.δ + ‖bc a‖)) (h := s * ‖bh a‖)
    (r := fun i => s * (2 * (O.Di i).δ + 2 * W i + ‖bi a i‖)) ?_ ?_ fun i => ?_) ?_
  · simp only [grad, bc_sub, bc_mk]
    refine (hO.parent.isTest.spatial x hx y hy (bc a)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hD h2j) (by positivity)
  · simp only [grad, bh_sub, bh_mk]
    split_ifs with h
    · rw [← smul_sub, mulV_sub_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB.le)]
      have := norm_mulV_le hD
        (fun α => (hO.parent.isMultiplier α).lipschitz x hx y hy) (bh a)
      refine (mul_le_mul_of_nonneg_left this (inv_nonneg.2 hB.le)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hs, le_div_iff₀ (by positivity)]
      have e : B⁻¹ * eucDist x y * (B * l) = eucDist x y * l := by field_simp
      rw [e, mul_comm (2 ^ j : ℝ)]
      exact mul_le_mul_of_nonneg_left (hNj h) hD
    · rw [sub_self, norm_zero]; positivity
  · have hli0 : 0 < li i := by linarith [(hli i).1]
    have ht0 : 0 ≤ li i / l := div_nonneg hli0.le hl0.le
    have hδi := (hO.child i).nonneg
    simp only [grad, bi_sub, bi_mk]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 c32_nonneg)]
    have hw : ‖cw i j y (c32 • bi a i)‖ ≤ 2 * W i + (O.Di i).δ + ‖bi a i‖ := by
      have h1 := (hc i).lip j y hy (c32 • bi a i) 0
      rw [sub_zero, norm_smul, Real.norm_of_nonneg c32_nonneg] at h1
      have h2 := mul_le_mul_of_nonneg_right c32_le (norm_nonneg (bi a i))
      have h3 := norm_le_insert' (cw i j y (c32 • bi a i)) (cw i j y 0)
      linarith [hW i y hy, norm_nonneg (bi a i)]
    have h1 : ‖(cw i j x (c32 • bi a i)).fst - (cw i j y (c32 • bi a i)).fst‖ ≤
        2 * eucDist x y * B⁻¹ * ((li i)⁻¹ + if nodeDepth (li i) ≤ j then 1 else 0) *
          (2 * (O.Di i).δ + 2 * W i + ‖bi a i‖) := by
      rw [← WithLp.sub_fst]
      refine (norm_pair_fst_le _).trans (((hc i).spatial j x hx y hy _).trans ?_)
      refine mul_le_mul_of_nonneg_left (by linarith) ?_
      have : (0 : ℝ) ≤ if nodeDepth (li i) ≤ j then 1 else 0 := by split_ifs <;> norm_num
      have := inv_nonneg.2 hli0.le
      have := inv_nonneg.2 hB.le
      positivity
    have h2 : li i / l * ((li i)⁻¹ + if nodeDepth (li i) ≤ j then 1 else 0) ≤ 2 * 2 ^ j / l := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl0, mul_add,
        mul_inv_cancel₀ hli0.ne']
      split_ifs with h
      · linarith [hkj i h]
      · linarith
    have hR : 0 ≤ 2 * (O.Di i).δ + 2 * W i + ‖bi a i‖ := by
      linarith [norm_nonneg (cw i j y (c32 • bi a i))]
    have hBi := inv_nonneg.2 hB.le
    calc li i / l * c32 * ‖(cw i j x (c32 • bi a i)).fst - (cw i j y (c32 • bi a i)).fst‖
        ≤ li i / l * c32 * (2 * eucDist x y * B⁻¹ *
            ((li i)⁻¹ + if nodeDepth (li i) ≤ j then 1 else 0) *
            (2 * (O.Di i).δ + 2 * W i + ‖bi a i‖)) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg ht0 c32_nonneg)
      _ = c32 * (2 * eucDist x y * B⁻¹ *
            (li i / l * ((li i)⁻¹ + if nodeDepth (li i) ≤ j then 1 else 0)) *
            (2 * (O.Di i).δ + 2 * W i + ‖bi a i‖)) := by ring
      _ ≤ 1 / 5 * (2 * eucDist x y * B⁻¹ * (2 * 2 ^ j / l) *
            (2 * (O.Di i).δ + 2 * W i + ‖bi a i‖)) := by
          have h3 : 0 ≤ li i / l * ((li i)⁻¹ + if nodeDepth (li i) ≤ j then 1 else 0) := by
            have : (0 : ℝ) ≤ if nodeDepth (li i) ≤ j then 1 else 0 := by split_ifs <;> norm_num
            have := inv_nonneg.2 hli0.le
            positivity
          refine mul_le_mul c32_le ?_ ?_ (by norm_num)
          · gcongr
          · positivity
      _ = 4 / 5 * (s * (2 * (O.Di i).δ + 2 * W i + ‖bi a i‖)) := by
          rw [hs]; field_simp; ring
      _ ≤ s * (2 * (O.Di i).δ + 2 * W i + ‖bi a i‖) := by
          have := mul_nonneg hs0 hR
          linarith
  · have e : ofReals (s * (O.D.δ + ‖bc a‖)) (s * ‖bh a‖)
        (fun i => s * (2 * (O.Di i).δ + 2 * W i + ‖bi a i‖)) =
        s • ofReals (O.D.δ + ‖bc a‖) ‖bh a‖ (fun i => 2 * (O.Di i).δ + 2 * W i + ‖bi a i‖) := by
      simp only [ofReals, ← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul, Pi.smul_def]
    rw [e, norm_smul, Real.norm_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left (norm_ofReals_spatial a hM hδ) hs0

/-- At the value of `F`, `∇Ψ_N` is `∇Ψ(·, F)` of the data. -/
theorem grad_top
    (hc : ∀ i, IsChild B (li i) (nodeDepth (li i)) (O.Di i) (O.yi i) (cw i))
    (hk : ∀ i, nodeDepth (li i) ≤ N) (v : RefinedVertex d n b N) :
    grad O B l li cw N v.point (source O v) =
      mk (O.D.G v.point (O.D.fc v)) (B⁻¹ • O.D.product v)
        fun i => (li i / l * c32) • (O.Di i).fc v := by
  have h : ∀ i, (cw i N v.point (c32 • (√32 : ℝ) • O.yi i v)).fst = (O.Di i).fc v := fun i => by
    rw [c32_smul_smul, (hc i).value N (hk i) v, WithLp.toLp_fst]
  simp only [grad, source, bc_mk, bh_mk, bi_mk, le_refl, ite_true, h]
  rfl

/-- `w_{i,j'}(x_D, y_i(p_D)) = g_i(p_D)` for `j' ≥ j - 1`: at a node the gradients `∇Ψ_j` and
`∇Ψ_N` agree at the value of `F`. -/
theorem grad_node (hO : O.IsObstruction B l li)
    (hc : ∀ i, IsChild B (li i) (nodeDepth (li i)) (O.Di i) (O.yi i) (cw i)) (j : ℕ)
    (p : InnerNode d b N) (hp : p.depth ≤ j + 1) :
    grad O B l li cw j p.point (source O (Sum.inr p)) =
      grad O B l li cw N p.point (source O (Sum.inr p)) := by
  have hpN : p.depth ≤ N := p.gen.isLt
  have h : ∀ i j', p.depth ≤ j' + 1 →
      (cw i j' p.point (c32 • (√32 : ℝ) • O.yi i (Sum.inr p))).fst = (O.Di i).fc (Sum.inr p) :=
    fun i j' hj' => by rw [c32_smul_smul, (hc i).node j' p hj', WithLp.toLp_fst]
  have h0 : mulV (fun α => O.D.ℓ α p.point) (O.D.fh (Sum.inr p)) = 0 := by
    rw [hO.parent.eq_zero p hpN]; ext α; simp [mulV]
  simp only [grad, source, bc_mk, bh_mk, bi_mk, h0, smul_zero, ite_self,
    h _ j hp, h _ N (le_trans hpN (Nat.le_succ N))]

/-- The difference `∇Ψ_{j-1} - ∇Ψ_j` at a node of depth `j`. -/
theorem grad_step (hB : 0 < B) (hO : O.IsObstruction B l li) (hl : 1 ≤ l)
    (hli : ∀ i, 1 ≤ li i ∧ li i ≤ l)
    (hc : ∀ i, IsChild B (li i) (nodeDepth (li i)) (O.Di i) (O.yi i) (cw i))
    (hNl : l ≤ 2 ^ N) (hkl : ∀ i, li i ≤ 2 ^ nodeDepth (li i)) (p : InnerNode d b N)
    (a : Space O) :
    ‖grad O B l li cw (p.depth - 1) p.point a - grad O B l li cw p.depth p.point a‖ ≤
      2 ^ p.depth / (B * l) * ‖a - source O (Sum.inr p)‖ := by
  have hl0 : 0 < l := by linarith
  have hpN : p.depth ≤ N := p.gen.isLt
  have hp1 : 1 ≤ p.depth := Nat.succ_le_succ (Nat.zero_le _)
  have hx := NodeCubes.innerPoint_mem p
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 ^ p.depth / (B * l) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rw [← hs]
  obtain ⟨e, he⟩ : ∃ e, e = a - source O (Sum.inr p) := ⟨_, rfl⟩
  rw [← he]
  have hfh : bh e = bh a := by
    rw [he, bh_sub, source, bh_mk, hO.parent.eq_zero p hpN, sub_zero]
  refine le_trans (norm_le_ofReals _ (c := 0) (h := s * ‖bh e‖) (r := fun i => s * ‖bi e i‖)
    ?_ ?_ fun i => ?_) ?_
  · simp only [grad, bc_sub, bc_mk, sub_self, norm_zero, le_refl]
  · simp only [grad, bh_sub, bh_mk]
    by_cases h : N ≤ p.depth
    · have h' : ¬ N ≤ p.depth - 1 := by omega
      have hN : p.depth = N := le_antisymm hpN h
      simp only [h, h', ite_true, ite_false, zero_sub, norm_neg]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hB.le), hfh]
      have := norm_mulV_le zero_le_one
        (fun α => (hO.parent.isMultiplier α).abs_le p.point hx) (bh a)
      rw [one_mul] at this
      refine mul_le_mul ?_ this (norm_nonneg _) hs0
      rw [hs, le_div_iff₀ (by positivity), hN]
      have e1 : B⁻¹ * (B * l) = l := by field_simp
      rw [e1]; exact hNl
    · have h' : ¬ N ≤ p.depth - 1 := by omega
      simp only [h, h', ite_false, sub_self, norm_zero]; positivity
  · have hli0 : 0 < li i := by linarith [(hli i).1]
    have ht0 : 0 ≤ li i / l := div_nonneg hli0.le hl0.le
    simp only [grad, bi_sub, bi_mk]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 c32_nonneg)]
    by_cases h : nodeDepth (li i) = p.depth
    · obtain ⟨q, hq⟩ : ∃ q, q = c32 • bi a i := ⟨_, rfl⟩
      rw [← hq]
      have h1 := (hc i).diff (p.depth - 1) p.depth (by omega) h.le p.point hx q
      -- the h-part vanishes at the node
      have hfi : (O.Di i).fh (Sum.inr p) = 0 := (hO.child i).eq_zero p h.ge
      have h2 : ‖(cw i p.depth p.point q).snd‖ ≤ 2 * ‖q - O.yi i (Sum.inr p)‖ := by
        have h3 := (hc i).lip p.depth p.point hx q (O.yi i (Sum.inr p))
        rw [(hc i).node p.depth p (Nat.le_succ _)] at h3
        refine le_trans ?_ h3
        refine le_of_eq_of_le ?_ (norm_pair_snd_le _)
        have h9 : (WithLp.toLp 2 ((O.Di i).fc (Sum.inr p), (0 : Volt (O.mhi i)))).snd = 0 := rfl
        rw [WithLp.sub_snd, hfi, h9, sub_zero]
      have h4 : q - O.yi i (Sum.inr p) = c32 • bi e i := by
        rw [he, bi_sub, source, bi_mk, smul_sub, c32_smul_smul, hq]
      rw [h4, norm_smul, Real.norm_of_nonneg c32_nonneg] at h2
      have h5 : ‖(cw i (p.depth - 1) p.point q).fst - (cw i p.depth p.point q).fst‖ ≤
          2 * B⁻¹ * (2 * (c32 * ‖bi e i‖)) := by
        rw [← WithLp.sub_fst]
        refine (norm_pair_fst_le _).trans (h1.trans ?_)
        exact mul_le_mul_of_nonneg_left h2 (by have := inv_nonneg.2 hB.le; positivity)
      have hBi := inv_nonneg.2 hB.le
      have h6 : li i / l * B⁻¹ ≤ s := by
        have h7 : li i ≤ 2 ^ p.depth := h ▸ hkl i
        have e1 : li i / l * B⁻¹ = li i / (B * l) := by field_simp
        rw [e1, hs]
        exact div_le_div_of_nonneg_right h7 (by positivity)
      have h8 : c32 * c32 ≤ 1 / 25 := by
        have := mul_le_mul c32_le c32_le c32_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)
        exact this.trans (by norm_num)
      calc li i / l * c32 * _ ≤ li i / l * c32 * (2 * B⁻¹ * (2 * (c32 * ‖bi e i‖))) :=
            mul_le_mul_of_nonneg_left h5 (mul_nonneg ht0 c32_nonneg)
        _ = 4 * (li i / l * B⁻¹) * (c32 * c32) * ‖bi e i‖ := by ring
        _ ≤ 4 * s * (1 / 25) * ‖bi e i‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul (by linarith) h8 (mul_nonneg c32_nonneg c32_nonneg) (by positivity)
        _ ≤ s * ‖bi e i‖ := by
            have := mul_nonneg hs0 (norm_nonneg (bi e i))
            linarith
    · have h1 := (hc i).same (p.depth - 1) p.depth (by omega) p.point hx (c32 • bi a i)
      rw [h1, sub_self, norm_zero, mul_zero]; positivity
  · have h1 : ‖ofReals 0 (s * ‖bh e‖) fun i => s * ‖bi e i‖‖ =
        s * ‖ofReals 0 ‖bh e‖ fun i => ‖bi e i‖‖ := by
      have e1 : ofReals 0 (s * ‖bh e‖) (fun i => s * ‖bi e i‖) =
          s • ofReals 0 ‖bh e‖ fun i => ‖bi e i‖ := by
        simp only [ofReals, ← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul, mul_zero, Pi.smul_def]
      rw [e1, norm_smul, Real.norm_of_nonneg hs0]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    conv_rhs => rw [← norm_ofReals_norm e]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sq_ofReals, norm_sq_ofReals]
    linarith [sq_nonneg ‖bc e‖]

/-- The difference `∇Ψ_j - ∇Ψ_N` at one point, `W i` the voltage of the child `i` at zero there. -/
theorem grad_sub_top (hB : 0 < B) (hO : O.IsObstruction B l li) (hl : 1 ≤ l)
    (hli : ∀ i, 1 ≤ li i ∧ li i ≤ l)
    (hc : ∀ i, IsChild B (li i) (nodeDepth (li i)) (O.Di i) (O.yi i) (cw i))
    (hk : ∀ i, nodeDepth (li i) ≤ N) (j : ℕ) {x : Vec d} (hx : x ∈ closedCell d) (a : Space O) :
    ‖grad O B l li cw j x a - grad O B l li cw N x a‖ ≤
      B⁻¹ * (‖a‖ + ‖(WithLp.toLp 2 fun i => ‖cw i N x 0‖ : Reals ι)‖) := by
  have hl0 : 0 < l := by linarith
  have hBi : 0 ≤ B⁻¹ := inv_nonneg.2 hB.le
  refine le_trans (norm_le_ofReals _ (c := 0) (h := B⁻¹ * ‖bh a‖)
    (r := fun i => B⁻¹ * (‖cw i N x 0‖ + ‖bi a i‖)) ?_ ?_ fun i => ?_) ?_
  · simp only [grad, bc_sub, bc_mk, sub_self, norm_zero, le_refl]
  · simp only [grad, bh_sub, bh_mk, le_refl, ite_true]
    split_ifs
    · rw [sub_self, norm_zero]; positivity
    · rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hBi]
      have := norm_mulV_le zero_le_one
        (fun α => (hO.parent.isMultiplier α).abs_le x hx) (bh a)
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_left this hBi
  · have hli0 : 0 < li i := by linarith [(hli i).1]
    have ht0 : 0 ≤ li i / l := div_nonneg hli0.le hl0.le
    have ht1 : li i / l ≤ 1 := (div_le_one hl0).2 (hli i).2
    simp only [grad, bi_sub, bi_mk]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg ht0 c32_nonneg)]
    by_cases h : nodeDepth (li i) ≤ j
    · rw [(hc i).same j N (iff_of_true h (hk i)) x hx, sub_self, norm_zero, mul_zero]
      positivity
    · obtain ⟨q, hq⟩ : ∃ q, q = c32 • bi a i := ⟨_, rfl⟩
      rw [← hq]
      have h1 := (hc i).diff j N (not_le.1 h) (hk i) x hx q
      have h2 : ‖cw i N x q‖ ≤ ‖cw i N x 0‖ + ‖bi a i‖ := by
        have h3 := (hc i).lip N x hx q 0
        rw [sub_zero, hq, norm_smul, Real.norm_of_nonneg c32_nonneg] at h3
        have h4 := mul_le_mul_of_nonneg_right c32_le (norm_nonneg (bi a i))
        rw [← hq] at h3
        linarith [norm_le_insert' (cw i N x q) (cw i N x 0), norm_nonneg (bi a i)]
      have h5 : ‖(cw i j x q).fst - (cw i N x q).fst‖ ≤
          2 * B⁻¹ * (‖cw i N x 0‖ + ‖bi a i‖) := by
        rw [← WithLp.sub_fst]
        refine (norm_pair_fst_le _).trans (h1.trans ?_)
        exact mul_le_mul_of_nonneg_left ((norm_pair_snd_le _).trans h2) (by positivity)
      have h6 : li i / l * c32 ≤ 1 / 5 := by
        have := mul_le_mul ht1 c32_le c32_nonneg zero_le_one
        rwa [one_mul] at this
      calc li i / l * c32 * _ ≤ 1 / 5 * (2 * B⁻¹ * (‖cw i N x 0‖ + ‖bi a i‖)) :=
            mul_le_mul h6 h5 (norm_nonneg _) (by norm_num)
        _ ≤ B⁻¹ * (‖cw i N x 0‖ + ‖bi a i‖) := by
            have : 0 ≤ B⁻¹ * (‖cw i N x 0‖ + ‖bi a i‖) := by positivity
            linarith
  · have e1 : ofReals 0 (B⁻¹ * ‖bh a‖) (fun i => B⁻¹ * (‖cw i N x 0‖ + ‖bi a i‖)) =
        B⁻¹ • (ofReals 0 ‖bh a‖ (fun i => ‖bi a i‖) +
          ofReals 0 0 (fun i => ‖cw i N x 0‖)) := by
      simp only [ofReals, ← WithLp.toLp_add, ← WithLp.toLp_smul, Prod.mk_add_mk, Prod.smul_mk,
        smul_eq_mul, mul_zero, add_zero, Pi.add_def, Pi.smul_def, add_comm ‖bi a _‖]
    rw [e1, norm_smul, Real.norm_of_nonneg hBi]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hBi
    · conv_rhs => rw [← norm_ofReals_norm a]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_sq_ofReals, norm_sq_ofReals]
      linarith [sq_nonneg ‖bc a‖]
    · refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
      rw [norm_sq_ofReals, zero_pow two_ne_zero, zero_add, zero_add]

end

end RecoveredVoltages

end HDHC
