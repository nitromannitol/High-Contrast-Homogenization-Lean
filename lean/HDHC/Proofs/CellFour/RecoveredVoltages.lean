module

public import HDHC.Statements.CellFour.RecoveredVoltages
import HDHC.Proofs.CellFour.NodeCubes.Points
import HDHC.Proofs.CellFour.NodeScalesExist
import HDHC.Proofs.CellFour.RecoveredVoltages.Absorption
import HDHC.Proofs.CellFour.RecoveredVoltages.Abstract
import HDHC.Defs.Network.Facts
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of `RecoveredVoltages.Stmt`

Target: `RecoveredVoltages.Stmt`. The constant is `c = 1200 d`. The absorption of Step 5 is made at
one node `p₀` of depth 1: first the children in `ℓ²`, then the parent, then the indices `j < N`
(`RecoveredVoltages/Absorption.lean`).
-/

public section

open Matrix

namespace HDHC

namespace RecoveredVoltages

private theorem nodeDepth_le {l l' : ℝ} (hl : 0 < l) (h : l ≤ l') : nodeDepth l ≤ nodeDepth l' :=
  max_le_max le_rfl (Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) hl h))

variable {d n b N : ℕ} {ι : Type} [Fintype ι] (O : NodeObstruction d n b N ι)

private theorem pairing_blocks {X : Type*} [Fintype X] (T : Matrix X X ℝ) (f g : X → Space O) :
    pairing T f g = pairing T (fun v => bc (f v)) (fun v => bc (g v)) +
      pairing T (fun v => bh (f v)) (fun v => bh (g v)) +
      ∑ i, pairing T (fun v => bi (f v) i) (fun v => bi (g v) i) := by
  simp only [pairing, inner_blocks, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- The two forms of (4.7) are the form of the network of `F` and `θ`. -/
private theorem cycle (B l : ℝ) (li : ι → ℝ)
    (cw : ∀ i, ℕ → Vec d → Volt (O.mci i) → Pair (O.mci i) (O.mhi i))
    (hc : ∀ i, IsChild B (li i) (nodeDepth (li i)) (O.Di i) (O.yi i) (cw i))
    (hk : ∀ i, nodeDepth (li i) ≤ N) (hO : O.IsObstruction B l li)
    (σ : Equiv.Perm (RefinedVertex d n b N)) :
    pairing (permNetwork σ) (fun v => source O v +
      (mk (O.zh v) 0 0 + grad O B l li cw N v.point (source O v))) (source O) ≤ 0 := by
  refine le_of_eq_of_le ?_ (hO.parent_load σ)
  have e1 : (fun v => bc (source O v + (mk (O.zh v) 0 0 +
      grad O B l li cw N v.point (source O v)))) =
      fun v => O.D.fc v + O.zh v + O.D.G v.point (O.D.fc v) := by
    funext v
    rw [grad_top O B l li cw hc hk v]
    simp only [bc_add, bc_mk, source, add_assoc]
  have e2 : (fun v => bh (source O v + (mk (O.zh v) 0 0 +
      grad O B l li cw N v.point (source O v)))) =
      fun v => O.D.fh v + B⁻¹ • O.D.product v := by
    funext v
    rw [grad_top O B l li cw hc hk v]
    simp only [bh_add, bh_mk, source, zero_add]
  have e3 : ∀ i, (fun v => bi (source O v + (mk (O.zh v) 0 0 +
      grad O B l li cw N v.point (source O v))) i) =
      fun v => (√32 : ℝ) • O.yi i v + (li i / l * c32) • (O.Di i).fc v := by
    intro i
    funext v
    rw [grad_top O B l li cw hc hk v]
    simp only [bi_add, bi_mk, source, Pi.zero_apply, zero_add]
  have e4 : ∀ i, pairing (permNetwork σ)
      (fun v => (√32 : ℝ) • O.yi i v + (li i / l * c32) • (O.Di i).fc v)
      (fun v => (√32 : ℝ) • O.yi i v) =
      (O.Di i).parentLoad (li i / l) (O.yi i) (permNetwork σ) := by
    intro i
    have h1 : (√32 : ℝ) * √32 = 32 := Real.mul_self_sqrt (by norm_num)
    have h2 : √32 * (li i / l * c32) = li i / l := by
      rw [mul_left_comm, mul_comm (√32) c32, c32_mul_sqrt, mul_one]
    simp only [NodeTest.parentLoad, energy, pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right]
    linear_combination (permNetwork σ x y * inner ℝ (O.yi i x) (O.yi i y)) * h1 +
      (permNetwork σ x y * inner ℝ ((O.Di i).fc x) (O.yi i y)) * h2
  have s1 : (fun v => bc (source O v)) = O.D.fc := rfl
  have s2 : (fun v => bh (source O v)) = O.D.fh := rfl
  have s3 : ∀ i, (fun v => bi (source O v) i) = fun v => (√32 : ℝ) • O.yi i v := fun _ => rfl
  rw [pairing_blocks, e1, e2, s1, s2]
  simp only [e3, s3, e4, NodeTest.load]

end RecoveredVoltages

open RecoveredVoltages in
theorem RecoveredVoltages.proof : RecoveredVoltages.Stmt := by
  classical
  intro d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨1200 * d, by linarith, ?_⟩
  intro n b N ι _ B l li hB hl hN hli O hO M K p₀ hM hK hp₀ hδ hz hzp
  have hB0 : 0 < B := by linarith
  have hB4 : 4 ≤ B := by linarith
  have hl0 : 0 < l := by linarith
  have hNl : l ≤ 2 ^ N := hN ▸ (NodeScalesExist.proof.2.2 l hl).1
  have h2N : (2 : ℝ) ^ N ≤ 2 * l := hN ▸ (NodeScalesExist.proof.2.2 l hl).2
  have hN1 : 1 ≤ N := hN ▸ le_max_left _ _
  have hk : ∀ i, nodeDepth (li i) ≤ N := fun i =>
    hN ▸ nodeDepth_le (by linarith [(hli i).1]) (hli i).2
  have hkl : ∀ i, li i ≤ 2 ^ nodeDepth (li i) := fun i =>
    (NodeScalesExist.proof.2.2 (li i) (hli i).1).1
  -- the voltages of the children
  choose cw hc using fun i =>
    exists_child hB4 (hli i).1 (hk i) (hO.child i) (hO.child_load i)
  obtain ⟨Φ, hΦ⟩ := hO.parent.isTest.isGradient
  choose φ hφ using fun i j => (hc i).grad j
  -- the voltages of the parent
  let g : closedCell d × ℕ → Space O → Space O := fun y a => grad O B l li cw y.2 y.1 a
  let ζ : RefinedVertex d n b N → Space O := fun v => mk (O.zh v) 0 0
  obtain ⟨w, ψ, wlip, wgrad, wdep, wval⟩ := exists_minimizers (source O)
    (fun v => ζ v + grad O B l li cw N v.point (source O v))
    (cycle O B l li cw hc hk hO) g
    (fun y a => potential O B l li Φ φ y.2 y.1 a)
    (fun y a => hasGradientAt_potential O B l li cw (hΦ y.1 y.1.2)
      (fun i q => hφ i y.2 y.1 y.1.2 q) a)
    (fun y a a' => grad_lipschitz O B l li cw hB4 hO hl hli hc y.2 y.1.2 a a')
  have S : Setup O B l li cw := ⟨hd, hB, hl, hli, hO, hc, hNl, h2N, hN1, hk, hkl⟩
  have hw : IsMin O B l li cw w := ⟨wlip, wdep, fun j v hv h => by
    refine wval _ _ _ ?_
    change mk (O.zh v) 0 0 + grad O B l li cw j v.point (source O v) = _
    rw [h]⟩
  have sub_ζ : ∀ z z' : Volt O.mc, (mk z 0 0 : Space O) - mk z' 0 0 = mk (z - z') 0 0 := by
    intro z z'
    simp only [mk, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  obtain ⟨X, hX⟩ : ∃ X, X = K * M := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (by linarith) hM
  have hMX : M ≤ X := by rw [hX]; exact le_mul_of_one_le_left hM hK
  rw [← hX] at hz hzp
  have hxs : p₀.point ∈ closedCell d := NodeCubes.innerPoint_mem p₀
  obtain ⟨hW7, hw0, hF⟩ :=
    S.zero_bounds hw hM hMX hδ hp₀ (rms_norm_le hd hX0 hz) hzp
  have hwy : ∀ j ≤ N, ∀ (y : closedCell d) (p : Volt O.mc),
      ‖w (y, j) (mk p 0 0)‖ ≤ 7 * X + 2 * ‖p‖ := by
    intro j hj y p
    have h1 := wlip (y, j) (mk p 0 0) 0
    rw [sub_zero, norm_mk_zero] at h1
    have h2 := norm_le_insert' (w (y, j) (mk p 0 0)) (w (y, j) 0)
    linarith [hw0 j hj y]
  have parx := fun j (x y : closedCell d) (a : Space O) => S.parent_sub hw hM hδ hxs j x y a
  obtain ⟨Wn, hWn⟩ : ∃ Wn, Wn = ‖childZero O cw p₀.point‖ := ⟨_, rfl⟩
  have hWn0 : 0 ≤ Wn := hWn ▸ norm_nonneg _
  simp only [← hWn] at parx hW7
  -- the voltage gradients
  let u : ℕ → Vec d → Volt O.mc → Volt O.mc := fun j x p =>
    if hx : x ∈ closedCell d then bc (w (⟨x, hx⟩, j) (mk p 0 0)) else 0
  have hu : ∀ j x (hx : x ∈ closedCell d) p, u j x p = bc (w (⟨x, hx⟩, j) (mk p 0 0)) :=
    fun j x hx p => by simp only [u, hx, dite_true]
  have hbc : ∀ a a' : Space O, ‖bc a - bc a'‖ ≤ ‖a - a'‖ := fun a a' => norm_bc_le (a - a')
  refine ⟨u, fun x => ?_, fun j hj => ⟨?_, fun x hx a a' => ?_, fun x hx y hy a => ?_⟩,
    fun p a => ?_, ?_⟩
  · have hx : x.point ∈ closedCell d := x.point_mem
    rw [hu N _ hx]
    have h := hw.val N (Sum.inl x) hx rfl
    change w (⟨x.point, hx⟩, N) (mk (O.zh (Sum.inl x)) 0 0) = _ at h
    rw [h, source, bc_mk]
  · -- the potential
    refine ⟨fun x p => if hx : x ∈ closedCell d then ψ (⟨x, hx⟩, j) (mk p 0 0) else 0,
      fun x hx p => ?_⟩
    simp only [hx, dite_true, hu j x hx]
    let J : Volt O.mc →L[ℝ] Space O := LinearMap.toContinuousLinearMap
      { toFun := fun z => mk z 0 0
        map_add' := fun z z' => by
          simp only [mk, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun c z => by
          simp only [mk, RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero] }
    have h := (wgrad (⟨x, hx⟩, j) (J p)).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h.comp p J.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    change inner ℝ (w (⟨x, hx⟩, j) (mk p 0 0)) (mk z 0 0) =
      inner ℝ (bc (w (⟨x, hx⟩, j) (mk p 0 0))) z
    rw [inner_blocks]
    simp only [bc_mk, bh_mk, bi_mk, Pi.zero_apply, inner_zero_right, Finset.sum_const_zero,
      add_zero]
  · rw [hu j x hx, hu j x hx]
    refine (hbc _ _).trans ((wlip _ _ _).trans_eq ?_)
    rw [sub_ζ, norm_mk_zero]
  · rw [hu j x hx, hu j y hy]
    refine (hbc _ _).trans ((parx j ⟨x, hx⟩ ⟨y, hy⟩ (mk a 0 0)).trans ?_)
    change 2 * (2 ^ j * eucDist x y / (B * l) *
      (2 * M + 4 * Wn + ‖w (⟨y, hy⟩, j) (mk a 0 0)‖)) ≤ _
    obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ j * eucDist x y / (B * l) := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := by
      have := eucDist_nonneg x y
      rw [hs]; positivity
    have e : 1200 * (d : ℝ) * K / (B * l) * 2 ^ j * eucDist x y * (M + ‖a‖) =
        s * (1200 * d * (K * (M + ‖a‖))) := by rw [hs]; ring
    rw [← hs, e]
    have h1 := hwy j hj ⟨y, hy⟩ a
    have h2 : 2 * (2 * M + 4 * Wn + ‖w (⟨y, hy⟩, j) (mk a 0 0)‖) ≤ 74 * X + 4 * ‖a‖ := by
      linarith
    have h3 : 74 * X + 4 * ‖a‖ ≤ 1200 * d * (K * (M + ‖a‖)) := by
      have h4 := le_mul_of_one_le_left (norm_nonneg a) hK
      have h5 : K * (M + ‖a‖) ≤ d * (K * (M + ‖a‖)) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) (add_nonneg hM (norm_nonneg _))) hd1
      rw [hX] at hX0 ⊢
      linarith [norm_nonneg a]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (h2.trans h3) hs0)
    ring
  · -- at a node
    have hpN : p.depth ≤ N := p.gen.isLt
    have hx := NodeCubes.innerPoint_mem p
    rw [hu _ _ hx, hu _ _ hx]
    refine (hbc _ _).trans ?_
    rw [norm_sub_rev]
    have h1 := wdep (⟨_, hx⟩, p.depth - 1) (⟨_, hx⟩, p.depth) (mk a 0 0)
    have h2 := grad_step O B l li cw hB0 hO hl hli hc hNl hkl p
      (w (⟨_, hx⟩, p.depth) (mk a 0 0))
    have h3 : w (⟨_, hx⟩, p.depth) (ζ (Sum.inr p)) = source O (Sum.inr p) :=
      hw.val p.depth (Sum.inr p) hx (grad_node O B l li cw hO hc p.depth p (Nat.le_succ _))
    have h4 := wlip (⟨_, hx⟩, p.depth) (mk a 0 0) (ζ (Sum.inr p))
    rw [h3, sub_ζ, norm_mk_zero] at h4
    refine h1.trans ?_
    have h5 : (0 : ℝ) ≤ 2 ^ p.depth / (B * l) := by positivity
    have h6 := h2.trans (mul_le_mul_of_nonneg_left h4 h5)
    have h7 : 4 * (2 ^ p.depth / (B * l)) ≤ 1200 * d * K / (B * l) * 2 ^ p.depth := by
      have h8 : (4 : ℝ) ≤ 1200 * d * K := by
        have := le_mul_of_one_le_right (show (0 : ℝ) ≤ 1200 * d by positivity) hK
        linarith
      have h9 := mul_le_mul_of_nonneg_right h8 h5
      refine h9.trans_eq ?_
      ring
    have h10 := mul_le_mul_of_nonneg_right h7 (norm_nonneg (a - O.zh (Sum.inr p)))
    change 2 * ‖grad O B l li cw (p.depth - 1) p.point (w (⟨_, hx⟩, p.depth) (mk a 0 0)) -
      grad O B l li cw p.depth p.point (w (⟨_, hx⟩, p.depth) (mk a 0 0))‖ ≤ _
    linear_combination 2 * h6 + h10
  · -- the area norms
    obtain ⟨f, hf⟩ : ∃ f : Terminal d n → ℝ, f = fun x => √(‖O.D.fc (Sum.inl x)‖ ^ 2 +
        ∑ i, ‖(O.Di i).fc (Sum.inl x)‖ ^ 2) := ⟨_, rfl⟩
    have hf2 : ∀ x, f x ^ 2 = ‖O.D.fc (Sum.inl x)‖ ^ 2 +
        ∑ i, ‖(O.Di i).fc (Sum.inl x)‖ ^ 2 := fun x => by
      rw [hf]; exact Real.sq_sqrt (by positivity)
    have hfx : ∀ x, f x ≤ 24 * X + 3 * ‖O.zh (Sum.inl x)‖ := by
      intro x
      have hfc : ‖O.D.fc (Sum.inl x)‖ ≤ 6 * X + 2 * ‖O.zh (Sum.inl x)‖ := by
        have h := norm_bc_le (source O (Sum.inl x))
        change ‖O.D.fc (Sum.inl x)‖ ≤ _ at h
        exact h.trans (hF _)
      have hfci : ∀ i, ‖(O.Di i).fc (Sum.inl x)‖ ≤ 1 * (O.Di i).δ + 1 * 0 +
          2 * ‖cw i N p₀.point 0‖ + 2 * ‖O.yi i (Sum.inl x)‖ := by
        intro i
        have h1 := (hc i).lip N x.point x.point_mem (O.yi i (Sum.inl x)) 0
        have h2 := (hc i).value N (hk i) (Sum.inl x)
        change cw i N x.point (O.yi i (Sum.inl x)) = _ at h2
        rw [sub_zero, h2] at h1
        have h3 := S.child_sub i N hxs x.point_mem
        have hδi := (hO.child i).nonneg
        have h5 := mul_le_mul_of_nonneg_right S.tau_le
          (add_nonneg hδi (norm_nonneg (cw i N p₀.point 0)))
        have h6 := norm_le_insert' (cw i N x.point 0) (cw i N p₀.point 0)
        have h7 := norm_le_insert'
          (WithLp.toLp 2 ((O.Di i).fc (Sum.inl x), (O.Di i).fh (Sum.inl x))) (cw i N x.point 0)
        have h8 := norm_pair_fst_le
          (WithLp.toLp 2 ((O.Di i).fc (Sum.inl x), (O.Di i).fh (Sum.inl x)))
        rw [WithLp.toLp_fst] at h8
        linarith [norm_nonneg (cw i N p₀.point 0)]
      have h := norm_reals_le₄ (W := fun i => ‖(O.Di i).fc (Sum.inl x)‖)
        (p := fun i => (O.Di i).δ) (q := fun _ => 0) (r := fun i => ‖cw i N p₀.point 0‖)
        (s := fun i => ‖O.yi i (Sum.inl x)‖) zero_le_one (fun i => norm_nonneg _) hfci
      have e2 : (WithLp.toLp 2 fun _ : ι => (0 : ℝ) : Reals ι) = 0 := rfl
      change _ ≤ _ + _ + 2 * ‖childZero O cw p₀.point‖ + _ at h
      rw [e2, norm_zero, ← hWn] at h
      have hδv : ‖(WithLp.toLp 2 fun i => (O.Di i).δ : Reals ι)‖ ≤ M := by
        refine le_of_sq_le_sq ?_ hM
        rw [norm_sq_reals]
        nlinarith [sq_nonneg O.D.δ]
      have h9 := (norm_yi_le (O := O) (Sum.inl x)).trans
        (div_le_div_of_nonneg_right (hF (Sum.inl x)) (by norm_num : (0 : ℝ) ≤ 5))
      have hfi : ‖(WithLp.toLp 2 fun i => ‖(O.Di i).fc (Sum.inl x)‖ : Reals ι)‖ ≤
          18 * X + ‖O.zh (Sum.inl x)‖ := by
        linarith [norm_nonneg (O.zh (Sum.inl x))]
      have h10 : f x ≤ ‖O.D.fc (Sum.inl x)‖ +
          ‖(WithLp.toLp 2 fun i => ‖(O.Di i).fc (Sum.inl x)‖ : Reals ι)‖ := by
        rw [hf]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [← norm_sq_reals fun i => ‖(O.Di i).fc (Sum.inl x)‖]
        nlinarith [mul_nonneg (norm_nonneg (O.D.fc (Sum.inl x)))
          (norm_nonneg (WithLp.toLp 2 fun i => ‖(O.Di i).fc (Sum.inl x)‖ : Reals ι))]
      linarith
    have hrms : rms f ≤ 27 * X := by
      have h := rms_le hd (f := f) (g := fun x => ‖O.zh (Sum.inl x)‖) (a := 24 * X) (c := 3)
        (by positivity) (by norm_num) (fun x => by rw [hf]; exact Real.sqrt_nonneg _) hfx
      have h' : rms (fun x => ‖O.zh (Sum.inl x)‖) ≤ X := rms_norm_le hd hX0 hz
      linarith
    have e : areaNormSq (onTerminals O.D.fc) + ∑ i, areaNormSq (onTerminals (O.Di i).fc) =
        2 * d * rms f ^ 2 := by
      have hd0 : (2 * (d : ℝ)) ≠ 0 := by positivity
      rw [rms_sq, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
      simp only [areaNormSq, onTerminals, hf2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) rfl Finset.sum_comm
    rw [e]
    have h1 := pow_le_pow_left₀ (rms_nonneg f) hrms 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * d by positivity)
    have h3 : 1200 * (d : ℝ) * K * M = 1200 * d * X := by rw [hX]; ring
    rw [h3]
    refine h2.trans ?_
    have h4 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg X)
    linear_combination (1458 : ℝ) * h5 + 1438542 * mul_nonneg (sq_nonneg (d : ℝ)) (sq_nonneg X)

end HDHC
