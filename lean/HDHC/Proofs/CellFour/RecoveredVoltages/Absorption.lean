module

public import HDHC.Proofs.CellFour.RecoveredVoltages.Children
public import HDHC.Proofs.CellFour.RecoveredVoltages.Means
import HDHC.Defs.Network.Facts
import HDHC.Proofs.CellFour.NodeCubes.Points
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The minimizers at zero

Helper for `RecoveredVoltages.Stmt`. At one node `p₀` of depth 1 and for the level `N`: first the
children in `ℓ²`, then the parent; then the levels `j < N` and all positions.
-/

public section

open Matrix

namespace HDHC

namespace RecoveredVoltages

/-- The absorption of Step 5, with `X = K M`, `τ = 8 d / B`. -/
private theorem absorb {τ M X V W : ℝ} (hτ : τ ≤ 1 / 100) (hM : 0 ≤ M)
    (hMX : M ≤ X) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (h1 : W ≤ τ * M + τ * W + 4 / 5 * (V + τ * (M + 2 * W + V) + 2 * X))
    (h2 : V ≤ τ * (M + 2 * W + V) + 4 * X) : V ≤ 5 * X ∧ W ≤ 7 * X := by
  have a1 := mul_le_mul_of_nonneg_right hτ hM
  have a2 := mul_le_mul_of_nonneg_right hτ hW
  have a3 := mul_le_mul_of_nonneg_right hτ (show 0 ≤ M + 2 * W + V by linarith)
  have hWV : W ≤ V + 2 * X := by linarith
  constructor <;> linarith

variable {d n b N : ℕ} {ι : Type} [Fintype ι] {O : NodeObstruction d n b N ι} {B l : ℝ}
  {li : ι → ℝ} {cw : ∀ i, ℕ → Vec d → Volt (O.mci i) → Pair (O.mci i) (O.mhi i)}

private theorem apply_areaMean {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (L : V →ₗ[ℝ] W)
    (f : Terminal d n → V) : L (areaMean f) = areaMean fun x => L (f x) := by
  simp only [areaMean, map_smul, map_sum]

/-- `a ↦ (a_c, 0, a_i)`. -/
private def dropH : Space O →ₗ[ℝ] Space O where
  toFun a := mk (bc a) 0 (bi a)
  map_add' a a' := by
    simp only [mk, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
    rfl
  map_smul' c a := by
    simp only [mk, RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
    rfl

private theorem dropH_sq (a : Space O) : ‖dropH a‖ ^ 2 + ‖bh a‖ ^ 2 = ‖a‖ ^ 2 := by
  change ‖mk (bc a) 0 (bi a)‖ ^ 2 + _ = _
  rw [norm_sq_blocks, norm_sq_blocks a]
  simp only [bc_mk, bh_mk, bi_mk, norm_zero]
  ring

private theorem norm_dropH_le (a : Space O) : ‖dropH a‖ ≤ ‖a‖ :=
  le_of_sq_le_sq (by linarith [dropH_sq a, sq_nonneg ‖bh a‖]) (norm_nonneg _)

/-- The area mean of `(f_c, 0, √32 y_i)` vanishes. -/
private theorem areaMean_dropH (S : Setup O B l li cw) :
    areaMean (fun x : Terminal d n => dropH (source O (Sum.inl x))) = 0 := by
  have hd := S.one_le_d
  have h1 : areaMean (fun x : Terminal d n => bc (dropH (source O (Sum.inl x)))) = 0 :=
    S.obstruction.parent.mean
  have h2 : areaMean (fun x : Terminal d n => bh (dropH (source O (Sum.inl x)))) = 0 := by
    have : (fun x : Terminal d n => bh (dropH (source O (Sum.inl x)))) = fun _ => 0 := rfl
    rw [this, areaMean_const hd]
  have h3 : ∀ i, areaMean (fun x : Terminal d n => bi (dropH (source O (Sum.inl x))) i) = 0 := by
    intro i
    have h : areaMean (fun x : Terminal d n => O.yi i (Sum.inl x)) = 0 :=
      S.obstruction.child_mean i
    have e : (fun x : Terminal d n => bi (dropH (source O (Sum.inl x))) i) =
        fun x => (√32 : ℝ) • O.yi i (Sum.inl x) := rfl
    have := apply_areaMean (d := d) (n := n)
      ((√32 : ℝ) • (LinearMap.id : Volt (O.mci i) →ₗ[ℝ] _)) fun x => O.yi i (Sum.inl x)
    rw [h, map_zero] at this
    rw [e]; exact this.symm
  refine norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
  rw [norm_sq_blocks]
  have l1 : ∀ g : Terminal d n → Space O, bc (areaMean g) = areaMean fun x => bc (g x) :=
    apply_areaMean { toFun := bc, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have l2 : ∀ g : Terminal d n → Space O, bh (areaMean g) = areaMean fun x => bh (g x) :=
    apply_areaMean { toFun := bh, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have l3 : ∀ i, ∀ g : Terminal d n → Space O,
      bi (areaMean g) i = areaMean fun x => bi (g x) i := fun i =>
    apply_areaMean { toFun := fun a => bi a i, map_add' := fun _ _ => rfl,
                     map_smul' := fun _ _ => rfl }
  simp only [l1, l2, l3, h1, h2, h3, norm_zero, zero_pow two_ne_zero,
    Finset.sum_const_zero, add_zero]

/-- The voltage of one child at `p₀` and zero, for the level `N`. -/
private theorem childZero_le (S : Setup O B l li cw) {p₀ : InnerNode d b N} (hp₀ : p₀.depth = 1)
    (i : ι) : ‖cw i N p₀.point 0‖ ≤ 8 * d / B * (O.Di i).δ + 8 * d / B * ‖cw i N p₀.point 0‖ +
      2 * rms (fun x : Terminal d n => ‖O.yi i (Sum.inl x)‖) + 2 * ‖O.yi i (Sum.inr p₀)‖ := by
  have hd := S.one_le_d
  have hxs : p₀.point ∈ closedCell d := NodeCubes.innerPoint_mem p₀
  have val_i : ∀ v, cw i N v.point (O.yi i v) = WithLp.toLp 2 ((O.Di i).fc v, (O.Di i).fh v) :=
    (S.child i).value N (S.depth_le i)
  have hfc : ‖(cw i N p₀.point 0).fst‖ ≤ 8 * d / B * ((O.Di i).δ + ‖cw i N p₀.point 0‖) +
      2 * rms (fun x : Terminal d n => ‖O.yi i (Sum.inl x)‖) := by
    have h1 : (cw i N p₀.point 0).fst = areaMean fun x : Terminal d n =>
        (cw i N p₀.point 0).fst - (O.Di i).fc (Sum.inl x) := by
      have h0 : areaMean (fun x : Terminal d n => (O.Di i).fc (Sum.inl x)) = 0 :=
        (S.obstruction.child i).mean
      rw [areaMean_sub, areaMean_const hd, h0, sub_zero]
    rw [h1]
    refine norm_areaMean_le_rms hd fun x => ?_
    have h2 := S.child_sub i N hxs x.point_mem
    rw [norm_sub_rev] at h2
    have h3 := (S.child i).lip N x.point x.point_mem 0 (O.yi i (Sum.inl x))
    have h4 := val_i (Sum.inl x)
    change cw i N x.point (O.yi i (Sum.inl x)) = _ at h4
    rw [h4, zero_sub, norm_neg] at h3
    have h5 := (norm_sub_le_norm_sub_add_norm_sub (cw i N p₀.point 0) (cw i N x.point 0)
      (WithLp.toLp 2 ((O.Di i).fc (Sum.inl x), (O.Di i).fh (Sum.inl x)))).trans
        (add_le_add h2 h3)
    have h6 := norm_pair_fst_le (cw i N p₀.point 0 -
      WithLp.toLp 2 ((O.Di i).fc (Sum.inl x), (O.Di i).fh (Sum.inl x)))
    rw [WithLp.sub_fst, WithLp.toLp_fst] at h6
    exact h6.trans h5
  have hfh : ‖(cw i N p₀.point 0).snd‖ ≤ 2 * ‖O.yi i (Sum.inr p₀)‖ := by
    have h0 : (O.Di i).fh (Sum.inr p₀) = 0 :=
      (S.obstruction.child i).eq_zero p₀ (hp₀ ▸ le_max_left _ _)
    have h3 := (S.child i).lip N p₀.point hxs 0 (O.yi i (Sum.inr p₀))
    have h4 := val_i (Sum.inr p₀)
    change cw i N p₀.point (O.yi i (Sum.inr p₀)) = _ at h4
    rw [h4, zero_sub, norm_neg] at h3
    have h6 := norm_pair_snd_le (cw i N p₀.point 0 -
      WithLp.toLp 2 ((O.Di i).fc (Sum.inr p₀), (O.Di i).fh (Sum.inr p₀)))
    have e : (WithLp.toLp 2 ((O.Di i).fc (Sum.inr p₀), (O.Di i).fh (Sum.inr p₀))).snd = 0 := h0
    rw [WithLp.sub_snd, e, sub_zero] at h6
    exact h6.trans h3
  have h6 : ‖cw i N p₀.point 0‖ ≤
      ‖(cw i N p₀.point 0).fst‖ + ‖(cw i N p₀.point 0).snd‖ := by
    rw [norm_pair]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (norm_nonneg (cw i N p₀.point 0).fst)
      (norm_nonneg (cw i N p₀.point 0).snd)]
  linarith

/-- (4.10): all minimizers at zero are at most `7 K M`, and `|F| ≤ 6 K M + 2 |ẑ|`. -/
theorem Setup.zero_bounds (S : Setup O B l li cw) {w : closedCell d × ℕ → Space O → Space O}
    (hw : IsMin O B l li cw w) {M X : ℝ} (hM : 0 ≤ M) (hMX : M ≤ X)
    (hδ : O.D.δ ^ 2 + ∑ i, (O.Di i).δ ^ 2 ≤ M ^ 2) {p₀ : InnerNode d b N} (hp₀ : p₀.depth = 1)
    (hz : rms (fun x : Terminal d n => ‖O.zh (Sum.inl x)‖) ≤ X)
    (hzp : ‖O.zh (Sum.inr p₀)‖ ≤ X) :
    ‖childZero O cw p₀.point‖ ≤ 7 * X ∧ (∀ j ≤ N, ∀ y : closedCell d, ‖w (y, j) 0‖ ≤ 7 * X) ∧
      ∀ v, ‖source O v‖ ≤ 6 * X + 2 * ‖O.zh v‖ := by
  have hd := S.one_le_d
  have hB0 := S.B_pos
  have hBi : 0 < B⁻¹ := inv_pos.2 hB0
  have hX0 : 0 ≤ X := hM.trans hMX
  have hp : p₀.depth ≤ N := hp₀ ▸ S.one_le_N
  have hxs : p₀.point ∈ closedCell d := NodeCubes.innerPoint_mem p₀
  have hδ0 := S.obstruction.parent.nonneg
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 8 * d / B := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 / 100 := hτ ▸ S.tau_le
  obtain ⟨Wn, hWn⟩ : ∃ Wn, Wn = ‖childZero O cw p₀.point‖ := ⟨_, rfl⟩
  have hWn0 : 0 ≤ Wn := hWn ▸ norm_nonneg _
  have hδv : ‖(WithLp.toLp 2 fun i => (O.Di i).δ : Reals ι)‖ ≤ M := by
    refine le_of_sq_le_sq ?_ hM
    rw [norm_sq_reals]
    nlinarith [sq_nonneg O.D.δ]
  obtain ⟨xs, hxs'⟩ : ∃ xs : closedCell d, xs.1 = p₀.point := ⟨⟨_, hxs⟩, rfl⟩
  have parx0 : ∀ j ≤ N, ∀ y : closedCell d,
      ‖w (y, j) 0 - w (xs, j) 0‖ ≤ τ * (M + 2 * Wn + ‖w (xs, j) 0‖) := by
    intro j hj y
    refine (S.parent_sub hw hM hδ hxs j y xs 0).trans ?_
    rw [← hWn]
    have h1 : (2 : ℝ) ^ j * eucDist y.1 xs.1 / (B * l) ≤ 2 * d / B := by
      have hl0 : 0 < l := by linarith [S.one_le_l]
      rw [div_le_div_iff₀ (by positivity) hB0]
      have h2 : (2 : ℝ) ^ j ≤ 2 * l := (pow_le_pow_right₀ one_le_two hj).trans S.two_pow_le
      have h3 : eucDist y.1 xs.1 ≤ d := S.dist_le y.2 xs.2
      have h4 := mul_le_mul h2 h3 (eucDist_nonneg _ _) (by positivity)
      have h5 := mul_le_mul_of_nonneg_right h4 hB0.le
      linear_combination h5
    have hR : 0 ≤ 2 * M + 4 * Wn + ‖w (xs, j) 0‖ := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hR) zero_le_two) ?_
    have e : 2 * (2 * (d : ℝ) / B * (2 * M + 4 * Wn + ‖w (xs, j) 0‖)) =
        τ * (M + 2 * Wn + ‖w (xs, j) 0‖ / 2) := by rw [hτ]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (w (xs, j) 0)]) hτ0
  obtain ⟨V, hV⟩ : ∃ V, V = ‖w (xs, N) 0‖ := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ norm_nonneg _
  obtain ⟨D, hD⟩ : ∃ D, D = τ * (M + 2 * Wn + V) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  -- the value `F` compared with the voltages at zero
  have vert : ∀ v (hv : v.point ∈ closedCell d),
      ‖w (⟨v.point, hv⟩, N) 0 - source O v‖ ≤ 2 * ‖O.zh v‖ := by
    intro v hv
    have h := hw.lip (⟨v.point, hv⟩, N) (RecoveredVoltages.mk (O.zh v) 0 0) 0
    rw [hw.val N v hv rfl, sub_zero, norm_mk_zero, norm_sub_rev] at h
    exact h
  have atx : ∀ v, ‖w (xs, N) 0 - source O v‖ ≤ D + 2 * ‖O.zh v‖ := by
    intro v
    have hv := NodeCubes.vertexPoint_mem v
    have h1 := parx0 N le_rfl ⟨v.point, hv⟩
    rw [← hV, ← hD, norm_sub_rev] at h1
    exact (norm_sub_le_norm_sub_add_norm_sub _ (w (⟨v.point, hv⟩, N) 0) _).trans
      (add_le_add h1 (vert v hv))
  have hF : ∀ v, ‖source O v‖ ≤ V + D + 2 * ‖O.zh v‖ := by
    intro v
    have h := norm_le_insert' (source O v) (w (xs, N) 0)
    rw [norm_sub_rev, ← hV] at h
    linarith [atx v]
  have hyv' : ∀ v, ‖(WithLp.toLp 2 fun i => ‖O.yi i v‖ : Reals ι)‖ ≤
      (V + D + 2 * ‖O.zh v‖) / 5 := fun v =>
    (norm_yi_le v).trans (div_le_div_of_nonneg_right (hF v) (by norm_num))
  -- the absorption for the children
  obtain ⟨m, hm⟩ : ∃ m : ι → ℝ, m = fun i => rms fun x : Terminal d n => ‖O.yi i (Sum.inl x)‖ :=
    ⟨_, rfl⟩
  have hmv : ‖(WithLp.toLp 2 m : Reals ι)‖ ≤ (V + D + 2 * X) / 5 := by
    have e : ‖(WithLp.toLp 2 m : Reals ι)‖ = rms fun x : Terminal d n =>
        ‖(WithLp.toLp 2 fun i => ‖O.yi i (Sum.inl x)‖ : Reals ι)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (rms_nonneg _)).1 ?_
      simp only [norm_sq_reals, rms_sq, hm, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e]
    have h := rms_le hd (f := fun x : Terminal d n =>
        ‖(WithLp.toLp 2 fun i => ‖O.yi i (Sum.inl x)‖ : Reals ι)‖)
      (g := fun x => ‖O.zh (Sum.inl x)‖) (a := (V + D) / 5) (c := 2 / 5)
      (by positivity) (by norm_num) (fun _ => norm_nonneg _)
      fun x => (hyv' (Sum.inl x)).trans_eq (by ring)
    linarith
  have hyp : ‖(WithLp.toLp 2 fun i => ‖O.yi i (Sum.inr p₀)‖ : Reals ι)‖ ≤ (V + D + 2 * X) / 5 :=
    (hyv' (Sum.inr p₀)).trans (by linarith)
  have abs1 : Wn ≤ τ * M + τ * Wn + 4 / 5 * (V + D + 2 * X) := by
    have h := norm_reals_le₄ (W := fun i => ‖cw i N p₀.point 0‖) (p := fun i => (O.Di i).δ)
      (q := fun i => ‖cw i N p₀.point 0‖) (r := m) (s := fun i => ‖O.yi i (Sum.inr p₀)‖) hτ0
      (fun i => norm_nonneg _) (fun i => by rw [hτ, hm]; exact childZero_le S hp₀ i)
    change ‖childZero O cw p₀.point‖ ≤ τ * _ + τ * ‖childZero O cw p₀.point‖ + _ + _ at h
    rw [← hWn] at h
    have h1 := mul_le_mul_of_nonneg_left hδv hτ0
    linarith
  -- the absorption for the parent
  have abs2 : V ≤ D + 4 * X := by
    have hPV : ‖dropH (w (xs, N) 0)‖ ≤ D + 2 * X := by
      have e : dropH (w (xs, N) 0) = areaMean fun x : Terminal d n =>
          dropH (w (xs, N) 0 - source O (Sum.inl x)) := by
        simp only [map_sub]
        rw [areaMean_sub, areaMean_const hd, areaMean_dropH S, sub_zero]
      rw [e]
      refine (norm_areaMean_le_rms hd (a := D) (g := fun x => ‖O.zh (Sum.inl x)‖)
        fun x => (norm_dropH_le _).trans (atx _)).trans (by linarith)
    have hPh : ‖bh (w (xs, N) 0)‖ ≤ 2 * X := by
      have h0 : O.D.fh (Sum.inr p₀) = 0 := S.obstruction.parent.eq_zero p₀ hp
      have e : bh (w (xs, N) 0) = bh (w (xs, N) 0 - source O (Sum.inr p₀)) := by
        rw [bh_sub, source, bh_mk, h0, sub_zero]
      have h1 := vert (Sum.inr p₀) hxs
      have e2 : (⟨RefinedVertex.point (n := n) (Sum.inr p₀), hxs⟩ : closedCell d) = xs :=
        Subtype.ext hxs'.symm
      rw [e2] at h1
      rw [e]
      exact (norm_bh_le _).trans (h1.trans (by linarith))
    have h : V ≤ ‖dropH (w (xs, N) 0)‖ + ‖bh (w (xs, N) 0)‖ := by
      rw [hV]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [← dropH_sq (w (xs, N) 0)]
      nlinarith [mul_nonneg (norm_nonneg (dropH (w (xs, N) 0)))
        (norm_nonneg (bh (w (xs, N) 0)))]
    linarith
  obtain ⟨hV5, hW7⟩ : V ≤ 5 * X ∧ Wn ≤ 7 * X := by
    rw [hD] at abs1 abs2
    exact absorb hτ1 hM hMX hV0 hWn0 abs1 abs2
  have hD1 : D ≤ X := by
    have := mul_le_mul_of_nonneg_right hτ1 (show 0 ≤ M + 2 * Wn + V by positivity)
    rw [hD]; linarith
  -- the other levels
  have hVj : ∀ j, ‖w (xs, j) 0‖ ≤ 6 * X := by
    intro j
    have h1 := hw.dep (xs, j) (xs, N) 0
    have h2 := grad_sub_top O B l li cw hB0 S.obstruction S.one_le_l S.li_mem S.child
      S.depth_le j xs.2 (w (xs, N) 0)
    change _ ≤ B⁻¹ * (_ + ‖childZero O cw xs.1‖) at h2
    rw [hxs'] at h1 h2
    rw [← hWn, ← hV] at h2
    have h3 : B⁻¹ ≤ 1 / 100 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [S.le_B])
    have h4 := mul_le_mul_of_nonneg_right h3 (add_nonneg hV0 hWn0)
    have h5 := norm_le_insert' (w (xs, j) 0) (w (xs, N) 0)
    rw [← hV] at h5
    linarith
  refine ⟨hWn ▸ hW7, fun j hj y => ?_, fun v => (hF v).trans (by linarith)⟩
  have h2 := parx0 j hj y
  have h3 := mul_le_mul_of_nonneg_right hτ1
    (show 0 ≤ M + 2 * Wn + ‖w (xs, j) 0‖ by positivity)
  have h5 := norm_le_insert' (w (y, j) 0) (w (xs, j) 0)
  linarith [hVj j]

end RecoveredVoltages

end HDHC
