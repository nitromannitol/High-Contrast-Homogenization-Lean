module

public import HDHC.Proofs.Three.GridHitting.Cutoff
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.AdjointObservation.Points
public import HDHC.Proofs.Walk.UnitPriceBounds

/-!
# A discrete divergence-free current near `K ∇g`

Helpers for `GridHitting.Stmt`. The paper takes the fluxes of `K ∇g` through the faces; here the
flux through a face is `Σ_j K_ij` times the mean of the central differences of `g` in the two cells
of the face. It is divergence free because `K` is skew, and it differs from the flux of `K ∇g` by a
term with the third derivatives of `g`.
-/

public section

open Matrix Set
open scoped ContDiff

namespace HDHC.GridHit

variable {d n : ℕ}

/-- The flux through the face of the cell `z` in the direction `i`, for the values `φ` of `g` at
the centers of the cells. -/
@[expose] noncomputable def flux (K : Mat d) (φ : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ)
    (i : Fin d) : ℝ :=
  ∑ j, K i j * (((φ (z + Pi.single j 1) - φ (z - Pi.single j 1)) / 2 +
    (φ (z + Pi.single i 1 + Pi.single j 1) - φ (z + Pi.single i 1 - Pi.single j 1)) / 2) / 2)

theorem sum_flux_sub (K : Mat d) (hK : Kᵀ = -K) (φ : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) :
    ∑ i, (flux K φ z i - flux K φ (z - Pi.single i 1) i) = 0 := by
  set D : Fin d → Fin d → ℝ := fun i j =>
    φ (z + Pi.single i 1 + Pi.single j 1) - φ (z + Pi.single i 1 - Pi.single j 1) -
      φ (z - Pi.single i 1 + Pi.single j 1) + φ (z - Pi.single i 1 - Pi.single j 1) with hD
  have hs : ∀ i j, D j i = D i j := fun i j => by
    have h1 : z + Pi.single j 1 + Pi.single i 1 = z + Pi.single i 1 + Pi.single j 1 := by abel
    have h2 : z + Pi.single j 1 - Pi.single i 1 = z - Pi.single i 1 + Pi.single j 1 := by abel
    have h3 : z - Pi.single j 1 + Pi.single i 1 = z + Pi.single i 1 - Pi.single j 1 := by abel
    have h4 : z - Pi.single j 1 - Pi.single i 1 = z - Pi.single i 1 - Pi.single j 1 := by abel
    simp only [hD, h1, h2, h3, h4]
    ring
  have h1 : ∑ i, (flux K φ z i - flux K φ (z - Pi.single i 1) i) = ∑ i, ∑ j, K i j * D i j / 4 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [flux, ← Finset.sum_sub_distrib, sub_add_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hD]
    ring
  have h2 : ∑ i, ∑ j, K i j * D i j / 4 = -∑ i, ∑ j, K i j * D i j / 4 := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h3 : K j i = -K i j := by
      have := congrFun (congrFun hK i) j
      simpa using this
    rw [h3, hs i j]
    ring
  rw [h1]
  linarith

/-- The currents of the terminals of the cell `z`. -/
@[expose] noncomputable def curr0 (K : Mat d) (φ : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ)
    (a : Terminal d n) : ℝ :=
  contactArea d n *
    if a.positive then flux K φ z a.dir else -flux K φ (z - Pi.single a.dir 1) a.dir

/-- The squares of one face have the total area one. -/
private theorem sum_terminal (f : Fin d → Bool → ℝ) :
    ∑ a : Terminal d n, contactArea d n * f a.dir a.positive =
      ∑ i, (f i true + f i false) := by
  have e : ∑ a : Terminal d n, contactArea d n * f a.dir a.positive =
      ∑ i : Fin d, ∑ b : Bool, ∑ _s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
        contactArea d n * f i b := by
    let e : Terminal d n ≃ Σ i : Fin d, Bool × ({j : Fin d // j ≠ i} → Fin (3 ^ n)) :=
      { toFun := fun a => ⟨a.dir, a.positive, a.idx⟩
        invFun := fun q => ⟨q.1, q.2.1, q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.sum_comp, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (Fintype.card ({j : Fin d // j ≠ i} → Fin (3 ^ n)) : ℝ) * contactArea d n = 1 := by
    have h1 : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [Fintype.card_fun, Fintype.card_fin, h1, contactArea, mesh]
    push_cast
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hc, one_mul,
    Fintype.sum_bool]

theorem isZeroTotal_curr0 (K : Mat d) (hK : Kᵀ = -K) (φ : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) :
    IsZeroTotal (curr0 (n := n) K φ z) := by
  have h := sum_terminal (d := d) (n := n) fun i b =>
    if b then flux K φ z i else -flux K φ (z - Pi.single i 1) i
  refine h.trans ?_
  simp only [↓reduceIte, Bool.false_eq_true, ← sub_eq_add_neg]
  exact sum_flux_sub K hK φ z

theorem isZeroTotal_flatCurrent (q : Vec d) :
    IsZeroTotal (flatCurrent (d := d) (n := n) q) := by
  have h := sum_terminal (d := d) (n := n) fun i b => q i * if b then 1 else -1
  have h1 : ∀ a : Terminal d n, flatCurrent q a =
      contactArea d n * (q a.dir * if a.positive then 1 else -1) := fun a => by
    simp [flatCurrent, vecDot, Terminal.normal, Terminal.sign, Pi.single_apply]
  unfold IsZeroTotal
  simp only [h1]
  rw [h]
  simp

/-- The currents of neighbor cells are opposite at the common terminals. -/
theorem glueSum_curr0 (K : Mat d) (φ : (Fin d → ℤ) → ℝ) (x : Contact d n) :
    glueSum (curr0 K φ) x = 0 := by
  rw [W3.glueSum_eq]
  simp [curr0, W3.posTerm, W3.negTerm, W3.nextCell]

/-- The distance of `curr0` to the flat current of `q`. -/
theorem currentNormSq_curr0_sub (K : Mat d) (φ : (Fin d → ℤ) → ℝ) (z : Fin d → ℤ) (q : Vec d)
    {E : ℝ} (h1 : ∀ i, |flux K φ z i - q i| ≤ E)
    (h2 : ∀ i, |flux K φ (z - Pi.single i 1) i - q i| ≤ E) :
    currentNormSq (fun a : Terminal d n => curr0 K φ z a - flatCurrent q a) ≤ 2 * d * E ^ 2 := by
  have hω := contactArea_pos d n
  have h : ∀ a : Terminal d n, ‖curr0 K φ z a - flatCurrent q a‖ ^ 2 / contactArea d n ≤
      contactArea d n * E ^ 2 := by
    intro a
    rw [Real.norm_eq_abs, sq_abs, div_le_iff₀ hω]
    have h3 : ∃ y : ℝ, |y| ≤ E ∧ (curr0 K φ z a - flatCurrent q a) ^ 2 =
        contactArea d n ^ 2 * y ^ 2 := by
      have hf : flatCurrent q a = contactArea d n * (q a.dir * a.sign) := by
        simp [flatCurrent, vecDot, Terminal.normal, Pi.single_apply]
      by_cases hp : a.positive = true
      · refine ⟨_, h1 a.dir, ?_⟩
        rw [hf, curr0, Terminal.sign, ite_eq_left hp, ite_eq_left hp]
        ring
      · refine ⟨_, h2 a.dir, ?_⟩
        rw [hf, curr0, Terminal.sign, ite_eq_right hp, ite_eq_right hp]
        ring
    obtain ⟨y, hy, e⟩ := h3
    have h4 : y ^ 2 ≤ E ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [e]
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (contactArea d n))
    linear_combination this
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  have h5 := sum_terminal (d := d) (n := n) fun _ _ => E ^ 2
  rw [h5]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## The values of a smooth function -/

variable {g : Vec d → ℝ}

/-- The gradient. -/
@[expose] noncomputable def vgrad (g : Vec d → ℝ) (u : Vec d) : Vec d :=
  fun j => dir (Pi.single j 1) g u

theorem vecDot_vgrad (g : Vec d → ℝ) (u v : Vec d) : vecDot (vgrad g u) v = fderiv ℝ g u v := by
  change _ = dir v g u
  rw [dir_eq_sum]
  simp only [vecDot, vgrad, mul_comm]

private theorem norm_single_le (i : Fin d) : ‖(Pi.single i 1 : Vec d)‖ ≤ 1 := by
  rw [Pi.norm_single, norm_one]

private theorem intVec_add (z w : Fin d → ℤ) : intVec (z + w) = intVec z + intVec w := by
  funext i
  simp [intVec]

private theorem intVec_sub (z w : Fin d → ℤ) : intVec (z - w) = intVec z - intVec w := by
  funext i
  simp [intVec]

private theorem intVec_single (i : Fin d) : intVec (Pi.single i 1) = Pi.single i 1 := by
  funext j
  simp [intVec, Pi.single_apply]

/-- The error of the flux at the middle of a face. -/
theorem abs_flux_sub_le (hg : ContDiff ℝ ∞ g) {B κ : ℝ} (hB : 0 ≤ B) (K : Mat d)
    (hK : ∀ i j, |K i j| ≤ κ)
    (h3 : ∀ a b c u : Vec d, |dir a (dir b (dir c g)) u| ≤ B * ‖a‖ * ‖b‖ * ‖c‖)
    (z : Fin d → ℤ) (i : Fin d) :
    |flux K (fun w => g (intVec w)) z i -
      (K *ᵥ vgrad g (intVec z + (1 / 2 : ℝ) • Pi.single i 1)) i| ≤ d * (κ * (2 * B)) := by
  have bound : ∀ (i j k : Fin d) (u : Vec d),
      |dir (Pi.single i 1) (dir (Pi.single j 1) (dir (Pi.single k 1) g)) u| ≤ B := by
    intro i j k u
    refine (h3 _ _ _ u).trans ?_
    refine (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hB (norm_nonneg _)) (norm_nonneg _))
      (norm_single_le k)).trans ?_
    refine (mul_le_of_le_one_right (mul_nonneg hB (norm_nonneg _)) (norm_single_le j)).trans ?_
    exact mul_le_of_le_one_right hB (norm_single_le i)
  -- the central difference at a center
  have central : ∀ (w : Vec d) (j : Fin d),
      |(g (w + Pi.single j 1) - g (w - Pi.single j 1)) / 2 - dir (Pi.single j 1) g w| ≤ B := by
    intro w j
    set e : Vec d := Pi.single j 1 with he
    have h := abs_central_le (f₀ := fun t : ℝ => g (w + t • e))
      (f₁ := fun t => dir e g (w + t • e)) (f₂ := fun t => dir e (dir e g) (w + t • e))
      (f₃ := fun t => dir e (dir e (dir e g)) (w + t • e))
      (hasDerivAt_line hg w e) (hasDerivAt_line (contDiff_dir hg e) w e)
      (hasDerivAt_line (contDiff_dir (contDiff_dir hg e) e) w e)
      (B := B) fun t => bound j j j _
    simpa [← sub_eq_add_neg] using h
  -- the mean of the two centers and the middle of the face
  have middle : ∀ (w : Vec d) (j : Fin d),
      |(dir (Pi.single j 1) g w + dir (Pi.single j 1) g (w + Pi.single i 1)) / 2 -
        dir (Pi.single j 1) g (w + (1 / 2 : ℝ) • Pi.single i 1)| ≤ B := by
    intro w j
    set e : Vec d := Pi.single i 1 with he
    set f : Vec d := Pi.single j 1 with hf
    have h := abs_midpoint_le (h₀ := fun t : ℝ => dir f g (w + t • e))
      (h₁ := fun t => dir e (dir f g) (w + t • e))
      (h₂ := fun t => dir e (dir e (dir f g)) (w + t • e))
      (hasDerivAt_line (contDiff_dir hg f) w e)
      (hasDerivAt_line (contDiff_dir (contDiff_dir hg f) e) w e)
      (B := B) fun t => bound i i j _
    simpa using h
  have hq : (K *ᵥ vgrad g (intVec z + (1 / 2 : ℝ) • Pi.single i 1)) i =
      ∑ j, K i j * dir (Pi.single j 1) g (intVec z + (1 / 2 : ℝ) • Pi.single i 1) := rfl
  rw [hq]
  simp only [flux, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => κ * (2 * B)) fun j _ => ?_).trans_eq (by simp)
  rw [abs_mul]
  refine mul_le_mul (hK i j) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hK i j))
  simp only [intVec_add, intVec_sub, intVec_single]
  have a := abs_le.1 (central (intVec z) j)
  have b := abs_le.1 (central (intVec z + Pi.single i 1) j)
  have c := abs_le.1 (middle (intVec z) j)
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- The voltage `g` on the terminals of a cell differs from the flat voltage of `∇g` by a function
with a small Lipschitz constant, up to a constant. -/
theorem hasLipBound_sub (hg : ContDiff ℝ ∞ g) {B : ℝ} (hB : 0 ≤ B)
    (h2 : ∀ a b u : Vec d, |dir a (dir b g) u| ≤ B * ‖a‖ * ‖b‖) (w : Vec d) :
    HasLipBound (fun a : Terminal d n => g (w + a.point) - g w - cellFlatVolt (vgrad g w) a) B := by
  intro a b
  have hcube : ∀ a : Terminal d n, a.point ∈ Metric.closedBall (0 : Vec d) (1 / 2) := fun a => by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun i => AdjointObservation.abs_point_le a i
  have hd : ∀ u : Vec d, HasFDerivAt (fun u => g (w + u) - fderiv ℝ g w u)
      (fderiv ℝ g (w + u) - fderiv ℝ g w) u := by
    intro u
    have h := (hg.differentiable (by simp) (w + u)).hasFDerivAt.comp u
      ((hasFDerivAt_id u).const_add w)
    rw [ContinuousLinearMap.comp_id] at h
    exact h.fun_sub (fderiv ℝ g w).hasFDerivAt
  have hlip : ∀ u ∈ Metric.closedBall (0 : Vec d) (1 / 2),
      ‖fderiv ℝ g (w + u) - fderiv ℝ g w‖ ≤ B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := dir v g)
      (C := B * ‖v‖)
      (fun x _ => (contDiff_dir hg v).differentiable (by simp) x)
      (fun x _ => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB (norm_nonneg _)) fun a => by
        rw [Real.norm_eq_abs, mul_right_comm]
        exact h2 a v x) (mem_univ w) (mem_univ (w + u))
    refine h.trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_of_le_one_right (mul_nonneg hB (norm_nonneg _)) (hu.trans (by norm_num))
  have h := (convex_closedBall (0 : Vec d) (1 / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u _ => (hd u).hasFDerivWithinAt) hlip (hcube b) (hcube a)
  have hn : ‖a.point - b.point‖ ≤ eucDist a.point b.point := by
    have h0 : (0 : ℝ) ≤ eucDist a.point b.point := Real.sqrt_nonneg _
    rw [pi_norm_le_iff_of_nonneg h0]
    intro i
    refine abs_apply_le_of_sq h0 ?_ i
    exact (Real.sq_sqrt (vecNormSq_nonneg (a.point - b.point))).ge
  have e : g (w + a.point) - g w - cellFlatVolt (vgrad g w) a -
      (g (w + b.point) - g w - cellFlatVolt (vgrad g w) b) =
      (g (w + a.point) - fderiv ℝ g w a.point) - (g (w + b.point) - fderiv ℝ g w b.point) := by
    simp only [cellFlatVolt, vecDot_vgrad]
    ring
  rw [e, ← Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left hn hB)

end HDHC.GridHit
