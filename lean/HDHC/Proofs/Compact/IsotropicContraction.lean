module

public import HDHC.Statements.Compact.IsotropicContraction
public import HDHC.Proofs.Compact.IsotropicContraction.Cell
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field
public import HDHC.Proofs.Walk.GlobalNetwork

/-!
# Contraction on isotropic boxes

Proof of `IsotropicContraction.Stmt`, node C6a. The equation is tested with `η w`, where `η` is a
cutoff in the maximum distance from the inner box. The margin is `k₀ = 1`.
-/

public section

open Matrix

namespace HDHC

namespace K7

variable {d n : ℕ}

/-- The maximum distance of a point from the box `[lo, hi]`. -/
private noncomputable def boxDist (lo hi : Fin d → ℤ) (y : Vec d) : ℝ :=
  ‖fun i => max (max ((lo i : ℝ) - y i) (y i - hi i)) 0‖

/-- One at distance at most `1` from the box, zero at distance at least `k`. -/
private noncomputable def boxCutoff (lo hi : Fin d → ℤ) (k : ℝ) (y : Vec d) : ℝ :=
  max 0 (min 1 ((k - boxDist lo hi y) / (k - 1)))

private theorem boxCutoff_nonneg (lo hi : Fin d → ℤ) (k : ℝ) (y : Vec d) :
    0 ≤ boxCutoff lo hi k y := le_max_left _ _

private theorem boxCutoff_eq_one {lo hi : Fin d → ℤ} {k : ℝ} (hk : 1 < k) {y : Vec d}
    (h : boxDist lo hi y ≤ 1) : boxCutoff lo hi k y = 1 := by
  have h1 : 1 ≤ (k - boxDist lo hi y) / (k - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [boxCutoff, min_eq_left h1, max_eq_right zero_le_one]

private theorem boxDist_lt_of_boxCutoff_ne_zero {lo hi : Fin d → ℤ} {k : ℝ} (hk : 1 < k)
    {y : Vec d} (h : boxCutoff lo hi k y ≠ 0) : boxDist lo hi y < k := by
  by_contra hc
  refine h (max_eq_left ((min_le_right _ _).trans ?_))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) (by linarith)

private theorem abs_boxCutoff_sub_le {lo hi : Fin d → ℤ} {k : ℝ} (hk : 1 < k) (y y' : Vec d) :
    |boxCutoff lo hi k y - boxCutoff lo hi k y'| ≤ (k - 1)⁻¹ * eucDist y y' := by
  have h1 : |boxDist lo hi y - boxDist lo hi y'| ≤ ‖y - y'‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    have h := norm_le_pi_norm (y - y') i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    refine max_le ?_ ?_
    · rwa [show (lo i : ℝ) - y i - (lo i - y' i) = -(y i - y' i) by ring, abs_neg]
    · rwa [show y i - hi i - (y' i - hi i) = y i - y' i by ring]
  have h2 : ‖y - y'‖ ≤ eucDist y y' := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => (y - y') j * (y - y') j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [sq]
    exact h
  have h3 : |boxCutoff lo hi k y - boxCutoff lo hi k y'| ≤
      |(k - boxDist lo hi y) / (k - 1) - (k - boxDist lo hi y') / (k - 1)| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  refine h3.trans ?_
  rw [div_sub_div_same, abs_div, abs_of_pos (by linarith : 0 < k - 1), div_eq_inv_mul,
    show k - boxDist lo hi y - (k - boxDist lo hi y') =
      -(boxDist lo hi y - boxDist lo hi y') by ring, abs_neg]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 (by linarith))

/-- A sum over the cells of `B` and their terminals, weighted by a function on `𝒳`, is a sum over
the contacts, if both cells of every contact in the support lie in `B`. -/
private theorem sum_glue_eq {B : Finset (Fin d → ℤ)} (f : Contact d n → ℝ)
    (hf : ∀ x, f x ≠ 0 → x.1 ∈ B ∧ W3.nextCell x ∈ B) (g : (Fin d → ℤ) → Terminal d n → ℝ) :
    ∑ z ∈ B, ∑ a, f (glue z a) * g z a =
      ∑ x ∈ (B ×ˢ Finset.univ).image (fun p => glue (n := n) p.1 p.2), f x * glueSum g x := by
  rw [← Finset.sum_product' B Finset.univ fun z a => f (glue z a) * g z a,
    ← Finset.sum_fiberwise_of_maps_to (g := fun p => glue (n := n) p.1 p.2)
      (t := (B ×ˢ Finset.univ).image fun p => glue (n := n) p.1 p.2)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∑ p ∈ (B ×ˢ Finset.univ).filter (fun p => glue (n := n) p.1 p.2 = x),
        f (glue p.1 p.2) * g p.1 p.2 =
      f x * ∑ p ∈ (B ×ˢ Finset.univ).filter (fun p => glue (n := n) p.1 p.2 = x), g p.1 p.2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  rw [h1]
  by_cases h0 : f x = 0
  · rw [h0, zero_mul, zero_mul]
  obtain ⟨h2, h3⟩ := hf x h0
  have h4 : (B ×ˢ Finset.univ).filter (fun p => glue (n := n) p.1 p.2 = x) =
      {(x.1, W3.posTerm x), (W3.nextCell x, W3.negTerm x)} := by
    ext ⟨z, a⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, W3.glue_eq_iff]
    constructor
    · exact fun h => h.2
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨h2, Or.inl ⟨rfl, rfl⟩⟩, ⟨h3, Or.inr ⟨rfl, rfl⟩⟩]
  have h5 : (x.1, W3.posTerm x) ≠ (W3.nextCell x, W3.negTerm x) := fun h =>
    W3.ne_nextCell x (Prod.mk.inj h).1
  rw [h4, Finset.sum_pair h5, W3.glueSum_eq]

/-- The identity that one gets from testing the equation with `η w`. -/
private theorem test_identity {B : Finset (Fin d → ℤ)} (hd : 1 ≤ d) {M : (Fin d → ℤ) → CellMap d n}
    (hM : ∀ z, IsNetwork (M z)) (η m w : Contact d n → ℝ) (s : ℝ)
    (hη : ∀ x, η x ≠ 0 → x.1 ∈ B ∧ W3.nextCell x ∈ B)
    (heq : ∀ z ∈ B, ∀ a, (globalNet M).op w (glue z a) + s * m (glue z a) * w (glue z a) = 0) :
    ∑ z ∈ B, (((fun a => η (glue z a)) * cellVolt w z) ⬝ᵥ (M z *ᵥ cellVolt w z)) +
      s / 2 * ∑ z ∈ B, ∑ a, η (glue z a) * (m (glue z a) * cellVolt w z a ^ 2) = 0 := by
  have h1 := sum_glue_eq (fun x => η x * w x)
    (fun x hx => hη x (left_ne_zero_of_mul hx)) fun z => M z *ᵥ cellVolt w z
  have h2 := sum_glue_eq η hη fun z a => m (glue z a) * w (glue z a) ^ 2
  have h3 : ∀ x ∈ (B ×ˢ Finset.univ).image (fun p => glue (n := n) p.1 p.2),
      η x * w x * glueSum (fun z => M z *ᵥ cellVolt w z) x +
        s / 2 * (η x * glueSum (fun z a => m (glue z a) * w (glue z a) ^ 2) x) = 0 := by
    intro x _
    by_cases h0 : η x = 0
    · simp [h0]
    obtain ⟨hx1, -⟩ := hη x h0
    have h4 := heq x.1 hx1 (W3.posTerm x)
    rw [W3.glue_posTerm, (GlobalNetwork.proof d n hd M hM).2.2.1] at h4
    have h5 : glueSum (fun z a => m (glue z a) * w (glue z a) ^ 2) x = 2 * (m x * w x ^ 2) := by
      rw [W3.glueSum_eq, W3.glue_posTerm, W3.glue_negTerm]; ring
    rw [h5]
    linear_combination (η x * w x) * h4
  have h6 := Finset.sum_eq_zero h3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h1, ← h2] at h6
  refine Eq.trans ?_ h6
  rfl

end K7

open K7 in
theorem IsotropicContraction.proof : IsotropicContraction.Stmt := by
  intro d hd
  refine ⟨1, fun c₁ hc₁ => ?_⟩
  set C₂ : ℝ := c₁ * d + 4 with hC₂
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁
  have hC₂0 : 0 ≤ C₂ := by
    have : 0 ≤ c₁ * d := mul_nonneg hc₁0 (Nat.cast_nonneg _)
    linarith
  set c : ℝ := max (2 * (C₂ + 2) * c₁ ^ 2) (2 * c₁) with hc
  have hc2 : 2 * c₁ ≤ c := le_max_right _ _
  refine ⟨c, by linarith, fun n U κ₀ t D₀ A H m hA hm hUt hD lo hi k hk => ?_⟩
  intro B₁ T h hH A' hA' w heq
  have hU : 1 ≤ U := hA.one_le_U
  have ht : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := by linarith
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  have hsum0 : ∀ z, 0 ≤ ∑ a, m (glue z a) * cellVolt w z a ^ 2 := fun z =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hm0 _) (sq_nonneg _)
  have hE0 : ∀ z, 0 ≤ cellE A z w := fun z => (hA.regular z).isNetwork.energy_nonneg _
  have hT0 : ∀ z, 0 ≤ T z w := fun z =>
    add_nonneg (hE0 z) (mul_nonneg (inv_nonneg.2 ht0.le) (hsum0 z))
  have hsub : Finset.Icc lo hi ⊆ B₁ := by
    refine Finset.Icc_subset_Icc (fun i => ?_) fun i => ?_
    · have : (0 : ℤ) ≤ k := Int.natCast_nonneg _
      lia
    · have : (0 : ℤ) ≤ k := Int.natCast_nonneg _
      lia
  have hST : 0 ≤ ∑ z ∈ B₁, T z w := Finset.sum_nonneg fun z _ => hT0 z
  rcases B₁.eq_empty_or_nonempty with hB | ⟨z₀, hz₀⟩
  · rw [hB] at hsub ⊢
    rw [Finset.subset_empty.1 hsub]
    simp
  have hh : 1 ≤ h := (hA.one_le_H z₀).trans (hH z₀ hz₀)
  -- the cutoff
  have hDt : 1 ≤ D₀ * √t := one_le_mul_of_one_le_of_one_le hD (Real.one_le_sqrt.2 ht)
  have hk1 : D₀ * √t ≤ (k : ℝ) - 1 := by
    push_cast at hk; linarith
  have hk2 : (1 : ℝ) < k := by linarith
  set b : ℝ := ((k : ℝ) - 1)⁻¹ with hb
  have hb0 : 0 ≤ b := inv_nonneg.2 (by linarith)
  have hbt : b * √t ≤ D₀⁻¹ := by
    have hD0 : 0 < D₀ := by linarith
    rw [hb, inv_mul_le_iff₀ (by linarith), ← div_eq_mul_inv, le_div_iff₀ hD0, mul_comm]
    exact hk1
  set η : Contact d n → ℝ := fun x => boxCutoff lo hi k x.point with hη
  have hηsupp : ∀ x, η x ≠ 0 → x.1 ∈ B₁ ∧ W3.nextCell x ∈ B₁ := by
    intro x hx
    have h1 : boxDist lo hi x.point < k := boxDist_lt_of_boxCutoff_ne_zero hk2 hx
    have h2 : ∀ (z : Fin d → ℤ) (a : Terminal d n), glue z a = x → z ∈ B₁ := by
      intro z a hz
      have h3 : ∀ i, max (max ((lo i : ℝ) - x.point i) (x.point i - hi i)) 0 < k := by
        intro i
        have := (norm_le_pi_norm
          (fun i => max (max ((lo i : ℝ) - x.point i) (x.point i - hi i)) 0) i).trans_lt h1
        rwa [Real.norm_of_nonneg (le_max_right _ _)] at this
      have h4 : ∀ i, x.point i = z i + a.point i := fun i => by
        rw [← hz, glue_point]; rfl
      have h5 : ∀ i, lo i - (k : ℤ) ≤ z i ∧ z i ≤ hi i + k := by
        intro i
        have h6 := abs_le.1 (a.point_mem i)
        have h7 := (le_max_left _ _).trans_lt (h3 i)
        have h8 := (le_max_left _ _).trans_lt h7
        have h9 := (le_max_right _ _).trans_lt h7
        rw [h4 i] at h8 h9
        constructor
        · have : ((lo i - k - 1 : ℤ) : ℝ) < z i := by push_cast; linarith [h6.2]
          have := Int.cast_lt.1 this
          lia
        · have : (z i : ℝ) < ((hi i + k + 1 : ℤ) : ℝ) := by push_cast; linarith [h6.1]
          have := Int.cast_lt.1 this
          lia
      exact Finset.mem_Icc.2 ⟨fun i => (h5 i).1, fun i => (h5 i).2⟩
    exact ⟨h2 _ _ (W3.glue_posTerm x), h2 _ _ (W3.glue_negTerm x)⟩
  -- the cell maps
  set M : ℝ := c₁ * h ^ c₁ with hM
  have hM1 : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le hc₁ (Real.one_le_rpow hh hc₁0)
  have hcell : ∀ z ∈ B₁, IsNetwork (A' z) ∧ IsIrreducible (A' z) ∧ HasCellBounds U c₁ M (A' z) ∧
      energy (A' z) (cellVolt w z) = cellE A z w := by
    intro z hz
    have hMz : c₁ * H z ^ c₁ ≤ M :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans (hA.one_le_H z)) (hH z hz) hc₁0) hc₁0
    have key : ∀ B : CellMap d n, IsRegularCellMap U c₁ (H z) B →
        energy B (cellVolt w z) = cellE A z w → IsNetwork B ∧ IsIrreducible B ∧
          HasCellBounds U c₁ M B ∧ energy B (cellVolt w z) = cellE A z w := fun B hr he =>
      ⟨hr.isNetwork, hr.isIrreducible, hr.bounds.mono hr.isNetwork (by linarith) le_rfl hMz, he⟩
    rcases hA' with hA' | hA'
    · rw [hA']; exact key _ (hA.regular z) rfl
    · rw [Set.mem_singleton_iff.1 hA']
      exact key _ (hA.transpose.regular z) (energy_transpose _ _)
  have hnet : ∀ z, IsNetwork (A' z) := by
    intro z
    rcases hA' with hA' | hA'
    · rw [hA']; exact (hA.regular z).isNetwork
    · rw [Set.mem_singleton_iff.1 hA']; exact (hA.regular z).isNetwork.transpose
  have htest := test_identity (B := B₁) hd hnet η m w t⁻¹ hηsupp heq
  set β : (Fin d → ℤ) → ℝ := fun z => areaMean (cellVolt w z) with hβ
  set η₀ : (Fin d → ℤ) → ℝ := fun z => boxCutoff lo hi k (intVec z) with hη₀
  -- one cell
  have hone : ∀ z ∈ B₁, η₀ z * cellE A z w - C₂ * M ^ 2 * b * √U * cellE A z w
      - |β z| * √(2 * M) * b * √(cellE A z w) ≤
        ((fun a => η (glue z a)) * cellVolt w z) ⬝ᵥ (A' z *ᵥ cellVolt w z) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hcell z hz
    have hlip : HasLipBound (fun a => η (glue z a)) b := fun x y => by
      have h5 := abs_boxCutoff_sub_le (lo := lo) (hi := hi) hk2 (glue z x).point (glue z y).point
      have h6 : eucDist (glue z x).point (glue z y).point = eucDist x.point y.point := by
        rw [eucDist, eucDist, glue_point, glue_point, add_sub_add_left_eq_sub]
      rwa [h6] at h5
    have hℓ₀ : ∀ a : Terminal d n, |η (glue z a) - η₀ z| ≤ b * √d := by
      intro a
      have h5 := abs_boxCutoff_sub_le (lo := lo) (hi := hi) hk2 (glue z a).point (intVec z)
      refine h5.trans (mul_le_mul_of_nonneg_left ?_ hb0)
      have h6 : eucDist (glue z a).point (intVec z) = eucDist a.point 0 := by
        rw [eucDist, eucDist, glue_point, add_sub_cancel_left, sub_zero]
      rw [h6]
      exact eucDist_le_of_mem a.point_mem fun i => by simp
    have := le_dotProduct_cutoff hd h1 h2 h3 hU hc₁0 hM1 hb0 _ (cellVolt w z) hlip hℓ₀
    rwa [h4] at this
  -- the mass term
  have hinner : ∀ z ∈ Finset.Icc lo hi,
      T z w / 2 ≤ η₀ z * cellE A z w +
        t⁻¹ / 2 * ∑ a, η (glue z a) * (m (glue z a) * cellVolt w z a ^ 2) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    have hdist : ∀ y : Vec d, (∀ i, |y i - z i| ≤ 1 / 2) → boxDist lo hi y ≤ 1 := by
      intro y hy
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      have h1 : (lo i : ℝ) ≤ z i := by exact_mod_cast hz.1 i
      have h2 : (z i : ℝ) ≤ hi i := by exact_mod_cast hz.2 i
      have h3 := abs_le.1 (hy i)
      exact max_le (max_le (by linarith) (by linarith)) zero_le_one
    have h1 : η₀ z = 1 := boxCutoff_eq_one hk2 (hdist _ fun i => by simp [intVec])
    have h2 : ∀ a, η (glue z a) = 1 := fun a => by
      refine boxCutoff_eq_one hk2 (hdist _ fun i => ?_)
      rw [glue_point, Pi.add_apply, show intVec z i = (z i : ℝ) from rfl, add_sub_cancel_left]
      exact a.point_mem i
    simp only [h1, h2, one_mul, T]
    linarith [hE0 z]
  have hrest : ∀ z, 0 ≤ η₀ z * cellE A z w +
      t⁻¹ / 2 * ∑ a, η (glue z a) * (m (glue z a) * cellVolt w z a ^ 2) := fun z => by
    refine add_nonneg (mul_nonneg (boxCutoff_nonneg _ _ _ _) (hE0 z))
      (mul_nonneg (div_nonneg (inv_nonneg.2 ht0.le) zero_le_two) (Finset.sum_nonneg fun a _ => ?_))
    exact mul_nonneg (boxCutoff_nonneg _ _ _ _) (mul_nonneg (hm0 _) (sq_nonneg _))
  -- the sum of the errors
  have hβsq : ∑ z ∈ B₁, β z ^ 2 ≤ t * ∑ z ∈ B₁, T z w := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 : β z ^ 2 ≤ areaNormSq (cellVolt w z) := by
      simpa only [Real.norm_eq_abs, sq_abs] using norm_areaMean_sq_le hd (cellVolt w z)
    have h2 : areaNormSq (cellVolt w z) ≤ ∑ a, m (glue z a) * cellVolt w z a ^ 2 :=
      Finset.sum_le_sum fun a _ => by
        rw [Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)
    have h3 : t * T z w = t * cellE A z w + ∑ a, m (glue z a) * cellVolt w z a ^ 2 := by
      simp only [T]
      rw [mul_add, mul_inv_cancel_left₀ ht0.ne']
    rw [h3]
    linarith [mul_nonneg ht0.le (hE0 z)]
  have hET : ∑ z ∈ B₁, cellE A z w ≤ ∑ z ∈ B₁, T z w :=
    Finset.sum_le_sum fun z _ => le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.2 ht0.le) (hsum0 z))
  have hcs : ∑ z ∈ B₁, |β z| * √(cellE A z w) ≤ √t * ∑ z ∈ B₁, T z w := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt B₁ _ _).trans ?_
    have h1 : ∑ z ∈ B₁, √(cellE A z w) ^ 2 = ∑ z ∈ B₁, cellE A z w :=
      Finset.sum_congr rfl fun z _ => Real.sq_sqrt (hE0 z)
    have h2 : ∑ z ∈ B₁, |β z| ^ 2 = ∑ z ∈ B₁, β z ^ 2 :=
      Finset.sum_congr rfl fun z _ => sq_abs _
    rw [h1, h2]
    refine (mul_le_mul (Real.sqrt_le_sqrt hβsq) (Real.sqrt_le_sqrt hET) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul ht0.le, mul_assoc, Real.mul_self_sqrt hST]
  have hmain : ∑ z ∈ Finset.Icc lo hi, T z w / 2 ≤
      (C₂ * M ^ 2 * b * √U) * ∑ z ∈ B₁, cellE A z w +
        √(2 * M) * b * ∑ z ∈ B₁, |β z| * √(cellE A z w) := by
    refine (Finset.sum_le_sum hinner).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hrest z).trans ?_)
    have h1 := Finset.sum_le_sum hone
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
    have h2 : ∑ z ∈ B₁, |β z| * √(2 * M) * b * √(cellE A z w) =
        √(2 * M) * b * ∑ z ∈ B₁, |β z| * √(cellE A z w) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h2, ← Finset.mul_sum B₁ (fun z => cellE A z w)] at h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum B₁ (fun z => ∑ a, _)]
    linarith [htest, h1]
  have hfinal : ∑ z ∈ Finset.Icc lo hi, T z w / 2 ≤
      ((C₂ + 2) * M ^ 2 * D₀⁻¹) * ∑ z ∈ B₁, T z w := by
    refine hmain.trans ?_
    have hsU : √U ≤ √t := Real.sqrt_le_sqrt hUt
    have hsM : √(2 * M) ≤ 2 * M ^ 2 := by
      have h1 : M ≤ M ^ 2 := by nlinarith
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      nlinarith [mul_le_mul h1 h1 (by linarith) (by positivity)]
    have h1 : (C₂ * M ^ 2 * b * √U) * ∑ z ∈ B₁, cellE A z w ≤
        (C₂ * M ^ 2 * b * √t) * ∑ z ∈ B₁, T z w :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsU (by positivity)) hET
        (Finset.sum_nonneg fun z _ => hE0 z) (by positivity)
    have h2 : √(2 * M) * b * ∑ z ∈ B₁, |β z| * √(cellE A z w) ≤
        (2 * M ^ 2) * b * (√t * ∑ z ∈ B₁, T z w) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsM hb0) hcs
        (Finset.sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (by positivity)
    have h3 : (C₂ + 2) * M ^ 2 * (b * √t) * ∑ z ∈ B₁, T z w ≤
        (C₂ + 2) * M ^ 2 * D₀⁻¹ * ∑ z ∈ B₁, T z w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbt (by positivity)) hST
    linarith
  rw [← Finset.sum_div] at hfinal
  have hconst : 2 * (C₂ + 2) * M ^ 2 ≤ c * h ^ c := by
    have h1 : M ^ 2 = c₁ ^ 2 * h ^ (2 * c₁) := by
      rw [hM, mul_pow, two_mul, Real.rpow_add (by linarith), sq (h ^ c₁)]
    rw [h1, ← mul_assoc]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hh hc2)
      (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hD0 : 0 ≤ D₀⁻¹ := inv_nonneg.2 (by linarith)
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hD0) hST
  linarith

end HDHC
