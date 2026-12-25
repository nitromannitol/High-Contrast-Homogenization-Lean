module

public import HDHC.Proofs.Compact.LocalMeasurement.Parts
public import HDHC.Proofs.Compact.LocalMeasurement.Test
public import HDHC.Proofs.Compact.LocalMeasurement.Multilinear

/-!
# The estimate of the skew part

Helper of `LocalMeasurement.Stmt`. The sum `Σ_C b_C (K ∇η(c_C)) · Σ_a ω v(a) n_a` is bounded by the
energies, through the interpolation of `v`: the values at the terminals are replaced by the
interpolation, whose part is an integral that vanishes by parts up to small errors.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ContDiff NNReal

namespace HDHC.K11

variable {d n : ℕ}

/-! ## Terminal points and neighbours -/

theorem point_mem_closedCell (a : Terminal d n) : a.point ∈ closedCell d := by
  intro j
  unfold Terminal.point
  split_ifs with h
  · unfold Terminal.sign
    split_ifs <;> norm_num [abs_div]
  · have h1 : 0 < mesh n := by unfold mesh; positivity
    have h2 : (3 ^ n : ℝ) * mesh n = 1 := by
      unfold mesh; exact mul_inv_cancel₀ (by positivity)
    have h3 : ((a.idx ⟨j, h⟩ : ℕ) : ℝ) + 1 ≤ 3 ^ n := by exact_mod_cast (a.idx ⟨j, h⟩).2
    have h4 := mul_le_mul_of_nonneg_right h3 h1.le
    rw [h2] at h4
    have h5 : 0 ≤ ((a.idx ⟨j, h⟩ : ℕ) : ℝ) * mesh n := mul_nonneg (Nat.cast_nonneg _) h1.le
    rw [abs_le]
    constructor <;> nlinarith

/-- The other name of the terminal `a` of the cell `z`. -/
def nbr (p : (Fin d → ℤ) × Terminal d n) : (Fin d → ℤ) × Terminal d n :=
  (if p.2.positive then p.1 + Pi.single p.2.dir 1 else p.1 - Pi.single p.2.dir 1, p.2.opposite)

theorem nbr_nbr (p : (Fin d → ℤ) × Terminal d n) : nbr (nbr p) = p := by
  obtain ⟨z, i, s, r⟩ := p
  cases s <;> simp [nbr, Terminal.opposite]

theorem glue_nbr (p : (Fin d → ℤ) × Terminal d n) :
    glue (nbr p).1 (nbr p).2 = glue p.1 p.2 := by
  obtain ⟨z, i, s, r⟩ := p
  cases s <;> simp [nbr, glue, Terminal.opposite]

theorem normal_opposite (a : Terminal d n) : a.opposite.normal = -a.normal := by
  unfold Terminal.normal Terminal.opposite Terminal.sign
  cases a.positive <;> simp [Pi.single_neg]

theorem nbr_fst_mem (p : (Fin d → ℤ) × Terminal d n) : (nbr p).1 ∈ latticeBox 1 p.1 := by
  refine Interp.mem_latticeBox.2 fun i => ?_
  unfold nbr
  dsimp only
  split_ifs <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> split_ifs <;> omega

theorem elen_intVec_sub_nbr (p : (Fin d → ℤ) × Terminal d n) :
    elen (intVec p.1 - intVec (nbr p).1) = 1 := by
  have h : intVec p.1 - intVec (nbr p).1 = -p.2.normal := by
    funext j
    unfold nbr Terminal.normal Terminal.sign intVec
    cases hp : p.2.positive <;> by_cases hj : j = p.2.dir <;> simp [hj]
  rw [h, elen_neg]
  have h2 : elen p.2.normal ^ 2 = 1 := by
    rw [elen_sq, vecNormSq, vecDot_eq_dotProduct, Terminal.normal, single_dotProduct,
      Pi.single_eq_same]
    unfold Terminal.sign
    split_ifs <;> norm_num
  exact (pow_left_inj₀ (elen_nonneg _) zero_le_one two_ne_zero).1 (by rw [h2, one_pow])

theorem elen_le_of_mem_closedCell {u : Vec d} (hu : u ∈ closedCell d) : elen u ≤ d := by
  refine (elen_le_of_abs_le (by norm_num) hu).trans ?_
  have h : √(d : ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hd]
    rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
    exact le_self_pow₀ (by exact_mod_cast hd) two_ne_zero
  nlinarith [Real.sqrt_nonneg (d : ℝ)]

/-! ## The interpolation near a finite set of cells -/

/-- The corner values of `interp v` cut off to the corners of the cells of `N`. -/
noncomputable def localInterp (N : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) (y : Vec d) : ℝ :=
  ∑ q ∈ N.biUnion fun z => Finset.Icc z (z + 1), Interp.weight y q * Interp.cornerVal v q

theorem localInterp_eq {N : Finset (Fin d → ℤ)} (v : Contact d n → ℝ) {z : Fin d → ℤ}
    (hz : z ∈ N) {u : Vec d} (hu : u ∈ closedCell d) :
    localInterp N v (intVec z + u) = cellPoly (Interp.cornerVal v) z u := by
  have hy : intVec z + u - intVec z ∈ closedCell d := by rwa [add_sub_cancel_left]
  rw [← cornerInterp_eq_cellPoly _ hu, Interp.cornerInterp_eq_sum _ hy]
  unfold localInterp
  symm
  refine Finset.sum_subset (fun q hq => Finset.mem_biUnion.2 ⟨z, hz, hq⟩) fun q _ hq => ?_
  rw [Interp.weight_eq_zero hy hq, zero_mul]

theorem exists_lipschitz_localInterp (N : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) :
    ∃ C : ℝ≥0, LipschitzWith C (localInterp N v) := by
  set Q := N.biUnion fun z => Finset.Icc z (z + 1)
  set C : ℝ := ∑ q ∈ Q, d * √d * |Interp.cornerVal v q| with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun q _ => by positivity
  refine ⟨C.toNNReal, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
  rw [Real.coe_toNNReal C hC0, Real.dist_eq]
  unfold localInterp
  rw [← Finset.sum_sub_distrib, hC, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← sub_mul, abs_mul]
  have h1 : eucDist y y' ≤ √d * dist y y' := by
    rw [eucDist, ← elen_eq_sqrt, dist_eq_norm]
    exact elen_le_sqrt_mul_norm _
  have h2 := (Interp.abs_weight_sub_le y y' q).trans
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d))
  refine (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans_eq ?_
  ring

theorem hasCompactSupport_localInterp (N : Finset (Fin d → ℤ)) (v : Contact d n → ℝ) :
    HasCompactSupport (localInterp N v) := by
  set Q := N.biUnion fun z => Finset.Icc z (z + 1) with hQ
  refine HasCompactSupport.intro
    (K := ⋃ q ∈ Q, Metric.closedBall (fun i => (q i : ℝ) - 1 / 2) 1) ?_ fun y hy => ?_
  · exact Q.isCompact_biUnion fun q _ => isCompact_closedBall _ _
  · refine Finset.sum_eq_zero fun q hq => ?_
    have h : ∃ i, 1 ≤ |y i - ((q i : ℝ) - 1 / 2)| := by
      by_contra hc
      push Not at hc
      refine hy (Set.mem_iUnion₂.2 ⟨q, hq, ?_⟩)
      rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
      exact fun i => (Real.dist_eq _ _).trans_le (hc i).le
    obtain ⟨i, hi⟩ := h
    rw [show Interp.weight y q = 0 from
      Finset.prod_eq_zero (Finset.mem_univ i) (max_eq_left (sub_nonpos.2 hi)), zero_mul]

/-! ## The difference of the voltage and its interpolation -/

private theorem abs_mul_le_sq (x y : ℝ) : |x| * y ≤ (x ^ 2 + y ^ 2) / 2 := by
  have h := two_mul_le_add_sq |x| y
  rw [sq_abs] at h
  linarith

/-- The part of the sum that comes from `v - 𝓟v`, by pairing the two names of each terminal. -/
theorem abs_jump_sum_le (N1 N2 : Finset (Fin d → ℤ)) (h12 : N1 ⊆ N2)
    (hnb : ∀ z ∈ N1, ∀ a : Terminal d n, (nbr (z, a)).1 ∈ N2)
    (Z0 : Finset (Fin d → ℤ)) (hZ1 : Z0 ⊆ N1)
    (hZn : ∀ z ∈ Z0, ∀ a : Terminal d n, (nbr (z, a)).1 ∈ N1)
    (δ : Contact d n → ℝ) (D : (Fin d → ℤ) → Vec d) (hD : ∀ z ∉ Z0, D z = 0)
    (e b : (Fin d → ℤ) → ℝ) {β1 β2 : ℝ} (hβ1 : 0 ≤ β1) (hβ2 : 0 ≤ β2)
    (hDD : ∀ z ∈ N1, ∀ a : Terminal d n, |(D z - D (nbr (z, a)).1) a.dir| ≤
      2 * (e z + e (nbr (z, a)).1) * β1 + |b (nbr (z, a)).1| * β2)
    (hδ : ∀ z ∈ N1, ∑ a, contactArea d n * δ (glue z a) ^ 2 ≤ (4 * d + 2) * e z ^ 2) :
    |∑ z ∈ N1, ∑ a : Terminal d n, contactArea d n * δ (glue z a) * (D z ⬝ᵥ a.normal)| ≤
      (6 * d + 2) * β1 * (∑ z ∈ N2, e z ^ 2) +
        (2 * d + 1) * β2 * (√(∑ z ∈ N2, e z ^ 2) * √(∑ z ∈ N2, b z ^ 2)) := by
  have hω : 0 < contactArea d n := contactArea_pos d n
  set E2 := ∑ z ∈ N2, e z ^ 2 with hE2
  set B2 := ∑ z ∈ N2, b z ^ 2 with hB2
  set f : (Fin d → ℤ) × Terminal d n → ℝ := fun p =>
    contactArea d n * δ (glue p.1 p.2) * (D p.1 ⬝ᵥ p.2.normal) with hf
  set P : Finset ((Fin d → ℤ) × Terminal d n) := N1 ×ˢ Finset.univ with hP
  have hnorm : ∀ a : Terminal d n, ∀ x : Vec d, |x ⬝ᵥ a.normal| = |x a.dir| := by
    intro a x
    rw [Terminal.normal, dotProduct_single, abs_mul]
    have h : |a.sign| = 1 := by
      unfold Terminal.sign
      split_ifs <;> simp
    rw [h, mul_one]
  have hf0 : ∀ p, p.1 ∉ Z0 → f p = 0 := fun p hp => by
    simp only [hf, hD _ hp, zero_dotProduct, mul_zero]
  set σ : (Fin d → ℤ) × Terminal d n ≃ (Fin d → ℤ) × Terminal d n :=
    ⟨nbr, nbr, nbr_nbr, nbr_nbr⟩ with hσ
  have htsum : ∑' p, f p = ∑ p ∈ P, f p := by
    refine tsum_eq_sum fun p hp => hf0 p fun h => hp ?_
    exact Finset.mem_product.2 ⟨hZ1 h, Finset.mem_univ _⟩
  have htsum' : ∑' p, f (nbr p) = ∑ p ∈ P, f (nbr p) := by
    refine tsum_eq_sum fun p hp => hf0 _ fun h => hp ?_
    have h1 := hZn _ h (nbr p).2
    have h2 : nbr ((nbr p).1, (nbr p).2) = p := by rw [Prod.mk.eta, nbr_nbr]
    rw [h2] at h1
    exact Finset.mem_product.2 ⟨h1, Finset.mem_univ _⟩
  have hsw : ∑ p ∈ P, f (nbr p) = ∑ p ∈ P, f p := by
    rw [← htsum, ← htsum']
    exact σ.tsum_eq f
  set g : (Fin d → ℤ) × Terminal d n → ℝ := fun p =>
    contactArea d n * δ (glue p.1 p.2) * ((D p.1 - D (nbr p).1) ⬝ᵥ p.2.normal) with hg
  have h2 : ∑ p ∈ P, g p = 2 * ∑ p ∈ P, f p := by
    have h3 : ∀ p, g p = f p + f (nbr p) := by
      intro p
      have h4 : (nbr p).2.normal = -p.2.normal := normal_opposite p.2
      simp only [hg, hf, glue_nbr, h4, sub_dotProduct, dotProduct_neg]
      ring
    simp only [h3, Finset.sum_add_distrib, hsw, two_mul]
  have hsum : ∑ z ∈ N1, ∑ a : Terminal d n, contactArea d n * δ (glue z a) * (D z ⬝ᵥ a.normal) =
      ∑ p ∈ P, f p := (Finset.sum_product N1 Finset.univ f).symm
  -- the three sums
  have hS1 : ∑ p ∈ P, contactArea d n * δ (glue p.1 p.2) ^ 2 ≤ (4 * d + 2) * E2 := by
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum hδ).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg h12 fun _ _ _ => sq_nonneg _) (by positivity)
  have hown : ∀ c : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ c z) →
      ∑ p ∈ P, contactArea d n * c p.1 ≤ 2 * d * ∑ z ∈ N2, c z := by
    intro c hc
    rw [Finset.sum_product]
    have h : ∀ z, ∑ _a : Terminal d n, contactArea d n * c z = 2 * d * c z := fun z => by
      rw [← Finset.sum_mul, sum_contactArea]
    simp only [h, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg h12 fun z _ _ => hc z) (by positivity)
  have hnbr : ∀ c : (Fin d → ℤ) → ℝ, (∀ z, 0 ≤ c z) →
      ∑ p ∈ P, contactArea d n * c (nbr p).1 ≤ 2 * d * ∑ z ∈ N2, c z := by
    intro c hc
    rw [Finset.sum_product_right]
    have h : ∀ a : Terminal d n, ∑ z ∈ N1, contactArea d n * c (nbr (z, a)).1 ≤
        contactArea d n * ∑ z ∈ N2, c z := by
      intro a
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hω.le
      have hinj : Set.InjOn (fun z => (nbr (z, a)).1) N1 := by
        intro z _ z' _ h
        unfold nbr at h
        dsimp only at h
        split_ifs at h
        · exact add_right_cancel h
        · exact sub_left_injective h
      rw [← Finset.sum_image (f := c) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun z _ _ => hc z
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact hnb z hz a
    refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
    rw [← Finset.sum_mul, sum_contactArea]
  set T1 := ∑ p ∈ P, contactArea d n * (|δ (glue p.1 p.2)| * (e p.1 + e (nbr p).1)) with hT1
  set T2 := ∑ p ∈ P, contactArea d n * (|δ (glue p.1 p.2)| * |b (nbr p).1|) with hT2
  have hbound : |∑ p ∈ P, g p| ≤ 2 * β1 * T1 + β2 * T2 := by
    rw [hT1, hT2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp1 := (Finset.mem_product.1 hp).1
    have h3 := hDD p.1 hp1 p.2
    rw [Prod.mk.eta] at h3
    have h5 : |g p| = contactArea d n * |δ (glue p.1 p.2)| *
        |(D p.1 - D (nbr p).1) p.2.dir| := by
      simp only [hg, abs_mul, hnorm, abs_of_pos hω]
    rw [h5]
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hω.le (abs_nonneg _))).trans_eq ?_
    ring
  have hT1le : T1 ≤ (6 * d + 2) * E2 := by
    have h : ∀ p ∈ P, contactArea d n * (|δ (glue p.1 p.2)| * (e p.1 + e (nbr p).1)) ≤
        contactArea d n * δ (glue p.1 p.2) ^ 2 + contactArea d n * e p.1 ^ 2 / 2 +
          contactArea d n * e (nbr p).1 ^ 2 / 2 := by
      intro p _
      have h1 := abs_mul_le_sq (δ (glue p.1 p.2)) (e p.1)
      have h2 := abs_mul_le_sq (δ (glue p.1 p.2)) (e (nbr p).1)
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hω.le
      linear_combination h3
    refine (Finset.sum_le_sum h).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    have h1 := hown (fun z => e z ^ 2) fun z => sq_nonneg _
    have h2 := hnbr (fun z => e z ^ 2) fun z => sq_nonneg _
    rw [← hE2] at h1 h2
    linear_combination hS1 + (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2
  have hT2le : T2 ≤ (4 * d + 2) * (√E2 * √B2) := by
    have hE20 : 0 ≤ E2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hB20 : 0 ≤ B2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : T2 ^ 2 ≤ (∑ p ∈ P, contactArea d n * δ (glue p.1 p.2) ^ 2) *
        ∑ p ∈ P, contactArea d n * b (nbr p).1 ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun p _ => mul_nonneg hω.le (sq_nonneg _))
        (fun p _ => mul_nonneg hω.le (sq_nonneg _)) fun p _ => le_of_eq ?_
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have h2 := hnbr (fun z => b z ^ 2) fun z => sq_nonneg _
    rw [← hB2] at h2
    have h3 : T2 ^ 2 ≤ ((4 * d + 2) * (√E2 * √B2)) ^ 2 := by
      refine h1.trans ((mul_le_mul hS1 h2 (Finset.sum_nonneg fun p _ =>
        mul_nonneg hω.le (sq_nonneg _)) (by positivity)).trans ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt hE20, Real.sq_sqrt hB20]
      have h4 : (4 * (d : ℝ) + 2) * (2 * d) ≤ (4 * d + 2) ^ 2 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hE20 hB20)
      linear_combination h5
    exact le_of_sq_le_sq h3 (by positivity)
  rw [hsum]
  rw [h2, abs_mul, abs_two] at hbound
  have h6 := mul_le_mul_of_nonneg_left hT1le (mul_nonneg zero_le_two hβ1)
  have h7 := mul_le_mul_of_nonneg_left hT2le hβ2
  linear_combination (1 / 2 : ℝ) * hbound + (1 / 2 : ℝ) * h6 + (1 / 2 : ℝ) * h7

/-! ## The whole skew part -/

/-- The integral part: the fluxes of the interpolation against `b_C K ∇η(c_C)`. -/
theorem abs_flux_sum_le (hd : 1 ≤ d) (v : Contact d n → ℝ) {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {K : Mat d} (hK : Kᵀ = -K) (Z0 N1 N2 : Finset (Fin d → ℤ))
    (hZ0 : ∀ z, ∀ u ∈ closedCell d, intVec z + u ∈ tsupport η → z ∈ Z0) (hZ1 : Z0 ⊆ N1)
    (h12 : N1 ⊆ N2) (e : (Fin d → ℤ) → ℝ) (he : ∀ z, 0 ≤ e z)
    (h1 : ∀ z ∈ N2, ∀ u ∈ closedCell d,
      |interp v (intVec z + u) - areaMean (cellVolt v z)| ≤ 2 * e z)
    (h2 : ∀ z ∈ N2, ∀ u ∈ closedCell d, ∀ i, |cellPart (Interp.cornerVal v) z i u| ≤ e z)
    {β1 β2 : ℝ} (hβ1 : 0 ≤ β1) (hβ2 : 0 ≤ β2) (hG1 : ∀ y, elen (K *ᵥ vecGrad η y) ≤ β1)
    (hG2 : ∀ y y', elen (K *ᵥ vecGrad η y - K *ᵥ vecGrad η y') ≤ β2 * elen (y - y')) :
    |∑ z ∈ N1, ∑ i, areaMean (cellVolt v z) * (K *ᵥ vecGrad η (intVec z)) i *
        cellPart (Interp.cornerVal v) z i 0| ≤
      2 * d * β1 * (∑ z ∈ N2, e z ^ 2) + d * β2 * (2 * (∑ z ∈ N2, e z ^ 2) +
        √(∑ z ∈ N2, e z ^ 2) * √(∑ z ∈ N2, areaMean (cellVolt v z) ^ 2)) := by
  set b : (Fin d → ℤ) → ℝ := fun z => areaMean (cellVolt v z) with hb
  set G : Vec d → Vec d := fun y => K *ᵥ vecGrad η y with hG
  set E2 := ∑ z ∈ N2, e z ^ 2 with hE2
  set B2 := ∑ z ∈ N2, b z ^ 2 with hB2
  set W := localInterp N2 v with hW
  obtain ⟨C, hC⟩ := exists_lipschitz_localInterp N2 v
  have hWc : HasCompactSupport W := hasCompactSupport_localInterp N2 v
  have hibp := integral_mul_skew_lineDeriv hC hWc hη hηc hK
  rw [← hW] at hibp
  -- the integrand is supported on the cells of `N1`
  set H : Vec d → ℝ := fun y => W y * ∑ i, G y i * lineDeriv ℝ W y (Pi.single i 1) with hH
  change ∫ y, H y = 0 at hibp
  have hGc : ∀ i, Continuous fun y => G y i := fun i =>
    (contDiff_pi.1 (contDiff_mulVec_vecGrad hη K) i).continuous
  have hHint : Integrable H := by
    have h3 : H = fun y => ∑ i, (W y * G y i) * lineDeriv ℝ W y (Pi.single i 1) := by
      funext y
      simp only [hH, Finset.mul_sum, mul_assoc]
    rw [h3]
    refine integrable_finsetSum _ fun i _ => ?_
    have h4 : Integrable fun y => W y * G y i :=
      (hC.continuous.mul (hGc i)).integrable_of_hasCompactSupport hWc.mul_right
    exact h4.mul_bdd (hC.memLp_lineDeriv (Pi.single i 1)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => norm_lineDeriv_le_of_lipschitz ℝ hC)
  set cell : (Fin d → ℤ) → Set (Vec d) := fun z =>
    Set.univ.pi fun i => Set.Ico ((z i : ℝ) - 1 / 2) (z i + 1 / 2) with hcell
  have hmem : ∀ y z, y ∈ cell z ↔ cellIndex y = z := by
    intro y z
    simp only [hcell, Set.mem_univ_pi, Set.mem_Ico, funext_iff, cellIndex, Int.floor_eq_iff]
    refine forall_congr' fun i => ?_
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hsub : ∀ y z, y ∈ cell z → y - intVec z ∈ closedCell d := by
    intro y z hy i
    have h := hy i (Set.mem_univ i)
    rw [abs_le, Pi.sub_apply]
    simp only [intVec]
    constructor <;> linarith [h.1, h.2]
  have hGz : ∀ y, y ∉ tsupport η → G y = 0 := by
    intro y hy
    have h0 : fderiv ℝ η y = 0 := by
      have h3 : η =ᶠ[nhds y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
      rw [h3.fderiv_eq]
      simp
    have h4 : vecGrad η y = 0 := by
      funext j
      simp [vecGrad, h0]
    simp only [hG, h4, mulVec_zero]
  have hmeas : ∀ z, MeasurableSet (cell z) := fun z =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hsplit : ∫ y, H y = ∑ z ∈ N1, ∫ y in cell z, H y := by
    have h3 : H = fun y => ∑ z ∈ N1, (cell z).indicator H y := by
      funext y
      by_cases hy : y ∈ tsupport η
      · have h4 : cellIndex y ∈ N1 := by
          have h5 := (hmem y (cellIndex y)).2 rfl
          exact hZ1 (hZ0 _ _ (hsub _ _ h5) (by rwa [add_sub_cancel]))
        rw [Finset.sum_eq_single_of_mem _ h4 fun z _ hz => ?_]
        · exact (Set.indicator_of_mem ((hmem _ _).2 rfl) H).symm
        · exact Set.indicator_of_notMem (fun h => hz ((hmem _ _).1 h).symm) H
      · have h4 : H y = 0 := by
          simp only [hH, hGz y hy, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
        rw [h4]
        refine (Finset.sum_eq_zero fun z _ => ?_).symm
        rw [Set.indicator_apply_eq_zero]
        exact fun _ => h4
    conv_lhs => rw [h3]
    rw [integral_finsetSum _ fun z _ => hHint.indicator (hmeas z)]
    exact Finset.sum_congr rfl fun z _ => integral_indicator (hmeas z)
  -- the integral over one cell
  set Ic : Set (Vec d) := Set.univ.pi fun _ : Fin d => Set.Ioo (-(1 / 2) : ℝ) (1 / 2) with hIc
  have hae : ∀ᵐ u ∂(volume.restrict (closedCell d)), u ∈ Ic := by
    have h3 : Ic =ᵐ[volume] closedCell d := by
      rw [hIc, closedCell_eq_pi, volume_pi]
      have h4 := Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
        (f := fun _ => -(1 / 2 : ℝ)) (g := fun _ => (1 / 2 : ℝ))
      rwa [← Set.pi_univ_Icc] at h4
    rw [← Measure.restrict_congr_set h3]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have hIcc : ∀ u ∈ Ic, u ∈ closedCell d := by
    intro u hu i
    have h := hu i (Set.mem_univ i)
    exact abs_le.2 ⟨h.1.le, h.2.le⟩
  have hcellint : ∀ z ∈ N1, ∫ y in cell z, H y = ∫ u in closedCell d,
      cellPoly (Interp.cornerVal v) z u *
        ∑ i, G (intVec z + u) i * cellPart (Interp.cornerVal v) z i u := by
    intro z hz
    have h3 : cell z =ᵐ[volume] (fun y => y - intVec z) ⁻¹' closedCell d := by
      have h4 : (fun y => y - intVec z) ⁻¹' closedCell d =
          Set.univ.pi fun i => Set.Icc ((z i : ℝ) - 1 / 2) (z i + 1 / 2) := by
        ext y
        simp only [Set.mem_preimage, closedCell, Set.mem_ofPred_eq, Set.mem_univ_pi,
          Set.mem_Icc, abs_le, Pi.sub_apply, intVec]
        refine forall_congr' fun i => ?_
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rw [h4, volume_pi]
      have h7 := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
        (f := fun i => (z i : ℝ) - 1 / 2) (g := fun i => (z i : ℝ) + 1 / 2)
      rwa [← Set.pi_univ_Icc] at h7
    rw [setIntegral_congr_set h3]
    have h5 := (measurePreserving_add_right volume (intVec z)).setIntegral_preimage_emb
      (MeasurableEquiv.addRight (intVec z)).measurableEmbedding H
      ((fun y => y - intVec z) ⁻¹' closedCell d)
    have h6 : (fun x => x + intVec z) ⁻¹' ((fun y => y - intVec z) ⁻¹' closedCell d) =
        closedCell d := by
      ext u
      simp
    rw [h6] at h5
    rw [← h5]
    refine integral_congr_ae ?_
    filter_upwards [hae] with u hu
    have hu' := hIcc u hu
    have hzN : z ∈ N2 := h12 hz
    have h7 : W (intVec z + u) = cellPoly (Interp.cornerVal v) z u := localInterp_eq v hzN hu'
    have h8 : ∀ i, lineDeriv ℝ W (intVec z + u) (Pi.single i 1) =
        cellPart (Interp.cornerVal v) z i u := by
      intro i
      have h9 : (fun s : ℝ => W (intVec z + u + s • Pi.single i 1)) =ᶠ[nhds 0]
          fun s => cellPoly (Interp.cornerVal v) z u +
            s * cellPart (Interp.cornerVal v) z i u := by
        have h10 : ∀ᶠ s : ℝ in nhds 0, u + s • Pi.single i 1 ∈ Ic := by
          have h11 : Continuous fun s : ℝ => u + s • (Pi.single i 1 : Vec d) := by fun_prop
          refine h11.continuousAt.preimage_mem_nhds ?_
          rw [zero_smul, add_zero]
          exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).mem_nhds hu
        filter_upwards [h10] with s hs
        rw [add_assoc, hW, localInterp_eq v hzN (hIcc _ hs), cellPoly_add_single]
      have h12' : HasDerivAt (fun s : ℝ => cellPoly (Interp.cornerVal v) z u +
          s * cellPart (Interp.cornerVal v) z i u) (cellPart (Interp.cornerVal v) z i u) 0 := by
        simpa only [one_mul] using
          ((hasDerivAt_id' (0 : ℝ)).mul_const (cellPart (Interp.cornerVal v) z i u)).const_add
            (cellPoly (Interp.cornerVal v) z u)
      exact (h12'.congr_of_eventuallyEq h9).deriv
    have h13 : intVec z + u = u + intVec z := add_comm _ _
    simp only [hH, ← h13, h7, h8]
  -- the comparison on one cell
  have hGcont : ∀ z i, Continuous fun u : Vec d => G (intVec z + u) i := fun z i =>
    (hGc i).comp (continuous_const.add continuous_id)
  have hpc : ∀ z i, Continuous fun u : Vec d => cellPart (Interp.cornerVal v) z i u := fun z i =>
    continuous_cellPart _ z i
  have hcint : ∀ (F : Vec d → ℝ), Continuous F → IntegrableOn F (closedCell d) := fun F hF =>
    ContinuousOn.integrableOn_compact isCompact_closedCell hF.continuousOn
  have hcell1 : ∀ z ∈ N1,
      |(∑ i, b z * G (intVec z) i * cellPart (Interp.cornerVal v) z i 0) -
        ∫ y in cell z, H y| ≤
      2 * d * β1 * e z ^ 2 + d * β2 * (|b z| * e z + 2 * e z ^ 2) := by
    intro z hz
    have hzN : z ∈ N2 := h12 hz
    have hA : ∑ i, b z * G (intVec z) i * cellPart (Interp.cornerVal v) z i 0 =
        ∫ u in closedCell d,
          ∑ i, b z * G (intVec z) i * cellPart (Interp.cornerVal v) z i u := by
      have hpi : ∀ i, IntegrableOn (fun u =>
          b z * G (intVec z) i * cellPart (Interp.cornerVal v) z i u) (closedCell d) := fun i =>
        hcint _ (continuous_const.mul (hpc z i))
      rw [integral_finsetSum _ fun i _ => hpi i]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, setIntegral_cellPart]
    have hi1 : IntegrableOn (fun u =>
        ∑ i, b z * G (intVec z) i * cellPart (Interp.cornerVal v) z i u) (closedCell d) :=
      hcint _ (continuous_finsetSum _ fun i _ => continuous_const.mul (hpc z i))
    have hi2 : IntegrableOn (fun u => cellPoly (Interp.cornerVal v) z u *
        ∑ i, G (intVec z + u) i * cellPart (Interp.cornerVal v) z i u) (closedCell d) :=
      hcint _ ((continuous_cellPoly _ z).mul
        (continuous_finsetSum _ fun i _ => (hGcont z i).mul (hpc z i)))
    rw [hA, hcellint z hz, ← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 2 * d * β1 * e z ^ 2 +
      d * β2 * (|b z| * e z + 2 * e z ^ 2)) ?_ fun u hu => ?_).trans_eq ?_
    · rw [volume_closedCell]; exact ENNReal.one_lt_top
    swap
    · rw [measureReal_def, volume_closedCell, ENNReal.toReal_one, mul_one]
    set V := cellPoly (Interp.cornerVal v) z u with hV
    set p : Vec d := fun i => cellPart (Interp.cornerVal v) z i u with hp
    have hVb : |V - b z| ≤ 2 * e z := by
      have h3 := h1 z hzN u hu
      have h4 : interp v (intVec z + u) = V := cornerInterp_eq_cellPoly _ hu
      rwa [h4] at h3
    have h5 : ∑ i, b z * G (intVec z) i * p i - V * ∑ i, G (intVec z + u) i * p i =
        (b z • G (intVec z) - V • G (intVec z + u)) ⬝ᵥ p := by
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct, dotProduct,
        smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hsq : √(d : ℝ) * √d = d := Real.mul_self_sqrt hdR
    have hs1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hd)
    have hpn : elen p ≤ √d * e z := elen_le_of_abs_le (he z) fun i => h2 z hzN u hu i
    have hun : elen u ≤ √d * (1 / 2) := elen_le_of_abs_le (by norm_num) hu
    have hdiff : elen (b z • G (intVec z) - V • G (intVec z + u)) ≤
        2 * e z * β1 + (|b z| + 2 * e z) * (β2 * (√d * (1 / 2))) := by
      have h6 : b z • G (intVec z) - V • G (intVec z + u) =
          (b z - V) • G (intVec z) + V • (G (intVec z) - G (intVec z + u)) := by module
      rw [h6]
      refine (elen_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [elen_smul, abs_sub_comm]
        exact mul_le_mul hVb (hG1 _) (elen_nonneg _) (mul_nonneg zero_le_two (he z))
      · rw [elen_smul]
        have h7 : |V| ≤ |b z| + 2 * e z := by
          have h8 := abs_add_le (b z) (V - b z)
          rw [add_sub_cancel] at h8
          linarith
        have h9 : elen (G (intVec z) - G (intVec z + u)) ≤ β2 * (√d * (1 / 2)) := by
          refine (hG2 _ _).trans (mul_le_mul_of_nonneg_left ?_ hβ2)
          rw [sub_add_cancel_left, elen_neg]
          exact hun
        exact mul_le_mul h7 h9 (elen_nonneg _)
          (add_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (he z)))
    have hRHS : 0 ≤ 2 * e z * β1 + (|b z| + 2 * e z) * (β2 * (√d * (1 / 2))) :=
      (elen_nonneg _).trans hdiff
    rw [Real.norm_eq_abs, h5]
    refine (abs_dotProduct_le_elen _ _).trans
      ((mul_le_mul hdiff hpn (elen_nonneg _) hRHS).trans ?_)
    have h10 : (2 * e z * β1 + (|b z| + 2 * e z) * (β2 * (√d * (1 / 2)))) * (√d * e z) =
        2 * √d * β1 * e z ^ 2 + (√d * √d) / 2 * β2 * (|b z| * e z + 2 * e z ^ 2) := by ring
    rw [h10, hsq]
    have h11 : √(d : ℝ) ≤ d := by
      calc √(d : ℝ) = √d * 1 := (mul_one _).symm
        _ ≤ √d * √d := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg _)
        _ = d := hsq
    have h12'' : 2 * √d * β1 * e z ^ 2 ≤ 2 * d * β1 * e z ^ 2 := by
      have := mul_nonneg hβ1 (sq_nonneg (e z))
      nlinarith
    have h13 : 0 ≤ β2 * (|b z| * e z + 2 * e z ^ 2) :=
      mul_nonneg hβ2 (add_nonneg (mul_nonneg (abs_nonneg _) (he z))
        (mul_nonneg zero_le_two (sq_nonneg _)))
    have h14 := mul_le_mul_of_nonneg_right (show (d : ℝ) / 2 ≤ d by linarith) h13
    linear_combination h12'' + h14
  have hfin : (∑ z ∈ N1, ∑ i, b z * G (intVec z) i * cellPart (Interp.cornerVal v) z i 0) =
      ∑ z ∈ N1, ((∑ i, b z * G (intVec z) i * cellPart (Interp.cornerVal v) z i 0) -
        ∫ y in cell z, H y) := by
    rw [Finset.sum_sub_distrib, ← hsplit, hibp, sub_zero]
  change |∑ z ∈ N1, ∑ i, b z * G (intVec z) i * cellPart (Interp.cornerVal v) z i 0| ≤ _
  rw [hfin]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell1).trans ?_)
  have hE : ∑ z ∈ N1, e z ^ 2 ≤ E2 :=
    Finset.sum_le_sum_of_subset_of_nonneg h12 fun _ _ _ => sq_nonneg _
  have hBE : ∑ z ∈ N1, |b z| * e z ≤ √E2 * √B2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg h12 fun z _ _ =>
      mul_nonneg (abs_nonneg _) (he z)).trans ?_
    have h3 := Real.sum_mul_le_sqrt_mul_sqrt N2 e fun z => |b z|
    simp only [sq_abs] at h3
    simpa only [mul_comm] using h3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine add_le_add (mul_le_mul_of_nonneg_left hE (mul_nonneg (mul_nonneg zero_le_two hd0) hβ1))
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hd0 hβ2))
  linear_combination hBE + 2 * hE

/-- The skew part, for cells on which `𝓟v` and `v` are within `e_C` of a number. -/
theorem abs_skew_sum_le (hd : 1 ≤ d) (v : Contact d n → ℝ) {η : Vec d → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {K : Mat d} (hK : Kᵀ = -K) (Z0 N1 N2 : Finset (Fin d → ℤ))
    (hZ0 : ∀ z, ∀ u ∈ closedCell d, intVec z + u ∈ tsupport η → z ∈ Z0)
    (hN1 : N1 = Z0.biUnion (latticeBox 1)) (hN2 : N2 = N1.biUnion (latticeBox 1))
    (e bm : (Fin d → ℤ) → ℝ) (he : ∀ z, 0 ≤ e z)
    (h1 : ∀ z ∈ N2, ∀ u ∈ closedCell d, |interp v (intVec z + u) - bm z| ≤ e z)
    (h2 : ∀ z ∈ N2, ∀ u ∈ closedCell d, ∀ u' ∈ closedCell d,
      |interp v (intVec z + u) - interp v (intVec z + u')| ≤
        e z * eucDist (intVec z + u) (intVec z + u'))
    (h3 : ∀ z ∈ N2, areaNormSq (fun a => cellVolt v z a - bm z) ≤ e z ^ 2)
    {β1 β2 : ℝ} (hβ1 : 0 ≤ β1) (hβ2 : 0 ≤ β2) (hG1 : ∀ y, elen (K *ᵥ vecGrad η y) ≤ β1)
    (hG2 : ∀ y y', elen (K *ᵥ vecGrad η y - K *ᵥ vecGrad η y') ≤ β2 * elen (y - y')) :
    |∑ z ∈ N1, areaMean (cellVolt v z) * ∑ a : Terminal d n,
        contactArea d n * cellVolt v z a * ((K *ᵥ vecGrad η (intVec z)) ⬝ᵥ a.normal)| ≤
      10 * d * (β1 * (∑ z ∈ N2, e z ^ 2) + β2 * ((∑ z ∈ N2, e z ^ 2) +
        √(∑ z ∈ N2, e z ^ 2) * √(∑ z ∈ N2, areaMean (cellVolt v z) ^ 2))) := by
  set b : (Fin d → ℤ) → ℝ := fun z => areaMean (cellVolt v z) with hb
  set G : Vec d → Vec d := fun y => K *ᵥ vecGrad η y with hG
  set E2 := ∑ z ∈ N2, e z ^ 2 with hE2
  set B2 := ∑ z ∈ N2, b z ^ 2 with hB2
  set f := Interp.cornerVal v with hf
  set δ : Contact d n → ℝ := fun x => v x - interp v x.point with hδ
  set D : (Fin d → ℤ) → Vec d := fun z => b z • G (intVec z) with hD
  have hsub : ∀ (S : Finset (Fin d → ℤ)), S ⊆ S.biUnion (latticeBox 1) := fun S z hz =>
    Finset.mem_biUnion.2 ⟨z, hz, Interp.self_mem_latticeBox 1 z⟩
  have hZ1 : Z0 ⊆ N1 := hN1 ▸ hsub Z0
  have h12 : N1 ⊆ N2 := hN2 ▸ hsub N1
  have hnb : ∀ z ∈ N1, ∀ a : Terminal d n, (nbr (z, a)).1 ∈ N2 := fun z hz a => by
    rw [hN2]
    exact Finset.mem_biUnion.2 ⟨z, hz, nbr_fst_mem (z, a)⟩
  have hZn : ∀ z ∈ Z0, ∀ a : Terminal d n, (nbr (z, a)).1 ∈ N1 := fun z hz a => by
    rw [hN1]
    exact Finset.mem_biUnion.2 ⟨z, hz, nbr_fst_mem (z, a)⟩
  have h0 : (0 : Vec d) ∈ closedCell d := fun i => by simp
  have hD0 : ∀ z ∉ Z0, D z = 0 := by
    intro z hz
    have h4 : intVec z ∉ tsupport η := fun h => hz (hZ0 z 0 h0 (by rwa [add_zero]))
    have h5 : fderiv ℝ η (intVec z) = 0 := by
      have h6 : η =ᶠ[nhds (intVec z)] 0 := notMem_tsupport_iff_eventuallyEq.1 h4
      rw [h6.fderiv_eq]
      simp
    have h7 : vecGrad η (intVec z) = 0 := by
      funext j
      simp [vecGrad, h5]
    simp only [hD, hG, h7, mulVec_zero, smul_zero]
  have hbm : ∀ z ∈ N2, |b z - bm z| ≤ e z := by
    intro z hz
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have h4 : areaMean (fun a => cellVolt v z a - bm z) = b z - bm z := by
      simp only [hb, areaMean, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_contactArea]
      rw [inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero hd0)]
    rw [← h4]
    exact abs_le_of_sq_le_sq ((W9.sq_areaMean_le hd _).trans (h3 z hz)) (he z)
  have hVp : ∀ z ∈ N2, ∀ u ∈ closedCell d, |interp v (intVec z + u) - b z| ≤ 2 * e z := by
    intro z hz u hu
    have h4 := abs_sub_le (interp v (intVec z + u)) (bm z) (b z)
    have h5 := hbm z hz
    rw [abs_sub_comm] at h5
    linarith [h1 z hz u hu]
  have hpart : ∀ z ∈ N2, ∀ u ∈ closedCell d, ∀ i, |cellPart f z i u| ≤ e z := by
    intro z hz u hu i
    set w : Vec d := Function.update u i (-(1 / 2)) with hw
    have hwc : w ∈ closedCell d := fun j => by
      rcases eq_or_ne j i with h | h
      · rw [hw, h, Function.update_self]
        norm_num
      · rw [hw, Function.update_of_ne h]
        exact hu j
    have hwc' : w + (1 : ℝ) • Pi.single i 1 ∈ closedCell d := fun j => by
      rcases eq_or_ne j i with h | h
      · rw [h, hw]
        norm_num
      · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero]
        exact hwc j
    have h4 : cellPart f z i u = cellPart f z i w := by
      have h5 : w + (u i + 1 / 2) • Pi.single i 1 = u := by
        funext j
        rcases eq_or_ne j i with h | h
        · rw [h, hw]
          simp only [Pi.add_apply, Function.update_self, Pi.smul_apply, Pi.single_eq_same,
            smul_eq_mul, mul_one]
          ring
        · rw [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero, add_zero, hw,
            Function.update_of_ne h]
      conv_lhs => rw [← h5]
      exact cellPart_update f z i w _
    have h6 := h2 z hz _ hwc' _ hwc
    have h7 : ∀ x ∈ closedCell d, interp v (intVec z + x) = cellPoly f z x := fun x hx =>
      cornerInterp_eq_cellPoly f hx
    rw [h7 _ hwc', h7 _ hwc, cellPoly_add_single, one_mul, add_sub_cancel_left] at h6
    have h8 : eucDist (intVec z + (w + (1 : ℝ) • Pi.single i 1)) (intVec z + w) = 1 := by
      rw [eucDist, ← elen_eq_sqrt, add_sub_add_left_eq_sub, add_sub_cancel_left, one_smul]
      have h9 : elen (Pi.single i 1 : Vec d) ^ 2 = 1 := by
        rw [elen_sq, vecNormSq, vecDot_eq_dotProduct, single_dotProduct, Pi.single_eq_same,
          one_mul]
      exact (pow_left_inj₀ (elen_nonneg _) zero_le_one two_ne_zero).1 (by rw [h9, one_pow])
    rw [h4]
    rwa [h8, mul_one] at h6
  -- the two parts of the sum
  have hptm : ∀ z (a : Terminal d n), interp v (glue z a).point = cellPoly f z a.point := by
    intro z a
    rw [glue_point]
    exact cornerInterp_eq_cellPoly f (point_mem_closedCell a)
  have hsplit : ∀ z, b z * ∑ a : Terminal d n,
      contactArea d n * cellVolt v z a * (G (intVec z) ⬝ᵥ a.normal) =
      (∑ i, b z * G (intVec z) i * cellPart f z i 0) +
        ∑ a : Terminal d n, contactArea d n * δ (glue z a) * (D z ⬝ᵥ a.normal) := by
    intro z
    have h4 : ∑ i, b z * G (intVec z) i * cellPart f z i 0 = b z * ∑ a : Terminal d n,
        contactArea d n * cellPoly f z a.point * (G (intVec z) ⬝ᵥ a.normal) := by
      simp only [← sum_terminal_cellPoly (n := n) f z, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h4]
    simp only [hD, smul_dotProduct, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hδ, hptm, cellVolt]
    ring
  have hjump := abs_jump_sum_le (n := n) N1 N2 h12 hnb Z0 hZ1 hZn δ D hD0 e b hβ1 hβ2 ?_ ?_
  · have hflux := abs_flux_sum_le hd v hη hηc hK Z0 N1 N2 hZ0 hZ1 h12 e he hVp hpart hβ1 hβ2
      hG1 hG2
    change |∑ z ∈ N1, b z * ∑ a : Terminal d n,
      contactArea d n * cellVolt v z a * (G (intVec z) ⬝ᵥ a.normal)| ≤ _
    simp only [hsplit, Finset.sum_add_distrib]
    refine (abs_add_le _ _).trans ((add_le_add hflux hjump).trans ?_)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hE0 : 0 ≤ E2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hEB : 0 ≤ √E2 * √B2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have t1 := mul_le_mul_of_nonneg_right (show (8 : ℝ) * d + 2 ≤ 10 * d by linarith)
      (mul_nonneg hβ1 hE0)
    have t2 := mul_le_mul_of_nonneg_right (show (3 : ℝ) * d + 1 ≤ 10 * d by linarith)
      (mul_nonneg hβ2 hEB)
    have t3 := mul_le_mul_of_nonneg_right (show (2 : ℝ) * d ≤ 10 * d by linarith)
      (mul_nonneg hβ2 hE0)
    change 2 * d * β1 * E2 + d * β2 * (2 * E2 + √E2 * √B2) +
      ((6 * d + 2) * β1 * E2 + (2 * d + 1) * β2 * (√E2 * √B2)) ≤
      10 * d * (β1 * E2 + β2 * (E2 + √E2 * √B2))
    linear_combination t1 + t2 + t3
  · intro z hz a
    set z' := (nbr (z, a)).1 with hz'
    have hz'2 : z' ∈ N2 := hnb z hz a
    have hp : intVec z' + a.opposite.point = intVec z + a.point := by
      have h4 := congrArg Contact.point (glue_nbr (z, a))
      rwa [glue_point, glue_point] at h4
    have h5 : |b z - b z'| ≤ 2 * e z + 2 * e z' := by
      have h6 := hVp z (h12 hz) a.point (point_mem_closedCell a)
      have h7 := hVp z' hz'2 a.opposite.point (point_mem_closedCell _)
      rw [hp] at h7
      have h8 := abs_sub_le (b z) (interp v (intVec z + a.point)) (b z')
      rw [abs_sub_comm (b z) (interp v (intVec z + a.point))] at h8
      linarith
    have h9 : (D z - D z') a.dir =
        (b z - b z') * G (intVec z) a.dir + b z' * (G (intVec z) - G (intVec z')) a.dir := by
      simp only [hD, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h9]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, show 2 * (e z + e z') = 2 * e z + 2 * e z' by ring]
      exact mul_le_mul h5 ((abs_apply_le_elen _ _).trans (hG1 _)) (abs_nonneg _)
        (add_nonneg (mul_nonneg zero_le_two (he z)) (mul_nonneg zero_le_two (he z')))
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_apply_le_elen _ _).trans ((hG2 _ _).trans_eq ?_))
        (abs_nonneg _)
      have h10 : elen (intVec z - intVec z') = 1 := elen_intVec_sub_nbr (z, a)
      rw [h10, mul_one]
  · intro z hz
    have hz2 : z ∈ N2 := h12 hz
    have h4 : ∀ a : Terminal d n, contactArea d n * δ (glue z a) ^ 2 ≤
        2 * (contactArea d n * (cellVolt v z a - bm z) ^ 2) +
          contactArea d n * (2 * e z ^ 2) := by
      intro a
      have h5 : δ (glue z a) = (cellVolt v z a - bm z) - (interp v (glue z a).point - bm z) := by
        simp only [hδ, cellVolt]
        ring
      have h6 : |interp v (glue z a).point - bm z| ≤ e z := by
        rw [glue_point]
        exact h1 z hz2 _ (point_mem_closedCell a)
      have h7 := pow_le_pow_left₀ (abs_nonneg _) h6 2
      rw [sq_abs] at h7
      have h8 := sq_nonneg ((cellVolt v z a - bm z) + (interp v (glue z a).point - bm z))
      have h9 : δ (glue z a) ^ 2 ≤ 2 * (cellVolt v z a - bm z) ^ 2 + 2 * e z ^ 2 := by
        rw [h5]
        linear_combination h8 + 2 * h7
      refine (mul_le_mul_of_nonneg_left h9 (contactArea_pos d n).le).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun a _ => h4 a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_contactArea]
    have h5 : ∑ a : Terminal d n, contactArea d n * (cellVolt v z a - bm z) ^ 2 ≤ e z ^ 2 := by
      refine le_trans (le_of_eq ?_) (h3 z hz2)
      unfold areaNormSq
      simp only [Real.norm_eq_abs, sq_abs]
    linear_combination 2 * h5

end HDHC.K11
