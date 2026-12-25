module

public import HDHC.Statements.Compact.StartSet
public import HDHC.Proofs.Compact.IsotropicContraction
public import HDHC.Proofs.Compact.StartSet.Sums

/-!
# The hypothesis (6.5) for isotropic data

Proof of `StartSet.Stmt`, node C6b. The set `D` consists of the terminals of the cells within
`(2K)^(b+2) t^(1/2+δ)` of `x₀`. Off `D` the contraction C6a is applied on `I` nested boxes. In place
of the split into a likely and an unlikely event of the paper, the weights are removed by
Cauchy-Schwarz over all samples; the polynomial loss is paid by `I`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace K7

/-- A finite set of cells near a point. -/
private theorem exists_cells {d : ℕ} (x₀ : Vec d) {R : ℝ} (hR : 1 ≤ R) :
    ∃ Z : Finset (Fin d → ℤ), (Z.card : ℝ) ≤ (5 * R) ^ d ∧
      ∀ z : Fin d → ℤ, ‖intVec z - x₀‖ ≤ R + 1 / 2 → z ∈ Z := by
  refine ⟨Finset.Icc (fun i => ⌈x₀ i - (R + 1 / 2)⌉) (fun i => ⌊x₀ i + (R + 1 / 2)⌋), ?_, ?_⟩
  · rw [Pi.card_Icc, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    rw [Int.card_Icc]
    have h1 := Int.floor_le (x₀ i + (R + 1 / 2))
    have h2 := Int.le_ceil (x₀ i - (R + 1 / 2))
    rcases le_total (⌊x₀ i + (R + 1 / 2)⌋ + 1 - ⌈x₀ i - (R + 1 / 2)⌉) 0 with h3 | h3
    · rw [Int.toNat_of_nonpos h3, Nat.cast_zero]; linarith
    · have h4 : (((⌊x₀ i + (R + 1 / 2)⌋ + 1 - ⌈x₀ i - (R + 1 / 2)⌉).toNat : ℕ) : ℝ) =
          ((⌊x₀ i + (R + 1 / 2)⌋ + 1 - ⌈x₀ i - (R + 1 / 2)⌉ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h3]
      rw [h4]; push_cast; linarith
  · intro z hz
    have h1 : ∀ i, |(z i : ℝ) - x₀ i| ≤ R + 1 / 2 := fun i => by
      have h2 := (norm_le_pi_norm (intVec z - x₀) i).trans hz
      rwa [Pi.sub_apply, Real.norm_eq_abs] at h2
    refine Finset.mem_Icc.2 ⟨fun i => Int.ceil_le.2 ?_, fun i => Int.le_floor.2 ?_⟩
    · linarith [(abs_le.1 (h1 i)).1]
    · linarith [(abs_le.1 (h1 i)).2]

private theorem abs_vecDot_le {d : ℕ} (p v : Vec d) :
    |vecDot p v| ≤ d * √(vecNormSq p) * ‖v‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i, |p i * v i| ≤ √(vecNormSq p) * ‖v‖ := fun i => by
    rw [abs_mul]
    refine mul_le_mul ?_ (norm_le_pi_norm v i) (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => p j * p j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- A constant is at most the same power of `2K`. -/
theorem const_le_rpow {C K : ℝ} (hC : 0 ≤ C) (hK : 1 ≤ K) : C ≤ (2 * K) ^ C := by
  have h2 : C ≤ (2 : ℝ) ^ C := by
    have h3 := Real.add_one_le_exp (C * Real.log 2 - 0)
    rw [Real.rpow_def_of_pos two_pos, mul_comm]
    have h4 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h5 := Real.quadratic_le_exp_of_nonneg
      (mul_nonneg hC (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))
    have h6 := Real.log_two_gt_d9
    nlinarith [mul_le_mul_of_nonneg_left h6.le hC, sq_nonneg (C * 0.69 - 0.7)]
  exact h2.trans (Real.rpow_le_rpow two_pos.le (by linarith) hC)

end K7

open K7 in
theorem StartSet.proof : StartSet.Stmt := by
  intro d s b prof hd hb
  set c₁ : ℝ := max s.c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  obtain ⟨k₀, hcontr⟩ := IsotropicContraction.proof d hd
  obtain ⟨cI, hcI, hcontr⟩ := hcontr c₁ hc₁1
  set I : ℝ → ℝ → ℕ := fun q δ => ⌈2 * (q + 4 * d + 1) / δ⌉₊ with hI
  set Lam : ℝ → ℝ → ℝ := fun q δ => I q δ * (k₀ + 2) + 1 with hLam
  set Lam₂ : ℝ → ℝ → ℝ := fun q δ => 2 * I q δ * (k₀ + 2) + 1 with hLam₂
  set Mw : ℝ → ℝ → ℝ := fun q δ => max (s.cH (cI * I q δ * 2)) 0 with hMw
  set C₁ : ℝ → ℝ → ℝ := fun q δ => 5 ^ d * (d + 1) * cI ^ I q δ * Lam₂ q δ ^ d with hC₁
  set C₀ : ℝ → ℝ → ℝ := fun q δ => Lam q δ ^ (2 * (q + 1) / δ) with hC₀
  set big : ℝ → ℝ → ℝ := fun q δ => C₁ q δ + (b + 3) * d + Mw q δ + prof 2 1 with hbig
  set small : ℝ → ℝ → ℝ := fun q δ => C₀ q δ + prof 1 1 with hsmall
  set prof' : ℝ → ℝ → ℝ := fun q δ =>
    max (prof q δ) (max (b + 3 + d) (max (big q δ) (small q δ))) with hprof'
  refine ⟨b + 3, prof', by linarith, fun q δ => le_max_left _ _, ?_⟩
  intro n S _ _ E K U hK hU hE p x₀ t B a c lo hi hV hsupp δ hδ hδ4
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have ht : 1 ≤ t := hU.trans hV.level_le
  have ht0 : 0 < t := by linarith
  have hB := hV.pos
  set R : ℝ := (2 * K) ^ (b + 2) * t ^ (1 / 2 + δ) with hR
  refine ⟨{y | ‖intVec y.1 - x₀‖ ≤ R}, fun y hy => ?_, fun N hN => ?_⟩
  · -- the set `D`
    have hpt : ‖y.point - x₀‖ ≤ (2 * K) ^ (b + 3) * t ^ (1 / 2 + δ) := by
      have h1 : y.point - x₀ = (intVec y.1 - x₀) +
          (⟨y.2.1, true, y.2.2⟩ : Terminal d n).point := by
        rw [Contact.point]; abel
      have h2 : ‖(⟨y.2.1, true, y.2.2⟩ : Terminal d n).point‖ ≤ 1 / 2 :=
        (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i =>
          Terminal.point_mem (⟨y.2.1, true, y.2.2⟩ : Terminal d n) i
      have h3 : 1 ≤ (2 * K) ^ (b + 2) * t ^ (1 / 2 + δ) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K1 (by linarith))
          (Real.one_le_rpow ht (by linarith))
      have h4 : (2 * K) ^ (b + 3) = (2 * K) ^ (b + 2) * (2 * K) := by
        rw [show b + 3 = b + 2 + 1 by ring, Real.rpow_add h2K0, Real.rpow_one]
      have h5 : R * 2 ≤ R * (2 * K) := mul_le_mul_of_nonneg_left h2K (by linarith)
      rw [h1, h4, mul_right_comm, ← hR]
      refine (norm_add_le _ _).trans ?_
      change ‖intVec y.1 - x₀‖ ≤ R at hy
      linarith [hR ▸ h3]
    refine ⟨hpt.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg h2K0.le _)), ?_⟩
    · rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    refine (abs_vecDot_le p _).trans ?_
    have h1 : (d : ℝ) ≤ (2 * K) ^ (d : ℝ) := by
      rw [Real.rpow_natCast]
      have h2 : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
      exact h2.trans (pow_le_pow_left₀ zero_le_two h2K d)
    have h3 : (2 * K) ^ (d : ℝ) * (2 * K) ^ (b + 3) ≤ (2 * K) ^ prof' 1 δ := by
      rw [← Real.rpow_add h2K0]
      refine Real.rpow_le_rpow_of_exponent_le h2K1 ?_
      refine le_trans ?_ (le_max_right _ _)
      refine le_trans ?_ (le_max_left _ _)
      linarith
    have h4 := mul_le_mul h1 hpt (norm_nonneg _) (Real.rpow_nonneg h2K0.le _)
    have h5 : (d : ℝ) * ‖y.point - x₀‖ ≤ (2 * K) ^ prof' 1 δ * t ^ (1 / 2 + δ) := by
      refine h4.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le _)
    calc (d : ℝ) * √(vecNormSq p) * ‖y.point - x₀‖
        = ((d : ℝ) * ‖y.point - x₀‖) * √(vecNormSq p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
  -- the sum off `D`
  set o : Observation d := Observation.flux a c with ho
  set Rb : ℝ := (2 * K) ^ (b + 3) * t ^ 3 with hRb
  have hRb1 : 1 ≤ Rb :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h2K1 (by linarith)) (one_le_pow₀ ht)
  obtain ⟨Z, hZcard, hZ⟩ := exists_cells x₀ hRb1
  set Zfar := Z.filter fun z => R < ‖intVec z - x₀‖ with hZfar
  set F : Contact d n → Sample d S → ℝ≥0∞ := fun y x =>
    ENNReal.ofReal (t⁻¹ * E.mass x y * E.adjoint U t o x y ^ 2) with hF
  have hsum : ∑' y : {y : Contact d n // y ∉ {y : Contact d n | ‖intVec y.1 - x₀‖ ≤ R} ∧
        ‖y.point - x₀‖ ≤ (2 * K) ^ (b + 3) * t ^ 3}, ∫⁻ x, F y x ∂E.law ≤
      ∑ z ∈ Zfar, ∫⁻ x, ∑ f : FacePlace d n, F (z, f) x ∂E.law := by
    refine le_trans ?_ (Finset.sum_le_sum fun z _ => sum_lintegral_le Finset.univ
      fun f x => F (z, f) x)
    rw [← Finset.sum_product' Zfar Finset.univ fun z f => ∫⁻ x, F (z, f) x ∂E.law]
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun u => ?_
    have hmap := Finset.sum_map u (Function.Embedding.subtype _)
      (fun y : Contact d n => ∫⁻ x, F y x ∂E.law)
    refine le_trans (le_of_eq hmap.symm) ?_
    refine Finset.sum_le_sum_of_subset fun y hy => ?_
    obtain ⟨⟨y', h1, h2⟩, -, rfl⟩ := Finset.mem_map.1 hy
    change y' ∈ Zfar ×ˢ Finset.univ
    have h3 : ‖intVec y'.1 - x₀‖ ≤ Rb + 1 / 2 := by
      have h4 : intVec y'.1 - x₀ = (y'.point - x₀) -
          (⟨y'.2.1, true, y'.2.2⟩ : Terminal d n).point := by
        rw [Contact.point]; abel
      have h5 : ‖(⟨y'.2.1, true, y'.2.2⟩ : Terminal d n).point‖ ≤ 1 / 2 :=
        (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i =>
          Terminal.point_mem (⟨y'.2.1, true, y'.2.2⟩ : Terminal d n) i
      rw [h4]
      exact (norm_sub_le _ _).trans (add_le_add h2 h5)
    exact Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨hZ _ h3, lt_of_not_ge h1⟩, Finset.mem_univ _⟩
  refine hsum.trans ?_
  have htN : t = t ^ (-N) * t ^ (N + 1) := by
    rw [← Real.rpow_add ht0, show -N + (N + 1) = 1 by ring, Real.rpow_one]
  have hfinal : ∀ e : ℝ, e ≤ prof' N δ →
      ENNReal.ofReal ((2 * K) ^ e * t ^ (-N) * B) ≤
        ENNReal.ofReal ((2 * K) ^ prof' N δ * t ^ (-N) * B) := fun e he => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h2K1 he)
        (Real.rpow_nonneg ht0.le _)) hB.le)
  have hI1 : 2 * (N + 4 * d + 1) / δ ≤ I N δ := Nat.le_ceil _
  have hLam1 : 1 ≤ Lam N δ := by
    have : (0 : ℝ) ≤ (I N δ : ℝ) * (k₀ + 2) := by positivity
    simp only [hLam]; linarith
  rcases le_or_gt (Lam N δ) (t ^ (δ / 2)) with hlarge | hsm
  swap
  · -- small times
    have htC : t ^ (N + 1) ≤ C₀ N δ := by
      have h1 : t ^ (N + 1) = (t ^ (δ / 2)) ^ (2 * (N + 1) / δ) := by
        rw [← Real.rpow_mul ht0.le]; congr 1; field_simp
      rw [h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) hsm.le
        (div_nonneg (by linarith) hδ.le)
    have h1 : ∑ z ∈ Zfar, ∫⁻ x, ∑ f : FacePlace d n, F (z, f) x ∂E.law ≤
        ∫⁻ x, E.totalCost U t o x ∂E.law :=
      sum_lintegral_le_totalCost hE (by linarith) ht0 Zfar
    have h2 := hV.profile 1 1 le_rfl one_pos
    have h3 : lqNorm 1 (E.totalCost U t o) E.law = ∫⁻ x, E.totalCost U t o x ∂E.law := by
      simp [lqNorm]
    rw [h3] at h2
    refine (h1.trans h2).trans ?_
    rw [lossFactor, Real.rpow_one, ← ENNReal.ofReal_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hfinal (small N δ)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)))
    have hC0 : 0 ≤ C₀ N δ := Real.rpow_nonneg (by linarith) _
    have h4 : t ≤ t ^ (-N) * (2 * K) ^ C₀ N δ := by
      conv_lhs => rw [htN]
      exact mul_le_mul_of_nonneg_left (htC.trans (const_le_rpow hC0 hK))
        (Real.rpow_nonneg ht0.le _)
    have h5 : (2 * K) ^ small N δ = (2 * K) ^ C₀ N δ * (2 * K) ^ prof 1 1 := by
      rw [← Real.rpow_add h2K0]
    have h6 := mul_le_mul_of_nonneg_left h4
      (mul_nonneg (Real.rpow_nonneg h2K0.le (prof 1 1)) hB.le)
    rw [h5]
    linarith
  · -- large times
    set D₀ : ℝ := t ^ (δ / 2) with hD₀
    have hD1 : 1 ≤ D₀ := Real.one_le_rpow ht (by linarith)
    set τ : ℝ := D₀ * √t with hτ
    have hτ1 : 1 ≤ τ := one_le_mul_of_one_le_of_one_le hD1 (Real.one_le_sqrt.2 ht)
    have hτpow : τ = t ^ (δ / 2 + 1 / 2) := by
      rw [hτ, hD₀, Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
    have hτt : τ ≤ t := by
      conv_rhs => rw [← Real.rpow_one t]
      rw [hτpow]
      exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
    set k : ℕ := ⌈τ⌉₊ + k₀ with hk
    have hkτ : τ + k₀ ≤ k := by
      rw [hk, Nat.cast_add]
      linarith [Nat.le_ceil τ]
    have hkτ' : (k : ℝ) ≤ τ + k₀ + 1 := by
      rw [hk, Nat.cast_add]
      linarith [Nat.ceil_lt_add_one (show 0 ≤ τ by linarith)]
    have hkk : (k : ℝ) ≤ (k₀ + 2) * τ := by
      have : (k₀ : ℝ) ≤ k₀ * τ := le_mul_of_one_le_right (Nat.cast_nonneg _) hτ1
      linarith
    set J : ℕ := I N δ with hJ
    have hJ1 : 1 ≤ J := by
      refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
      have h1 : 0 < 2 * (N + 4 * d + 1) / δ := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        exact div_pos (by linarith) hδ
      rw [h0, Nat.cast_zero] at hI1
      linarith
    set q : ℝ := (d + 1) * cI ^ J * (D₀⁻¹) ^ J with hq
    have hq0 : 0 ≤ q := by
      have : 0 ≤ D₀⁻¹ := inv_nonneg.2 (by linarith)
      have : 0 ≤ cI := by linarith
      positivity
    have hcard : ∀ z : Fin d → ℤ, ((latticeBox (J * k) z).card : ℝ) ≤ (Lam₂ N δ * t) ^ d := by
      intro z
      rw [card_latticeBox, Nat.cast_pow]
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
      have h1 : (k : ℝ) ≤ (k₀ + 2) * t :=
        hkk.trans (mul_le_mul_of_nonneg_left hτt (by positivity))
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * J by positivity)
      simp only [hLam₂, ← hJ]
      push_cast
      linarith
    have hLt : 1 ≤ Lam₂ N δ * t := by
      refine one_le_mul_of_one_le_of_one_le ?_ ht
      have : (0 : ℝ) ≤ 2 * (I N δ : ℝ) * (k₀ + 2) := by positivity
      simp only [hLam₂]; linarith
    have hMw0 : 0 ≤ Mw N δ := le_max_right _ _
    -- one far cell
    have hfar : ∀ z ∈ Zfar, ∫⁻ x, ∑ f : FacePlace d n, F (z, f) x ∂E.law ≤
        ENNReal.ofReal (q * ((Lam₂ N δ * t) ^ d * (2 * K) ^ Mw N δ) *
          ((2 * K) ^ prof 2 1 * t * B)) := by
      intro z hz
      have hzfar : R < ‖intVec z - x₀‖ := (Finset.mem_filter.1 hz).2
      have hdata : ∀ z' ∈ latticeBox (J * k + 1) z, a z' = 0 ∧ c z' = 0 := by
        intro z' hz'
        by_contra hne
        have h1 : ‖intVec z' - x₀‖ ≤ (2 * K) ^ b * √t := by
          refine hsupp z' ?_
          by_contra h2
          rw [not_or, not_ne_iff, not_ne_iff] at h2
          exact hne h2
        have h2 : ‖intVec z - intVec z'‖ ≤ J * k + 1 := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
          have h3 := mem_latticeBox_iff.1 hz' i
          rw [abs_sub_comm] at h3
          rw [Pi.sub_apply, Real.norm_eq_abs]
          simp only [intVec]
          exact_mod_cast h3
        have h3 : ‖intVec z - x₀‖ ≤ J * k + 1 + (2 * K) ^ b * √t :=
          (norm_sub_le_norm_sub_add_norm_sub _ (intVec z') _).trans (add_le_add h2 h1)
        have h4 : (J : ℝ) * k + 1 ≤ Lam N δ * τ := by
          have h5 := mul_le_mul_of_nonneg_left hkk (Nat.cast_nonneg (α := ℝ) J)
          simp only [hLam, ← hJ]
          linarith
        have h6 : R = (2 * K) ^ (b + 2) * t ^ (1 / 2 + δ) := rfl
        have h7 : t ^ (1 / 2 + δ) = D₀ * τ := by
          rw [hτpow, hD₀, ← Real.rpow_add ht0]
          congr 1; ring
        have h8 : 4 * (2 * K) ^ b ≤ (2 * K) ^ (b + 2) := by
          rw [Real.rpow_add h2K0, Real.rpow_two, mul_comm 4]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg h2K0.le _)
        have h9 : 1 ≤ (2 * K) ^ b := Real.one_le_rpow h2K1 hb
        have h10 : √t ≤ t ^ (1 / 2 + δ) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
        have h11 : 4 * (2 * K) ^ b * t ^ (1 / 2 + δ) ≤ R :=
          mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg ht0.le _)
        have h12 : (2 * K) ^ b * √t ≤ (2 * K) ^ b * t ^ (1 / 2 + δ) :=
          mul_le_mul_of_nonneg_left h10 (by linarith)
        have h13 : 1 * t ^ (1 / 2 + δ) ≤ (2 * K) ^ b * t ^ (1 / 2 + δ) :=
          mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg ht0.le _)
        have h14 : Lam N δ * τ ≤ D₀ * τ :=
          mul_le_mul_of_nonneg_right hlarge (by linarith)
        have h15 : 0 < D₀ * τ := mul_pos (by linarith) (by linarith)
        linarith
      have h2 := hV.profile 2 1 one_le_two one_pos
      rw [lossFactor, Real.rpow_one, ← ENNReal.ofReal_mul (by positivity)] at h2
      exact lintegral_far_le hd hE hK (le_max_left _ _) (zero_le_one.trans hc₁1)
        hcontr hcI ht0 hV.level_le hD1 hJ1 hkτ z hdata hV.supported
        (hcard z) (one_le_pow₀ hLt) h2
    refine (Finset.sum_le_sum hfar).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hfinal (big N δ)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)))
    have hZf : (Zfar.card : ℝ) ≤ (5 * Rb) ^ d :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) hZcard
    have hDt : (D₀⁻¹) ^ J * t ^ (4 * d + 1) ≤ t ^ (-N) := by
      have h1 : (D₀⁻¹) ^ J = t ^ (-(δ / 2 * J)) := by
        rw [hD₀, inv_pow, ← Real.rpow_natCast (t ^ (δ / 2)) J, ← Real.rpow_mul ht0.le,
          ← Real.rpow_neg ht0.le]
      have h2 : t ^ (4 * d + 1) = t ^ ((4 * d + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      rw [h1, h2, ← Real.rpow_add ht0]
      refine Real.rpow_le_rpow_of_exponent_le ht ?_
      have h3 := (div_le_iff₀ hδ).1 hI1
      push_cast
      linarith
    have hC10 : 0 ≤ C₁ N δ := by
      have h1 : 0 ≤ Lam₂ N δ := by simp only [hLam₂]; positivity
      have h2 : 0 ≤ cI := by linarith
      simp only [hC₁]; positivity
    have hsplit : (2 * K) ^ big N δ = (2 * K) ^ C₁ N δ * (2 * K) ^ ((b + 3) * d) *
        (2 * K) ^ Mw N δ * (2 * K) ^ prof 2 1 := by
      rw [← Real.rpow_add h2K0, ← Real.rpow_add h2K0, ← Real.rpow_add h2K0]
    have hRbpow : Rb ^ d = (2 * K) ^ ((b + 3) * d) * t ^ (3 * d) := by
      rw [hRb, mul_pow, ← pow_mul, Real.rpow_mul_natCast h2K0.le]
    have htpow : t ^ (3 * d) * t ^ d * t = t ^ (4 * d + 1) := by
      rw [← pow_add, ← pow_succ]; congr 1; lia
    set P : ℝ := (2 * K) ^ ((b + 3) * d) * (2 * K) ^ Mw N δ * (2 * K) ^ prof 2 1 * B with hP
    have hP0 : 0 ≤ P := by
      have := hB.le
      positivity
    refine (mul_le_mul_of_nonneg_right hZf (by
      have : 0 ≤ (Lam₂ N δ * t) ^ d := pow_nonneg (by linarith) _
      have := hB.le
      positivity)).trans ?_
    have h1 : (5 * Rb) ^ d * (q * ((Lam₂ N δ * t) ^ d * (2 * K) ^ Mw N δ) *
          ((2 * K) ^ prof 2 1 * t * B)) =
        C₁ N δ * ((D₀⁻¹) ^ J * t ^ (4 * d + 1)) * P := by
      rw [mul_pow 5 Rb, hRbpow, mul_pow (Lam₂ N δ), ← htpow, hq, hP]
      simp only [hC₁, ← hJ]
      ring
    have h2 : (2 * K) ^ big N δ * t ^ (-N) * B = (2 * K) ^ C₁ N δ * t ^ (-N) * P := by
      rw [hsplit, hP]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (const_le_rpow hC10 hK) hDt
      (mul_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) (pow_nonneg ht0.le _))
      (Real.rpow_nonneg h2K0.le _)) hP0

end HDHC
