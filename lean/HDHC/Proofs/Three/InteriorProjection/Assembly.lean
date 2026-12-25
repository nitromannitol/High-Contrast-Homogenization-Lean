module

public import HDHC.Proofs.Three.InteriorProjection.Sums
public import HDHC.Proofs.Walk.AffineResolvent.Geometry

/-!
# The split of the sum over the starts, the exceptional sums and the counts

Helpers for `InteriorProjection.Stmt`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.H7

open W8 CompactK2 CompactK10

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst}
  {K U t : ℝ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ}
  {P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S}
  {path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → List (WPath d n)}

/-- A sum over the starts in the cells of `N` is a finite sum. -/
theorem tsum_ite_cells (N : Finset (Fin d → ℤ)) (f : Contact d n → ℝ≥0∞) :
    ∑' y : Contact d n, (if y.1 ∈ N then f y else 0) =
      ∑ y ∈ N ×ˢ (Finset.univ : Finset (FacePlace d n)), f y := by
  classical
  rw [tsum_eq_sum (s := N ×ˢ (Finset.univ : Finset (FacePlace d n)))]
  · exact Finset.sum_congr rfl fun y hy => ite_eq_left (Finset.mem_product.1 hy).1
  · intro y hy
    exact ite_eq_right fun h => hy (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)

theorem sum_split_le (hR : Records E s t ν P path) (hE : E.IsEnvironment s K U)
    {A : Mat d} {r rt τ Rb : ℝ} (h : Frame A r rt) (hd : 1 ≤ d) (hτ : 1 ≤ τ)
    (hRb : 2 ≤ Rb) (hop : 2 * opNorm (r • A) ≤ Rb) (p x₀ : Vec d) {z₀ : Fin d → ℤ}
    (hz₀ : ∀ i, |(z₀ i : ℝ) - x₀ i| ≤ Rb / 2) (k : ℕ) (G : Sample d S → ℝ) :
    let N := cellsIn x₀ ((4 * τ * rt) • A)
    let Dc := cellsIn x₀ ((6 * τ * rt) • A)
    let Q := Finset.Icc (cellBoxLo x₀ Rb) (cellBoxHi x₀ Rb)
    let I := fun (V : Contact d n → Set (WPath d n)) (y : Contact d n) =>
      ∫⁻ q, ENNReal.ofReal (E.mass q.2 y) * ((V y).indicator 1 (recPath P path y q) *
        ENNReal.ofReal (recProj ν E.law P G y q ^ 2)) ∂ν.prod E.law
    ∑' y : Contact d n, ∫⁻ q, ENNReal.ofReal (E.mass q.2 y) *
        ((ENNReal.ofReal (vecDot p (y.point - x₀) ^ 2) *
            (visitSet (cellsIn x₀ (r • A)) y).indicator 1 (recPath P path y q)) *
          ENNReal.ofReal (recProj ν E.law P G y q ^ 2)) ∂ν.prod E.law ≤
      ENNReal.ofReal (9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p)) *
          (∑ y ∈ N ×ˢ Finset.univ, I (stays Dc) y +
            ∑ y ∈ N ×ˢ Finset.univ, I (fun y => exitSet ((τ * rt) • A) y) y) +
        ENNReal.ofReal (vecNormSq p * ((d : ℝ) * Rb ^ 2)) *
          ∑ y ∈ Q ×ˢ Finset.univ, I (fun y => exitSet ((τ * rt) • A) y) y +
        ENNReal.ofReal (vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4 + k) * (Rb ^ k)⁻¹ *
            (Rb ^ 2)⁻¹ * 3 ^ (2 * d)) *
          ∑' y : Contact d n, farCellWeight z₀ y.1 *
            ∫⁻ q, ENNReal.ofReal (E.mass q.2 y) *
              (ENNReal.ofReal (rangeSize y (recPath P path y q) ^ (2 * d + 4 + k)) *
                ENNReal.ofReal (recProj ν E.law P G y q ^ 2)) ∂ν.prod E.law := by
  classical
  intro N Dc Q I
  set c1 : ℝ≥0∞ := ENNReal.ofReal (9 * τ ^ 2 * rt ^ 2 * vecNormSq (A *ᵥ p)) with hc1
  set c2 : ℝ≥0∞ := ENNReal.ofReal (vecNormSq p * ((d : ℝ) * Rb ^ 2)) with hc2
  set c3 : ℝ≥0∞ := ENNReal.ofReal (vecNormSq p * (d : ℝ) * 2 ^ (2 * d + 4 + k) * (Rb ^ k)⁻¹ *
    (Rb ^ 2)⁻¹ * 3 ^ (2 * d)) with hc3
  set J : Contact d n → ℝ≥0∞ := fun y => ∫⁻ q, ENNReal.ofReal (E.mass q.2 y) *
    (ENNReal.ofReal (rangeSize y (recPath P path y q) ^ (2 * d + 4 + k)) *
      ENNReal.ofReal (recProj ν E.law P G y q ^ 2)) ∂ν.prod E.law with hJ
  have key : ∀ y : Contact d n, ∫⁻ q, ENNReal.ofReal (E.mass q.2 y) *
        ((ENNReal.ofReal (vecDot p (y.point - x₀) ^ 2) *
            (visitSet (cellsIn x₀ (r • A)) y).indicator 1 (recPath P path y q)) *
          ENNReal.ofReal (recProj ν E.law P G y q ^ 2)) ∂ν.prod E.law ≤
      (if y.1 ∈ N then c1 * I (stays Dc) y else 0) +
      (if y.1 ∈ N then c1 * I (fun y => exitSet ((τ * rt) • A) y) y else 0) +
      (if y.1 ∈ Q then c2 * I (fun y => exitSet ((τ * rt) • A) y) y else 0) +
      c3 * (farCellWeight z₀ y.1 * J y) := by
    intro y
    set m : Ξ × Sample d S → ℝ≥0∞ := fun q => ENNReal.ofReal (E.mass q.2 y) with hmd
    set Gq : Ξ × Sample d S → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (recProj ν E.law P G y q ^ 2) with hGq
    have hmm : Measurable m := ((hE.measurable_mass y).comp measurable_snd).ennreal_ofReal
    have hGm : Measurable Gq := measurable_recProj_sq G (hR.recordMap y) 2
    have hpm : ∀ Φ : WPath d n → ℝ≥0∞, Measurable fun q => Φ (recPath P path y q) := fun Φ =>
      measurable_recPath (hR.recordMap y) (hR.measurable_path y) Φ
    have hterm : ∀ Φ : WPath d n → ℝ≥0∞,
        Measurable fun q => m q * (Φ (recPath P path y q) * Gq q) := fun Φ =>
      hmm.mul ((hpm Φ).mul hGm)
    have hite : ∀ (C : Prop) [Decidable C] (c : ℝ≥0∞) (Φ : WPath d n → ℝ≥0∞),
        ∫⁻ q, (if C then c else 0) * (m q * (Φ (recPath P path y q) * Gq q)) ∂ν.prod E.law =
          if C then c * ∫⁻ q, m q * (Φ (recPath P path y q) * Gq q) ∂ν.prod E.law else 0 := by
      intro C _ c Φ
      rw [lintegral_const_mul _ (hterm Φ)]
      split_ifs
      · rfl
      · rw [zero_mul]
    set Φ1 : WPath d n → ℝ≥0∞ := (stays Dc y).indicator 1 with hΦ1
    set Φ2 : WPath d n → ℝ≥0∞ := (exitSet ((τ * rt) • A) y).indicator 1 with hΦ2
    set Φ3 : WPath d n → ℝ≥0∞ := fun l =>
      ENNReal.ofReal (rangeSize y l ^ (2 * d + 4 + k)) with hΦ3
    set w3 : ℝ≥0∞ := c3 * farCellWeight z₀ y.1 with hw3
    have hpt : ∀ q, m q * ((ENNReal.ofReal (vecDot p (y.point - x₀) ^ 2) *
          (visitSet (cellsIn x₀ (r • A)) y).indicator 1 (recPath P path y q)) * Gq q) ≤
        (if y.1 ∈ N then c1 else 0) * (m q * (Φ1 (recPath P path y q) * Gq q)) +
        (if y.1 ∈ N then c1 else 0) * (m q * (Φ2 (recPath P path y q) * Gq q)) +
        (if y.1 ∈ Q then c2 else 0) * (m q * (Φ2 (recPath P path y q) * Gq q)) +
        w3 * (m q * (Φ3 (recPath P path y q) * Gq q)) := by
      intro q
      have h1 := split_le h hd hτ hRb hop p x₀ hz₀ k y (recPath P path y q)
      have h2 : ∀ (C : Prop) [Decidable C] (c u : ℝ≥0∞),
          (if C then c * u else 0) = (if C then c else 0) * u := fun C _ c u => by
        split_ifs
        · rfl
        · rw [zero_mul]
      simp only [h2] at h1
      refine (mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)).trans_eq ?_
      simp only [hw3, hΦ3, hc1, hc2, hc3, hΦ1, hΦ2]
      ring
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    have m1 : Measurable fun q =>
        (if y.1 ∈ N then c1 else 0) * (m q * (Φ1 (recPath P path y q) * Gq q)) :=
      (hterm Φ1).const_mul _
    have m2 : Measurable fun q =>
        (if y.1 ∈ N then c1 else 0) * (m q * (Φ2 (recPath P path y q) * Gq q)) :=
      (hterm Φ2).const_mul _
    have m3 : Measurable fun q =>
        (if y.1 ∈ Q then c2 else 0) * (m q * (Φ2 (recPath P path y q) * Gq q)) :=
      (hterm Φ2).const_mul _
    rw [lintegral_add_left ((m1.fun_add m2).fun_add m3), lintegral_add_left (m1.fun_add m2),
      lintegral_add_left m1, hite, hite, hite, lintegral_const_mul _ (hterm Φ3)]
    congr 1
    rw [hw3, mul_assoc]
  refine (ENNReal.tsum_le_tsum key).trans (le_of_eq ?_)
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_cells, tsum_ite_cells,
    tsum_ite_cells, ENNReal.tsum_mul_left, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_add]

/-- The starts of the cells of `A` with paths that leave an ellipsoid. -/
theorem sum_exit_le (hR : Records E s t ν P path) [IsProbabilityMeasure ν]
    (hE : E.IsEnvironment s K U) (hadm : ∀ᵐ x ∂E.law, (E.walk t x).IsAdmissible)
    (hlaw : ∀ y, ∀ᵐ x ∂E.law, ∀ l, ν {ξ | (path y ((P y).record ξ x)).flatten = l} =
      (E.walk t x).pathWeight y l)
    (hm0 : ∀ᵐ x ∂E.law, ∀ y, 0 ≤ E.mass x y)
    {G : Sample d S → ℝ} (hGm : Measurable G) (hG : Integrable G E.law)
    (hG4 : Integrable (fun x => G x ^ 4) E.law) (A : Finset (Fin d → ℤ)) (M : Mat d)
    {h0 M2 g8 : ℝ} (hh0 : 0 ≤ h0) (hM2 : 0 ≤ M2) (hg8 : 0 ≤ g8)
    (hexit : ∑ q : FacePlace d n, ∫⁻ x, ENNReal.ofReal (E.mass x (0, q)) *
      (E.walk t x).prob (0, q) (exitSet M (0, q)) ∂E.law ≤ ENNReal.ofReal h0)
    (hmass : ∀ z, lqNorm (2 : ℕ) (fun x => ENNReal.ofReal (faceSum z (E.mass x))) E.law ≤
      ENNReal.ofReal M2)
    (h8 : (∫⁻ x, ENNReal.ofReal (G x ^ 8) ∂E.law) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (g8 ^ 2)) :
    ∑ y ∈ A ×ˢ (Finset.univ : Finset (FacePlace d n)),
        ∫⁻ q, ENNReal.ofReal (E.mass q.2 y) *
          ((exitSet M y).indicator 1 (recPath P path y q) *
            ENNReal.ofReal (recProj ν E.law P G y q ^ 2)) ∂ν.prod E.law ≤
      ENNReal.ofReal (A.card * √h0 * √M2 * g8) := by
  classical
  have := hE.isProbabilityMeasure
  have hmm : ∀ y, Measurable fun x => ENNReal.ofReal (E.mass x y) := fun y =>
    (hE.measurable_mass y).ennreal_ofReal
  have h1 := sq_sum_exit_le hR hE hadm hlaw hGm hG hG4 (A ×ˢ Finset.univ)
    (fun y => exitSet M y)
  have h2 : ∑ y ∈ A ×ˢ (Finset.univ : Finset (FacePlace d n)),
        ∫⁻ x, ENNReal.ofReal (E.mass x y) * (E.walk t x).prob y (exitSet M y) ∂E.law ≤
      ENNReal.ofReal (A.card * h0) := by
    rw [Finset.sum_product]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal h0) fun z _ => ?_).trans_eq ?_
    · have h3 := lintegral_exit_cell hE t M z
      rw [lintegral_finsetSum Finset.univ (f := fun q x => ENNReal.ofReal (E.mass x (z, q)) *
        (E.walk t x).prob (z, q) (exitSet M (z, q)))
        fun q _ => (hmm (z, q)).fun_mul (measurable_prob hE t _ _)] at h3
      exact h3.trans_le hexit
    · rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hG8m : Measurable fun x => ENNReal.ofReal (G x ^ 4) := (hGm.pow_const 4).ennreal_ofReal
  have h4 : ∑ y ∈ A ×ˢ (Finset.univ : Finset (FacePlace d n)),
        ∫⁻ x, ENNReal.ofReal (E.mass x y) * ENNReal.ofReal (G x ^ 4) ∂E.law ≤
      ENNReal.ofReal (A.card * (M2 * g8 ^ 2)) := by
    rw [Finset.sum_product]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (M2 * g8 ^ 2))
      fun z _ => ?_).trans_eq ?_
    swap
    · rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [← lintegral_finsetSum Finset.univ
      (f := fun q x => ENNReal.ofReal (E.mass x (z, q)) * ENNReal.ofReal (G x ^ 4))
      fun q _ => (hmm (z, q)).fun_mul hG8m]
    have h5 : ∫⁻ x, ∑ q : FacePlace d n,
          ENNReal.ofReal (E.mass x (z, q)) * ENNReal.ofReal (G x ^ 4) ∂E.law =
        ∫⁻ x, ENNReal.ofReal (faceSum z (E.mass x)) * ENNReal.ofReal (G x ^ 4) ∂E.law := by
      refine lintegral_congr_ae (hm0.mono fun x hx => ?_)
      dsimp only
      rw [← Finset.sum_mul, faceSum, ENNReal.ofReal_sum_of_nonneg fun q _ => hx (z, q)]
    rw [h5]
    have hF := measurable_ofReal_faceSum_mass hE z
    have h6 := lintegral_mul_sq_le (μ := E.law) hF.aemeasurable hG8m.aemeasurable
    have h7 := ENNReal.rpow_le_rpow h6 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h7
    rw [ENNReal.ofReal_mul hM2]
    refine h7.trans (mul_le_mul' ?_ (le_of_eq_of_le ?_ h8))
    · refine le_trans (le_of_eq ?_) (hmass z)
      simp only [lqNorm, Nat.cast_ofNat, ENNReal.rpow_two]
    · refine congrArg (· ^ (1 / 2 : ℝ)) (lintegral_congr fun x => ?_)
      have h9 : 0 ≤ G x ^ 4 := Even.pow_nonneg (by decide) _
      rw [← ENNReal.ofReal_pow h9, ← pow_mul]
  have h10 := h1.trans (mul_le_mul' h2 h4)
  rw [← ENNReal.ofReal_mul (by positivity)] at h10
  have h11 : (A.card : ℝ) * h0 * (A.card * (M2 * g8 ^ 2)) =
      (A.card * √h0 * √M2 * g8) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hh0, Real.sq_sqrt hM2]
    ring
  rw [h11, ENNReal.ofReal_pow (by positivity)] at h10
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h10

/-- The cells of a larger ellipsoid are counted by their box. -/
theorem card_cells_le {A : Mat d} {r rt σ Rb : ℝ} (h : Frame A r rt) (hσ : 1 ≤ σ)
    (hRb : 4 ≤ Rb) (hop : 2 * opNorm (r • A) ≤ Rb) (x₀ : Vec d) :
    ((cellsIn x₀ ((σ * rt) • A)).card : ℝ) ≤ (σ * rt * Rb + 1) ^ d := by
  have hr0 := h.r_pos
  have hrt0 := h.rt_pos
  have hrt1 : 1 ≤ rt := h.one_le.trans h.le_rt
  have h1 : 1 ≤ σ * rt := one_le_mul_of_one_le_of_one_le hσ hrt1
  have hle : r ≤ σ * rt := h.le_rt.trans (le_mul_of_one_le_left hrt0.le hσ)
  have h' : Frame A (σ * rt) (σ * rt) := by
    refine ⟨h.posDef, h.transpose, h1, le_rfl, fun w => ?_⟩
    have h2 := h.radius w
    have h3 : ∀ c : ℝ, vecNormSq ((c • A) *ᵥ w) = c ^ 2 * vecNormSq (A *ᵥ w) := by
      intro c
      rw [smul_mulVec]
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3] at h2 ⊢
    exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hle 2)
      (vecNormSq_nonneg _))
  have hR : opNorm ((σ * rt) • A) ≤ σ * rt * Rb / 2 := by
    have h4 : (σ * rt) • A = (σ * rt / r) • (r • A) := by
      rw [smul_smul, div_mul_cancel₀ _ hr0.ne']
    have h5 : opNorm ((σ * rt / r) • (r • A)) = σ * rt / r * opNorm (r • A) := by
      unfold opNorm
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h6 : σ * rt / r ≤ σ * rt := div_le_self (by linarith) h.one_le
    have h7 : 0 ≤ opNorm (r • A) := norm_nonneg _
    rw [h4, h5]
    refine (mul_le_mul_of_nonneg_right h6 h7).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  set R2 : ℝ := σ * rt * Rb / 2 with hR2
  have hR20 : 0 ≤ R2 := by
    rw [hR2]
    have : 0 ≤ σ * rt := by linarith
    have : 0 ≤ Rb := by linarith
    positivity
  set lo : Fin d → ℤ := fun i => ⌈x₀ i - R2⌉ with hlo
  set hi : Fin d → ℤ := fun i => ⌊x₀ i + R2⌋ with hhi
  have hsub : cellsIn x₀ ((σ * rt) • A) ⊆ Finset.Icc lo hi := by
    intro z hz
    have h8 := fun i => abs_le.1 ((h'.abs_cell_le hz i).trans hR)
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · refine Int.ceil_le.2 ?_
      have := (h8 i).1
      linarith
    · refine Int.le_floor.2 ?_
      have := (h8 i).2
      linarith
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans ?_
  have h9 : σ * rt * Rb + 1 = 2 * R2 + 1 := by
    rw [hR2]
    ring
  rw [h9, Pi.card_Icc, Nat.cast_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => 2 * R2 + 1) (fun _ _ => Nat.cast_nonneg _)
    fun i _ => ?_).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rw [Int.card_Icc]
  have h10 := Int.floor_le (x₀ i + R2)
  have h11 := Int.le_ceil (x₀ i - R2)
  by_cases h12 : 0 ≤ hi i + 1 - lo i
  · have h13 : (((hi i + 1 - lo i).toNat : ℕ) : ℝ) = ((hi i + 1 - lo i : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h12
    rw [h13]
    push_cast
    simp only [hlo, hhi]
    linarith
  · rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
    linarith

end HDHC.H7
