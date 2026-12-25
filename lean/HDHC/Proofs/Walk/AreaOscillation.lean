module

public import HDHC.Proofs.Walk.AreaOscillation.Faces
public import HDHC.Statements.Walk.AreaOscillation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Oscillation in the area norm

Target `AreaOscillation.Stmt`.

The Poincaré bound in each cell, the shared face of two neighbors, and a lattice path inside the
box.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

/-- In a box two cells are joined by a lattice path inside the box: a function whose steps are at
most `t` differs by at most `t` times the `ℓ¹` distance. -/
theorem abs_sub_le_of_lattice_steps {lo hi : Fin d → ℤ} {f : (Fin d → ℤ) → ℝ} {t : ℝ}
    (hstep : ∀ z ∈ Finset.Icc lo hi, ∀ i, z + Pi.single i 1 ∈ Finset.Icc lo hi →
      |f (z + Pi.single i 1) - f z| ≤ t)
    {z w : Fin d → ℤ} (hz : z ∈ Finset.Icc lo hi) (hw : w ∈ Finset.Icc lo hi) :
    |f w - f z| ≤ (∑ i, (w i - z i).natAbs : ℕ) * t := by
  generalize hk : ∑ i, (w i - z i).natAbs = k
  induction k generalizing z with
  | zero =>
    have h : w = z := by
      funext i
      have := Finset.sum_eq_zero_iff.1 hk i (Finset.mem_univ i)
      omega
    simp [h]
  | succ k ih =>
    obtain ⟨i, hi0⟩ : ∃ i, w i ≠ z i := by
      by_contra h
      push Not at h
      simp [h] at hk
    rw [Finset.mem_Icc] at hz hw
    -- one step from `z` towards `w` in the direction `i`
    obtain ⟨z', hz', hstep', hdist⟩ : ∃ z', z' ∈ Finset.Icc lo hi ∧ |f z' - f z| ≤ t ∧
        ∑ j, (w j - z' j).natAbs = k := by
      have key : ∀ z' : Fin d → ℤ, (∀ j ≠ i, z' j = z j) →
          (w i - z' i).natAbs + 1 = (w i - z i).natAbs → ∑ j, (w j - z' j).natAbs = k := by
        intro z' h1 h2
        have h3 := Finset.sum_erase_add Finset.univ (fun j => (w j - z j).natAbs)
          (Finset.mem_univ i)
        have h4 := Finset.sum_erase_add Finset.univ (fun j => (w j - z' j).natAbs)
          (Finset.mem_univ i)
        have h5 : ∑ j ∈ Finset.univ.erase i, (w j - z' j).natAbs =
            ∑ j ∈ Finset.univ.erase i, (w j - z j).natAbs :=
          Finset.sum_congr rfl fun j hj => by rw [h1 j (Finset.ne_of_mem_erase hj)]
        omega
      have hbox : ∀ z' : Fin d → ℤ, (∀ j ≠ i, z' j = z j) → lo i ≤ z' i → z' i ≤ hi i →
          z' ∈ Finset.Icc lo hi := by
        intro z' h1 h2 h3
        rw [Finset.mem_Icc]
        refine ⟨fun j => ?_, fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
        · exact h2
        · rw [h1 j hj]; exact hz.1 j
        · exact h3
        · rw [h1 j hj]; exact hz.2 j
      have hlo : lo i ≤ z i := hz.1 i
      have hhi : z i ≤ hi i := hz.2 i
      have hwlo : lo i ≤ w i := hw.1 i
      have hwhi : w i ≤ hi i := hw.2 i
      rcases lt_or_gt_of_ne hi0 with h | h
      · set z' := z - Pi.single i 1 with hz'
        have h1 : ∀ j ≠ i, z' j = z j := fun j hj => by simp [hz', hj]
        have h2 : z' i = z i - 1 := by simp [hz']
        have h3 : z' + Pi.single i 1 = z := by simp [hz']
        have h4 : z' ∈ Finset.Icc lo hi := hbox z' h1 (by omega) (by omega)
        refine ⟨z', h4, ?_, key z' h1 (by omega)⟩
        have h5 := hstep z' h4 i (by rw [h3, Finset.mem_Icc]; exact hz)
        rwa [h3, abs_sub_comm] at h5
      · set z' := z + Pi.single i 1 with hz'
        have h1 : ∀ j ≠ i, z' j = z j := fun j hj => by simp [hz', hj]
        have h2 : z' i = z i + 1 := by simp [hz']
        have h4 : z' ∈ Finset.Icc lo hi := hbox z' h1 (by omega) (by omega)
        exact ⟨z', h4, hstep z (Finset.mem_Icc.2 hz) i h4, key z' h1 (by omega)⟩
    have h1 := ih hz' hdist
    calc |f w - f z| ≤ |f w - f z'| + |f z' - f z| := abs_sub_le _ _ _
      _ ≤ k * t + t := add_le_add h1 hstep'
      _ = (k + 1 : ℕ) * t := by push_cast; ring

/-- The number of cells of a box of side at most `D₀`, and the lattice distance in it. -/
theorem card_Icc_le {D₀ : ℕ} {lo hi : Fin d → ℤ} (h : ∀ i, hi i - lo i ≤ D₀) :
    (Finset.Icc lo hi).card ≤ (D₀ + 1) ^ d := by
  rw [Pi.card_Icc]
  refine (Finset.prod_le_prod (g := fun _ => D₀ + 1) fun i _ => ?_).trans (by simp)
  rw [Int.card_Icc]
  have := h i
  omega

theorem sum_natAbs_sub_le {D₀ : ℕ} {lo hi z w : Fin d → ℤ} (h : ∀ i, hi i - lo i ≤ D₀)
    (hz : z ∈ Finset.Icc lo hi) (hw : w ∈ Finset.Icc lo hi) :
    ∑ i, (w i - z i).natAbs ≤ d * D₀ := by
  rw [Finset.mem_Icc] at hz hw
  refine (Finset.sum_le_card_nsmul _ _ D₀ fun i _ => ?_).trans (by simp)
  have := h i
  have : lo i ≤ z i := hz.1 i
  have : z i ≤ hi i := hz.2 i
  have : lo i ≤ w i := hw.1 i
  have : w i ≤ hi i := hw.2 i
  omega

/-- The geometric part of (5.6)-area: no network, only the area norms of the single cells. -/
theorem sum_areaNormSq_sub_le (hd : 1 ≤ d) (D₀ : ℕ) {lo hi : Fin d → ℤ}
    (hD : ∀ i, hi i - lo i ≤ D₀) {B : Finset (Fin d → ℤ)} (hB : B.Nonempty)
    (hsub : B ⊆ Finset.Icc lo hi) (v : Contact d n → ℝ) (b : ℝ)
    (hb : b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) :
    ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
      (2 + 4 * d * (D₀ + 1) ^ d * (1 + 2 * d * D₀) ^ 2) *
        ∑ z ∈ Finset.Icc lo hi,
          areaNormSq (fun a => cellVolt v z a - areaMean (cellVolt v z)) := by
  set I := Finset.Icc lo hi with hI
  set μ : (Fin d → ℤ) → ℝ := fun z => areaMean (cellVolt v z) with hμ
  set δ : (Fin d → ℤ) → ℝ := fun z => areaNormSq (fun a => cellVolt v z a - μ z) with hδ
  set S : ℝ := ∑ z ∈ I, δ z with hS
  have hδ0 : ∀ z, 0 ≤ δ z := fun z => areaNormSq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun z _ => hδ0 z
  have hδS : ∀ z ∈ I, δ z ≤ S := fun z hz => Finset.single_le_sum (fun w _ => hδ0 w) hz
  have hstep : ∀ z ∈ I, ∀ i, z + Pi.single i 1 ∈ I → |μ (z + Pi.single i 1) - μ z| ≤ 2 * √S := by
    intro z hz i hz'
    have h1 := sq_areaMean_sub_neighbor_le v z i (μ z) (μ (z + Pi.single i 1))
    have h2 := hδS z hz
    have h3 := hδS _ hz'
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hS0]
    calc (μ (z + Pi.single i 1) - μ z) ^ 2 = (μ z - μ (z + Pi.single i 1)) ^ 2 := by ring
      _ ≤ 2 * δ z + 2 * δ (z + Pi.single i 1) := h1
      _ ≤ 2 ^ 2 * S := by linarith
  have hpath : ∀ z ∈ I, ∀ w ∈ I, |μ w - μ z| ≤ 2 * d * D₀ * √S := by
    intro z hz w hw
    refine (abs_sub_le_of_lattice_steps hstep hz hw).trans ?_
    have h1 : ((∑ i, (w i - z i).natAbs : ℕ) : ℝ) ≤ d * D₀ := by
      exact_mod_cast sum_natAbs_sub_le hD hz hw
    calc ((∑ i, (w i - z i).natAbs : ℕ) : ℝ) * (2 * √S) ≤ (d * D₀) * (2 * √S) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * d * D₀ * √S := by ring
  have hbμ : ∀ w ∈ I, |b - μ w| ≤ (1 + 2 * d * D₀) * √S := by
    intro w hw
    have hsqrt : 0 ≤ √S := Real.sqrt_nonneg _
    rcases hb with rfl | ⟨z, hz, rfl⟩
    · -- the mean over the faces of `B`
      set φ : (Fin d → ℤ) → Fin d → ℝ := fun z i =>
        ∑ s : FaceIdx d n i, contactArea d n * cellVolt v z ⟨i, true, s⟩ with hφ
      have hbox : boxMean B v = (d * (B.card : ℝ))⁻¹ * ∑ z ∈ B, ∑ i, φ z i := by
        rw [boxMean]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [faceSum, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
        simp [cellVolt, glue]
      have hcard : (0 : ℝ) < d * (B.card : ℝ) := by
        have h1 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
        have h2 : (0 : ℝ) < d := by exact_mod_cast hd
        positivity
      have h1 : ∀ z ∈ B, ∀ i, |φ z i - μ w| ≤ (1 + 2 * d * D₀) * √S := by
        intro z hz i
        have h2 : |φ z i - μ z| ≤ √S := by
          refine abs_le_of_sq_le_sq ?_ hsqrt
          rw [Real.sq_sqrt hS0]
          exact (sq_faceMean_sub_le i true (cellVolt v z) (μ z)).trans (hδS z (hsub hz))
        have h3 := hpath w hw z (hsub hz)
        calc |φ z i - μ w| ≤ |φ z i - μ z| + |μ z - μ w| := abs_sub_le _ _ _
          _ ≤ (1 + 2 * d * D₀) * √S := by linarith
      have h4 : (d * (B.card : ℝ)) * (boxMean B v - μ w) = ∑ z ∈ B, ∑ i, (φ z i - μ w) := by
        rw [hbox, mul_sub, mul_inv_cancel_left₀ hcard.ne']
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      have h5 : |∑ z ∈ B, ∑ i, (φ z i - μ w)| ≤
          (d * (B.card : ℝ)) * ((1 + 2 * d * D₀) * √S) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul B _ (d * ((1 + 2 * d * D₀) * √S)) fun z hz => ?_).trans
          (le_of_eq (by rw [nsmul_eq_mul]; ring))
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ ((1 + 2 * d * D₀) * √S) fun i _ => h1 z hz i).trans
          (le_of_eq (by simp [nsmul_eq_mul]))
      rw [← h4, abs_mul, abs_of_pos hcard] at h5
      exact le_of_mul_le_mul_left h5 hcard
    · refine (hpath w hw z hz).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hsqrt
  have hcell : ∀ w ∈ I, areaNormSq (fun a => cellVolt v w a - b) ≤
      2 * δ w + 4 * d * ((1 + 2 * d * D₀) ^ 2 * S) := by
    intro w hw
    have h1 : (b - μ w) ^ 2 ≤ (1 + 2 * d * D₀) ^ 2 * S := by
      have h2 := hbμ w hw
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt hS0] at h3
    have h4 : areaNormSq (fun a => cellVolt v w a - b) ≤
        ∑ a : Terminal d n, (2 * (contactArea d n * ‖cellVolt v w a - μ w‖ ^ 2) +
          contactArea d n * (2 * (b - μ w) ^ 2)) := by
      refine Finset.sum_le_sum fun a _ => ?_
      simp only [Real.norm_eq_abs, sq_abs]
      have h5 := (contactArea_pos d n).le
      have h6 : (cellVolt v w a - b) ^ 2 ≤
          2 * (cellVolt v w a - μ w) ^ 2 + 2 * (b - μ w) ^ 2 := by
        nlinarith [sq_nonneg ((cellVolt v w a - μ w) + (b - μ w))]
      have h7 := mul_le_mul_of_nonneg_left h6 h5
      linear_combination h7
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_contactArea] at h4
    refine h4.trans ?_
    have h8 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * d by positivity)
    change 2 * δ w + 2 * ↑d * (2 * (b - μ w) ^ 2) ≤ _
    linear_combination h8
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← hS]
  have h1 : (I.card : ℝ) ≤ (D₀ + 1) ^ d := by exact_mod_cast card_Icc_le hD
  have h2 := mul_le_mul_of_nonneg_right h1
    (show (0 : ℝ) ≤ 4 * d * ((1 + 2 * d * D₀) ^ 2 * S) by positivity)
  linear_combination h2

end WalkW5

theorem AreaOscillation.proof : AreaOscillation.Stmt := by
  intro d D₀ c₁ hd hc₁
  set C : ℝ := 2 + 4 * d * (D₀ + 1) ^ d * (1 + 2 * d * D₀) ^ 2 with hC
  have hC1 : 1 ≤ C := by
    have : (0 : ℝ) ≤ 4 * d * (D₀ + 1) ^ d * (1 + 2 * d * D₀) ^ 2 := by positivity
    linarith
  have hCc : c₁ ≤ C * c₁ := le_mul_of_one_le_left (zero_le_one.trans hc₁) hC1
  refine ⟨C * c₁, one_le_mul_of_one_le_of_one_le hC1 hc₁, ?_⟩
  intro n U κ₀ A H hA lo hi B hD hB hsub h hh v b hb
  obtain ⟨z₀, hz₀⟩ := hB
  have hU : 0 ≤ U := zero_le_one.trans hA.one_le_U
  have hh1 : 1 ≤ h := (hA.one_le_H z₀).trans (hh z₀ (hsub hz₀))
  have hh0 : 0 ≤ h := zero_le_one.trans hh1
  have hE : ∀ z, 0 ≤ cellE A z v := fun z => (hA.regular z).isNetwork.energy_nonneg _
  have hcell : ∀ z ∈ Finset.Icc lo hi,
      areaNormSq (fun a => cellVolt v z a - areaMean (cellVolt v z)) ≤
        c₁ * h ^ c₁ * U * cellE A z v := by
    intro z hz
    refine ((hA.regular z).bounds.mean (cellVolt v z)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hU) (hE z)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans (hA.one_le_H z))
      (hh z hz) (zero_le_one.trans hc₁)) (zero_le_one.trans hc₁)
  refine (WalkW5.sum_areaNormSq_sub_le hd D₀ hD ⟨z₀, hz₀⟩ hsub v b hb).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (zero_le_one.trans hC1)).trans ?_
  rw [← Finset.mul_sum]
  have hsum : 0 ≤ ∑ z ∈ Finset.Icc lo hi, cellE A z v := Finset.sum_nonneg fun z _ => hE z
  have hpow : h ^ c₁ ≤ h ^ (C * c₁) := Real.rpow_le_rpow_of_exponent_le hh1 hCc
  have h1 := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ C * c₁ * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v from
      mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hC1) (zero_le_one.trans hc₁)) hU) hsum)
  linear_combination h1

end HDHC
