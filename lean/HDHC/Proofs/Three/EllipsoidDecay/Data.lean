module

public import HDHC.Proofs.Three.EllipsoidDecay.Cells
public import HDHC.Proofs.Three.EllipsoidDecay.Variance

/-!
# The data of the abstract iteration at the first time

Helpers for `EllipsoidDecay.Stmt`: the weights on the ellipsoids of radius `S_U U^{7κ/16} 2^{e_i j}`
satisfy the hypotheses of the abstract iteration.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.EllDecay

/-- The hypotheses of the iteration for one environment `W`. -/
theorem exists_iterationData {d n : ℕ} {S : Type} [MeasurableSpace S] {V : CellEnv d S}
    {F : Level d n S} {c : ℝ} (hF : IsLevel V c F) (W : WalkEnv d n S) (p : Vec d)
    {K R T₀ κ κg τ δ δ' b P cO cv cT C : ℝ} {N : ℕ} {σ : ℕ → ℝ} (hd : 3 ≤ d) (hK : 1 < K)
    (hR : 1 ≤ R) (hUR : F.U ≤ R ^ 2) (hκ : 0 ≤ κ) (hκg : 0 ≤ κg)
    (hlow : ∀ a : Vec d, (2 * K) ^ (-κg) * vecNormSq a ≤ vecNormSq (F.A *ᵥ a))
    (hup : ∀ a : Vec d, vecNormSq (F.A *ᵥ a) ≤ (2 * K) ^ κg * F.U * vecNormSq a)
    (hUg : (2 * K) ^ (κg + d) ≤ F.U) (hT : F.U * R ^ 2 * F.U ^ κ ≤ T₀)
    (hT' : T₀ ≤ 2 * (F.U * R ^ 2 * F.U ^ κ)) (hTb : T₀ ≤ (2 * K) ^ b * F.U ^ b)
    (hσ0 : ∀ i, 0 ≤ σ i) (hσ1 : ∀ i ≤ N, σ i ≤ 1)
    (hstep : ∀ i < N, 2 * ((2 + σ i) / (d + 2)) ≤ 1 ∧
      τ + 2 * ((2 + σ i) / (d + 2)) - 1 - σ i ≤ -σ (i + 1) ∧
      τ + 1 - (2 + σ i) / (d + 2) * d ≤ -σ (i + 1))
    (hδ : 0 ≤ δ) (hδτ : 2 * δ ≤ τ) (hbδ : b * δ ≤ κ / 16) (hP1 : 2 * κg + 8 ≤ P)
    (hP : 3 / 2 ≤ (P - b) * δ) (hPδ : P * δ' ≤ κ / 16) (hCo : cO + b * δ + 2 ≤ C)
    (hCs : cT + P * δ' + 16 * ballConst d ≤ C)
    (hCl : cv + κg * d + b * δ + 16 * ballConst d ≤ C)
    (hOS : ∀ j J : ℕ, j ≤ J → ∀ M s : ℝ, 1 ≤ M → 0 ≤ s → s ≤ 1 →
      (∀ j' ≤ J, W.corrLevel p T₀ j' ≤
        ENNReal.ofReal (M * 2 ^ (-(s * j'))) * W.energyMax p T₀ J) →
      (∀ j', 1 ≤ j' → W.meanEnergy (W.increment p T₀ j') ≤ W.corrLevel p T₀ j' / 8) →
      ∀ l : ℝ, 1 ≤ l → R ≤ l → l ≤ dyadicTime T₀ j →
      ∀ π : (Fin d → ℤ) → ℝ, IsAverageWeight π →
      (∀ z, π z ≠ 0 → intVec z ∈ ellipsoid 0 (l • F.A)) →
        ∃ bb : Sample d S → ℝ, Measurable bb ∧ MemLp bb 2 W.law ∧
          W.spread p T₀ π j bb ≤
            ENNReal.ofReal (M * ((2 * K) ^ cO * dyadicTime T₀ j ^ δ *
              (F.U * l ^ 2 * 2 ^ (-(s * j)) / dyadicTime T₀ j))) * W.energyMax p T₀ J)
    (hDinc : ∀ j', 1 ≤ j' → W.meanEnergy (W.increment p T₀ j') ≤ W.corrLevel p T₀ j' / 8)
    (hMV : ∀ (t : ℝ) (r : (Fin d → ℤ) → ℝ) (lo hi : Fin d → ℤ), F.U ≤ t →
      (∀ i, ((hi i : ℝ) - lo i + 1) ≤ (2 * K) ^ (κg + 4) * t) →
      (∀ z ∉ Finset.Icc lo hi, r z = 0) →
      evariance (W.massAverage p t r) W.law ≤
        lossFactor K t cv δ * ENNReal.ofReal (√F.U * t ^ 2 * ∑ z ∈ Finset.Icc lo hi, r z ^ 2) *
          W.slopeEnergy p t)
    (hTV : ∀ t : ℝ, F.U * R ^ 2 ≤ t → t ≤ (2 * K * F.U) ^ P →
      ∀ (r : (Fin d → ℤ) → ℝ) (lo hi : Fin d → ℤ),
      (∀ i, ((hi i : ℝ) - lo i + 1) ≤ (2 * K * F.U) ^ P) → (∀ z ∉ Finset.Icc lo hi, r z = 0) →
      evariance (W.massAverage p t r) W.law ≤
        lossFactor K ((2 * K * F.U) ^ P) cT δ' * ENNReal.ofReal
          (t * (∑ z ∈ Finset.Icc lo hi, r z ^ 2) *
            (R ^ d * F.A.det * (t / (F.U * R ^ 2)))) * W.slopeEnergy p t)
    (hsm : IsBootSmall N σ fun _ => (2 * K) ^ C * F.U ^ (-(κ / 16))) :
    ∃ (π : ℕ → ℕ → (Fin d → ℤ) → ℝ) (O Ξ : ℕ → ℕ → ℝ) (η : ℕ → ℝ),
      IsIterationData W p T₀ N σ π O Ξ η := by
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K0 : (0 : ℝ) < 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have hU := hF.one_le
  have hU0 : 0 < F.U := by linarith
  have hR0 : 0 < R := by linarith
  have hUκ : 1 ≤ F.U ^ κ := Real.one_le_rpow hU hκ
  have hUT : F.U * R ^ 2 ≤ T₀ :=
    (le_mul_of_one_le_right (mul_nonneg hU0.le (sq_nonneg _)) hUκ).trans hT
  have hUT' : F.U ≤ T₀ := (le_mul_of_one_le_right hU0.le (one_le_pow₀ hR)).trans hUT
  have hT1 : 1 ≤ T₀ := hU.trans hUT'
  have hT0 : 0 < T₀ := by linarith
  have hdy : ∀ j, dyadicTime T₀ j = 2 ^ j * T₀ := fun j => by simp only [dyadicTime]
  have htj : ∀ j : ℕ, T₀ ≤ 2 ^ j * T₀ := fun j =>
    le_mul_of_one_le_left hT0.le (one_le_pow₀ one_le_two)
  have htj0 : ∀ j : ℕ, 0 < (2 : ℝ) ^ j * T₀ := fun j => by linarith [htj j]
  -- the lengths
  set l : ℕ → ℕ → ℝ := fun i j =>
    R * F.U ^ (7 * κ / 16) * 2 ^ ((2 + σ i) / (d + 2) * j) with hl
  have hex0 : ∀ i, 0 ≤ (2 + σ i) / (d + 2 : ℝ) := fun i =>
    div_nonneg (by linarith [hσ0 i]) (by positivity)
  have hlen : ∀ i < N, ∀ j, R ≤ l i j ∧ F.U * l i j ^ 2 ≤ 2 ^ j * T₀ := fun i hi j =>
    length_facts hU hR0 hκ (hex0 i) (hstep i hi).1 hT
  have hRl : ∀ i j, R ≤ l i j := fun i j => by
    have h1 : 1 ≤ F.U ^ (7 * κ / 16) := Real.one_le_rpow hU (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ ((2 + σ i) / (d + 2) * (j : ℝ)) :=
      Real.one_le_rpow one_le_two (mul_nonneg (hex0 i) (Nat.cast_nonneg _))
    exact (le_mul_of_one_le_right hR0.le h1).trans
      (le_mul_of_one_le_right (mul_nonneg hR0.le (Real.rpow_nonneg hU0.le _)) h2)
  have hl1 : ∀ i j, 1 ≤ l i j := fun i j => hR.trans (hRl i j)
  have hl0 : ∀ i j, 0 < l i j := fun i j => by linarith [hl1 i j]
  have hbig : ∀ i j, (2 * K) ^ κg * d ≤ l i j ^ 2 := fun i j => by
    have h4 : (d : ℝ) ≤ (2 * K) ^ (d : ℝ) :=
      W9.le_rpow_self_of_two_le h2K (Nat.cast_nonneg _)
    have h5 : (2 * K) ^ κg * (2 * K) ^ (d : ℝ) ≤ F.U := by
      rwa [← Real.rpow_add h2K0]
    refine (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg h2K0.le _)).trans
      (h5.trans (hUR.trans ?_))
    exact pow_le_pow_left₀ hR0.le (hRl i j) 2
  have hw := fun i j => level_weight hF hK hκg hlow hup (hl0 i j) (hbig i j)
  -- the bounds
  set O : ℕ → ℕ → ℝ := fun i j =>
    (2 * K) ^ C * F.U ^ (-(κ / 16)) * 2 ^ (-(σ (i + 1) * j)) / 2 with hO
  set Ξ : ℕ → ℕ → ℝ := fun i j =>
    (2 * K) ^ C * F.U ^ (-(κ / 16)) * 2 ^ (-(σ (i + 1) * j)) / 8 with hΞ
  have hη0 : 0 ≤ (2 * K) ^ C * F.U ^ (-(κ / 16)) :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hU0.le _)
  have hη2 : ∀ i j : ℕ, 0 ≤ (2 * K) ^ C * F.U ^ (-(κ / 16)) * 2 ^ (-(σ (i + 1) * j)) :=
    fun i j => mul_nonneg hη0 (Real.rpow_nonneg zero_le_two _)
  have hVAR : ∀ i < N, ∀ (j : ℕ) (t : ℝ), T₀ ≤ t → t ≤ 2 ^ j * T₀ → 2 ^ j * T₀ ≤ 2 * t →
      ENNReal.ofReal (2 ^ j * T₀)⁻¹ * W.averageVar p (ellWeight (l i j • F.A)) t ≤
        ENNReal.ofReal (Ξ i j) * W.slopeEnergy p t := by
    intro i hi j t h1 h2 h3
    have hs := (hstep i hi).2.2
    have hτ0 : 0 ≤ τ := le_trans (by linarith) hδτ
    exact var_bound W p (e := (2 + σ i) / (d + 2)) (s' := σ (i + 1)) hd hK hU hR hκ hκg hδ
      hT hT' hTb hP hP1 hbδ hPδ (by linarith) (by linarith) (det_A_ge hF hK hκg hlow)
      (ballConst_nonneg d) hCs hCl (hlen i hi j).2 hMV hTV _ (hw i j).2.1 (hw i j).2.2 h1 h2 h3
  refine ⟨fun i j => ellWeight (l i j • F.A), O, Ξ,
    fun _ => (2 * K) ^ C * F.U ^ (-(κ / 16)), ?_, ?_, ?_, ?_, ?_, ?_, hsm⟩
  · exact fun i _ j => (hw i j).1
  · intro i _ j
    exact ⟨div_nonneg (hη2 i j) zero_le_two, div_nonneg (hη2 i j) (by norm_num), hη0⟩
  · intro i hi J M hM hx j hj
    have hlT : l i j ≤ dyadicTime T₀ j := by
      rw [hdy]
      refine le_trans ?_ (hlen i hi j).2
      refine (le_self_pow₀ (hl1 i j) two_ne_zero).trans ?_
      exact le_mul_of_one_le_left (sq_nonneg _) hU
    obtain ⟨bb, hbm, hbmem, hbb⟩ := hOS j J hj M (σ i) hM (hσ0 i) (hσ1 i hi.le) hx hDinc
      (l i j) (hl1 i j) (hRl i j) hlT (ellWeight (l i j • F.A)) (hw i j).1
      fun z hz => mem_ellipsoid_of_ellWeight_ne_zero hz
    refine ⟨bb, hbm, hbmem, hbb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩
    have hs := (hstep i hi).2.1
    have hτ0 : 0 ≤ τ := le_trans (by linarith) hδτ
    rw [hdy]
    exact osc_real (e := (2 + σ i) / (d + 2)) (s := σ i) (s' := σ (i + 1)) h2K hU hR0 hδ
      (by linarith) hT hTb hbδ (by linarith) hCo
  · intro i hi j
    simp only [hdy]
    exact hVAR i hi j _ (htj j) le_rfl (by linarith [htj0 j])
  · intro i hi j
    have h1 : (2 : ℝ) ^ (j + 1) * T₀ = 2 * (2 ^ j * T₀) := by
      rw [pow_succ]
      ring
    simp only [hdy]
    refine hVAR i hi (j + 1) _ (htj j) ?_ h1.le
    rw [h1]
    linarith [htj0 j]
  · intro i _ j
    simp only [hO, hΞ]
    exact le_of_eq (by ring)

end HDHC.EllDecay
