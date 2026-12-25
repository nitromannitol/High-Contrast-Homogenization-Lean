module

public import HDHC.Proofs.Compact.PotentialMoments.Bounds

/-!
# The four quantities of `PotentialMoments`, for two bounded fields

Last assertion. If `F` and `J`, with the derivatives of `J`, are at most `β` near `y`, then the four
quantities of the statement at `y` are at most `boundConst · P^(4k+4) β²`, where `P` bounds the
matrices.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace PotentialMoments

/-- The constant of the deterministic bounds. -/
@[expose] noncomputable def boundConst {d : ℕ} (χ : Vec d → ℝ) (k : ℕ) : ℝ :=
  16 * (d : ℝ) ^ 5 * (kernelSum χ k + (d : ℝ) ^ k + 1) ^ 2

theorem four_bounds (hKD : KernelDerivative.Stmt) {d : ℕ} (hd1 : 1 ≤ d) {χ : Vec d → ℝ}
    (hχ : IsBump χ) (o : Option (Mat d)) {L' K' Λ : Mat d} (hL' : L'.PosDef) {P : ℝ} (hP : 1 ≤ P)
    (hL'P : opNorm L' ≤ P) (hL'i : opNorm L'⁻¹ ≤ P) (hK'P : opNorm K' ≤ P) (hΛ : opNorm Λ ≤ P)
    (ho : ∀ L, o = some L → L.PosDef ∧ opNorm L ≤ P ∧ opNorm L⁻¹ ≤ P) (hK0 : o = none → K' = 0)
    {k : ℕ} (j : Fin k → Fin d) {y ν : Vec d} (hν : vecNormSq ν = 1) {Fs J : Vec d → Vec d}
    {Φ : Vec d → ℝ} (hΦ : LocallyLipschitz Φ) (hΦF : vecGrad Φ = Fs) (hFi : LocallyIntegrable Fs)
    (hJs : ContDiff ℝ ∞ J) {β : ℝ} (hβ : 0 ≤ β)
    (hF : ∀ᵐ z : Vec d, Near (2 * P) y z → ‖Fs z‖ ≤ β)
    (hJb : ∀ (m : ℕ), m = 0 ∨ m = k → ∀ (l : Fin m → Fin d) (z : Vec d),
      Near (2 * P) y z → ‖coordDeriv 1 l J z‖ ≤ β) :
    vecNormSq (coordDeriv Λ j (kernelMean χ L' Fs) y) ≤
        boundConst χ k * P ^ (4 * k + 4) * β ^ 2 ∧
      vecNormSq (coordDeriv Λ j (kernelMean χ L' J) y) ≤
        boundConst χ k * P ^ (4 * k + 4) * β ^ 2 ∧
      (o ≠ none ∨ k = 0 → coordDeriv Λ j (meanDiff χ o L' Φ) y ^ 2 ≤
        boundConst χ k * P ^ (4 * k + 4) * β ^ 2) ∧
      vecNormSq (coordDeriv Λ j
          (fun y' => skewPotential χ L' (driftField χ o K' Fs J) y' *ᵥ ν) y) ≤
        boundConst χ k * P ^ (4 * k + 4) * β ^ 2 := by
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  set aχ : ℝ := kernelSum χ k + (d : ℝ) ^ k + 1 with haχ
  set A : ℝ := 16 * (d : ℝ) ^ 5 * aχ ^ 2 with hA
  have hAc : boundConst χ k = A := rfl
  set e : ℕ := 4 * k + 4 with he
  rw [hAc]
  have hJ0 : ∀ z, Near (2 * P) y z → ‖J z‖ ≤ β := fun z hz => by
    have h := hJb 0 (Or.inl rfl) Fin.elim0 z hz
    rwa [coordDeriv_zero] at h
  have haχ1 : 1 ≤ aχ := by
    have h1 := kernelSum_nonneg χ k
    have h2 : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
    linarith
  have haχ0 : 0 ≤ aχ := zero_le_one.trans haχ1
  have hA0 : 0 ≤ A := by positivity
  have hPP : 1 ≤ P * P := one_le_mul_of_one_le_of_one_le hP hP
  -- bounds by powers of `P`
  have hpow : ∀ i : ℕ, i ≤ e → P ^ i ≤ P ^ e := fun i hi => pow_le_pow_right₀ hP hi
  have mean : ∀ (g : Vec d → Vec d), LocallyIntegrable g → ∀ β : ℝ, 0 ≤ β →
      (∀ᵐ z : Vec d, Near (2 * P) y z → ‖g z‖ ≤ β) →
      vecNormSq (coordDeriv Λ j (kernelMean χ L' g) y) ≤ A * P ^ e * β ^ 2 := by
    intro g hg β hβ hgb
    have h := norm_coordDeriv_mean_le hχ hL' hP0 hL'P hL'i hΛ j
      (MeanPotential.contDiff_kernelMean hχ hL' hg)
      (fun l x => (hKD d χ hd1 hχ.contDiff (MeanPotential.hasCompactSupport_bump hχ)
        hχ.support).1 L' g hL' hg k l x) (z := y) (b := β)
      (hgb.mono fun z hz hn => hz fun i => (hn i).trans (by linarith))
    have hks : kernelSum χ k ≤ aχ := by
      have h2 : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
      linarith
    have h1 : ‖coordDeriv Λ j (kernelMean χ L' g) y‖ ≤ (P * P) ^ k * (aχ * β) :=
      h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hks hβ) (by positivity))
    refine (vecNormSq_le_card_mul _).trans ?_
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (Nat.cast_nonneg _)).trans ?_
    have e1 : (d : ℝ) * ((P * P) ^ k * (aχ * β)) ^ 2 = (d * aχ ^ 2) * P ^ (4 * k) * β ^ 2 := by
      ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul ?_ (hpow _ (by omega)) (by positivity) hA0
    have h5 : (d : ℝ) ≤ d ^ 5 := le_self_pow₀ hd1' (by norm_num)
    rw [hA]
    exact mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 5])
      (sq_nonneg _)
  refine ⟨mean _ hFi β hβ hF,
    mean _ hJs.continuous.locallyIntegrable β hβ (Filter.Eventually.of_forall hJ0),
    fun hok => ?_, ?_⟩
  · -- the potential
    have h := abs_coordDeriv_meanDiff_le hKD hd1 hχ o hL' hP hβ hΛ hL'P ho hok
      j hΦ (y := y) (hF.mono fun z hz hn => by rw [hΦF]; exact hz hn)
    have hks : kernelSum χ k + 1 ≤ aχ := by
      have h2 : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
      linarith
    have h1 : |coordDeriv Λ j (meanDiff χ o L' Φ) y| ≤
        (P * P) ^ k * (aχ * (d * P * β)) :=
      h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hks (by positivity))
        (by positivity))
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans ?_
    have e1 : ((P * P) ^ k * (aχ * (d * P * β))) ^ 2 =
        ((d : ℝ) ^ 2 * aχ ^ 2) * P ^ (4 * k + 2) * β ^ 2 := by ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine mul_le_mul ?_ (hpow _ (by omega)) (by positivity) hA0
    have h5 : (d : ℝ) ^ 2 ≤ d ^ 5 := pow_le_pow_right₀ hd1' (by norm_num)
    rw [hA]
    exact mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 5])
      (sq_nonneg _)
  · -- the skew potential
    have hdPβ : β + d * P * β ≤ 2 * d * P * β := by
      have h1 : (1 : ℝ) ≤ d * P := one_le_mul_of_one_le_of_one_le hd1' hP
      nlinarith [mul_le_mul_of_nonneg_right h1 hβ]
    set Sb : ℝ := (P * P) ^ k * (aχ * (2 * d * P * β)) with hSb
    have hSb0 : 0 ≤ Sb := by positivity
    have hD : ContDiff ℝ ∞ (driftField χ o K' Fs J) ∧
        ∀ z, Near P y z →
          ‖coordDeriv Λ j (driftField χ o K' Fs J) z‖ ≤ Sb := by
      cases ho' : o with
      | none =>
        have e0 : driftField χ none K' Fs J = J := by
          funext z
          simp [driftField, optMean, hK0 ho']
        rw [e0]
        refine ⟨hJs, fun z hz => ?_⟩
        have h := norm_coordDeriv_mul_le 1 Λ j hJs z hΛ
        rw [Matrix.one_mul] at h
        have h1 : ∑ l : Fin k → Fin d, ‖coordDeriv 1 l J z‖ ≤ (d : ℝ) ^ k * β := by
          refine (Finset.sum_le_sum fun l _ =>
            hJb k (Or.inr rfl) l z fun i => (hz i).trans (by linarith)).trans_eq ?_
          simp
        refine h.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
        refine mul_le_mul (pow_le_pow_left₀ hP0 (le_mul_of_one_le_left hP0 hP) k)
          (mul_le_mul ?_ ?_ hβ haχ0) (by positivity) (by positivity)
        · have h2 := kernelSum_nonneg χ k
          linarith
        · have h2 : (1 : ℝ) ≤ 2 * d * P := one_le_mul_of_one_le_of_one_le (by linarith) hP
          exact le_mul_of_one_le_left hβ h2
      | some L =>
        obtain ⟨hLp, hLP, hLi⟩ := ho L ho'
        set g : Vec d → Vec d := fun z => J z - K' *ᵥ Fs z with hg
        have hgi : LocallyIntegrable g := by
          have h1 : LocallyIntegrable fun z => K' *ᵥ Fs z := by
            refine locallyIntegrable_iff.2 fun t ht => ?_
            exact (LinearMap.toContinuousLinearMap (Matrix.mulVecLin K')).integrable_comp
              (hFi.integrableOn_isCompact ht)
          exact hJs.continuous.locallyIntegrable.sub h1
        have e0 : driftField χ (some L) K' Fs J = kernelMean χ L g := rfl
        rw [e0]
        refine ⟨MeanPotential.contDiff_kernelMean hχ hLp hgi, fun z hz => ?_⟩
        have hgb : ∀ᵐ u : Vec d, Near P z u → ‖g u‖ ≤ β + d * P * β := by
          filter_upwards [hF] with u hu hn
          have hn' : Near (2 * P) y u := fun i => by
            have e2 : u i - y i = (u i - z i) + (z i - y i) := by ring
            rw [e2, two_mul]
            exact (abs_add_le _ _).trans (add_le_add (hn i) (hz i))
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · exact hJ0 u hn'
          · refine (norm_mulVec_le_card K' _).trans ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_left hK'P (Nat.cast_nonneg _)) (hu hn')
              (norm_nonneg _) (by positivity)
        have h := norm_coordDeriv_mean_le hχ hLp hP0 hLP hLi hΛ j
          (MeanPotential.contDiff_kernelMean hχ hLp hgi)
          (fun l u => (hKD d χ hd1 hχ.contDiff (MeanPotential.hasCompactSupport_bump hχ)
            hχ.support).1 L g hLp hgi k l u) hgb
        refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine mul_le_mul ?_ hdPβ (by positivity) haχ0
        have h2 : (0 : ℝ) ≤ (d : ℝ) ^ k := by positivity
        linarith
    refine (vecNormSq_coordDeriv_skew_le hχ hL' hP0 hSb0 hL'P j hD.1 hν
      hD.2).trans ?_
    have e1 : (d : ℝ) * (d * (2 * (P * Sb))) ^ 2 = A * P ^ e * β ^ 2 := by
      rw [hA, hSb, he]
      ring
    exact e1.le

end PotentialMoments

end HDHC
