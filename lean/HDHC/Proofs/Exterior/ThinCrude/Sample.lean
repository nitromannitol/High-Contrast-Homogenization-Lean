module

public import HDHC.Statements.Exterior.ThinCrude
import HDHC.Proofs.Compact.CellSumVariance.Flux
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.ConstantMono

/-!
# The crude bound for bounded levels: one cell and one sample

For one sample the term of the cell `z` in `𝓕(u_t)` is at most `C |ψ(z)| h_z^a t |p| |b₁|`, where
`h_z` is the maximum of the weights near `z`: this is the bound of one cell by its energy and the
bound of the energy of `u_t`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

/-- The variance is at most the second moment, for any function. -/
theorem evariance_le_lintegral_ofReal_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    evariance X μ ≤ ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂μ := by
  have hsq : ∀ x, ‖X x‖ₑ ^ 2 = ENNReal.ofReal (X x ^ 2) := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  by_cases hX : AEStronglyMeasurable X μ
  · by_cases htop : ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂μ = ∞
    · rw [htop]; exact le_top
    have hi : Integrable (fun x => X x ^ 2) μ := by
      refine ⟨hX.pow 2, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg (X x))]
      exact lt_top_iff_ne_top.2 htop
    have h2 : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX).2 hi
    rw [← h2.ofReal_variance_eq,
      ← ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun x => sq_nonneg (X x))]
    exact ENNReal.ofReal_le_ofReal (variance_le_expectation_sq hX)
  · have h0 : ∫ x, X x ∂μ = 0 := integral_non_aestronglyMeasurable hX
    refine le_of_eq (lintegral_congr fun x => ?_)
    rw [h0, sub_zero, hsq]

/-- A sum of cell terms bounded by `√A |ψ| √(h^a)`, squared. -/
theorem sq_sum_le_of_sq_le {ι : Type*} (Z : Finset ι) {f ψ H : ι → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hH : ∀ z ∈ Z, 0 ≤ H z) (h : ∀ z ∈ Z, f z ^ 2 ≤ A * ψ z ^ 2 * H z) :
    (∑ z ∈ Z, f z) ^ 2 ≤ A * (∑ z ∈ Z, |ψ z|) * ∑ z ∈ Z, |ψ z| * H z := by
  have hf : ∀ z ∈ Z, |f z| ≤ √A * (|ψ z| * √(H z)) := by
    intro z hz
    refine abs_le_of_sq_le_sq ((h z hz).trans_eq ?_) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt (hH z hz), sq_abs, mul_assoc]
  have hcs : (∑ z ∈ Z, |ψ z| * √(H z)) ^ 2 ≤ (∑ z ∈ Z, |ψ z|) * ∑ z ∈ Z, |ψ z| * H z := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Z (fun _ _ => abs_nonneg _)
      (fun z hz => mul_nonneg (abs_nonneg _) (hH z hz)) fun z hz => le_of_eq ?_
    rw [mul_pow, Real.sq_sqrt (hH z hz)]
    ring
  have h1 : |∑ z ∈ Z, f z| ≤ √A * ∑ z ∈ Z, |ψ z| * √(H z) := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hf)
  calc (∑ z ∈ Z, f z) ^ 2 = |∑ z ∈ Z, f z| ^ 2 := (sq_abs _).symm
    _ ≤ (√A * ∑ z ∈ Z, |ψ z| * √(H z)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = A * (∑ z ∈ Z, |ψ z| * √(H z)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hA]
    _ ≤ A * ((∑ z ∈ Z, |ψ z|) * ∑ z ∈ Z, |ψ z| * H z) := mul_le_mul_of_nonneg_left hcs hA
    _ = _ := (mul_assoc _ _ _).symm

/-- The second moment of `𝓕(u_t)` for one sample: the sum over the cells, with the maximum of the
weights at distance at most `k'` in place of the weight. -/
theorem sq_fluxValue_le_weights (c₁ : ℝ) (k : ℕ) (hc₁ : 1 ≤ c₁) :
    ∃ (a M : ℝ) (k' : ℕ), 1 ≤ a ∧ 0 ≤ M ∧
      ∀ (n : ℕ) (U κ₀ : ℝ) (A : (Fin 4 → ℤ) → CellMap 4 n) (H : (Fin 4 → ℤ) → ℝ)
        (m : Contact 4 n → ℝ), IsNetworkField U c₁ κ₀ A H → IsSpeedMass c₁ k A H m →
      ∀ (t B : ℝ) (p : Vec 4) (ψ : (Fin 4 → ℤ) → ℝ) (α γ : Vec 4) (Z : Finset (Fin 4 → ℤ)),
        1 ≤ t → 0 ≤ B → vecNormSq α ≤ B → vecNormSq γ ≤ B → (∀ z ∉ Z, ψ z = 0) →
        Observation.fluxValue U A (fun z => ψ z • α) (fun z => ψ z • γ)
            (affineVolt κ₀ t A m p) ^ 2 ≤
          M * B * t ^ 2 * vecNormSq p * (∑ z ∈ Z, |ψ z|) *
            ∑ z ∈ Z, |ψ z| * ∑ z' ∈ latticeBox k' z, H z' ^ a := by
  obtain ⟨cP, hcP, hflux⟩ := K7.exists_sq_fluxTerm_le 4 (by norm_num) c₁
  obtain ⟨c, k', hc, hE⟩ := (AffineResolvent.proof 4 (by norm_num)).2 c₁ k hc₁
  refine ⟨cP + c, 6 * cP * c, k', by linarith, by positivity, ?_⟩
  intro n U κ₀ A H m hA hm t B p ψ α γ Z ht hB hα hγ hZ
  set u := affineVolt κ₀ t A m p with hu
  have hsum : Observation.fluxValue U A (fun z => ψ z • α) (fun z => ψ z • γ) u =
      ∑ z ∈ Z, K7.fluxTerm U A (fun z => ψ z • α) (fun z => ψ z • γ) u z :=
    K7.fluxValue_eq_sum (fun z hz => by simp [hZ z hz]) u
  have hp : 0 ≤ vecNormSq p := vecNormSq_nonneg p
  have hsmul : ∀ (s : ℝ) (v : Vec 4), vecNormSq (s • v) = s ^ 2 * vecNormSq v := by
    intro s v
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hself : ∀ z : Fin 4 → ℤ, z ∈ latticeBox k' z := fun z => by
    simp only [latticeBox, Finset.mem_Icc]
    exact ⟨fun i => by simp, fun i => by simp⟩
  have hH0 : ∀ z, 0 ≤ H z := fun z => zero_le_one.trans (hA.one_le_H z)
  have hterm : ∀ z ∈ Z,
      K7.fluxTerm U A (fun z => ψ z • α) (fun z => ψ z • γ) u z ^ 2 ≤
        6 * cP * c * B * t ^ 2 * vecNormSq p * ψ z ^ 2 *
          ∑ z' ∈ latticeBox k' z, H z' ^ (cP + c) := by
    intro z _
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image (latticeBox k' z) H ⟨z, hself z⟩
    have hh : 1 ≤ H y := hA.one_le_H y
    have hh0 : 0 < H y := zero_lt_one.trans_le hh
    have hsB : (|ψ z| * √B) ^ 2 = ψ z ^ 2 * B := by
      rw [mul_pow, sq_abs, Real.sq_sqrt hB]
    have hcell := (hflux n U A H (fun z => ψ z • α) (fun z => ψ z • γ) z (|ψ z| * √B)
      hA.one_le_U (hA.one_le_H z) (hA.regular z)
      (by rw [hsmul, hsB]; exact mul_le_mul_of_nonneg_left hα (sq_nonneg _))
      (by rw [hsmul, hsB]; exact mul_le_mul_of_nonneg_left hγ (sq_nonneg _))).2 u
    have hen : cellE A z u ≤ c * H y ^ c * t ^ 2 * vecNormSq p :=
      hE n U κ₀ A H m hA hm t p z (H y) ht hmax
    have hHz : H z ^ cP ≤ H y ^ cP :=
      Real.rpow_le_rpow (hH0 z) (hmax z (hself z)) (by linarith)
    have hcP0 : 0 ≤ cP := by linarith
    have hE0 : 0 ≤ cellE A z u := (hA.regular z).isNetwork.energy_nonneg _
    have hpow : H y ^ (cP + c) ≤ ∑ z' ∈ latticeBox k' z, H z' ^ (cP + c) :=
      Finset.single_le_sum (f := fun z' => H z' ^ (cP + c))
        (fun z' _ => Real.rpow_nonneg (hH0 z') _) hy
    calc _ ≤ 6 * cP * H z ^ cP * (|ψ z| * √B) ^ 2 * cellE A z u := hcell
      _ ≤ 6 * cP * H y ^ cP * (ψ z ^ 2 * B) * (c * H y ^ c * t ^ 2 * vecNormSq p) := by
          rw [hsB]
          gcongr
      _ = 6 * cP * c * B * t ^ 2 * vecNormSq p * ψ z ^ 2 * H y ^ (cP + c) := by
          rw [Real.rpow_add hh0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [hsum]
  exact sq_sum_le_of_sq_le Z (by positivity)
    (fun z _ => Finset.sum_nonneg fun z' _ => Real.rpow_nonneg (hH0 z') _) hterm

/-- A real number is at most a power of any `x ≥ 2`. -/
theorem le_rpow_ceil {M x : ℝ} (hx : 2 ≤ x) : M ≤ x ^ (⌈M⌉₊ : ℝ) := by
  rw [Real.rpow_natCast]
  refine (Nat.le_ceil M).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hx _)
  exact_mod_cast (Nat.lt_two_pow_self (n := ⌈M⌉₊)).le

end HDHC.ExtE
