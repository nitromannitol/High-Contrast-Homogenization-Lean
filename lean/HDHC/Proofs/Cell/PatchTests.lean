module

public import HDHC.Statements.Cell.PatchTests
public import HDHC.Statements.Cell.RobinMean
public import HDHC.Statements.Cell.PatchBoxes
public import HDHC.Statements.Cell.PatchSum
public import HDHC.Proofs.Cell.PatchTests.Core

/-!
# `PatchTests` (Lemma 3.1): nonlinear tests on boundary patches

Target `HDHC.PatchTests.Stmt`, from the statements `RobinMean`, `PatchBoxes`, `PatchSum`,
`CutLimit`, `RobinNetwork`, `RobinEnergy`, `CellContacts` as hypotheses.

The scaling of the voltage is by `E_P(v)^{1/2}`; Step 4 is in `PatchTests/Core.lean`.
-/

public section

open MeasureTheory Matrix

namespace HDHC

open PatchTestsAux

namespace PatchTestsAux

/-- The collection of the constants. -/
private theorem arith {c₁ c₂ H R κ T : ℝ} {N : ℕ} (hc₂ : 1 ≤ c₂) (hH : 1 ≤ H)
    (hR : 1 ≤ R) (hκ : 0 ≤ κ)
    (h : T ≤ c₂ * H ^ c₂ * R * (√(25 * (N + 1)) + √(25 * N * (c₁ * H))) +
      10 * √(2 * (2 * N + 1) * (c₂ * H ^ c₂)) * R + 10 * κ * N + 1) :
    T ≤ (c₂ * (√(25 * (N + 1)) + √(25 * N * c₁)) + 10 * √(2 * (2 * N + 1) * c₂) +
      10 * κ * N + 1) * H ^ (c₂ + 1) * R := by
  have hH0 : 0 < H := by linarith
  set P := H ^ c₂ with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hH (by linarith)
  have hQ : H ^ (c₂ + 1) = P * H := by rw [Real.rpow_add hH0, Real.rpow_one]
  have hQ1 : 1 ≤ P * H := one_le_mul_of_one_le_of_one_le hP1 hH
  have hsH : √H ≤ H := by
    rw [Real.sqrt_le_left hH0.le]; nlinarith
  have hsP : √P ≤ P := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have s1 : √(25 * N * (c₁ * H)) ≤ √(25 * N * c₁) * H := by
    rw [← mul_assoc, Real.sqrt_mul' _ hH0.le]
    exact mul_le_mul_of_nonneg_left hsH (Real.sqrt_nonneg _)
  have s2 : √(25 * (N + 1)) ≤ √(25 * (N + 1)) * H := le_mul_of_one_le_right (Real.sqrt_nonneg _) hH
  have s3 : √(2 * (2 * N + 1) * (c₂ * P)) ≤ √(2 * (2 * N + 1) * c₂) * (P * H) := by
    rw [← mul_assoc, Real.sqrt_mul' _ (by linarith : (0 : ℝ) ≤ P)]
    exact mul_le_mul_of_nonneg_left (hsP.trans (le_mul_of_one_le_right (by linarith) hH))
      (Real.sqrt_nonneg _)
  have t1 : c₂ * P * R * (√(25 * (N + 1)) + √(25 * N * (c₁ * H))) ≤
      c₂ * (√(25 * (N + 1)) + √(25 * N * c₁)) * (P * H) * R := by
    refine (mul_le_mul_of_nonneg_left (add_le_add s2 s1)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))).trans_eq ?_
    ring
  have t2 : 10 * √(2 * (2 * N + 1) * (c₂ * P)) * R ≤
      10 * √(2 * (2 * N + 1) * c₂) * (P * H) * R := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s3 (by norm_num))
      (by linarith)).trans_eq ?_
    ring
  have t3 : 10 * κ * N + 1 ≤ (10 * κ * N + 1) * (P * H) * R := by
    have h0 : 0 ≤ 10 * κ * N + 1 := by positivity
    calc 10 * κ * N + 1 = (10 * κ * N + 1) * 1 * 1 := by ring
      _ ≤ (10 * κ * N + 1) * (P * H) * R := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hQ1 h0) hR zero_le_one
            (mul_nonneg h0 (by linarith))
  rw [hQ]
  refine h.trans ?_
  linear_combination t1 + t2 + t3

end PatchTestsAux

/-- Lemma 3.1 from its inputs. -/
theorem PatchTests.proof_of (hMean : RobinMean.Stmt) (hBox : PatchBoxes.Stmt)
    (hSum : PatchSum.Stmt) (hCut : CutLimit.Stmt) (hNet : RobinNetwork.Stmt)
    (hE : RobinEnergy.Stmt) (hC : CellContacts.Stmt) : PatchTests.Stmt := by
  intro d hd γ hγ0 hγ1 κ hκ N
  have : NeZero d := ⟨by omega⟩
  obtain ⟨N', hBox⟩ := hBox d hd κ hκ
  obtain ⟨c₁, hc₁, hMean⟩ := hMean d hd γ hγ0 hγ1
  have hA : (1 : ℝ) ≤ 2 * d + c₁ := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  obtain ⟨c₂, hc₂, hSum⟩ := hSum d hd γ hγ0 hγ1 κ (2 * d + c₁) hκ hA N N'
  set C := c₂ * (√(25 * (N + 1)) + √(25 * N * c₁)) + 10 * √(2 * (2 * N + 1) * c₂) +
    10 * κ * N + 1 with hCdef
  refine ⟨max C (c₂ + 1), le_trans (by linarith) (le_max_right _ _), ?_⟩
  intro ρ H hρ hH z a hB n k hn hk Λ hΛ ι _ ψ y hfam m v M φ hv0 hM hEM hφ
  obtain ⟨hΛn, hΛi⟩ := robin_isNetwork hNet hC a z hΛ
  have hρ0 : 0 < ρ := by linarith
  have hPn : IsNetwork (ρ • Λ) := hΛn.smul hρ0.le
  set c := max C (c₂ + 1) with hc
  set E := energy (ρ • Λ) v with hEdef
  have hE0 : 0 ≤ E := hPn.energy_nonneg v
  set ψ' : ι → Terminal d n → ℝ := fun i x => ψ i ((unitCell z).position x) with hψ'
  rcases hE0.eq_or_lt with hzero | hpos
  · -- zero energy: the voltage vanishes
    have h1 : energy Λ v = 0 := by
      have h := hzero
      rw [hEdef, energy_smul] at h
      exact (mul_eq_zero.1 h.symm).resolve_left hρ0.ne'
    rw [energy_eq_sum_components] at h1
    have h2 : ∀ j : Fin m, energy Λ (fun x => v x j) = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hΛn.energy_nonneg _).1 h1 j (Finset.mem_univ j)
    have h3 : ∀ x, v x = 0 := fun x => by
      refine PiLp.ext fun j => ?_
      have hc' : (fun x' => v x' j) = fun _ => v x j :=
        funext fun x' => hΛi _ (h2 j) x' x
      have h4 := areaMean_component v j
      rw [hc', areaMean_const (by omega), hv0] at h4
      simpa using h4
    have h5 : ∀ i, pairing Λ (ψ' i) (fun x => φ i (v x)) = 0 := fun i => by
      have e : (fun x => φ i (v x)) = fun _ : Terminal d n => φ i 0 := by
        funext x; rw [h3 x]
      rw [e]; exact pairing_const_right hΛn _ _
    simp only [hψ'] at h5
    simp only [h5, abs_zero, Finset.sum_const_zero, ← hzero, Real.sqrt_zero, mul_zero, le_refl]
  -- positive energy: scale by its square root
  set s := √E with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hsM : s ≤ M := by
    rw [hs, Real.sqrt_le_left hM.le]; exact hEM
  have hss : s ^ 2 = E := Real.sq_sqrt hE0
  have hMs : 0 < M * s := mul_pos hM hs0
  set Z : Terminal d n → Volt m := fun x => s⁻¹ • v x with hZ
  set φ' : ι → Volt m → ℝ := fun i b => (φ i (s • b) - φ i 0) / (M * s) with hφ'
  have hE1 : energy (ρ • Λ) Z = 1 := by
    have h : energy (ρ • Λ) Z = s⁻¹ ^ 2 * E := by
      rw [hEdef, hPn.energy_eq, hPn.energy_eq]
      simp only [hZ, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), mul_pow,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
    rw [h, ← hss]
    field_simp
  have hZ0 : areaMean Z = 0 := by
    have h : areaMean Z = s⁻¹ • areaMean v := by
      simp only [areaMean, hZ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        simp only [smul_smul]; congr 1; ring
    rw [h, hv0, smul_zero]
  have hφ'0 : ∀ i, φ' i 0 = 0 := fun i => by simp [hφ']
  have hφ'L : ∀ i b b', |φ' i b - φ' i b'| ≤ (1 + ‖b‖ + ‖b'‖) * ‖b - b'‖ := fun i b b' => by
    have h := hφ i (s • b) (s • b')
    rw [← smul_sub, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hs0.le] at h
    have e : φ' i b - φ' i b' = (φ i (s • b) - φ i (s • b')) / (M * s) := by
      simp only [hφ']; ring
    rw [e, abs_div, abs_of_pos hMs, div_le_iff₀ hMs]
    refine h.trans ?_
    have h1 : M + s * ‖b‖ + s * ‖b'‖ ≤ M * (1 + ‖b‖ + ‖b'‖) := by
      have := mul_le_mul_of_nonneg_right hsM (norm_nonneg b)
      have := mul_le_mul_of_nonneg_right hsM (norm_nonneg b')
      linear_combination this + ‹s * ‖b‖ ≤ M * ‖b‖›
    refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg hs0.le (norm_nonneg _))).trans_eq ?_
    ring
  -- the mean oscillation
  have hW : areaNormSq Z ≤ c₁ * H := by
    have h : ∀ j : Fin m, areaNormSq (fun x => Z x j) ≤ c₁ * H * energy (ρ • Λ) (fun x => Z x j) :=
      fun j => by
        have h := hMean ρ H hρ hH z a hB n hn Λ hΛ fun x => Z x j
        rw [areaMean_component, hZ0] at h
        simpa using h
    rw [areaNormSq_eq_sum_components]
    refine (Finset.sum_le_sum fun j _ => h j).trans_eq ?_
    rw [← Finset.mul_sum, ← energy_eq_sum_components, hE1, mul_one]
  have hhatE : energy (ρ • Λ) (fun x => hat (Z x)) = 1 := by
    rw [← hE1, hPn.energy_eq, hPn.energy_eq]
    simp only [norm_hat_sub]
  have hhatW : areaNormSq (fun x => hat (Z x)) ≤ (2 * d + c₁) * H := by
    have h : areaNormSq (fun x => hat (Z x)) = 2 * d + areaNormSq Z := by
      simp only [areaNormSq, norm_hat_sq, mul_add, mul_one, Finset.sum_add_distrib,
        sum_contactArea]
    have h1 : (2 * d : ℝ) ≤ 2 * d * H := le_mul_of_one_le_right (by positivity) hH
    rw [h, add_mul]
    exact add_le_add h1 hW
  -- the boxes and the estimate over them
  obtain ⟨O, hcov⟩ := hBox N k z ι ψ y hfam
  set R := mesh k ^ (-((1 + γ) / 2)) with hR
  have hR1 : 1 ≤ R := by
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (mesh_pos k)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) (by linarith)
  have hR2 : mesh k ^ (-(1 + γ)) = R ^ 2 := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul (mesh_pos k).le]
    congr 1; push_cast; ring
  set K := c₂ * H ^ c₂ with hK
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  have hsum : SumBound z a Λ ψ O ρ K R (fun x => hat (Z x)) := by
    intro J _ P τ Λ' hval hrob yy
    have h := hSum ρ H hρ hH z a hB n k hn hk Λ hΛ ι ψ O hfam.regular hcov J P τ Λ' hval hrob
      (m + 1) (fun x => hat (Z x)) hhatE.le hhatW
    exact ⟨fun w => (h.1 w).1, by rw [← hR2]; exact h.2⟩
  have hcore := core_bound hNet hE hC hCut z a hk hΛ hcov (κ := κ) (by linarith)
    hfam.regular hρ hK0 (by linarith : 0 ≤ R) Z hE1 hW φ' hφ'0 hφ'L hsum
  have hfin := arith hc₂ hH hR1 (by linarith : 0 ≤ κ) hcore
  -- undo the scaling
  have hback : ∀ i, pairing Λ (ψ' i) (fun x => φ i (v x)) =
      M * s * pairing Λ (ψ' i) (fun x => φ' i (Z x)) := fun i => by
    have e : ∀ x, φ i (v x) = M * s * φ' i (Z x) - -φ i 0 := fun x => by
      simp only [hφ', hZ, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
      field_simp
      ring
    simp only [e]
    rw [pairing_sub_const_right hΛn]
    simp only [pairing, Finset.mul_sum, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
  have hsum' : ∑ i, |pairing Λ (ψ' i) (fun x => φ i (v x))| =
      M * s * ∑ i, |pairing Λ (ψ' i) (fun x => φ' i (Z x))| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hback, abs_mul, abs_of_pos hMs]
  change ∑ i, |pairing Λ (ψ' i) (fun x => φ i (v x))| ≤ c * H ^ c * R * (M * s)
  rw [hsum', mul_comm (M * s)]
  refine mul_le_mul_of_nonneg_right (hfin.trans ?_) hMs.le
  refine mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
    (Real.rpow_le_rpow_of_exponent_le hH (le_max_right _ _))
    (Real.rpow_nonneg (by linarith) _) ?_) (by linarith)
  exact le_trans (by linarith) (le_max_right C (c₂ + 1))

end HDHC
