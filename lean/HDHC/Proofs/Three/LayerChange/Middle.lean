module

public import HDHC.Proofs.Three.LayerChange.Sum

/-!
# The middle region for a unit test

Helper for node AC19c. For a cell whose box of the last step of C17a has no data, the local costs
are small off the bad event.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H5

open CompactK2

variable {d n : ℕ}

/-- A box in an orthonormal frame about a point near `x₀` lies in a large ball about `x₀`. -/
theorem frameBox_subset_ellipsoid_of {O : Mat d} (hO : Oᵀ * O = 1) {x₀ y₁ : Vec d}
    {ρ : Fin d → ℝ} {Rm Dz Pb : ℝ} (hRm : 0 ≤ Rm) (hρ : ∀ i, ρ i ≤ Rm)
    (hy : ∀ i, |(y₁ - x₀) i| ≤ Dz) (hPb : 0 < Pb) (h : d * (d * Rm + Dz) ^ 2 < Pb ^ 2) :
    frameBox O y₁ ρ ⊆ ellipsoid x₀ (Pb • (1 : Mat d)) := by
  have hOO : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  intro y hyy
  refine ⟨Pb⁻¹ • (y - x₀), ?_, ?_⟩
  swap
  · rw [smul_mulVec, one_mulVec, smul_smul, mul_inv_cancel₀ hPb.ne', one_smul]
    abel
  have h1 : vecNormSq (Oᵀ *ᵥ (y - y₁)) ≤ d * Rm ^ 2 :=
    H4.vecNormSq_le_of_abs_le fun i => (hyy i).trans (hρ i)
  rw [H4.vecNormSq_mulVec_of_orthogonal (by rw [transpose_transpose]; exact hOO)] at h1
  have hyz : ∀ i, |(y - y₁) i| ≤ d * Rm := by
    refine fun i => H4.abs_le_of_vecNormSq_le (mul_nonneg (Nat.cast_nonneg _) hRm)
      (h1.trans ?_) i
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Nat.le_self_pow two_ne_zero d
  have h2 : vecNormSq (y - x₀) ≤ d * (d * Rm + Dz) ^ 2 := by
    refine H4.vecNormSq_le_of_abs_le fun i => ?_
    have e1 : (y - x₀) i = (y - y₁) i + (y₁ - x₀) i := by
      simp only [Pi.sub_apply]
      ring
    rw [e1]
    exact (abs_add_le _ _).trans (add_le_add (hyz i) (hy i))
  have h3 : ∀ (c : ℝ) (v : Vec d), vecNormSq (c • v) = c ^ 2 * vecNormSq v := by
    intro c v
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, inv_pow, inv_mul_lt_iff₀ (pow_pos hPb 2), mul_one]
  exact h2.trans_lt h

/-- A cell far from the data in the frame of the matrix of the level has no data in the box of the
last step. -/
theorem box_free {Am O : Mat d} {ev : Fin d → ℝ} (hO : IsEigenbasis Am O ev)
    (hev : ∀ i, 0 ≤ ev i) (hAdet : Am.det ≠ 0) {Sp : Finset (Fin d → ℤ)} {x₀ : Vec d} {r : ℝ}
    (hr : 0 ≤ r) (hSp : ∀ w ∈ Sp, eLen (Am⁻¹ *ᵥ (x₀ - intVec w)) ≤ r) {z : Fin d → ℤ}
    {Q : Fin d → ℝ} (hfar : ∃ i, Q i + r * ev i + 2 * d < |(Oᵀ *ᵥ (intVec z - x₀)) i|) :
    ∀ w ∈ cellsMeeting (frameBox O (intVec z) Q),
      ∀ w' : Fin d → ℤ, (∀ i, |w' i - w i| ≤ 1) → w' ∉ Sp := by
  rintro w ⟨y, hy, hw⟩ w' hw' hmem
  obtain ⟨i, hi⟩ := hfar
  have hOO : O * Oᵀ = 1 := mul_eq_one_comm.1 hO.1
  have hd' : (1 : ℝ) ≤ d := by
    have : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact_mod_cast this
  have h1 : |(Oᵀ *ᵥ (x₀ - intVec w')) i| ≤ r * ev i := by
    obtain ⟨v, hv⟩ : ∃ v, v = Am⁻¹ *ᵥ (x₀ - intVec w') := ⟨_, rfl⟩
    have hAv : Am *ᵥ v = x₀ - intVec w' := by
      rw [hv, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hAdet), one_mulVec]
    have hA1 : eLen v ≤ r := hv ▸ hSp w' hmem
    rw [← hAv, H4.eig_coords hO]
    dsimp only
    rw [abs_mul, abs_of_nonneg (hev i), mul_comm r]
    refine mul_le_mul_of_nonneg_left ?_ (hev i)
    refine H4.abs_le_of_vecNormSq_le hr ?_ i
    rw [H4.vecNormSq_mulVec_of_orthogonal (by rw [transpose_transpose]; exact hOO),
      vecNormSq_eq_eLen_sq]
    exact pow_le_pow_left₀ (eLen_nonneg _) hA1 2
  have h2 : |(Oᵀ *ᵥ (intVec w' - (intVec w + y))) i| ≤ 2 * d := by
    have h3 : vecNormSq (intVec w' - (intVec w + y)) ≤ d * (3 / 2 : ℝ) ^ 2 := by
      refine H4.vecNormSq_le_of_abs_le fun j => ?_
      have h4 : |((w' j : ℝ)) - (w j : ℝ)| ≤ 1 := by exact_mod_cast hw' j
      have h6 := abs_le.1 h4
      have h7 := abs_le.1 (hy j)
      change |(w' j : ℝ) - ((w j : ℝ) + y j)| ≤ 3 / 2
      rw [abs_le]
      constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
    refine H4.abs_le_of_vecNormSq_le (by positivity) ?_ i
    rw [H4.vecNormSq_mulVec_of_orthogonal (by rw [transpose_transpose]; exact hOO)]
    refine h3.trans ?_
    have h8 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
    nlinarith only [h8, hd']
  have h9 := hw i
  have h10 : (Oᵀ *ᵥ (intVec z - x₀)) i =
      -(Oᵀ *ᵥ (intVec w + y - intVec z)) i - (Oᵀ *ᵥ (x₀ - intVec w')) i -
        (Oᵀ *ᵥ (intVec w' - (intVec w + y))) i := by
    have e : intVec z - x₀ = -(intVec w + y - intVec z) - (x₀ - intVec w') -
        (intVec w' - (intVec w + y)) := by abel
    rw [e, mulVec_sub, mulVec_sub, mulVec_neg]
    rfl
  refine absurd hi (not_lt.2 ?_)
  rw [h10]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ h1)) h2)
  rw [abs_neg]
  exact h9

/-- **The middle region for one sample.** `h17` is the property of `LocalMeasurement` off its bad
event. -/
theorem middle_sample {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    {m : Contact d n → ℝ} {U κ₀ c₁ t : ℝ} {k : ℕ} (hd : 1 ≤ d)
    (hA : IsNetworkField U c₁ κ₀ A H) (hS : IsSpeedMass c₁ k A H m) (hU : 0 ≤ U) (ht : 1 ≤ t)
    {a c : (Fin d → ℤ) → Vec d} {Sp : Finset (Fin d → ℤ)} (hac : ∀ z ∉ Sp, a z = 0 ∧ c z = 0)
    {Am O : Mat d} {ev : Fin d → ℝ} (hO : IsEigenbasis Am O ev) (hev : ∀ i, 0 ≤ ev i)
    (hAdet : Am.det ≠ 0) {x₀ : Vec d} {r : ℝ} (hr : 0 ≤ r)
    (hSp : ∀ w ∈ Sp, eLen (Am⁻¹ *ᵥ (x₀ - intVec w)) ≤ r) (z : Fin d → ℤ) (kE J : ℕ)
    {step : Fin d → ℝ} (hstep : ∀ i, 0 ≤ step i)
    (hfar : ∃ i, (d : ℝ) * kE + J * step i + r * ev i + 2 * d <
      |(Oᵀ *ᵥ (intVec z - x₀)) i|)
    {Rm Dz Pb g : ℝ} (hg : ∀ i, g * ev i ≤ step i)
    (hRm : ∀ i, (d : ℝ) * kE + J * step i ≤ Rm) (hRm0 : 0 ≤ Rm)
    (hz : ∀ i, |(intVec z - x₀) i| ≤ Dz) (hPb : 0 < Pb)
    (hball : d * (d * Rm + Dz) ^ 2 < Pb ^ 2) {Fc : ℝ≥0∞}
    (h17 : ∀ (r₁ r₂ : Fin d → ℝ) (y₁ : Vec d), (∀ i, 0 ≤ r₁ i) →
      (∀ i, r₁ i + g * ev i ≤ r₂ i) →
      frameBox O y₁ r₂ ⊆ ellipsoid x₀ (Pb • (1 : Mat d)) →
      (∀ w ∈ cellsMeeting (frameBox O y₁ r₂), ∀ y : Terminal d n,
        (globalNet fun z => (A z)ᵀ).op ((Observation.flux a c).adjoint κ₀ U t A m) (glue w y) +
          t⁻¹ * m (glue w y) * (Observation.flux a c).adjoint κ₀ U t A m (glue w y) = 0) →
      massiveEnergy t (fun z => (A z)ᵀ) m ((Observation.flux a c).adjoint κ₀ U t A m)
          (frameBox O y₁ r₁) ≤
        Fc * massiveEnergy t (fun z => (A z)ᵀ) m ((Observation.flux a c).adjoint κ₀ U t A m)
          (frameBox O y₁ r₂)) :
    ENNReal.ofReal (∑ w ∈ latticeBox kE z, (Observation.flux a c).cost κ₀ U t A m w) ≤
      Fc ^ J * (1 + ((latticeBox 1 (0 : Fin d → ℤ)).card : ℝ≥0∞)) *
        ∑' w, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m w) := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hm0 : ∀ y, 0 ≤ m y := fun y => (contactArea_pos d n).le.trans (hS.area_le y)
  rw [ENNReal.ofReal_sum_of_nonneg fun w _ => W8.cost_nonneg ht0 hU hA hm0 _ _, mul_assoc]
  refine sum_box_cost_le hd hA hS hU ht hac hO.1 z kE J (r₀ := fun _ => (d : ℝ) * kE)
    (step := step) (fun _ => le_rfl) hstep ?_ fun j hj heq => ?_
  · exact box_free hO hev hAdet hr hSp hfar
  · refine h17 _ _ _ (fun i => add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
      (hstep i))) (fun i => ?_) ?_ heq
    · have h1 := hg i
      push_cast
      linarith
    · refine frameBox_subset_ellipsoid_of hO.1 hRm0 (fun i => ?_) hz hPb hball
      refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (hstep i))) (hRm i)
      exact_mod_cast hj

end HDHC.H5
