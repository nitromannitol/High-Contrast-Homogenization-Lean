module

public import HDHC.Proofs.Walk.ObservationDifference.Summation

/-!
# The flux observation on the cells

Helpers for nodes (6.10) and (6.11); the last paragraph but one of the proof of Lemma `w:l6.10`:
from the value of `⟨g, 𝒯u₂ - u₁⟩` for `g = 𝓕₁` to the difference `𝓕₂(u₂) - 𝓕₁(u₁)`.
-/

@[expose] public section

open Matrix

namespace HDHC.Change

variable {d n : ℕ}

theorem support_glueSum_finite {f : (Fin d → ℤ) → Terminal d n → ℝ} {B : Set (Fin d → ℤ)}
    (hB : B.Finite) (hf : ∀ z ∉ B, f z = 0) : (glueSum f).support.Finite := by
  classical
  refine ((hB.prod (Set.finite_univ (α := Terminal d n))).image fun p => glue p.1 p.2).subset
    fun x hx => ?_
  by_contra hc
  refine hx ?_
  have h : ∀ z, (∑ a, if glue z a = x then f z a else 0) = 0 := fun z =>
    Finset.sum_eq_zero fun a _ => by
      split_ifs with h1
      · by_cases hz : z ∈ B
        · exact absurd ⟨(z, a), ⟨hz, Set.mem_univ _⟩, h1⟩ hc
        · rw [hf z hz]; rfl
      · rfl
  change ∑' z, (∑ a, if glue z a = x then f z a else 0) = 0
  simp only [h, tsum_zero]

theorem summable_of_zero_off {B : Set (Fin d → ℤ)} (hB : B.Finite) {s : (Fin d → ℤ) → ℝ}
    (hs : ∀ z ∉ B, s z = 0) : Summable s ∧ ∑' z, s z = ∑ z ∈ hB.toFinset, s z := by
  have h : ∀ z ∉ hB.toFinset, s z = 0 := fun z hz => hs z (by simpa using hz)
  exact ⟨summable_of_ne_finset_zero h, tsum_eq_sum h⟩

/-- `𝓕_A^T l_C + k_C / √U` on the terminals of one cell; its glued sum is the source `g`. -/
noncomputable def fluxSource (U : ℝ) (A : (Fin d → ℤ) → CellMap d n)
    (a c : (Fin d → ℤ) → Vec d) (z : Fin d → ℤ) : Terminal d n → ℝ :=
  (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (c z)

theorem fluxSource_eq_zero {U : ℝ} {A : (Fin d → ℤ) → CellMap d n} {a c : (Fin d → ℤ) → Vec d}
    {z : Fin d → ℤ} (ha : a z = 0) (hc : c z = 0) : fluxSource (n := n) U A a c z = 0 := by
  have h1 : (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 := by
    funext b; simp [cellFlatVolt, vecDot, ha]
  have h2 : (flatCurrent (c z) : Terminal d n → ℝ) = 0 := by
    funext b; simp [flatCurrent, vecDot, hc]
  rw [fluxSource, h1, h2, mulVec_zero, smul_zero, add_zero]

/-- The difference of the flux observations, from `⟨g, 𝒯u₂ - u₁⟩ = Σ_C D_C(u₂, w) + R`. -/
theorem flux_difference (hd : 1 ≤ d) {U : ℝ} {A₁ A₂ : (Fin d → ℤ) → CellMap d n}
    {a c : (Fin d → ℤ) → Vec d} {B : Set (Fin d → ℤ)} (hB : B.Finite)
    (ha : ∀ z ∉ B, a z = 0) (hc : ∀ z ∉ B, c z = 0) {O : Set (Fin d → ℤ)}
    {u₁ u₂ w : Contact d n → ℝ} {R : ℝ}
    (sC : Summable fun z => transferCell O A₁ A₂ z u₂ w)
    (e : ∑' x, glueSum (fluxSource U A₁ a c) x * (transfer O u₂ x - u₁ x) =
      ∑' z, transferCell O A₁ A₂ z u₂ w + R) :
    let S₁ := fun z => transferCell O A₁ A₂ z u₂ fun x => w x - vecDot (a z) (x.point - intVec z)
    Summable S₁ ∧
      Observation.fluxValue U A₂ a c u₂ - Observation.fluxValue U A₁ a c u₁ =
        ∑' z, S₁ z + R +
          (√U)⁻¹ * ∑' z, flatCurrent (c z) ⬝ᵥ cellVolt (fun x => u₂ x - transfer O u₂ x) z := by
  intro S₁
  set k : (Fin d → ℤ) → Terminal d n → ℝ := fun z => (√U)⁻¹ • flatCurrent (c z) with hk
  set F : (Fin d → ℤ) → Terminal d n → ℝ := fluxSource U A₁ a c with hF
  have hFz : ∀ z, F z = (A₁ z)ᵀ *ᵥ cellFlatVolt (a z) + k z := fun _ => rfl
  have hl0 : ∀ z ∉ B, (cellFlatVolt (a z) : Terminal d n → ℝ) = 0 := fun z hz => by
    funext b; simp [cellFlatVolt, vecDot, ha z hz]
  have hf0 : ∀ z ∉ B, (flatCurrent (c z) : Terminal d n → ℝ) = 0 := fun z hz => by
    funext b; simp [flatCurrent, vecDot, hc z hz]
  have hF0 : ∀ z ∉ B, F z = 0 := fun z hz => fluxSource_eq_zero (ha z hz) (hc z hz)
  -- the value of the observation on the cells of `B`
  have hdot : ∀ (z) (A : CellMap d n) (v : Terminal d n → ℝ),
      (Aᵀ *ᵥ cellFlatVolt (a z)) ⬝ᵥ v = (A *ᵥ v) ⬝ᵥ cellFlatVolt (a z) := fun z A v => by
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  have hkd : ∀ (z) (v : Terminal d n → ℝ),
      k z ⬝ᵥ v = (√U)⁻¹ * (flatCurrent (c z) ⬝ᵥ v) := fun z v => by
    rw [hk, smul_dotProduct, smul_eq_mul]
  have hval : ∀ (A : (Fin d → ℤ) → CellMap d n) (v : Contact d n → ℝ),
      Observation.fluxValue U A a c v = ∑ z ∈ hB.toFinset,
        ((A z *ᵥ cellVolt v z) ⬝ᵥ cellFlatVolt (a z) + k z ⬝ᵥ cellVolt v z) := by
    intro A v
    rw [Observation.fluxValue]
    refine (summable_of_zero_off hB fun z hz => ?_).2.trans
      (Finset.sum_congr rfl fun z _ => by rw [hkd])
    rw [hl0 z hz, hf0 z hz, dotProduct_zero, zero_dotProduct, mul_zero, add_zero]
  have hpair : ∑' x, glueSum F x * (transfer O u₂ x - u₁ x) = ∑ z ∈ hB.toFinset,
      (((A₁ z *ᵥ cellVolt (transfer O u₂) z) ⬝ᵥ cellFlatVolt (a z) +
          k z ⬝ᵥ cellVolt (transfer O u₂) z) -
        ((A₁ z *ᵥ cellVolt u₁ z) ⬝ᵥ cellFlatVolt (a z) + k z ⬝ᵥ cellVolt u₁ z)) := by
    set v : Contact d n → ℝ := fun x => transfer O u₂ x - u₁ x with hv
    have h1 := (tsum_mul_glueSum F v (summable_of_zero_off hB fun z hz =>
      Finset.sum_eq_zero fun b _ => by rw [hF0 z hz, Pi.zero_apply, zero_mul, abs_zero]).1).2.2
    rw [show (∑' x, glueSum F x * (transfer O u₂ x - u₁ x)) = ∑' x, v x * glueSum F x from
      tsum_congr fun x => mul_comm _ _, h1,
      (summable_of_zero_off hB fun z hz => by rw [hF0 z hz, zero_dotProduct]).2]
    refine Finset.sum_congr rfl fun z _ => ?_
    have e2 : cellVolt v z = cellVolt (transfer O u₂) z - cellVolt u₁ z := rfl
    rw [hFz, e2]
    simp only [add_dotProduct, hdot, dotProduct_sub]
  have hL : ∀ z, cellVolt (transfer O fun x => w x - vecDot (a z) (x.point - intVec z)) z =
      cellVolt (transfer O w) z - cellFlatVolt (a z) := by
    intro z
    have h1 : (fun x : Contact d n => vecDot (a z) (x.point - intVec z)) =
        fun x => vecDot (a z) x.point + -vecDot (a z) (intVec z) := by
      funext x
      simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have h2 : transfer O (fun x : Contact d n => vecDot (a z) (x.point - intVec z)) =
        fun x => vecDot (a z) (x.point - intVec z) := by
      rw [h1, Interp.transfer_affine hd]
    rw [Interp.transfer_sub O w fun x => vecDot (a z) (x.point - intVec z), h2]
    funext b
    simp only [cellVolt, Pi.sub_apply, cellFlatVolt, glue_point, add_sub_cancel_left]
  have hLv : ∀ z, cellVolt (fun x => w x - vecDot (a z) (x.point - intVec z)) z =
      cellVolt w z - cellFlatVolt (a z) := fun z => by
    funext b
    simp only [cellVolt, Pi.sub_apply, cellFlatVolt, glue_point, add_sub_cancel_left]
  have hS1 : ∀ z, S₁ z = transferCell O A₁ A₂ z u₂ w +
      ((A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellFlatVolt (a z) -
        (A₁ z *ᵥ cellVolt (transfer O u₂) z) ⬝ᵥ cellFlatVolt (a z)) := fun z => by
    simp only [S₁, transferCell, hL, hLv, dotProduct_sub]
    ring
  have hex := summable_of_zero_off hB (s := fun z =>
    (A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellFlatVolt (a z) -
      (A₁ z *ᵥ cellVolt (transfer O u₂) z) ⬝ᵥ cellFlatVolt (a z)) fun z hz => by
    rw [hl0 z hz, dotProduct_zero, dotProduct_zero, sub_zero]
  have s1 : Summable S₁ := (sC.add hex.1).congr fun z => (hS1 z).symm
  refine ⟨s1, ?_⟩
  have eS1 : ∑' z, S₁ z = ∑' z, transferCell O A₁ A₂ z u₂ w + ∑ z ∈ hB.toFinset,
      ((A₂ z *ᵥ cellVolt u₂ z) ⬝ᵥ cellFlatVolt (a z) -
        (A₁ z *ᵥ cellVolt (transfer O u₂) z) ⬝ᵥ cellFlatVolt (a z)) := by
    rw [tsum_congr hS1, sC.tsum_add hex.1, hex.2]
  have eK : (√U)⁻¹ * ∑' z, flatCurrent (c z) ⬝ᵥ cellVolt (fun x => u₂ x - transfer O u₂ x) z =
      ∑ z ∈ hB.toFinset, (k z ⬝ᵥ cellVolt u₂ z - k z ⬝ᵥ cellVolt (transfer O u₂) z) := by
    rw [← tsum_mul_left]
    refine (summable_of_zero_off hB fun z hz => ?_).2.trans
      (Finset.sum_congr rfl fun z _ => ?_)
    · rw [hf0 z hz, zero_dotProduct, mul_zero]
    · have e2 : cellVolt (fun x => u₂ x - transfer O u₂ x) z =
          cellVolt u₂ z - cellVolt (transfer O u₂) z := rfl
      rw [e2, dotProduct_sub, mul_sub, hkd, hkd]
  rw [eS1, eK, hval, hval]
  rw [hpair] at e
  have h' : ∑' z, transferCell O A₁ A₂ z u₂ w =
      (∑ z ∈ hB.toFinset,
        (((A₁ z *ᵥ cellVolt (transfer O u₂) z) ⬝ᵥ cellFlatVolt (a z) +
            k z ⬝ᵥ cellVolt (transfer O u₂) z) -
          ((A₁ z *ᵥ cellVolt u₁ z) ⬝ᵥ cellFlatVolt (a z) + k z ⬝ᵥ cellVolt u₁ z))) - R := by
    rw [e]; ring
  rw [h']
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end HDHC.Change
