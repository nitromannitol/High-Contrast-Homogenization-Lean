module

public import HDHC.Proofs.Compact.LocalMinimizer.Space
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues

/-!
# The minimizer of the local problem

Target `LocalMinimizer.Stmt`: The model is `exists_cube_minimizer` of `Proofs/Cube/Minimizer.lean`.

The space of corrections of the region is finite-dimensional, and the cost is positive definite on
it, so the minimizer is given by the normal equations (`Proofs/Compact/LocalMinimizer/Space.lean`).
Outside the region the load and the correction vanish, so `localMin` is the finite minimum.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace LocalMin

variable {d n : ℕ} {S : Type*}

/-- The price of the zero pair vanishes, for every map. -/
theorem price_zero_zero {X : Type*} [Fintype X] (Λ : Matrix X X ℝ) : price Λ 0 0 = 0 := by
  have h0 : energy Λ (0 : X → ℝ) = 0 := by simp [energy, pairing]
  have hsm : ∀ (t : ℝ) (f : X → ℝ), energy Λ (t • f) = t ^ 2 * energy Λ f := by
    intro t f
    simp only [energy, pairing, Pi.smul_apply, inner_smul_left, inner_smul_right, conj_trivial,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h1 : dualEnergy Λ (0 : X → ℝ) = 0 := by
    have hg : (fun f : X → ℝ => 2 * ((0 : X → ℝ) ⬝ᵥ f) - energy Λ f) = fun f => -energy Λ f := by
      funext f
      simp
    rw [dualEnergy, hg]
    by_cases hb : BddAbove (Set.range fun f : X → ℝ => -energy Λ f)
    · refine le_antisymm (ciSup_le fun f => ?_) (le_ciSup_of_le hb 0 (by rw [h0, neg_zero]))
      by_contra hf
      push Not at hf
      obtain ⟨M, hM⟩ := hb
      have hM0 : 0 ≤ M := by
        have := hM ⟨0, rfl⟩
        simpa [h0] using this
      set t : ℝ := M / (-energy Λ f) + 1 with ht
      have ht1 : 1 ≤ t := le_add_of_nonneg_left (div_nonneg hM0 hf.le)
      have h2 : -energy Λ (t • f) ≤ M := hM ⟨t • f, rfl⟩
      rw [hsm] at h2
      have h3 : t * -energy Λ f = M + -energy Λ f := by
        rw [ht, add_mul, one_mul, div_mul_cancel₀ _ hf.ne']
      have h4 : t * -energy Λ f ≤ t ^ 2 * -energy Λ f :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ ht1 two_ne_zero) hf.le
      linarith
    · exact Real.iSup_of_not_bddAbove hb
  rw [price, mulVec_zero, sub_zero, h0, h1, add_zero]

/-- A cell without load and correction costs nothing. -/
theorem loadPrice_eq_zero (F : Level d n S) (x : Sample d S) {b : Vec d → BlockVec d}
    {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ} {z : Fin d → ℤ}
    (hb : b (intVec z) = 0) (hy : cellVolt y z = 0) (hh : h z = 0) :
    loadPrice F x b y h z = 0 := by
  have h1 : (cellFlatVolt (0 : Vec d) : Terminal d n → ℝ) = 0 := by
    funext a
    simp [cellFlatVolt, vecDot]
  have h2 : (flatCurrent (0 : Vec d) : Terminal d n → ℝ) = 0 := by
    funext a
    simp [flatCurrent, vecDot]
  rw [loadPrice, hb, hy, hh, Prod.fst_zero, Prod.snd_zero, h1, h2, add_zero, unitPrice, smul_zero,
    price_zero_zero, ENNReal.ofReal_zero]

/-- The cost of a correction supported in `Z`, for loads that vanish off `Z`, is a finite sum. -/
theorem loadCost_eq_sum (F : Level d n S) (x : Sample d S) (s : ℝ) {b : Vec d → BlockVec d}
    {Z : Finset (Fin d → ℤ)} (hb : ∀ z ∉ Z, b (intVec z) = 0) {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (hy : IsCorrection (Z : Set (Fin d → ℤ)) y h) :
    loadCost F x s b y h = ∑ z ∈ Z, loadPrice F x b y h z +
      ENNReal.ofReal s * ∑ z ∈ Z, ENNReal.ofReal (areaNormSq (cellVolt y z)) := by
  rw [loadCost, tsum_eq_sum (s := Z) fun z hz => loadPrice_eq_zero F x (hb z hz)
      (hy.volt_eq_zero z (by simpa using hz)) (hy.current_eq_zero z (by simpa using hz)),
    tsum_eq_sum (s := Z) fun z hz => by
      rw [hy.volt_eq_zero z (by simpa using hz)]
      simp [areaNormSq]]

/-- For networks on `Z` the cost is `regionCost`. -/
theorem loadCost_eq_regionCost (F : Level d n S) (x : Sample d S) {s : ℝ} (hs : 0 ≤ s)
    {b : Vec d → BlockVec d} {Z : Finset (Fin d → ℤ)} (hb : ∀ z ∉ Z, b (intVec z) = 0)
    (hx : ∀ z ∈ Z, IsNetwork (F.field x z) ∧ IsIrreducible (F.field x z))
    {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ}
    (hy : IsCorrection (Z : Set (Fin d → ℤ)) y h) :
    loadCost F x s b y h =
      ENNReal.ofReal (regionCost Z F.U s (F.field x) (fun z => b (intVec z)) y h) := by
  have hz0 : ∀ z, IsZeroTotal ((√F.U)⁻¹ • (flatCurrent (b (intVec z)).2 + h z) :
      Terminal d n → ℝ) := by
    intro z
    have h1 := WalkW10.sum_flatCurrent (n := n) (b (intVec z)).2
    have h2 := hy.isCurrentField.1 z
    simp only [IsZeroTotal] at h1 h2 ⊢
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      h1, h2, add_zero, mul_zero]
  have hp : ∀ z ∈ Z, 0 ≤ unitPrice F.U (F.field x z)
      (cellFlatVolt (b (intVec z)).1 + cellVolt y z) (flatCurrent (b (intVec z)).2 + h z) :=
    fun z hz => PriceN2.price_nonneg (hx z hz).1 (hx z hz).2 _ (hz0 z)
  have ha : ∀ z : Fin d → ℤ, 0 ≤ areaNormSq (cellVolt y z) := fun z =>
    Finset.sum_nonneg fun a _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
  rw [loadCost_eq_sum F x s hb hy, regionCost,
    Finset.sum_coe_sort Z (fun z => unitPrice F.U (F.field x z)
      (cellFlatVolt (b (intVec z)).1 + cellVolt y z) (flatCurrent (b (intVec z)).2 + h z) +
        s * areaNormSq (cellVolt y z)), Finset.sum_add_distrib, ← Finset.mul_sum,
    ENNReal.ofReal_add (Finset.sum_nonneg hp)
      (mul_nonneg hs (Finset.sum_nonneg fun z _ => ha z)),
    ENNReal.ofReal_mul hs, ENNReal.ofReal_sum_of_nonneg hp,
    ENNReal.ofReal_sum_of_nonneg fun z _ => ha z]
  rfl

/-- Outside the cells of `x₀ + Γ r A B` a load supported in `x₀ + r A B` vanishes. -/
theorem theta_intVec_eq_zero {L : Mat d} {r Γ : ℝ} (hr : 0 ≤ r) (hΓ : 1 ≤ Γ) {x₀ : Vec d}
    {θ : Vec d → ℝ} (hθ : ∀ y ∉ ellipsoid x₀ (r • L), θ y = 0) {z : Fin d → ℤ}
    (hz : z ∉ cellsMeeting (ellipsoid x₀ ((Γ * r) • L))) : θ (intVec z) = 0 := by
  refine hθ _ fun h => hz ⟨0, fun i => by simp, ?_⟩
  rw [add_zero]
  exact ellipsoid_smul_subset x₀ L hr (le_mul_of_one_le_left hr hΓ) h

end LocalMin

open LocalMin in
theorem LocalMinimizer.proof : LocalMinimizer.Stmt := by
  intro d n Z U s _ hU hs
  let y : (Z → CellMap d n) → (Z → BlockVec d) →ₗ[ℝ] (Contact d n → ℝ) := fun M =>
    (LinearMap.fst ℝ _ _).comp ((corrOf Z n).comp (solCoeff U s M))
  let j : (Z → CellMap d n) → (Z → BlockVec d) →ₗ[ℝ] ((Fin d → ℤ) → Terminal d n → ℝ) := fun M =>
    (LinearMap.snd ℝ _ _).comp ((corrOf Z n).comp (solCoeff U s M))
  let φ : (Z → CellMap d n) → (Z → BlockVec d) →ₗ[ℝ] Coords Z n := fun M =>
    LinearMap.prod LinearMap.id (solCoeff U s M)
  let q : (Z → CellMap d n) → QuadraticForm ℝ (Z → BlockVec d) := fun M =>
    LinearMap.BilinMap.toQuadraticMap ((costForm U s M).compl₁₂ (φ M) (φ M))
  have hq : ∀ M D, q M D = costForm U s M (D, solCoeff U s M D) (D, solCoeff U s M D) :=
    fun M D => rfl
  have hentry : ∀ (z : Z) (a b : Terminal d n),
      Measurable fun m : (Z → CellMap d n) × (Z → BlockVec d) => m.1 z a b := fun z a b =>
    (Measurable.eval_matrix (M := fun N : Z → CellMap d n => N z)
      (measurable_pi_apply z)).comp measurable_fst
  have hsol : Measurable fun m : (Z → CellMap d n) × (Z → BlockVec d) =>
      solCoeff U s m.1 m.2 :=
    Measurable.of_eval fun k => measurable_solCoeff U s hentry measurable_snd k
  -- the minimizer
  have hmin : ∀ A : (Fin d → ℤ) → CellMap d n,
      (∀ z ∈ Z, IsNetwork (A z) ∧ IsIrreducible (A z)) → ∀ D : Z → BlockVec d,
      let M : Z → CellMap d n := fun z => A z
      regionCost Z U s A D (y M D) (j M D) = q M D ∧
      ∀ y' j', IsCorrection (Z : Set (Fin d → ℤ)) y' j' →
        q M D ≤ regionCost Z U s A D y' j' ∧
        (regionCost Z U s A D y' j' = q M D → y' = y M D ∧ j' = j M D) := by
    intro A hA D M
    have hM : ∀ z : Z, IsNetwork (M z) ∧ IsIrreducible (M z) := fun z => hA z.1 z.2
    refine ⟨?_, fun y' j' hc => ?_⟩
    · exact (costForm_self_eq_regionCost (A := A) (fun _ => rfl) hM (D, solCoeff U s M D)).symm
    · obtain ⟨c, hcc⟩ := exists_corrOf_eq Z (p := (y', j')) hc
      have h1 : regionCost Z U s A D y' j' = costForm U s M (D, c) (D, c) := by
        rw [costForm_self_eq_regionCost (A := A) (fun _ => rfl) hM, hcc]
      rw [costForm_eq_add hU hs hM, ← hq] at h1
      refine ⟨h1 ▸ le_add_of_nonneg_right (costForm_nonneg hs.le hM _), fun h2 => ?_⟩
      rw [h2, left_eq_add] at h1
      have h3 := sub_eq_zero.1 (eq_zero_of_costForm_self_eq_zero hU hs hM h1)
      rw [h3] at hcc
      exact ⟨(congrArg Prod.fst hcc).symm, (congrArg Prod.snd hcc).symm⟩
  refine ⟨y, j, q, fun a => ?_, fun z a => ?_, ?_, fun M D => corrOf_mem Z _, hmin, ?_⟩
  · exact measurable_linearMap_comp
      ((LinearMap.proj a).comp ((LinearMap.fst ℝ _ _).comp (corrOf Z n))) hsol
  · exact measurable_linearMap_comp ((LinearMap.proj a).comp ((LinearMap.proj z).comp
      ((LinearMap.snd ℝ _ _).comp (corrOf Z n)))) hsol
  · have h := measurable_costForm U s hentry (measurable_snd.prodMk hsol)
      (measurable_snd.prodMk hsol)
    exact h
  intro S F x r Γ x₀ θ b hFU hsr hr hΓ _ hZ hθ hx
  have hload : ∀ z ∉ Z, (fun w => θ w • b) (intVec z) = 0 := by
    intro z hz
    have := theta_intVec_eq_zero (L := F.A) hr.le hΓ (x₀ := x₀) (θ := θ) hθ (z := z)
      (by rw [← hZ]; simpa using hz)
    simp only [this, zero_smul]
  have hs' : (F.U * r ^ 2)⁻¹ = s := by rw [hFU, hsr]
  obtain ⟨h1, h2⟩ := hmin (F.field x) hx fun z => θ (intVec z) • b
  have hcost : ∀ y' j', IsCorrection (Z : Set (Fin d → ℤ)) y' j' →
      loadCost F x s (fun w => θ w • b) y' j' = ENNReal.ofReal
        (regionCost Z U s (F.field x) (fun z => θ (intVec z) • b) y' j') := by
    intro y' j' hc
    rw [loadCost_eq_regionCost F x hs.le hload hx hc, hFU]
  rw [localMin, hs', ← hZ]
  congr 1
  refine le_antisymm ?_ (le_iInf fun y' => le_iInf fun j' => le_iInf fun hc => ?_)
  · refine iInf_le_of_le (y (fun z => F.field x z) fun z => θ (intVec z) • b)
      (iInf_le_of_le (j (fun z => F.field x z) fun z => θ (intVec z) • b)
        (iInf_le_of_le (corrOf_mem Z _) ?_))
    exact (hcost _ _ (corrOf_mem Z _)).le.trans (ENNReal.ofReal_le_ofReal h1.le)
  · rw [hcost _ _ hc]
    exact ENNReal.ofReal_le_ofReal (h2 y' j' hc).1

end HDHC
