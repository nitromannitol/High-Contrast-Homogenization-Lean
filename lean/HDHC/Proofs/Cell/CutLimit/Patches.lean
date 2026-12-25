module

public import HDHC.Proofs.Cell.CutLimit.Traces
public import HDHC.Proofs.Cell.PatchPairing.Boundary
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The new contacts of (3.7) and linearity of the forward problem

The contacts, are chosen here as level sets of the traces, on which these oscillate by at most
`1/M`.
-/

public section

open MeasureTheory Set Filter Topology Matrix

namespace HDHC.C6

/-- A finite partition of `Γ`, up to a null set, into sets of positive measure on which finitely
many functions with values in `[0, 1]` oscillate by at most `1 / M`. -/
theorem exists_level_partition {α X : Type*} [MeasurableSpace α] [Fintype X] (μ : Measure α)
    {Γ : Set α} (hΓ : MeasurableSet Γ) (G : X → α → ℝ) (hG : ∀ x, Measurable (G x))
    (h0 : ∀ x y, 0 ≤ G x y) (h1 : ∀ x y, G x y ≤ 1) (M : ℕ) (hM : 0 < M) :
    ∃ (J : ℕ) (P : Fin J → Set α), (∀ j, MeasurableSet (P j)) ∧ (∀ j, 0 < μ (P j)) ∧
      (∀ j, P j ⊆ Γ) ∧ Pairwise (fun j j' => Disjoint (P j) (P j')) ∧ μ (Γ \ ⋃ j, P j) = 0 ∧
      ∀ j x, ∀ y ∈ P j, ∀ y' ∈ P j, |G x y - G x y'| ≤ (M : ℝ)⁻¹ := by
  classical
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set cell : (X → Fin (M + 1)) → Set α := fun κ => Γ ∩ {y | ∀ x, ⌊(M : ℝ) * G x y⌋₊ = κ x}
    with hcell
  have hm : ∀ κ, MeasurableSet (cell κ) := by
    intro κ
    refine hΓ.inter ?_
    have e : {y | ∀ x, ⌊(M : ℝ) * G x y⌋₊ = κ x} =
        ⋂ x, (fun y => ⌊(M : ℝ) * G x y⌋₊) ⁻¹' {(κ x : ℕ)} := by
      ext y
      simp
    rw [e]
    exact MeasurableSet.iInter fun x =>
      (Measurable.comp Nat.measurable_floor ((hG x).const_mul _)) (measurableSet_singleton _)
  set S := Finset.univ.filter fun κ => μ (cell κ) ≠ 0 with hS
  set e := S.equivFin with he
  refine ⟨S.card, fun j => cell (e.symm j).1, fun j => hm _, fun j => ?_,
    fun j => inter_subset_left,
    fun j j' h => ?_, ?_, fun j x y hy y' hy' => ?_⟩
  · have h : (e.symm j).1 ∈ Finset.univ.filter fun κ => μ (cell κ) ≠ 0 := (e.symm j).2
    exact pos_iff_ne_zero.2 (Finset.mem_filter.1 h).2
  · refine Set.disjoint_left.2 fun y hy hy' => h (e.symm.injective (Subtype.ext ?_))
    funext x
    exact Fin.ext ((hy.2 x).symm.trans (hy'.2 x))
  · refine measure_mono_null (t := ⋃ κ ∈ Finset.univ.filter fun κ => μ (cell κ) = 0, cell κ)
      (fun y hy => ?_) ((measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun κ hκ =>
        (Finset.mem_filter.1 hκ).2)
    have hb : ∀ x, ⌊(M : ℝ) * G x y⌋₊ < M + 1 := fun x => by
      refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
      exact mul_le_of_le_one_right hM'.le (h1 x y)
    set κ : X → Fin (M + 1) := fun x => ⟨_, hb x⟩ with hκ
    have hyc : y ∈ cell κ := ⟨hy.1, fun x => rfl⟩
    refine mem_biUnion (x := κ) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) hyc
    by_contra h
    have hκS : κ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
    refine hy.2 (mem_iUnion.2 ⟨e ⟨κ, hκS⟩, ?_⟩)
    rw [e.symm_apply_apply]
    exact hyc
  · have e1 := (hy.2 x).trans (hy'.2 x).symm
    have a1 := Nat.floor_le (mul_nonneg hM'.le (h0 x y))
    have a2 := Nat.lt_floor_add_one ((M : ℝ) * G x y)
    have b1 := Nat.floor_le (mul_nonneg hM'.le (h0 x y'))
    have b2 := Nat.lt_floor_add_one ((M : ℝ) * G x y')
    rw [e1] at a1 a2
    have h2 : |(M : ℝ) * G x y - (M : ℝ) * G x y'| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [← mul_sub, abs_mul, abs_of_pos hM'] at h2
    rw [inv_eq_one_div, le_div_iff₀ hM', mul_comm]
    exact h2

/-- The forward problem is linear. -/
theorem forward_sum {d : ℕ} {O : Box d} {X Y : Type*} [Fintype Y] {𝒦 : ContactSystem d Y}
    {a : CoeffField d} (hO : O.IsNondegenerate) (ha : IsEllipticOn O.toSet a) (s : Finset X)
    (c : X → ℝ) {φ : X → Y → ℝ} {u : X → H1Function O.toSet} {g : X → Vec d → ℝ}
    (h : ∀ x ∈ s, IsForwardExtension O 𝒦 a (φ x) (u x) (g x)) {w : H1Function O.toSet}
    (h1 : w.toFun = fun y => ∑ x ∈ s, c x * (u x).toFun y)
    (h2 : w.grad = fun y => ∑ x ∈ s, c x • (u x).grad y) :
    IsForwardExtension O 𝒦 a (fun y => ∑ x ∈ s, c x * φ x y) w
      fun y => ∑ x ∈ s, c x * g x y := by
  have := isFiniteMeasure_surface O
  refine ⟨isTrace_sum hO s c (fun x hx => (h x hx).trace) h1 h2, fun v k hv => ?_⟩
  have iL : ∀ x ∈ s, Integrable (fun y => c x * vecDot (v.grad y) (matVecMul (a y) ((u x).grad y)))
      (volume.restrict O.toSet) := fun x _ =>
    (integrable_vecDot v.gradMemL2 fun i => memLp_flux ha (u x).gradMemL2 i).const_mul _
  have eL : ∀ y, vecDot (v.grad y) (matVecMul (a y) (w.grad y)) =
      ∑ x ∈ s, c x * vecDot (v.grad y) (matVecMul (a y) ((u x).grad y)) := by
    intro y
    rw [h2]
    change v.grad y ⬝ᵥ (a y *ᵥ ∑ x ∈ s, c x • (u x).grad y) =
      ∑ x ∈ s, c x * (v.grad y ⬝ᵥ (a y *ᵥ (u x).grad y))
    rw [mulVec_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [integral_congr_ae (ae_of_all _ eL), integral_finsetSum _ iL]
  have eR : ∀ x ∈ s, ∫ y in O.toSet, c x * vecDot (v.grad y) (matVecMul (a y) ((u x).grad y)) =
      ∑ z, c x * (𝒦.cond z * ∫ y in 𝒦.patch z, k y * (φ x z - g x y) ∂O.surface) := by
    intro x hx
    rw [integral_const_mul, (h x hx).weak v k hv, Finset.mul_sum]
  rw [Finset.sum_congr rfl eR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hi : ∀ x ∈ s, Integrable (fun y => c x * (k y * (φ x z - g x y)))
      (O.surface.restrict (𝒦.patch z)) := fun x hx =>
    ((hv.memL2.restrict _).integrable_mul
      ((memLp_const (φ x z)).sub ((h x hx).trace.memL2.restrict _))).const_mul _
  have e : ∀ y, k y * ((∑ x ∈ s, c x * φ x z) - ∑ x ∈ s, c x * g x y) =
      ∑ x ∈ s, c x * (k y * (φ x z - g x y)) := by
    intro y
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_const_mul]
  ring

/-- A sequence that tends to zero in `L²` does so against every function of `L²`. -/
theorem tendsto_integral_mul_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    {h : ℕ → α → ℝ} (hp : MemLp p 2 μ) (hh : ∀ s, MemLp (h s) 2 μ)
    (h0 : Tendsto (fun s => ∫ x, h s x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun s => ∫ x, p x * h s x ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s => √(∫ x, p x ^ 2 ∂μ) * √(∫ x, h s x ^ 2 ∂μ)) atTop (𝓝 0) := by
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at h2
    have h3 := h2.const_mul (√(∫ x, p x ^ 2 ∂μ))
    rwa [mul_zero] at h3
  refine squeeze_zero_norm (fun s => ?_) h1
  have hi : Integrable (fun x => |p x * h s x|) μ := (hp.integrable_mul (hh s)).abs
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)).trans
    (abs_integral_mul_le hp (hh s))
  rw [Real.norm_eq_abs]

theorem tendsto_integral_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → ℝ}
    {h : ℕ → α → ℝ} (hp : MemLp p 2 μ) (hh : ∀ s, MemLp (h s) 2 μ)
    (h0 : Tendsto (fun s => ∫ x, h s x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun s => ∫ x, (p x - h s x) ^ 2 ∂μ) atTop (𝓝 (∫ x, p x ^ 2 ∂μ)) := by
  have e : ∀ s, ∫ x, (p x - h s x) ^ 2 ∂μ =
      (∫ x, p x ^ 2 ∂μ) - 2 * (∫ x, p x * h s x ∂μ) + ∫ x, h s x ^ 2 ∂μ := by
    intro s
    have i1 : Integrable (fun x => p x ^ 2) μ := hp.integrable_sq
    have i2 : Integrable (fun x => 2 * (p x * h s x)) μ :=
      (hp.integrable_mul (hh s)).const_mul _
    have i3 : Integrable (fun x => h s x ^ 2) μ := (hh s).integrable_sq
    have i4 : Integrable (fun x => p x ^ 2 - 2 * (p x * h s x)) μ := i1.sub i2
    rw [← integral_const_mul, ← integral_sub i1 i2, ← integral_add i4 i3]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have h1 := ((tendsto_integral_mul_zero hp hh h0).const_mul 2).const_sub (∫ x, p x ^ 2 ∂μ)
  have h2 := h1.add h0
  rw [mul_zero, sub_zero, add_zero] at h2
  simpa only [e] using h2

end HDHC.C6
