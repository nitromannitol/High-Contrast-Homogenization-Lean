module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.ThreeStart.Basic
public import HDHC.Proofs.Walk.ObservationDifference
public import HDHC.Proofs.Walk.WalkProjection.Ingredients
public import HDHC.Proofs.Walk.WalkProjection.Sum
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.AdjointSolution
public import HDHC.Proofs.Walk.AdjointObservation
public import HDHC.Proofs.Three.EllipsoidExit.Sample

/-!
# The costs of a flux observation away from its data

Helper for node AC19c. Away from the data the cost of a cell is its massive energy, so the middle
region is bounded by the iteration of C17a on boxes about the cell, and the far region by
`AdjointFar`. The source of a flux observation and its equation are as in the proof of C17b.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.H5

variable {d n : ℕ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ}
  {a c : (Fin d → ℤ) → Vec d} {U κ₀ c₁ t : ℝ}

/-- The source of a flux observation vanishes on the terminals of a cell whose neighbours have no
data. -/
theorem source_eq_zero (z : Fin d → ℤ) (y : Terminal d n)
    (h : ∀ z' : Fin d → ℤ, (∀ i, |z' i - z i| ≤ 1) → a z' = 0 ∧ c z' = 0) :
    (Observation.flux a c).source U A m (glue z y) = 0 := by
  change glueSum (fun z' => (A z')ᵀ *ᵥ cellFlatVolt (a z') + (√U)⁻¹ • flatCurrent (c z'))
    (glue z y) = 0
  unfold glueSum
  have h1 : ∀ z' : Fin d → ℤ, (∑ b : Terminal d n, if glue z' b = glue z y then
      (((A z')ᵀ *ᵥ cellFlatVolt (a z') + (√U)⁻¹ • flatCurrent (c z') :
        Terminal d n → ℝ)) b else 0) = 0 := by
    intro z'
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hg
    · have h2 : ∀ i, |z' i - z i| ≤ 1 := by
        intro i
        have h3 := congrFun (congrArg Prod.fst hg) i
        have key : ∀ (w : Fin d → ℤ) (e : Terminal d n),
            w i - 1 ≤ (glue w e).1 i ∧ (glue w e).1 i ≤ w i := by
          intro w e
          simp only [glue]
          split_ifs
          · omega
          · rw [Pi.sub_apply, Pi.single_apply]
            split_ifs <;> omega
        have h4 := key z' b
        have h5 := key z y
        rw [abs_le]
        omega
      obtain ⟨ha, hc⟩ := h z' h2
      have h4 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [cellFlatVolt, vecDot]
      have h5 : flatCurrent (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [flatCurrent, vecDot]
      rw [ha, hc, h4, h5, mulVec_zero, smul_zero, add_zero, Pi.zero_apply]
    · rfl
  rw [tsum_congr h1, tsum_zero]

/-- The source of a flux observation with data in a finite set of cells has finite support. -/
theorem finite_support_source (N : Finset (Fin d → ℤ)) (h : ∀ z ∉ N, a z = 0 ∧ c z = 0) :
    ((Observation.flux a c).source U A m).support.Finite := by
  classical
  refine ((N ×ˢ (Finset.univ : Finset (Terminal d n))).image
    fun p => glue p.1 p.2).finite_toSet.subset fun u hu => ?_
  by_contra hcon
  refine hu ?_
  change glueSum (fun z' => (A z')ᵀ *ᵥ cellFlatVolt (a z') + (√U)⁻¹ • flatCurrent (c z')) u = 0
  unfold glueSum
  have h1 : ∀ z' : Fin d → ℤ, (∑ b : Terminal d n, if glue z' b = u then
      (((A z')ᵀ *ᵥ cellFlatVolt (a z') + (√U)⁻¹ • flatCurrent (c z') :
        Terminal d n → ℝ)) b else 0) = 0 := by
    intro z'
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hg
    · have hz : z' ∉ N := fun hz => hcon (Finset.mem_image.2
        ⟨(z', b), Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩, hg⟩)
      obtain ⟨ha, hc⟩ := h z' hz
      have h4 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [cellFlatVolt, vecDot]
      have h5 : flatCurrent (n := n) (0 : Vec d) = 0 := by
        funext x
        simp [flatCurrent, vecDot]
      rw [ha, hc, h4, h5, mulVec_zero, smul_zero, add_zero, Pi.zero_apply]
    · rfl
  rw [tsum_congr h1, tsum_zero]

/-- The equation of the adjoint solution, on all terminals. -/
theorem adjoint_equation (hd : 1 ≤ d) {k : ℕ} (ht : 1 ≤ t) (f : IsNetworkField U c₁ κ₀ A H)
    (s : IsSpeedMass c₁ k A H m) (N : Finset (Fin d → ℤ)) (hac : ∀ z ∉ N, a z = 0 ∧ c z = 0)
    (x : Contact d n) :
    (globalNet fun z => (A z)ᵀ).op ((Observation.flux a c).adjoint κ₀ U t A m) x +
        t⁻¹ * m x * (Observation.flux a c).adjoint κ₀ U t A m x =
      (Observation.flux a c).source U A m x := by
  have h := (Change.adjoint_facts GlobalNetwork.proof AdjointSolution.proof
    AdjointObservation.proof hd ht f s (finite_support_source (U := U) (A := A) (m := m) N hac)).2 x
  rw [(GlobalNetwork.proof d n hd (fun z => (A z)ᵀ)
    fun z => (f.regular z).isNetwork.transpose).2.2.1]
  exact h

/-- Away from the data the cost of a cell is its energy and its mass term. -/
theorem cost_eq_of_free {Sp : Finset (Fin d → ℤ)} (hac : ∀ z ∉ Sp, a z = 0 ∧ c z = 0)
    (w : Fin d → ℤ) (hw : ∀ w' : Fin d → ℤ, (∀ i, |w' i - w i| ≤ 1) → w' ∉ Sp) :
    (Observation.flux a c).cost κ₀ U t A m w =
      cellE A w ((Observation.flux a c).adjoint κ₀ U t A m) +
        t⁻¹ * faceSum w fun x => m x * (Observation.flux a c).adjoint κ₀ U t A m x ^ 2 := by
  have h0 := hac w (hw w fun i => by simp)
  have h4 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
    funext x
    simp [cellFlatVolt, vecDot]
  have h1 : (Observation.flux a c).slope w = 0 := h0.1
  have h2 : (Observation.flux a c).dataCost U t w = 0 := by
    change ∑ i : Fin d, ∑ e : Bool,
      (vecNormSq (a w - a (w + Pi.single i (if e then 1 else -1))) +
        U⁻¹ * vecNormSq (c w - c (w + Pi.single i (if e then 1 else -1)))) = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e _ => ?_
    have h3 := hac _ (hw (w + Pi.single i (if e then 1 else -1)) fun j => by
      rw [Pi.add_apply, add_sub_cancel_left, Pi.single_apply]
      split_ifs <;> simp)
    rw [h0.1, h0.2, h3.1, h3.2]
    simp [vecNormSq, vecDot]
  unfold Observation.cost
  rw [h1, h2, h4, sub_zero, add_zero]
  rfl

/-- The mass term of a cell is at most `t` times its cost. -/
theorem faceSum_le_cost (hA : IsNetworkField U c₁ κ₀ A H) (hU : 0 ≤ U) (ht : 0 < t)
    (o : Observation d) (w : Fin d → ℤ) :
    t⁻¹ * faceSum w (fun x => m x * o.adjoint κ₀ U t A m x ^ 2) ≤ o.cost κ₀ U t A m w := by
  have h1 : 0 ≤ energy (A w) (cellVolt (o.adjoint κ₀ U t A m) w - cellFlatVolt (o.slope w)) :=
    (hA.regular w).isNetwork.energy_nonneg _
  have h2 : 0 ≤ o.dataCost U t w := by
    cases o with
    | mass r => exact mul_nonneg ht.le (sq_nonneg _)
    | flux a c =>
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => ?_
      exact add_nonneg (vecNormSq_nonneg _) (mul_nonneg (inv_nonneg.2 hU) (vecNormSq_nonneg _))
  unfold Observation.cost
  linarith

/-- The sum over the positive faces of a cell is at most the sum over all its terminals. -/
theorem faceSum_le_sum_glue (w : Fin d → ℤ) {f : Contact d n → ℝ} (hf : ∀ x, 0 ≤ f x) :
    faceSum w f ≤ ∑ b : Terminal d n, f (glue w b) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : FacePlace d n → Terminal d n, g = fun s => ⟨s.1, true, s.2⟩ :=
    ⟨_, rfl⟩
  have hgl : ∀ s, glue w (g s) = (w, s) := fun s => by
    rw [hg]
    simp [glue]
  have hinj : Function.Injective g := fun a b h => by
    have := congrArg (glue w) h
    rw [hgl, hgl] at this
    exact (Prod.ext_iff.1 this).2
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (s := Finset.univ.image g) (Finset.subset_univ _) fun b _ _ => hf _)
  rw [Finset.sum_image hinj.injOn]
  exact Finset.sum_congr rfl fun s _ => by rw [hgl]

/-- The lattice points within `k` of `z` lie in the box with half-sides `r₀ ≥ d k`. -/
theorem mem_cellsMeeting_of_latticeBox {O : Mat d} (hO : Oᵀ * O = 1) {z w : Fin d → ℤ} {k : ℕ}
    (hw : w ∈ latticeBox k z) {r : Fin d → ℝ} (hr : ∀ i, (d : ℝ) * k ≤ r i) :
    w ∈ cellsMeeting (frameBox O (intVec z) r) := by
  have hOO : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  refine ⟨0, fun i => by simp, fun i => ?_⟩
  rw [add_zero]
  have h1 : vecNormSq (intVec w - intVec z) ≤ d * (k : ℝ) ^ 2 := by
    refine H4.vecNormSq_le_of_abs_le fun j => ?_
    have h := (W8.mem_latticeBox.1 hw) j
    have h' : |((w j : ℝ)) - (z j : ℝ)| ≤ (k : ℝ) := by exact_mod_cast h
    exact h'
  have h2 : vecNormSq (Oᵀ *ᵥ (intVec w - intVec z)) ≤ ((d : ℝ) * k) ^ 2 := by
    rw [H4.vecNormSq_mulVec_of_orthogonal (by rwa [transpose_transpose])]
    refine h1.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Nat.le_self_pow two_ne_zero d
  exact (H4.abs_le_of_vecNormSq_le (by positivity) h2 i).trans (hr i)

/-- **The middle region.** If the box of the last step about `z` has no data and each step of C17a
contracts by `Fc`, the costs of the cells within `kE` of `z` are at most `Fc^J` times the total
cost. -/
theorem sum_box_cost_le (hd : 1 ≤ d) {k : ℕ} (hA : IsNetworkField U c₁ κ₀ A H)
    (hS : IsSpeedMass c₁ k A H m) (hU : 0 ≤ U) (ht : 1 ≤ t) {Sp : Finset (Fin d → ℤ)}
    (hac : ∀ z ∉ Sp, a z = 0 ∧ c z = 0) {O : Mat d} (hO : Oᵀ * O = 1) (z : Fin d → ℤ)
    (kE J : ℕ) {r₀ step : Fin d → ℝ} (hr₀ : ∀ i, (d : ℝ) * kE ≤ r₀ i) (hstep : ∀ i, 0 ≤ step i)
    (hfree : ∀ w ∈ cellsMeeting (frameBox O (intVec z) fun i => r₀ i + J * step i),
      ∀ w' : Fin d → ℤ, (∀ i, |w' i - w i| ≤ 1) → w' ∉ Sp)
    {Fc : ℝ≥0∞}
    (h17 : ∀ j < J,
      (∀ w ∈ cellsMeeting (frameBox O (intVec z) fun i => r₀ i + ((j + 1 : ℕ) : ℝ) * step i),
        ∀ y : Terminal d n,
          (globalNet fun z => (A z)ᵀ).op ((Observation.flux a c).adjoint κ₀ U t A m) (glue w y) +
            t⁻¹ * m (glue w y) * (Observation.flux a c).adjoint κ₀ U t A m (glue w y) = 0) →
      massiveEnergy t (fun z => (A z)ᵀ) m ((Observation.flux a c).adjoint κ₀ U t A m)
          (frameBox O (intVec z) fun i => r₀ i + (j : ℝ) * step i) ≤
        Fc * massiveEnergy t (fun z => (A z)ᵀ) m ((Observation.flux a c).adjoint κ₀ U t A m)
          (frameBox O (intVec z) fun i => r₀ i + ((j + 1 : ℕ) : ℝ) * step i)) :
    ∑ w ∈ latticeBox kE z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m w) ≤
      Fc ^ J * ((1 + ((latticeBox 1 (0 : Fin d → ℤ)).card : ℝ≥0∞)) *
        ∑' w, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m w)) := by
  set v := (Observation.flux a c).adjoint κ₀ U t A m with hv
  have ht0 : 0 < t := by linarith
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht0.le
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hS.area_le x)
  set B : ℕ → Set (Vec d) := fun j => frameBox O (intVec z) fun i => r₀ i + (j : ℝ) * step i
    with hB
  have hmono : ∀ j ≤ J, cellsMeeting (B j) ⊆ cellsMeeting (B J) := by
    rintro j hj w ⟨y, hy, hw⟩
    refine ⟨y, hy, fun i => (hw i).trans (add_le_add le_rfl ?_)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (hstep i)
  have hfreew : ∀ w ∈ cellsMeeting (B J), (Observation.flux a c).cost κ₀ U t A m w =
      cellE (fun z => (A z)ᵀ) w v + t⁻¹ * faceSum w fun x => m x * v x ^ 2 := by
    intro w hw
    rw [cost_eq_of_free hac w (hfree w hw)]
    unfold cellE
    rw [energy_transpose]
  have h1 : ∑ w ∈ latticeBox kE z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m w) ≤
      massiveEnergy t (fun z => (A z)ᵀ) m v (B 0) := by
    have hsub : ∀ w ∈ latticeBox kE z, w ∈ cellsMeeting (B 0) := fun w hw =>
      mem_cellsMeeting_of_latticeBox hO hw fun i => by
        simpa only [Nat.cast_zero, zero_mul, add_zero] using hr₀ i
    have h2 : ∀ w ∈ latticeBox kE z,
        ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m w) ≤
          (cellsMeeting (B 0)).indicator (fun w => ENNReal.ofReal
            (cellE (fun z => (A z)ᵀ) w v +
              t⁻¹ * ∑ b, m (glue w b) * v (glue w b) ^ 2)) w := by
      intro w hw
      rw [Set.indicator_of_mem (hsub w hw), hfreew w (hmono 0 (Nat.zero_le _) (hsub w hw))]
      refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ht'))
      exact faceSum_le_sum_glue w (f := fun x => m x * v x ^ 2)
        fun x => mul_nonneg (hm0 _) (sq_nonneg _)
    refine (Finset.sum_le_sum h2).trans ((ENNReal.sum_le_tsum _).trans_eq ?_)
    exact (tsum_subtype (cellsMeeting (B 0)) fun w => ENNReal.ofReal
      (cellE (fun z => (A z)ᵀ) w v + t⁻¹ * ∑ b, m (glue w b) * v (glue w b) ^ 2)).symm
  have h3 : ∀ j ≤ J, massiveEnergy t (fun z => (A z)ᵀ) m v (B 0) ≤
      Fc ^ j * massiveEnergy t (fun z => (A z)ᵀ) m v (B j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      refine mul_le_mul_right (h17 j (by omega) fun w hw y => ?_) _
      have h4 := adjoint_equation (a := a) (c := c) (U := U) (κ₀ := κ₀) hd ht hA hS Sp hac
        (glue w y)
      rw [← hv] at h4
      rw [h4]
      exact source_eq_zero w y fun w' hw' => hac w' (hfree w (hmono (j + 1) hj hw) w' hw')
  have h5 : massiveEnergy t (fun z => (A z)ᵀ) m v (B J) ≤
      (1 + ((latticeBox 1 (0 : Fin d → ℤ)).card : ℝ≥0∞)) *
        ∑' w, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m w) := by
    set C : (Fin d → ℤ) → ℝ≥0∞ := fun w =>
      ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m w) with hC
    have h6 : ∀ w : cellsMeeting (B J), ENNReal.ofReal (cellE (fun z => (A z)ᵀ) w v +
        t⁻¹ * ∑ b, m (glue (w : Fin d → ℤ) b) * v (glue (w : Fin d → ℤ) b) ^ 2) ≤
        C w + ∑ w' ∈ latticeBox 1 (w : Fin d → ℤ), C w' := by
      intro w
      have hE0 : 0 ≤ cellE (fun z => (A z)ᵀ) w v :=
        ((hA.regular _).isNetwork.transpose).energy_nonneg _
      have hf0 : ∀ w', 0 ≤ faceSum w' fun x => m x * v x ^ 2 := fun w' =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)
      have h7 : t⁻¹ * ∑ b, m (glue (w : Fin d → ℤ) b) * v (glue (w : Fin d → ℤ) b) ^ 2 ≤
          ∑ w' ∈ latticeBox 1 (w : Fin d → ℤ), t⁻¹ * faceSum w' fun x => m x * v x ^ 2 := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ ht'
        exact H4.sum_glue_le_box (w : Fin d → ℤ) le_rfl (g := fun x => m x * v x ^ 2)
          fun x => mul_nonneg (hm0 _) (sq_nonneg _)
      have h8 : cellE (fun z => (A z)ᵀ) w v ≤ (Observation.flux a c).cost κ₀ U t A m w := by
        rw [hfreew w w.2]
        exact le_add_of_nonneg_right (mul_nonneg ht' (hf0 _))
      have hc0 : ∀ w', 0 ≤ (Observation.flux a c).cost κ₀ U t A m w' := fun w' =>
        W8.cost_nonneg ht0.le hU hA hm0 _ _
      rw [ENNReal.ofReal_add hE0 (mul_nonneg ht' (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hm0 _) (sq_nonneg _)))]
      refine add_le_add (ENNReal.ofReal_le_ofReal h8) ?_
      rw [hC, ← ENNReal.ofReal_sum_of_nonneg fun w' _ => hc0 w']
      exact ENNReal.ofReal_le_ofReal (h7.trans (Finset.sum_le_sum fun w' _ =>
        faceSum_le_cost hA hU ht0 _ w'))
    refine (ENNReal.tsum_le_tsum h6).trans ?_
    rw [ENNReal.tsum_add, add_mul, one_mul]
    refine add_le_add (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective C) ?_
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun w => ∑ w' ∈ latticeBox 1 w, C w').trans ?_
    have h9 : ∀ w : Fin d → ℤ, ∑ w' ∈ latticeBox 1 w, C w' =
        ∑ e ∈ latticeBox 1 (0 : Fin d → ℤ), C (e + w) := fun w => by
      rw [W8.latticeBox_eq_map 1 w, Finset.sum_map]
      rfl
    simp only [h9]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_)
    exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective e) C
  exact h1.trans ((h3 J le_rfl).trans (mul_le_mul_right h5 _))

end HDHC.H5
