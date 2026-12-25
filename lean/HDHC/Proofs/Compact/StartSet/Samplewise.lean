module

public import HDHC.Statements.Compact.IsotropicContraction
public import HDHC.Statements.Walk.AdjointSolution
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field

/-!
# The hypothesis (6.5) for isotropic data: the estimates for one sample

Proof of `StartSet.Stmt`, node C6b. The adjoint solution of a flux observation solves the
homogeneous equation away from the data, so the contraction C6a applies on nested boxes.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.K7

variable {d n : ℕ} {U c κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m : Contact d n → ℝ} {a cc : (Fin d → ℤ) → Vec d}

/-- A network field stays a network field with a larger structure constant. -/
theorem isNetworkField_mono {c' : ℝ} (h : IsNetworkField U c κ₀ A H) (hc : c ≤ c') (hc' : 0 ≤ c') :
    IsNetworkField U c' κ₀ A H := by
  refine ⟨h.one_le_U, h.one_le_H, fun z => ?_, h.rate_le⟩
  have hr := h.regular z
  have h1 : 1 ≤ H z := h.one_le_H z
  refine ⟨hr.isNetwork, hr.isIrreducible,
    hr.bounds.mono hr.isNetwork (by linarith [h.one_le_U]) hc ?_⟩
  rcases le_total c 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (Real.rpow_nonneg (by linarith) _)).trans
      (mul_nonneg hc' (Real.rpow_nonneg (by linarith) _))
  · exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le h1 hc) (Real.rpow_nonneg (by linarith) _)
      hc'

theorem dataCost_flux_nonneg (hU : 0 ≤ U) (z : Fin d → ℤ) :
    0 ≤ (Observation.flux a cc).dataCost U t z := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => ?_
  have h : ∀ v : Vec d, 0 ≤ vecNormSq v := fun v =>
    by unfold vecNormSq vecDot; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
  exact add_nonneg (h _) (mul_nonneg (inv_nonneg.2 hU) (h _))

/-- The two parts of the local cost that do not involve the data. -/
theorem add_le_cost (hU : 0 ≤ U) (w : Contact d n → ℝ)
    (hw : w = (Observation.flux a cc).adjoint κ₀ U t A m) (z : Fin d → ℤ) :
    energy (A z) (cellVolt w z - cellFlatVolt (a z)) +
        t⁻¹ * faceSum z (fun x => m x * w x ^ 2) ≤
      (Observation.flux a cc).cost κ₀ U t A m z := by
  subst hw
  exact le_add_of_nonneg_right (dataCost_flux_nonneg hU z)

theorem faceSum_nonneg_sq (hm : ∀ x, 0 ≤ m x) (w : Contact d n → ℝ) (z : Fin d → ℤ) :
    0 ≤ faceSum z (fun x => m x * w x ^ 2) :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)

theorem cost_nonneg (hA : ∀ z, IsNetwork (A z)) (hU : 0 ≤ U) (ht : 0 < t) (hm : ∀ x, 0 ≤ m x)
    (z : Fin d → ℤ) : 0 ≤ (Observation.flux a cc).cost κ₀ U t A m z :=
  le_trans (add_nonneg ((hA z).energy_nonneg _)
    (mul_nonneg (inv_nonneg.2 ht.le) (faceSum_nonneg_sq hm _ _))) (add_le_cost hU _ rfl z)

/-- The mass term of one cell is at most its cost. -/
theorem faceSum_le_cost (hA : ∀ z, IsNetwork (A z)) (hU : 0 ≤ U) (w : Contact d n → ℝ)
    (hw : w = (Observation.flux a cc).adjoint κ₀ U t A m) (z : Fin d → ℤ) :
    t⁻¹ * faceSum z (fun x => m x * w x ^ 2) ≤
      (Observation.flux a cc).cost κ₀ U t A m z :=
  le_trans (le_add_of_nonneg_left ((hA z).energy_nonneg _)) (add_le_cost hU w hw z)

/-- The terminals of a cell are those of its positive faces and those of the positive faces of the
neighbors. -/
theorem sum_glue_le (f : Contact d n → ℝ) (hf : ∀ x, 0 ≤ f x) (z : Fin d → ℤ) :
    ∑ a, f (glue z a) ≤ faceSum z f + ∑ i : Fin d, faceSum (z - Pi.single i 1) f := by
  let e : Terminal d n ≃ Bool × FacePlace d n :=
    { toFun := fun a => (a.positive, ⟨a.dir, a.idx⟩)
      invFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ∑ a, f (glue z a) =
      ∑ p : Bool × FacePlace d n, f (glue z (e.symm p)) :=
    (Equiv.sum_comp e.symm fun a => f (glue z a)).symm
  rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
  refine add_le_add (le_of_eq rfl) ?_
  have h2 : ∀ s : FacePlace d n, f (glue z (e.symm (false, s))) ≤
      ∑ i : Fin d, f (z - Pi.single i 1, s) := fun s =>
    Finset.single_le_sum (f := fun i => f (z - Pi.single i 1, s)) (fun _ _ => hf _)
      (Finset.mem_univ s.1)
  refine (Finset.sum_le_sum fun s _ => h2 s).trans_eq ?_
  rw [Finset.sum_comm]
  rfl

theorem latticeBox_add (k l : ℕ) (z : Fin d → ℤ) :
    Finset.Icc (fun i => (z i - k) - l) (fun i => (z i + k) + l) = latticeBox (k + l) z := by
  unfold latticeBox
  congr 1 <;> funext i <;> push_cast <;> ring

theorem mem_latticeBox_iff {k : ℕ} {z z' : Fin d → ℤ} :
    z' ∈ latticeBox k z ↔ ∀ i, |z' i - z i| ≤ k := by
  rw [W3.mem_latticeBox]
  refine forall_congr' fun i => ?_
  rw [abs_le]; lia

theorem latticeBox_mono {k l : ℕ} (h : k ≤ l) (z : Fin d → ℤ) : latticeBox k z ⊆ latticeBox l z :=
  fun z' hz' => mem_latticeBox_iff.2 fun i => (mem_latticeBox_iff.1 hz' i).trans (by lia)

theorem card_latticeBox (k : ℕ) (z : Fin d → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ d := by
  rw [latticeBox, Pi.card_Icc]
  have : ∀ i, (Finset.Icc (z i - k) (z i + k)).card = 2 * k + 1 := fun i => by
    rw [Int.card_Icc]; lia
  simp [this]

/-- The nested boxes: with `I` applications of C6a, the mass term at the cell `z₀` is small if the
data vanish near the largest box. -/
theorem faceSum_le_of_far (hd : 1 ≤ d) {c₁ cI : ℝ} {k₀ : ℕ}
    (hcontr : ∀ (n : ℕ) (U κ₀ t D₀ : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → (∀ x, contactArea d n ≤ m x) →
      U ≤ t → 1 ≤ D₀ → ∀ (lo hi : Fin d → ℤ) (k : ℕ), D₀ * √t + k₀ ≤ k →
      let B₁ := Finset.Icc (fun i => lo i - (k : ℤ)) fun i => hi i + k
      let T : (Fin d → ℤ) → (Contact d n → ℝ) → ℝ := fun z w =>
        cellE A z w + t⁻¹ * ∑ a, m (glue z a) * cellVolt w z a ^ 2
      ∀ h : ℝ, (∀ z ∈ B₁, H z ≤ h) →
      ∀ A' ∈ ({A, fun z => (A z)ᵀ} : Set ((Fin d → ℤ) → CellMap d n)), ∀ w : Contact d n → ℝ,
        (∀ z ∈ B₁, ∀ a, (globalNet A').op w (glue z a) + t⁻¹ * m (glue z a) * w (glue z a) = 0) →
        ∑ z ∈ Finset.Icc lo hi, T z w ≤ cI * h ^ cI * D₀⁻¹ * ∑ z ∈ B₁, T z w)
    (hcI : 0 ≤ cI) (hA : IsNetworkField U c₁ κ₀ A H) (hm : ∀ x, contactArea d n ≤ m x)
    (hUt : U ≤ t) {D₀ h : ℝ} (hD : 1 ≤ D₀) {k I : ℕ} (hk : D₀ * √t + k₀ ≤ k) (z₀ : Fin d → ℤ)
    (hh : ∀ z ∈ latticeBox (I * k) z₀, H z ≤ h)
    (hdata : ∀ z ∈ latticeBox (I * k + 1) z₀, a z = 0 ∧ cc z = 0)
    (hfin : ((Observation.flux a cc).source U A m).support.Finite) :
    let w := (Observation.flux a cc).adjoint κ₀ U t A m
    t⁻¹ * faceSum z₀ (fun x => m x * w x ^ 2) ≤
      (cI * h ^ cI * D₀⁻¹) ^ I * ((d + 1) *
        ∑ z ∈ latticeBox (I * k + 1) z₀, (Observation.flux a cc).cost κ₀ U t A m z) := by
  intro w
  have hU : 1 ≤ U := hA.one_le_U
  have ht : 0 < t := by linarith
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hnetT : ∀ z, IsNetwork (A z)ᵀ := fun z => (hnet z).transpose
  have hw : w = (Observation.flux a cc).adjoint κ₀ U t A m := rfl
  -- the equation
  have hadm : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).IsAdmissible :=
    ((GlobalNetwork.proof d n hd _ hnetT).2.2.2.2.2.2 U c₁ κ₀ t H m hA.transpose ht hm).1
  have heq : ∀ z ∈ latticeBox (I * k) z₀, ∀ b, (globalNet fun z => (A z)ᵀ).op w (glue z b) +
      t⁻¹ * m (glue z b) * w (glue z b) = 0 := by
    intro z hz b
    have h1 := (AdjointSolution.proof (Fin d → ℤ) (Contact d n) _ hadm _ hfin).1 (glue z b)
    have h2 : (Observation.flux a cc).source U A m (glue z b) = 0 := by
      have h3 : ∀ z', z' ∈ latticeBox 1 z → a z' = 0 ∧ cc z' = 0 := fun z' hz' => by
        refine hdata z' (mem_latticeBox_iff.2 fun i => ?_)
        have h4 := mem_latticeBox_iff.1 hz i
        have h5 := mem_latticeBox_iff.1 hz' i
        have h6 := abs_sub_le (z' i) (z i) (z₀ i)
        push_cast at h4 h5 ⊢
        lia
      change glueSum _ (glue z b) = 0
      rw [glueSum, tsum_congr (g := fun _ => (0 : ℝ)) (fun z' => ?_), tsum_zero]
      refine Finset.sum_eq_zero fun b' _ => ?_
      split
      · rename_i e
        have h7 : z' ∈ latticeBox 1 z := by
          have h8 := (W3.glue_eq_iff z b (glue z b)).1 rfl
          have h9 := (W3.glue_eq_iff z' b' (glue z b)).1 e
          have h10 : ∀ y, y = (glue z b).1 ∨ y = W3.nextCell (glue z b) →
              ∀ i, 0 ≤ y i - (glue z b).1 i ∧ y i - (glue z b).1 i ≤ 1 := by
            rintro y (rfl | rfl) i
            · simp
            · simp only [W3.nextCell, Pi.add_apply, Pi.single_apply]
              split_ifs <;> lia
          refine mem_latticeBox_iff.2 fun i => ?_
          have h11 := h10 z (h8.imp And.left And.left) i
          have h12 := h10 z' (h9.imp And.left And.left) i
          rw [abs_le]; push_cast; lia
        obtain ⟨ha, hc⟩ := h3 z' h7
        have h10 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
          funext x; simp [cellFlatVolt, vecDot]
        have h11 : flatCurrent (n := n) (0 : Vec d) = 0 := by
          funext x; simp [flatCurrent, vecDot]
        rw [ha, hc, h10, h11, mulVec_zero, smul_zero, add_zero, Pi.zero_apply]
      · rfl
    rw [h2] at h1
    have h3 : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).net = globalNet fun z => (A z)ᵀ := rfl
    rw [h3, show (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).time = t from rfl, one_div] at h1
    exact h1
  set T : (Fin d → ℤ) → (Contact d n → ℝ) → ℝ := fun z w =>
    cellE A z w + t⁻¹ * ∑ b, m (glue z b) * cellVolt w z b ^ 2 with hT
  have hT0 : ∀ z, 0 ≤ T z w := fun z => add_nonneg ((hnet z).energy_nonneg _)
    (mul_nonneg (inv_nonneg.2 ht.le)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)))
  set G : ℕ → ℝ := fun i => ∑ z ∈ latticeBox (i * k) z₀, T z w with hG
  have hh1 : 1 ≤ h := (hA.one_le_H z₀).trans
    (hh z₀ (mem_latticeBox_iff.2 fun i => by rw [sub_self, abs_zero]; positivity))
  set q := cI * h ^ cI * D₀⁻¹ with hq
  have hq0 : 0 ≤ q := by
    have : 0 ≤ D₀⁻¹ := inv_nonneg.2 (by linarith)
    have : 0 ≤ h ^ cI := Real.rpow_nonneg (by linarith) _
    positivity
  have hstep : ∀ i < I, G i ≤ q * G (i + 1) := by
    intro i hi
    have hsize : i * k + k ≤ I * k := by
      have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi)
      rwa [Nat.succ_mul] at this
    have hB : Finset.Icc (fun j => (z₀ j - (i * k : ℕ)) - (k : ℤ))
        (fun j => (z₀ j + (i * k : ℕ)) + k) = latticeBox ((i + 1) * k) z₀ := by
      rw [latticeBox_add, Nat.succ_mul]
    have h1 := hcontr n U κ₀ t D₀ A H m hA hm hUt hD (fun j => z₀ j - (i * k : ℕ))
      (fun j => z₀ j + (i * k : ℕ)) k hk
    simp only [hB] at h1
    refine h1 h (fun z hz => hh z (latticeBox_mono ?_ _ hz)) _
      (Set.mem_insert_of_mem _ rfl) w fun z hz b => heq z (latticeBox_mono ?_ _ hz) b
    all_goals rwa [Nat.succ_mul]
  have hiter : ∀ i ≤ I, G 0 ≤ q ^ i * G i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      refine (ih (by lia)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep i (by lia)) (pow_nonneg hq0 _)
  -- the two ends
  have hlow : t⁻¹ * faceSum z₀ (fun x => m x * w x ^ 2) ≤ G 0 := by
    have h1 : G 0 = T z₀ w := by
      have : latticeBox 0 z₀ = {z₀} := by
        unfold latticeBox; simp
      simp only [hG, zero_mul, this, Finset.sum_singleton]
    have h2 : faceSum z₀ (fun x => m x * w x ^ 2) ≤ ∑ b, m (glue z₀ b) * cellVolt w z₀ b ^ 2 := by
      let e : FacePlace d n → Terminal d n := fun s => ⟨s.1, true, s.2⟩
      have he : Function.Injective e := fun x y hxy => by
        obtain ⟨i, s⟩ := x
        obtain ⟨j, s'⟩ := y
        simp only [e, Terminal.mk.injEq, true_and] at hxy
        obtain ⟨rfl, h2⟩ := hxy
        rw [eq_of_heq h2]
      have h3 : faceSum z₀ (fun x => m x * w x ^ 2) =
          ∑ b ∈ Finset.univ.image e, m (glue z₀ b) * cellVolt w z₀ b ^ 2 := by
        rw [Finset.sum_image fun x _ y _ h => he h]
        refine Finset.sum_congr rfl fun s _ => ?_
        have : glue z₀ (e s) = (z₀, s) := by simp [e, glue]
        simp only [cellVolt, this]
      rw [h3]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => mul_nonneg (hm0 _) (sq_nonneg _)
    rw [h1]
    exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ht.le)).trans
      (le_add_of_nonneg_left ((hnet z₀).energy_nonneg _))
  have hup : G I ≤ (d + 1) *
      ∑ z ∈ latticeBox (I * k + 1) z₀, (Observation.flux a cc).cost κ₀ U t A m z := by
    set C := ∑ z ∈ latticeBox (I * k + 1) z₀, (Observation.flux a cc).cost κ₀ U t A m z with hC
    have hcost : ∀ z, 0 ≤ (Observation.flux a cc).cost κ₀ U t A m z := fun z =>
      cost_nonneg hnet (by linarith) ht hm0 z
    have h1 : ∀ z ∈ latticeBox (I * k) z₀, T z w ≤ (Observation.flux a cc).cost κ₀ U t A m z +
        ∑ i : Fin d, (Observation.flux a cc).cost κ₀ U t A m (z - Pi.single i 1) := by
      intro z hz
      have h2 := sum_glue_le (fun x => m x * w x ^ 2)
        (fun x => mul_nonneg (hm0 _) (sq_nonneg _)) z
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ht.le)
      rw [mul_add] at h3
      have h4 : cellE A z w + t⁻¹ * faceSum z (fun x => m x * w x ^ 2) ≤
          (Observation.flux a cc).cost κ₀ U t A m z := by
        have h5 := add_le_cost (κ₀ := κ₀) (t := t) (A := A) (m := m) (a := a) (cc := cc)
          (by linarith : 0 ≤ U) w hw z
        have h6 : a z = 0 := (hdata z (latticeBox_mono (Nat.le_succ _) _ hz)).1
        have h7 : cellFlatVolt (n := n) (0 : Vec d) = 0 := by
          funext x; simp [cellFlatVolt, vecDot]
        rwa [h6, h7, sub_zero] at h5
      have h8 : t⁻¹ * ∑ i : Fin d, faceSum (z - Pi.single i 1) (fun x => m x * w x ^ 2) ≤
          ∑ i : Fin d, (Observation.flux a cc).cost κ₀ U t A m (z - Pi.single i 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => faceSum_le_cost hnet (by linarith) w hw _
      change cellE A z w + t⁻¹ * ∑ b, m (glue z b) * w (glue z b) ^ 2 ≤ _
      linarith
    have h9 : ∑ z ∈ latticeBox (I * k) z₀, (Observation.flux a cc).cost κ₀ U t A m z ≤ C :=
      Finset.sum_le_sum_of_subset_of_nonneg (latticeBox_mono (Nat.le_succ _) _)
        fun z _ _ => hcost z
    have h10 : ∀ i : Fin d, ∑ z ∈ latticeBox (I * k) z₀,
        (Observation.flux a cc).cost κ₀ U t A m (z - Pi.single i 1) ≤ C := by
      intro i
      rw [← Finset.sum_image (s := latticeBox (I * k) z₀) (g := fun z => z - Pi.single i 1)
        (f := fun z => (Observation.flux a cc).cost κ₀ U t A m z)
        (fun x _ y _ hxy => sub_left_injective hxy)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z' hz' => ?_) fun z _ _ => hcost z
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
      refine mem_latticeBox_iff.2 fun j => ?_
      have h11 := mem_latticeBox_iff.1 hz j
      rw [abs_le] at h11 ⊢
      rw [Pi.sub_apply, Pi.single_apply]
      push_cast at h11 ⊢
      split_ifs <;> lia
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h12 := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => h10 i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h12
    linarith
  exact hlow.trans ((hiter I le_rfl).trans (mul_le_mul_of_nonneg_left hup (pow_nonneg hq0 _)))

end HDHC.K7
