module

public import HDHC.Proofs.Exterior.LocalEnergyRobin.EntropySum

/-!
# The entropy densities of a box as functions of the network

The densities depend only on the network and the mass in the box, commute with the shifts and are
measurable. The energy of a bounded solution in a cell inside the box is at most four times the sum
of the densities of two exit problems, which differ in the law of the label at a killing only. The
densities contain no value of the solution.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal ENNReal

namespace HDHC.ExtF

variable {d n : ℕ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ} {μ : ℝ}
  {B : Finset (Fin d → ℤ)}

/-! ## Locality, shifts, measurability -/

/-- The density depends on the data in the box only. -/
theorem boxEntropy_congr {A' : (Fin d → ℤ) → CellMap d n} {m' : Contact d n → ℝ}
    {k k' : Contact d n → Bool → ℝ} (hA : ∀ z ∈ B, A z = A' z)
    (hm : ∀ x ∈ boxContacts n B, m x = m' x) (hk : ∀ x ∈ boxContacts n B, k x = k' x) :
    boxEntropy A m μ B k = boxEntropy A' m' μ B k' := by
  funext x
  unfold boxEntropy
  rw [boxData_congr hA hm hk]

/-- The density in a shifted box is the density for the shifted data. -/
theorem boxEntropy_shift (c : Fin d → ℤ) (k : Contact d n → Bool → ℝ) (x : Contact d n) :
    boxEntropy A m μ (B.map (addRightEmbedding c)) k (shiftContact c x) =
      boxEntropy (fun z => A (z + c)) (fun x => m (shiftContact c x)) μ B
        (fun x => k (shiftContact c x)) x := by
  by_cases h : x ∈ boxContacts n B
  · refine (boxEntropy_coe (boxShift n B c ⟨x, h⟩)).trans ?_
    refine Eq.trans ?_ (boxEntropy_coe ⟨x, h⟩).symm
    rw [← boxData_shift, ExitData.entropy_relabel]
  · rw [boxEntropy, boxEntropy, dite_eq_right h, dite_eq_right fun h' =>
      h ((mem_boxContacts_shift c x).1 h')]

/-- The density is measurable if the data are. -/
theorem measurable_boxEntropy {Ω : Type*} [MeasurableSpace Ω] {Aω : Ω → (Fin d → ℤ) → CellMap d n}
    {mω : Ω → Contact d n → ℝ} (hA : ∀ z a b, Measurable fun ω => Aω ω z a b)
    (hm : ∀ x, Measurable fun ω => mω ω x) (k : Contact d n → Bool → ℝ) (x : Contact d n) :
    Measurable fun ω => boxEntropy (Aω ω) (mω ω) μ B k x := by
  classical
  unfold boxEntropy
  by_cases h : x ∈ boxContacts n B
  · simp only [dite_eq_left h]
    refine ExitData.measurable_entropy (fun ω => boxData (Aω ω) (mω ω) μ B k)
      (C := {x | x.1 ∈ innerContacts n (B : Set (Fin d → ℤ))}) (fun _ => rfl) (fun x y => ?_)
      (fun x => ?_) (fun x j => measurable_const) (fun x j => measurable_const)
      (fun j => measurable_const) _
    · simp only [boxData, globalNet]
      refine Finset.measurable_sum _ fun z _ => Finset.measurable_sum _ fun a _ =>
        Finset.measurable_sum _ fun b _ => ?_
      split_ifs
      · exact (hA z a b).neg.real_toNNReal
      · exact measurable_const
    · exact ((hm x.1).const_mul μ).real_toNNReal
  · simp only [dite_eq_right h]
    exact measurable_const

/-! ## The bound of the energy -/

/-- The label at a killing is `+1`. -/
noncomputable def killOne : Contact d n → Bool → ℝ := fun _ b => if b then 1 else 0

/-- The label at a killing in `x` has the mean `κ x`. -/
noncomputable def killMean (κ : Contact d n → ℝ) : Contact d n → Bool → ℝ := fun x b =>
  if b then (1 + κ x) / 2 else (1 - κ x) / 2

theorem killOne_nonneg (x : Contact d n) (b : Bool) : 0 ≤ killOne x b := by
  cases b <;> simp [killOne]

theorem killOne_sum (x : Contact d n) : killOne x true + killOne x false = 1 := by
  simp [killOne]

theorem killMean_nonneg {κ : Contact d n → ℝ} (hκ : ∀ x, |κ x| ≤ 1) (x : Contact d n) (b : Bool) :
    0 ≤ killMean κ x b := by
  have := abs_le.1 (hκ x)
  cases b
  · simp only [killMean, Bool.false_eq_true, ite_false]
    linarith only [this.2]
  · simp only [killMean, ite_true]
    linarith only [this.1]

theorem killMean_sum (κ : Contact d n → ℝ) (x : Contact d n) :
    killMean κ x true + killMean κ x false = 1 := by
  simp only [killMean, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The energy in a cell inside the box of a solution `u` with a datum `c + κ`, where `u`, `c` and
`κ` are at most one. The right side contains neither `u` nor `c`. -/
theorem cellE_le_boxEntropy (hA : ∀ z, IsNetwork (A z)) (hm : ∀ x, 0 < m x) (hμ : 0 < μ)
    {κ : Contact d n → ℝ} (hκ : ∀ x, |κ x| ≤ 1) {c : ℝ} (hc : |c| ≤ 1) {u f : Contact d n → ℝ}
    (hu : ∀ x, |u x| ≤ 1) (hf : ∀ x ∈ boxContacts n B, f x = c + κ x)
    (heq : ∀ x, (globalNet A).op u x + μ * m x * u x = μ * m x * f x) {z : Fin d → ℤ}
    (hz : ∀ a, glue z a ∈ innerContacts n (B : Set (Fin d → ℤ))) :
    cellE A z u ≤ 4 * ∑ a, (boxEntropy A m μ B killOne (glue z a) +
      boxEntropy A m μ B (killMean κ) (glue z a)) := by
  classical
  have h₁ := boxData_isRegular (A := A) (B := B) hm hμ killOne_nonneg killOne_sum
  have h₂ := boxData_isRegular (A := A) (B := B) hm hμ (killMean_nonneg hκ) (killMean_sum κ)
  let a₁ : boxContacts n B ⊕ Bool → ℝ := Sum.elim (fun _ => 0) fun b => if b then 1 else 0
  let a₂ : boxContacts n B ⊕ Bool → ℝ := Sum.elim (fun i => u i.1) fun b => if b then 1 else -1
  have ha₁ : ∀ i, |a₁ i| ≤ 1 := by rintro (i | b) <;> [skip; cases b] <;> simp [a₁]
  have ha₂ : ∀ i, |a₂ i| ≤ 1 := by
    rintro (i | b)
    · exact hu i.1
    · cases b <;> simp [a₂]
  have hkill : ∀ (k : Contact d n → Bool → ℝ) (x : boxContacts n B),
      ((boxData A m μ B k).kill x : ℝ) = μ * m x.1 := fun k x =>
    Real.coe_toNNReal _ (mul_pos hμ (hm _)).le
  -- the solution is a combination of the two expected payoffs
  have hw : (fun x : boxContacts n B => u x.1 - c * (boxData A m μ B killOne).payoff a₁ x) =
      (boxData A m μ B (killMean κ)).payoff a₂ := by
    refine h₂.eq_payoff a₂ _ (fun x hx => ?_) fun x hx => ?_
    · have h : (boxData A m μ B killOne).payoff a₁ x = 0 := by
        have hx' : x ∉ (boxData A m μ B killOne).cont := hx
        rw [ExitData.payoff, (boxData A m μ B killOne).isSolution_law.stopped x hx']
        simp [boxData, a₁]
      rw [h]
      simp [boxData, a₂]
    · have h := h₁.payoff_eqn a₁ (x := x) hx
      have hu' := heq x.1
      rw [op_globalNet_inner u hx] at hu'
      have hk₁ : ∑ i, (boxData A m μ B killOne).killLaw x i * a₁ i = 1 := by
        simp [boxData, a₁, killOne]
      have hk₂ : ∑ i, (boxData A m μ B (killMean κ)).killLaw x i * a₂ i = κ x.1 := by
        simp only [boxData, a₂, killMean, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          zero_mul, Finset.sum_const_zero, Fintype.sum_bool, Bool.false_eq_true, ite_false,
          ite_true]
        ring
      have hr : ∀ y, ((boxData A m μ B (killMean κ)).rate x y : ℝ) =
        ((boxData A m μ B killOne).rate x y : ℝ) := fun _ => rfl
      have hr' : ∀ y : boxContacts n B, ((∑ z ∈ B, (globalNet A).rate z x.1 y.1 : ℝ≥0) : ℝ) =
        ((boxData A m μ B killOne).rate x y : ℝ) := fun _ => rfl
      rw [hk₁, ExitData.total, hkill, add_mul, Finset.sum_mul] at h
      rw [hk₂, ExitData.total, hkill, add_mul, Finset.sum_mul]
      rw [hf x.1 x.2] at hu'
      simp only [hr, hr', mul_sub, Finset.sum_sub_distrib] at hu' ⊢
      have e : ∀ F : boxContacts n B → ℝ, ∑ y, ((boxData A m μ B killOne).rate x y : ℝ) *
          (c * F y) = c * ∑ y, ((boxData A m μ B killOne).rate x y : ℝ) * F y := fun F => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      have e' : ∑ y, ((boxData A m μ B killOne).rate x y : ℝ) *
          (c * (boxData A m μ B killOne).payoff a₁ x) =
          c * ∑ y, ((boxData A m μ B killOne).rate x y : ℝ) *
            (boxData A m μ B killOne).payoff a₁ x := e fun _ => _
      rw [e', e]
      linear_combination hu' - c * h
  have hmem : ∀ a, glue z a ∈ boxContacts n B := fun a => mem_boxContacts_of_inner (hz a)
  let g : Terminal d n → boxContacts n B := fun a => ⟨glue z a, hmem a⟩
  have hg : Function.Injective g := fun a b h =>
    W3.glue_injective z (congrArg Subtype.val h)
  have hrate : ∀ a b, a ≠ b →
      -A z a b ≤ ((∑ c ∈ B, (globalNet A).rate c (glue z a) (glue z b) : ℝ≥0) : ℝ) := by
    intro a b hab
    have hzB : z ∈ B := hz a z a rfl
    have h0 : ∀ a' b', 0 ≤ if glue z a' = glue z a ∧ glue z b' = glue z b ∧ a' ≠ b' then
        -A z a' b' else 0 := fun a' b' => by
      split_ifs with h
      exacts [neg_nonneg.2 ((hA z).offDiag_nonpos a' b' h.2.2), le_rfl]
    have h1 : -A z a b ≤ ((globalNet A).rate z (glue z a) (glue z b) : ℝ) := by
      rw [W3.coe_rate_eq z (hA z)]
      refine le_trans ?_ (Finset.single_le_sum
        (fun a' _ => Finset.sum_nonneg fun b' _ => h0 a' b') (Finset.mem_univ a))
      refine le_trans ?_ (Finset.single_le_sum (fun b' _ => h0 a b') (Finset.mem_univ b))
      rw [ite_eq_left ⟨rfl, rfl, hab⟩]
    refine h1.trans (NNReal.coe_le_coe.2 ?_)
    exact Finset.single_le_sum (f := fun c => (globalNet A).rate c (glue z a) (glue z b))
      (fun _ _ => zero_le) hzB
  have h := ExitData.energy_le_entropy h₁ h₂ (hA z) hg hz hz hrate hrate ha₁ ha₂ hc
  have e : cellVolt u z = fun a => (boxData A m μ B (killMean κ)).payoff a₂ (g a) +
      c * (boxData A m μ B killOne).payoff a₁ (g a) := by
    funext a
    rw [← hw]
    simp [cellVolt, g]
  rw [cellE, e]
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← boxEntropy_coe, ← boxEntropy_coe]

end HDHC.ExtF
