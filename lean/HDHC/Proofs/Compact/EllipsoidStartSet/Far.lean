module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Walk.Variance
import HDHC.Proofs.Compact.EllipsoidStartSet.Average
import HDHC.Proofs.Compact.EllipsoidStartSet.Sample
import HDHC.Proofs.Compact.LocalMeasurement.Events

/-!
# The sum of expectations over contacts far from the data

Helper of `EllipsoidStartSet.Stmt`. The massive energy of a box with no data near it is at most
three times the total cost; iterating the estimate of one box and Cauchy-Schwarz on the bad event
give the bound of the sum.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.C17b

variable {d n : ℕ}

/-- The massive energy of a box with no data near it is at most three times the total cost. -/
theorem massiveEnergy_le_three (hd : 1 ≤ d) {κ₀ U t : ℝ} (ht : 0 < t) (hU : 0 ≤ U)
    {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) {m : Contact d n → ℝ}
    (hm : ∀ u, contactArea d n ≤ m u) {a c : (Fin d → ℤ) → Vec d} {O : Set (Vec d)}
    (hfin : (cellsMeeting O).Finite) (hfree : ∀ z ∈ cellsMeeting O, a z = 0) :
    massiveEnergy t (fun z => (A z)ᵀ) m ((Observation.flux a c).adjoint κ₀ U t A m) O ≤
      3 * ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) := by
  set w := (Observation.flux a c).adjoint κ₀ U t A m with hw
  have hm0 : ∀ u, 0 ≤ m u := fun u => (contactArea_pos d n).le.trans (hm u)
  have hW : (hfin.toFinset : Set (Fin d → ℤ)) = cellsMeeting O := hfin.coe_toFinset
  rw [K11.massiveEnergy_eq_sum hd ht (fun z => (hA z).transpose) hm hW]
  set W := hfin.toFinset with hWdef
  have hen : ∀ z, cellE (fun z => (A z)ᵀ) z w = energy (A z) (cellVolt w z) := fun z =>
    energy_transpose (A z) (cellVolt w z)
  have hen0 : ∀ z, 0 ≤ energy (A z) (cellVolt w z) := fun z => (hA z).energy_nonneg _
  have hf0 : ∀ z, 0 ≤ t⁻¹ * faceSum z (fun u => m u * w u ^ 2) := fun z =>
    mul_nonneg (inv_nonneg.2 ht.le) (Finset.sum_nonneg fun s _ => mul_nonneg (hm0 _) (sq_nonneg _))
  have hcost0 : ∀ z, t⁻¹ * faceSum z (fun u => m u * w u ^ 2) ≤
      (Observation.flux a c).cost κ₀ U t A m z := fun z =>
    (le_cost (t := t) (κ₀ := κ₀) (m := m) (a := a) (c := c) hA hU z).1
  obtain ⟨Z2, hZ2⟩ := sum_glue_le W (fun u => m u * w u ^ 2)
    fun u => mul_nonneg (hm0 u) (sq_nonneg _)
  have h1 : ∑ z ∈ W, (cellE (fun z => (A z)ᵀ) z w +
        t⁻¹ * ∑ a, m (glue z a) * w (glue z a) ^ 2) ≤
      (∑ z ∈ W, energy (A z) (cellVolt w z)) +
        2 * ∑ z ∈ Z2, t⁻¹ * faceSum z (fun u => m u * w u ^ 2) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
    exact add_le_add (Finset.sum_le_sum fun z _ => (hen z).le)
      (mul_le_mul_of_nonneg_left hZ2 (inv_nonneg.2 ht.le))
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  have h2 : ENNReal.ofReal (∑ z ∈ W, energy (A z) (cellVolt w z)) ≤
      ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => hen0 z]
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) (ENNReal.sum_le_tsum W)
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := (le_cost (t := t) (κ₀ := κ₀) (m := m) (a := a) (c := c) hA hU z).2
      (hfree z (hfin.mem_toFinset.1 hz))
    exact le_trans (le_add_of_nonneg_right (hf0 z)) h3
  have h4 : ENNReal.ofReal (∑ z ∈ Z2, t⁻¹ * faceSum z (fun u => m u * w u ^ 2)) ≤
      ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ₀ U t A m z) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => hf0 z]
    exact le_trans (Finset.sum_le_sum fun z _ => ENNReal.ofReal_le_ofReal (hcost0 z))
      (ENNReal.sum_le_tsum Z2)
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun z _ => hen0 z)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun z _ => hf0 z)),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine (add_le_add h2 (mul_le_mul' le_rfl h4)).trans_eq ?_
  ring

/-- The sum over contacts of one cell is at most the massive energy of a box containing its centre.
-/
theorem ofReal_faceSum_le_massiveEnergy (z : Fin d → ℤ) {t : ℝ} (ht : 0 < t)
    {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) {m w : Contact d n → ℝ}
    (hm0 : ∀ u, 0 ≤ m u) {O : Set (Vec d)} (hz : z ∈ cellsMeeting O) :
    ENNReal.ofReal (t⁻¹ * faceSum z fun u => m u * w u ^ 2) ≤ massiveEnergy t A m w O := by
  unfold massiveEnergy
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.le_tsum
    (f := fun y : cellsMeeting O => ENNReal.ofReal
      (cellE A y.1 w + t⁻¹ * ∑ a, m (glue y.1 a) * w (glue y.1 a) ^ 2)) ⟨z, hz⟩)
  have h1 := faceSum_le_sum_glue z (fun u => m u * w u ^ 2)
    fun u => mul_nonneg (hm0 u) (sq_nonneg _)
  have h2 : 0 ≤ cellE A z w := (hA z).energy_nonneg _
  exact le_trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht.le)) (le_add_of_nonneg_left h2)

/-- The contacts of a family are summed cell by cell. -/
theorem sum_ofReal_le_sum_cells {t : ℝ} (ht : 0 < t) {m w : Contact d n → ℝ}
    (hm0 : ∀ u, 0 ≤ m u) {P : Contact d n → Prop} (J : Finset {y : Contact d n // P y})
    (Zr : Finset (Fin d → ℤ)) (hZr : ∀ y, P y → y.1 ∈ Zr) (Q : ℝ≥0∞)
    (hQ : ∀ y, P y → ENNReal.ofReal (t⁻¹ * faceSum y.1 fun u => m u * w u ^ 2) ≤ Q) :
    ∑ y ∈ J, ENNReal.ofReal (t⁻¹ * m y.1 * w y.1 ^ 2) ≤ (Zr.card + 1) * Q := by
  classical
  have h0 : ∀ u, 0 ≤ t⁻¹ * (m u * w u ^ 2) := fun u =>
    mul_nonneg (inv_nonneg.2 ht.le) (mul_nonneg (hm0 u) (sq_nonneg _))
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y => y.1.1) (t := Zr)
    (fun y _ => hZr y.1 y.2)]
  have h1 : ∀ z ∈ Zr, ∑ y ∈ J with y.1.1 = z, ENNReal.ofReal (t⁻¹ * m y.1 * w y.1 ^ 2) ≤ Q := by
    intro z _
    set J' := J.filter fun y => y.1.1 = z with hJ'
    by_cases hne : J'.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact zero_le
    obtain ⟨y0, hy0⟩ := hne
    have hy0z := (Finset.mem_filter.1 hy0).2
    refine le_trans ?_ (hy0z ▸ hQ y0.1 y0.2)
    have h2 : ∑ y ∈ J', ENNReal.ofReal (t⁻¹ * m y.1 * w y.1 ^ 2) =
        ENNReal.ofReal (∑ y ∈ J', t⁻¹ * (m y.1 * w y.1 ^ 2)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ => h0 y.1]
      exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc]
    rw [h2]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold faceSum
    rw [Finset.mul_sum]
    have h4 : ∀ y ∈ J', (z, y.1.2) = y.1 := fun y hy => by
      rw [← (Finset.mem_filter.1 hy).2]
    have h3 : ∑ y ∈ J', t⁻¹ * (m y.1 * w y.1 ^ 2) =
        ∑ s ∈ J'.image (fun y => y.1.2), t⁻¹ * (m (z, s) * w (z, s) ^ 2) := by
      rw [Finset.sum_image]
      · exact Finset.sum_congr rfl fun y hy => by rw [h4 y hy]
      · intro y hy y' hy' h
        refine Subtype.ext ?_
        rw [← h4 y hy, ← h4 y' hy']
        exact congrArg (Prod.mk z) h
    rw [h3]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => h0 _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul' le_self_add le_rfl

/-- Iteration of a one-step bound. -/
theorem le_pow_mul_of_step {E : ℕ → ℝ≥0∞} {q : ℝ≥0∞} {I : ℕ} (h : ∀ i < I, E i ≤ q * E (i + 1)) :
    E 0 ≤ q ^ I * E I := by
  have h1 : ∀ i ≤ I, E 0 ≤ q ^ i * E i := by
    intro i
    induction i with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul' le_rfl (h i (by omega))
  exact h1 I le_rfl

/-- Pointwise, the sum over any set of contacts is at most the total cost. -/
theorem ae_sum_le_totalCost {S : Type} [MeasurableSpace S] {𝓦 : WalkEnv d n S}
    (s : WalkConst) {K U t : ℝ} (hU : 1 ≤ U) (hUt : U ≤ t) (hEnv : 𝓦.IsEnvironment s K U)
    (a c : (Fin d → ℤ) → Vec d) (P : Contact d n → Prop) :
    ∀ᵐ x ∂𝓦.law, ∑' y : {y // P y}, ENNReal.ofReal
        (t⁻¹ * 𝓦.mass x y.1 * 𝓦.adjoint U t (Observation.flux a c) x y.1 ^ 2) ≤
      𝓦.totalCost U t (Observation.flux a c) x := by
  have ht0 : 0 < t := zero_lt_one.trans_le (hU.trans hUt)
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  set o : Observation d := Observation.flux a c with ho
  filter_upwards [hEnv.isNetworkField, hEnv.isSpeedMass] with x hnet hsm
  have hm : ∀ u, 0 ≤ 𝓦.mass x u := fun u => (contactArea_pos d n).le.trans (hsm.area_le u)
  have hcost : ∀ (Zs : Finset (Fin d → ℤ)), ∑ z ∈ Zs, ENNReal.ofReal
      (t⁻¹ * faceSum z fun u => 𝓦.mass x u * 𝓦.adjoint U t o x u ^ 2) ≤
      𝓦.totalCost U t o x := by
    intro Zs
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) (ENNReal.sum_le_tsum Zs)
    exact ENNReal.ofReal_le_ofReal (le_cost (fun z => (hnet.regular z).isNetwork) hU0 z).1
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun J => ?_
  classical
  have h0 : ∀ u, 0 ≤ t⁻¹ * (𝓦.mass x u * 𝓦.adjoint U t o x u ^ 2) := fun u =>
    mul_nonneg (inv_nonneg.2 ht0.le) (mul_nonneg (hm u) (sq_nonneg _))
  set I0 : Finset (Contact d n) := J.image Subtype.val with hI0
  have h1 : ∑ y ∈ J, ENNReal.ofReal (t⁻¹ * 𝓦.mass x y.1 * 𝓦.adjoint U t o x y.1 ^ 2) =
      ∑ u ∈ I0, ENNReal.ofReal (t⁻¹ * (𝓦.mass x u * 𝓦.adjoint U t o x u ^ 2)) := by
    rw [hI0, Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
    exact Finset.sum_congr rfl fun y _ => by rw [mul_assoc]
  rw [h1]
  have h2 : ∑ u ∈ I0, ENNReal.ofReal (t⁻¹ * (𝓦.mass x u * 𝓦.adjoint U t o x u ^ 2)) ≤
      ∑ u ∈ (I0.image Prod.fst) ×ˢ (Finset.univ : Finset (FacePlace d n)),
        ENNReal.ofReal (t⁻¹ * (𝓦.mass x u * 𝓦.adjoint U t o x u ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => Finset.mem_product.2
      ⟨Finset.mem_image_of_mem _ hu, Finset.mem_univ _⟩) fun _ _ _ => zero_le
  refine h2.trans (le_trans (le_of_eq ?_) (hcost (I0.image Prod.fst)))
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold faceSum
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun s _ => h0 (z, s)]

/-- The sum of the expectations over contacts whose boxes have no data near them. -/
theorem far_sum_le (hd : 1 ≤ d) {S : Type} [MeasurableSpace S] (𝓦 : WalkEnv d n S)
    (s : WalkConst) {K U t : ℝ} (hU : 1 ≤ U) (hUt : U ≤ t) (hEnv : 𝓦.IsEnvironment s K U)
    (a c : (Fin d → ℤ) → Vec d) (N : Finset (Fin d → ℤ)) (hN : ∀ z ∉ N, a z = 0 ∧ c z = 0)
    {P : Contact d n → Prop} (Zr : Finset (Fin d → ℤ)) (hZr : ∀ y, P y → y.1 ∈ Zr)
    (I : ℕ) (box : (Fin d → ℤ) → ℕ → Set (Vec d))
    (hbox0 : ∀ y, P y → y.1 ∈ cellsMeeting (box y.1 0))
    (hfin : ∀ y, P y → (cellsMeeting (box y.1 I)).Finite)
    (hnodata : ∀ y, P y → ∀ i ≤ I, ∀ z' ∈ cellsMeeting (box y.1 i),
      ∀ z'' : Fin d → ℤ, (∀ j, |z'' j - z' j| ≤ 1) → a z'' = 0 ∧ c z'' = 0)
    (Bad : Set (Sample d S)) {q coef : ℝ} (hq : 0 ≤ q) (hcoef0 : 0 < coef)
    (hcoef : (Zr.card + 1) * q ^ I * 3 ≤ coef)
    (hstep : ∀ᵐ x ∂𝓦.law, x ∉ Bad → ∀ y, P y → ∀ i < I, ∀ v : Contact d n → ℝ,
      (∀ z' ∈ cellsMeeting (box y.1 (i + 1)), ∀ yy : Terminal d n,
        (globalNet fun z => (𝓦.field x z)ᵀ).op v (glue z' yy) +
          t⁻¹ * 𝓦.mass x (glue z' yy) * v (glue z' yy) = 0) →
      massiveEnergy t (fun z => (𝓦.field x z)ᵀ) (𝓦.mass x) v (box y.1 i) ≤
        ENNReal.ofReal q *
          massiveEnergy t (fun z => (𝓦.field x z)ᵀ) (𝓦.mass x) v (box y.1 (i + 1))) :
    ∑' y : {y // P y}, ∫⁻ x, ENNReal.ofReal
        (t⁻¹ * 𝓦.mass x y.1 * 𝓦.adjoint U t (Observation.flux a c) x y.1 ^ 2) ∂𝓦.law ≤
      ENNReal.ofReal coef * ∫⁻ x, 𝓦.totalCost U t (Observation.flux a c) x ∂𝓦.law +
        𝓦.law Bad ^ (1 / 2 : ℝ) *
          lqNorm 2 (𝓦.totalCost U t (Observation.flux a c)) 𝓦.law := by
  have ht1 : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  set o : Observation d := Observation.flux a c with ho
  have hae : ∀ᵐ x ∂𝓦.law, IsNetworkField U s.c 𝓦.rateBound (𝓦.field x) (𝓦.weights x) ∧
      IsSpeedMass s.c s.k (𝓦.field x) (𝓦.weights x) (𝓦.mass x) :=
    hEnv.isNetworkField.and hEnv.isSpeedMass
  have hm : ∀ x, IsSpeedMass s.c s.k (𝓦.field x) (𝓦.weights x) (𝓦.mass x) →
      ∀ u, 0 ≤ 𝓦.mass x u := fun x h u => (contactArea_pos d n).le.trans (h.area_le u)
  have hfT := ae_sum_le_totalCost s hU hUt hEnv a c P
  have hgood : ∀ᵐ x ∂𝓦.law, x ∉ Bad → ∑' y : {y // P y}, ENNReal.ofReal
      (t⁻¹ * 𝓦.mass x y.1 * 𝓦.adjoint U t o x y.1 ^ 2) ≤
      ENNReal.ofReal coef * 𝓦.totalCost U t o x := by
    filter_upwards [hae, hstep] with x hx hxs hxB
    obtain ⟨hnet, hsm⟩ := hx
    set w : Contact d n → ℝ := 𝓦.adjoint U t o x with hw
    set T : ℝ≥0∞ := 𝓦.totalCost U t o x with hT
    have hBn : ∀ z, IsNetwork ((𝓦.field x z)ᵀ) := fun z => (hnet.regular z).isNetwork.transpose
    have hfinS : (o.source U (𝓦.field x) (𝓦.mass x)).support.Finite :=
      finite_support_source N hN
    have heq := adjoint_equation hd (k := s.k) (κ₀ := 𝓦.rateBound) ht1 hnet hsm
      (a := a) (c := c) hfinS
    have hQ : ∀ y, P y → ENNReal.ofReal (t⁻¹ * faceSum y.1 fun u => 𝓦.mass x u * w u ^ 2) ≤
        ENNReal.ofReal q ^ I * (3 * T) := by
      intro y hy
      have h0 := ofReal_faceSum_le_massiveEnergy y.1 ht0 hBn (w := w) (hm x hsm) (hbox0 y hy)
      have hiter := le_pow_mul_of_step
        (E := fun i => massiveEnergy t (fun z => (𝓦.field x z)ᵀ) (𝓦.mass x) w (box y.1 i))
        (q := ENNReal.ofReal q) (I := I) fun i hi => by
          refine hxs hxB y hy i hi w fun z' hz' yy => ?_
          have h1 := heq (glue z' yy)
          rw [source_eq_zero z' yy fun z'' hz'' => hnodata y hy (i + 1) hi z' hz' z'' hz''] at h1
          exact h1
      refine h0.trans (hiter.trans (mul_le_mul' le_rfl ?_))
      refine massiveEnergy_le_three hd ht0 hU0 (fun z => (hnet.regular z).isNetwork)
        hsm.area_le (hfin y hy) fun z hz => ?_
      exact (hnodata y hy I le_rfl z hz z fun j => by simp).1
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun J => ?_
    refine (sum_ofReal_le_sum_cells ht0 (hm x hsm) J Zr hZr _ hQ).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl)
    rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hq _)),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq,
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    ring
  exact tsum_lintegral_le_of_bad _ _ Bad
    (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hcoef0) ENNReal.ofReal_ne_top hfT hgood

end HDHC.C17b
