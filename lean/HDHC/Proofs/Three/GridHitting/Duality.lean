module

public import HDHC.Proofs.Walk.HittingBound
public import HDHC.Proofs.Walk.EquilibriumFunction
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.AdjointObservation.Glue
public import HDHC.Proofs.Walk.UnitPriceBounds
public import HDHC.Proofs.Network.PriceValues

/-!
# The hitting bound of one sample by a trial pair

Helpers for `GridHitting.Stmt`: the equilibrium function `h` of `D` in `D₀`, the hitting bound, and
the duality `E(h) ≤ 2 Σ_C Q_C(V, k)` for a trial voltage `V` equal to `h` on `D` and off `D₀` and a
current field `k`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.GridHit

variable {d n : ℕ}

/-- The duality of one cell. -/
theorem cell_dual (hd : 1 ≤ d) {U c H : ℝ} (hU : 1 ≤ U) {B : CellMap d n}
    (hB : IsRegularCellMap U c H B) (hH : 1 ≤ H) (g V k : Terminal d n → ℝ)
    (hk : IsZeroTotal k) :
    V ⬝ᵥ (B *ᵥ g) + (√U)⁻¹ * (g ⬝ᵥ k) ≤ energy B g / 2 + unitPrice U B V k := by
  have hn := hB.isNetwork
  obtain ⟨cu, -, h⟩ := UnitPriceBounds.proof d c hd
  obtain ⟨h1, h2, h3, -⟩ := h n U H hU hH B hB
  have hs : 0 < √U := Real.sqrt_pos.2 (by linarith)
  have hz : IsZeroTotal (√U • B *ᵥ g) := by
    simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hn.col_sum]
  have h4 := h1 g (√U • B *ᵥ g) V k hz hk
  rw [h2] at h4
  have h5 : pairPairing g (√U • B *ᵥ g) V k / √U = V ⬝ᵥ (B *ᵥ g) + (√U)⁻¹ * (g ⬝ᵥ k) := by
    rw [pairPairing, smul_dotProduct, smul_eq_mul, dotProduct_comm (B *ᵥ g) V]
    field_simp
    ring
  have hE : 0 ≤ energy B g := hn.energy_nonneg g
  have hQ : 0 ≤ unitPrice U B V k := (hn.energy_nonneg V).trans (h3 V k hk)
  have h6 : √(2 * energy B g * unitPrice U B V k) ≤ energy B g / 2 + unitPrice U B V k := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (energy B g / 2 - unitPrice U B V k)]
  rw [← h5]
  refine le_trans ?_ (h4.trans h6)
  exact div_le_div_of_nonneg_right (le_abs_self _) hs.le

variable {B : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {U c : ℝ}

/-- `Σ_x V(x) 𝖠h(x) = Σ_C ⟨V, 𝖠_C h⟩` over a finite set `T` of cells outside which `h` vanishes,
and the same for `⟨h, k⟩`. -/
private theorem sum_glue (T : Finset (Fin d → ℤ)) (X : Finset (Contact d n))
    (hX : ∀ z ∈ T, ∀ a : Terminal d n, glue z a ∈ X)
    (f : (Fin d → ℤ) → Terminal d n → ℝ) (V : Contact d n → ℝ)
    (hf : ∀ z ∉ T, f z = 0) :
    ∑ x ∈ X, V x * glueSum f x = ∑ z ∈ T, cellVolt V z ⬝ᵥ f z := by
  have h1 : ∀ x, glueSum f x = ∑ z ∈ T, ∑ a, if glue z a = x then f z a else 0 := by
    intro x
    refine tsum_eq_sum fun z hz => ?_
    simp [hf z hz]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_comm, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (glue z a)]
  · simp [cellVolt]
  · intro x _ hx
    rw [ite_eq_right fun h => hx h.symm, mul_zero]
  · exact fun h => absurd (hX z hz a) h

/-- `E(h) ≤ 2 Σ_{C ∈ T} Q_C(V, k)`. -/
theorem energySum_le_price (hd : 1 ≤ d) (hU : 1 ≤ U)
    (hB : ∀ z, IsRegularCellMap U c (H z) (B z)) (hH : ∀ z, 1 ≤ H z)
    {D D₀ : Set (Contact d n)} (hD₀ : D₀.Finite) {h V : Contact d n → ℝ}
    (hh0 : ∀ x ∉ D₀, h x = 0) (hop : ∀ x ∈ D₀ \ D, (globalNet B).op h x = 0)
    (hVD : ∀ x ∈ D, V x = h x) (hVD₀ : ∀ x ∉ D₀, V x = h x)
    {k : (Fin d → ℤ) → Terminal d n → ℝ} (hk : IsCurrentField k)
    (T : Finset (Fin d → ℤ)) (hT : ∀ z ∉ T, cellVolt h z = 0) :
    (globalNet B).energySum h ≤
      ENNReal.ofReal (2 * ∑ z ∈ T, unitPrice U (B z) (cellVolt V z) (k z)) := by
  classical
  have hn : ∀ z, IsNetwork (B z) := fun z => (hB z).isNetwork
  have hreg : (globalNet B).IsRegular := W3.isRegular_globalNet hn
  set X : Finset (Contact d n) :=
    hD₀.toFinset ∪ (T ×ˢ (Finset.univ : Finset (Terminal d n))).image (fun q => glue q.1 q.2)
    with hXdef
  have hX : ∀ z ∈ T, ∀ a : Terminal d n, glue z a ∈ X := fun z hz a =>
    Finset.mem_union_right _ (Finset.mem_image.2
      ⟨(z, a), Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩, rfl⟩)
  have hhX : ∀ x ∉ X, h x = 0 := fun x hx =>
    hh0 x fun h0 => hx (Finset.mem_union_left _ (hD₀.mem_toFinset.2 h0))
  obtain ⟨hfin, hid⟩ := W3.energy_identity hreg hhX
  have hf0 : ∀ z ∉ T, B z *ᵥ cellVolt h z = 0 := fun z hz => by
    rw [hT z hz, mulVec_zero]
  have hop' : ∀ x, (globalNet B).op h x = glueSum (fun z => B z *ᵥ cellVolt h z) x :=
    fun x => W3.op_globalNet hn h x
  -- `V` may replace `h` in the pairing with `𝖠h`
  have h1 : ∑ x ∈ X, h x * (globalNet B).op h x = ∑ x ∈ X, V x * (globalNet B).op h x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ D
    · rw [hVD x hx]
    by_cases hx0 : x ∈ D₀
    · rw [hop x ⟨hx0, hx⟩, mul_zero, mul_zero]
    · rw [hVD₀ x hx0]
  have h2 : ∑ x ∈ X, V x * (globalNet B).op h x =
      ∑ z ∈ T, cellVolt V z ⬝ᵥ (B z *ᵥ cellVolt h z) := by
    simp only [hop']
    exact sum_glue T X hX _ V hf0
  have h3 : ∑ z ∈ T, cellVolt h z ⬝ᵥ k z = 0 := by
    have h4 : ∑ z ∈ T, cellVolt h z ⬝ᵥ k z = ∑ z ∈ T, cellVolt h z ⬝ᵥ
        (fun z => if z ∈ T then k z else 0) z :=
      Finset.sum_congr rfl fun z hz => by simp only [ite_eq_left hz]
    rw [h4, ← sum_glue T X hX _ h fun z hz => ite_eq_right hz]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : h x = 0
    · rw [hx, zero_mul]
    -- both cells of a terminal at which `h` is not zero belong to `T`
    have h5 : glueSum (fun z => if z ∈ T then k z else 0) x = glueSum k x := by
      refine tsum_congr fun z => Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : glue z a = x
      · have hz : z ∈ T := by
          by_contra hz
          have := congrFun (hT z hz) a
          rw [cellVolt, ha] at this
          exact hx this
        simp only [ite_eq_left hz]
      · rw [ite_eq_right ha, ite_eq_right ha]
    rw [h5, hk.2 x, mul_zero]
  have hE : (globalNet B).energySum h = ∑ z ∈ T, ENNReal.ofReal (energy (B z) (cellVolt h z)) := by
    rw [RateNetwork.energySum]
    have h4 : ∀ z, (globalNet B).cellEnergy z h = ENNReal.ofReal (energy (B z) (cellVolt h z)) :=
      fun z => W3.cellEnergy_globalNet z (hn z) h
    simp only [h4]
    refine tsum_eq_sum fun z hz => ?_
    rw [hT z hz]
    simp [energy, pairing]
  have hsum : (globalNet B).energySum h =
      ENNReal.ofReal (∑ z ∈ T, energy (B z) (cellVolt h z)) := by
    rw [hE, ENNReal.ofReal_sum_of_nonneg fun z _ => (hn z).energy_nonneg _]
  have h6 : ∑ z ∈ T, energy (B z) (cellVolt h z) =
      ∑ z ∈ T, (cellVolt V z ⬝ᵥ (B z *ᵥ cellVolt h z) +
        (√U)⁻¹ * (cellVolt h z ⬝ᵥ k z)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h3, mul_zero, add_zero, ← h2, ← h1, hid,
      hsum, ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ => (hn z).energy_nonneg _)]
  have h7 : ∑ z ∈ T, energy (B z) (cellVolt h z) ≤
      (∑ z ∈ T, energy (B z) (cellVolt h z)) / 2 +
        ∑ z ∈ T, unitPrice U (B z) (cellVolt V z) (k z) := by
    conv_lhs => rw [h6]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ =>
      cell_dual hd hU (hB z) (hH z) (cellVolt h z) (cellVolt V z) (k z) (hk.1 z)
  rw [hsum]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The hitting bound of `D` by a trial pair. -/
theorem sum_prob_le (hd : 1 ≤ d) (hU : 1 ≤ U) {κ₀ t : ℝ} (ht : 0 < t)
    (hA : IsNetworkField U c κ₀ B H) {m : Contact d n → ℝ} (hm : ∀ x, contactArea d n ≤ m x)
    {D D₀ : Set (Contact d n)} (hDD : D ⊆ D₀) (hD₀ : D₀.Finite) {V : Contact d n → ℝ}
    (hVD : ∀ x ∈ D, V x = 1) (hVD₀ : ∀ x ∉ D₀, V x = 0)
    {k : (Fin d → ℤ) → Terminal d n → ℝ} (hk : IsCurrentField k)
    (T : Finset (Fin d → ℤ))
    (hT : ∀ z, ∀ a : Terminal d n, glue z a ∈ D₀ → z ∈ T) :
    ∑' y, ENNReal.ofReal (m y) * (fieldWalk κ₀ B m t).prob y
        {l | ∃ z ∈ WalkPath.positions y l, z ∈ D} ≤
      ENNReal.ofReal (∑ x ∈ hD₀.toFinset, m x) +
        ENNReal.ofReal (4 * t * ∑ z ∈ T, unitPrice U (B z) (cellVolt V z) (k z)) := by
  have hn : ∀ z, IsNetwork (B z) := fun z => (hA.regular z).isNetwork
  have hreg : (globalNet B).IsRegular := W3.isRegular_globalNet hn
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (FacePlace d n) := ⟨⟨⟨0, hd⟩, fun _ => 0⟩⟩
  have : Infinite (Contact d n) := Prod.infinite_of_left
  obtain ⟨h, -, hh⟩ := EquilibriumFunction.proof (Fin d → ℤ) (Contact d n) Unit
    (fun _ => globalNet B) (fun _ => hreg)
    (fun _ v hv => W3.globalNet_const_of_energy hd hn (fun z => (hA.regular z).isIrreducible) v hv)
    (fun _ _ _ => measurable_const) D D₀ hDD hD₀
  obtain ⟨⟨h1, h0, hop⟩, -, hb⟩ := hh ()
  have hadm : (fieldWalk κ₀ B m t).IsAdmissible :=
    AdjointObservation.isAdmissible_fieldWalk GlobalNetwork.proof hd hA ht hm
  have hit := (HittingBound.proof (Fin d → ℤ) (Contact d n) (fieldWalk κ₀ B m t) hadm D (h ()) h1
    fun x => (hb x).2.2).2
  have hE := energySum_le_price hd hU hA.regular hA.one_le_H hD₀ h0 hop (V := V)
    (fun x hx => by rw [hVD x hx, h1 x hx]) (fun x hx => by rw [hVD₀ x hx, h0 x hx]) hk T
    (fun z hz => by
      funext a
      exact h0 _ fun ha => hz (hT z a ha))
  refine hit.trans (add_le_add ?_ ?_)
  · have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
    change massNormSq m (h ()) ≤ _
    rw [massNormSq, tsum_eq_sum (s := hD₀.toFinset) fun x hx => by
      rw [h0 x (fun h => hx (hD₀.mem_toFinset.2 h))]
      simp, ENNReal.ofReal_sum_of_nonneg fun x _ => hm0 x]
    refine Finset.sum_le_sum fun x _ => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_right (hm0 x) (pow_le_one₀ (hb x).1 (hb x).2.1)
  · change ENNReal.ofReal (2 * t) * (globalNet B).energySum (h ()) ≤ _
    refine (mul_le_mul_right hE _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    ring_nf

end HDHC.GridHit
