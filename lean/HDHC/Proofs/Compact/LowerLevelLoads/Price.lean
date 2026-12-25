module

public import HDHC.Proofs.Compact.SmoothLoads.Modes
public import HDHC.Proofs.Compact.LocalMinimum.Region
public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Network.PriceValues

/-!
# Prices along a chain of levels, and counts of cells

Helpers of `LowerLevelLoads.Stmt` (node C3a).
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.LoadK6

open HDHC.CubeQ1

variable {d n : ℕ}

/-- The price of a difference is at most twice the sum of the two prices. -/
theorem unitPrice_sub_le {U : ℝ} {Λ : CellMap d n} (hΛ : IsGoodCell Λ)
    (v v' : Terminal d n → ℝ) {g g' : Terminal d n → ℝ} (hg : IsZeroTotal g)
    (hg' : IsZeroTotal g') :
    unitPrice U Λ (v - v') (g - g') ≤ 2 * (unitPrice U Λ v g + unitPrice U Λ v' g') := by
  have hz : ∀ h : Terminal d n → ℝ, IsZeroTotal h → IsZeroTotal ((√U)⁻¹ • h) := by
    intro h hh
    have h2 : ∑ a, h a = 0 := hh
    simp [IsZeroTotal, ← Finset.mul_sum, h2]
  have hsub : IsZeroTotal (g - g') := PriceN2.isZeroTotal_sub hg hg'
  unfold unitPrice
  rw [price_eq_priceForm hΛ.1 hΛ.2 _ (hz _ hsub), price_eq_priceForm hΛ.1 hΛ.2 _ (hz _ hg),
    price_eq_priceForm hΛ.1 hΛ.2 _ (hz _ hg')]
  set B := priceForm Λ with hB
  set p : (Terminal d n → ℝ) × (Terminal d n → ℝ) := (v, (√U)⁻¹ • g) with hp
  set q : (Terminal d n → ℝ) × (Terminal d n → ℝ) := (v', (√U)⁻¹ • g') with hq
  have e : ((v - v', (√U)⁻¹ • (g - g')) : (Terminal d n → ℝ) × (Terminal d n → ℝ)) = p - q := by
    rw [hp, hq, smul_sub]
    rfl
  rw [e]
  have hsum : 0 ≤ B (p + q) (p + q) := by
    have e2 : p + q = (v + v', (√U)⁻¹ • (g + g')) := by
      rw [hp, hq, smul_add]
      rfl
    have h3 : IsZeroTotal (g + g') := by
      have h1 : ∑ a, g a = 0 := hg
      have h2 : ∑ a, g' a = 0 := hg'
      simp [IsZeroTotal, Finset.sum_add_distrib, h1, h2]
    rw [e2]
    exact priceForm_self_nonneg hΛ.1 hΛ.2 _ (hz _ h3)
  have key : B (p - q) (p - q) + B (p + q) (p + q) = 2 * (B p p + B q q) := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  linarith

/-- The mass term over the faces of a cell is a sum over its positive terminals. -/
theorem faceSum_eq_sum_terminal (m y : Contact d n → ℝ) (z : Fin d → ℤ) :
    faceSum z (fun y' => m y' * y y' ^ 2) =
      ∑ a : Terminal d n, (if a.positive then m (glue z a) else 0) * cellVolt y z a ^ 2 := by
  unfold faceSum
  refine Fintype.sum_of_injective (fun s : FacePlace d n => (⟨s.1, true, s.2⟩ : Terminal d n))
    ?_ _ _ ?_ ?_
  · rintro ⟨i, s⟩ ⟨i', s'⟩ h
    simp only [Terminal.mk.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  · rintro ⟨i, pos, s⟩ ha
    cases pos
    · simp
    · exact absurd ⟨⟨i, s⟩, rfl⟩ ha
  · rintro ⟨i, s⟩
    simp [cellVolt, glue]

variable {S : Type*} [MeasurableSpace S]

/-- Prices along a chain of reductions: `Q_F ≤ κ^N Q_W` on almost every cell. -/
theorem chain_unitPrice_le {V : CellEnv d S} {κ c : ℝ} (hκ : 0 ≤ κ) {W : Level d n S} :
    ∀ (N : ℕ) (F : Level d n S), IsLevel V c F → IsChainBelow V κ c N F W →
      W.U ≤ F.U ∧ ∀ᵐ x ∂V.law, ∀ z, ∀ v g : Terminal d n → ℝ, IsZeroTotal g →
        unitPrice F.U (F.field x z) v g ≤ κ ^ N * unitPrice W.U (W.field x z) v g := by
  intro N
  induction N with
  | zero =>
    intro F _ h
    change W = F at h
    subst h
    exact ⟨le_rfl, Filter.Eventually.of_forall fun x z v g _ => by rw [pow_zero, one_mul]⟩
  | succ N ih =>
    intro F hF h
    obtain ⟨F', hF', hred, hchain⟩ := h
    obtain ⟨hle, hae⟩ := ih F' hF' hchain
    refine ⟨hle.trans hred.le, ?_⟩
    filter_upwards [hred.price_le, hae] with x hp hx z v g hg
    have hU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
    have hU' : 0 < F'.U := lt_of_lt_of_le one_pos hF'.one_le
    have hsm : ∀ G : Level d n S, unitPrice G.U (G.field x z) v g =
        (√G.U)⁻¹ * price (G.net (x z)) v g := fun G =>
      PriceN2.price_smul _ _ _ (inv_nonneg.2 (Real.sqrt_nonneg _))
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (hx z v g hg) hκ)
      (le_of_eq (by rw [pow_succ']; ring)))
    rw [hsm F, hsm F']
    refine (mul_le_mul_of_nonneg_left (hp z v g hg).2
      (inv_nonneg.2 (Real.sqrt_nonneg _))).trans_eq ?_
    have h1 : √F.U ≠ 0 := (Real.sqrt_pos.2 hU).ne'
    rw [Real.sqrt_div hU.le]
    field_simp

/-! ## Counts of cells -/

/-- The number of cells that meet the ellipsoid of radius `Γ`. -/
theorem card_cells_le {L : Mat d} (hL : HasRadiusGE L 1) {Γ : ℝ} (hΓ : 0 < Γ) (x₁ : Vec d)
    (s : Finset (Fin d → ℤ)) (hs : ∀ z ∈ s, z ∈ cellsMeeting (ellipsoid x₁ (Γ • L))) :
    (s.card : ℝ≥0∞) ≤ ENNReal.ofReal ((Γ + √d) ^ d) * volume (ellipsoid (0 : Vec d) L) := by
  have hdet := CompactK2.det_ne_zero_of_hasRadiusGE hL
  have h0 : 0 ≤ Γ + √d := add_nonneg hΓ.le (Real.sqrt_nonneg _)
  have h1 := LocalMin.card_mul_det_le s (1 : Mat d) 0
    (E := ellipsoid x₁ ((Γ + √d) • L)) fun k hk u hu => by
    rw [zero_add, one_mulVec, CompactK2.mem_ellipsoid_smul_iff hdet
      (lt_of_lt_of_le hΓ (le_add_of_nonneg_right (Real.sqrt_nonneg _)))]
    have h2 := CompactK2.eLen_lt_of_mem_cellsMeeting hL hΓ (hs k hk)
    have h3 : CompactK2.eLen (L⁻¹ *ᵥ u) ≤ √d / 2 := by
      refine (CompactK2.eLen_inv_mulVec_le hL u).trans ?_
      have h4 := LocalMin.sqrt_vecNormSq_le_of_mem_halfCell hu
      rwa [LocalMin.sqrt_vecNormSq] at h4
    have e : intVec k + u - x₁ = (intVec k - x₁) + u := by abel
    rw [e, mulVec_add]
    exact lt_of_le_of_lt (CompactK2.eLen_add_le _ _) (by linarith)
  rw [det_one, abs_one, ENNReal.ofReal_one, mul_one] at h1
  refine h1.trans_eq ?_
  rw [CompactK2.volume_ellipsoid_smul x₁ 0 L h0]

/-- The volume of an ellipsoid is bounded by the volume of a cube of side `2 ‖L‖`. -/
theorem volume_ellipsoid_le_opNorm (L : Mat d) :
    volume (ellipsoid (0 : Vec d) L) ≤ ENNReal.ofReal ((2 * opNorm L) ^ d) := by
  have h0 : 0 ≤ opNorm L := norm_nonneg _
  have hsub : ellipsoid (0 : Vec d) L ⊆ Metric.closedBall 0 (opNorm L) := by
    rintro v ⟨w, hw, rfl⟩
    rw [zero_add, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg h0]
    intro i
    have h1 : CompactK2.eLen (L *ᵥ w) ≤ opNorm L * CompactK2.eLen w := by
      have h2 := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) L).le_opNorm (WithLp.toLp 2 w)
      rwa [Matrix.toEuclideanCLM_toLp] at h2
    have h3 : CompactK2.eLen w ≤ 1 := by
      have h4 := CompactK2.vecNormSq_eq_eLen_sq w
      nlinarith [CompactK2.eLen_nonneg w]
    have h5 : ‖(L *ᵥ w) i‖ ≤ CompactK2.eLen (L *ᵥ w) :=
      PiLp.norm_apply_le (WithLp.toLp 2 (L *ᵥ w)) i
    exact h5.trans (h1.trans (mul_le_of_le_one_right h0 h3))
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_pi_closedBall 0 h0, Fintype.card_fin]

end HDHC.LoadK6
