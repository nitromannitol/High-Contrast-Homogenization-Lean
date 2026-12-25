module

public import HDHC.Statements.Walk.PlateVoltage
public import HDHC.Proofs.Walk.EquilibriumFunction
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.PlateVoltage.Positions
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues

/-!
# Plates

Proof of `PlateVoltage.Stmt`: The plate voltage is the equilibrium function of the two balls. For
the energy bound one pairs `𝖫h` with a cutoff function and uses the duality (2.4) in each cell.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace W3

variable {d n : ℕ}

/-- `|⟨η, B h⟩|² ≤ 𝒬_B(η, 0) · 2 E_B(h)`. -/
theorem sq_dotProduct_mulVec_le {X : Type} [Fintype X] {B : Matrix X X ℝ} (hn : IsNetwork B)
    (hi : IsIrreducible B) {η h : X → ℝ} {M : ℝ} (hM : price B η 0 ≤ M) :
    (η ⬝ᵥ (B *ᵥ h)) ^ 2 ≤ M * (2 * energy B h) := by
  have hk : IsZeroTotal (B *ᵥ h) := by
    simp only [IsZeroTotal, mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hn.col_sum]
  have h0 : IsZeroTotal (0 : X → ℝ) := by simp [IsZeroTotal]
  have h1 := (PriceDuality.proof X B hn hi η 0 h0).2.2.2 h (B *ᵥ h) hk
  rw [(((PriceValues.proof X B hn hi).1 h).1 : price B h (B *ᵥ h) = _)] at h1
  have h3 : pairPairing η 0 h (B *ᵥ h) = η ⬝ᵥ (B *ᵥ h) := by simp [pairPairing]
  rw [h3] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hM (mul_nonneg two_pos.le (hn.energy_nonneg h)))

/-- The cutoff that is one up to distance `10 d` from `z`, zero from `100 d` on, and linear. -/
noncomputable def cutoff (z : Fin d → ℤ) (x : Contact d n) : ℝ :=
  max 0 (min 1 ((100 * d - ‖x.point - intVec z‖) / (90 * d)))

theorem cutoff_of_near (hd : 1 ≤ d) {z : Fin d → ℤ} {x : Contact d n}
    (hx : ‖x.point - intVec z‖ ≤ 10 * d) : cutoff z x = 1 := by
  have h0 : (0 : ℝ) < 90 * d := by positivity
  rw [cutoff, min_eq_left ((one_le_div h0).2 (by linarith only [hx])), max_eq_right zero_le_one]

theorem cutoff_of_far (hd : 1 ≤ d) {z : Fin d → ℤ} {x : Contact d n}
    (hx : 100 * d ≤ ‖x.point - intVec z‖) : cutoff z x = 0 := by
  have h0 : (0 : ℝ) < 90 * d := by positivity
  refine max_eq_left (min_le_of_right_le ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hx]) h0.le

theorem hasLipBound_cutoff (hd : 1 ≤ d) (z z' : Fin d → ℤ) :
    HasLipBound (cellVolt (cutoff (n := n) z) z') 1 := by
  intro a b
  have h0 : (0 : ℝ) < 90 * d := by positivity
  have h1 : (1 : ℝ) ≤ 90 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [this]
  have h2 : ‖a.point - b.point‖ ≤ eucDist a.point b.point := by
    refine (pi_norm_le_iff_of_nonneg (eucDist_nonneg _ _)).2 fun i => ?_
    rw [Real.norm_eq_abs, eucDist]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => (a.point - b.point) j * (a.point - b.point) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h3 : |‖(glue z' a).point - intVec z‖ - ‖(glue z' b).point - intVec z‖| ≤
      ‖a.point - b.point‖ := by
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [glue_point, glue_point]
    congr 1
    abel
  rw [one_mul]
  refine le_trans ?_ h2
  unfold cellVolt cutoff
  rw [max_comm, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [← sub_div, abs_div, abs_of_pos h0, div_le_iff₀ h0, sub_sub_sub_cancel_left, abs_sub_comm]
  exact h3.trans (le_mul_of_one_le_right (norm_nonneg _) h1)

/-- The cells with a terminal at distance less than `100 d` from `z`. -/
theorem mem_box_of_near {z z' : Fin d → ℤ} {a : Terminal d n}
    (h : ‖(glue z' a).point - intVec z‖ < 100 * d) : z' ∈ latticeBox (100 * d) z := by
  refine mem_latticeBox_of_dist h.le ?_
  push_cast
  linarith only

theorem latticeBox_mono {k l : ℕ} (h : k ≤ l) (z : Fin d → ℤ) :
    latticeBox k z ⊆ latticeBox l z := by
  intro z' hz'
  rw [mem_latticeBox] at hz' ⊢
  intro i
  have := hz' i
  omega

end W3

open W3 in
theorem PlateVoltage.proof : PlateVoltage.Stmt := by
  intro d c₁ hd hc₁
  set N : ℝ := (((2 * (100 * d) + 1) ^ d : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨2 * c₁ * N, ?_, fun n B H hH hB z => ?_⟩
  · have := mul_le_mul hc₁ hN1 zero_le_one (zero_le_one.trans hc₁)
    linarith only [this]
  have hnet : ∀ z', IsNetwork (B z') := fun z' => (hB z').isNetwork
  have hirr : ∀ z', IsIrreducible (B z') := fun z' => (hB z').isIrreducible
  have hreg := isRegular_globalNet hnet
  have := infinite_contact (n := n) hd
  set D : Set (Contact d n) := {x | ‖x.point - intVec z‖ ≤ 10 * d} with hD
  set D₀ : Set (Contact d n) := {x | ‖x.point - intVec z‖ < 100 * d} with hD₀
  have h10 : (10 : ℝ) * d < 100 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith only [this]
  have hDD : D ⊆ D₀ := fun x hx => lt_of_le_of_lt hx h10
  have hfin : D₀.Finite :=
    (finite_contacts_dist z (100 * d)).subset fun x (hx : _ < _) => hx.le
  obtain ⟨g, -, hg⟩ := EquilibriumFunction.proof (Fin d → ℤ) (Contact d n) Unit
    (fun _ => globalNet B) (fun _ => hreg) (fun _ => globalNet_const_of_energy hd hnet hirr)
    (fun _ _ _ => measurable_const) D D₀ hDD hfin
  obtain ⟨⟨h1, h0, hharm⟩, huniq, hbd⟩ := hg ()
  set h := g ()
  have h0' : ∀ x : Contact d n, 100 * d ≤ ‖x.point - intVec z‖ → h x = 0 :=
    fun x hx => h0 x (not_lt.2 hx)
  have hplate : IsPlate (globalNet B) z h :=
    ⟨h1, h0', fun x hx hx' => hharm x ⟨hx', not_le.2 hx⟩⟩
  refine ⟨h, hplate, fun g' hg' => ?_, fun x => ⟨(hbd x).1, (hbd x).2.1, (hbd x).2.2, ?_⟩,
    fun w hw => ?_, fun B' hB' hBB => ?_⟩
  · exact huniq g' hg'.one (fun x hx => hg'.zero x (not_lt.1 hx))
      fun x hx => hg'.harmonic x (not_le.1 hx.2) hx.1
  · by_cases hxD : x ∈ D
    · rw [h1 x hxD, sub_self, zero_mul]
    by_cases hx0 : x ∈ D₀
    · rw [hharm x ⟨hx0, hxD⟩, mul_zero]
    rw [h0 x hx0, zero_sub, neg_one_mul, neg_nonneg, op_eq_sum hreg]
    refine Finset.sum_nonpos fun e _ => mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) ?_
    rw [h0 x hx0, zero_sub, neg_nonpos]
    exact (hbd e.2).1
  · -- the energy bound
    set F := hfin.toFinset with hF
    have hmemF : ∀ x, x ∈ F ↔ ‖x.point - intVec z‖ < 100 * d := fun x => by simp [hF, hD₀]
    have hhF : ∀ x ∉ F, h x = 0 := fun x hx => h0 x fun hx' => hx ((hmemF x).2 hx')
    have hηF : ∀ x ∉ F, cutoff z x = 0 := fun x hx =>
      cutoff_of_far hd (not_lt.1 fun hx' => hx ((hmemF x).2 hx'))
    obtain ⟨hfinE, hid⟩ := energy_identity hreg hhF
    set E := ((globalNet B).energySum h).toReal with hE
    set Bx := latticeBox (100 * d) z with hBx
    have hE1 : E = ∑ x ∈ F, cutoff z x * (globalNet B).op h x := by
      rw [← hid, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [← sub_mul]
      by_cases hxD : x ∈ D
      · rw [h1 x hxD, cutoff_of_near hd hxD, sub_self, zero_mul]
      · rw [hharm x ⟨(hmemF x).1 hx, hxD⟩, mul_zero]
    have hE2 : E = ∑ z' ∈ Bx, cellVolt (cutoff z) z' ⬝ᵥ (B z' *ᵥ cellVolt h z') := by
      rw [hE1]
      simp only [op_globalNet hnet]
      exact sum_mul_glueSum hηF (fun z' a ha => mem_box_of_near ((hmemF _).1 ha))
        fun z' => B z' *ᵥ cellVolt h z'
    have hw1 : 1 ≤ w := (hH z).trans (hw z (by
      rw [mem_latticeBox]; intro i; omega))
    set M : ℝ := c₁ * w ^ c₁ with hM
    have hM0 : 0 ≤ M := mul_nonneg (zero_le_one.trans hc₁) (Real.rpow_nonneg (by linarith) _)
    have hcell : ∀ z' ∈ Bx, |cellVolt (cutoff z) z' ⬝ᵥ (B z' *ᵥ cellVolt h z')| ≤
        √(2 * M) * √(cellE B z' h) := by
      intro z' hz'
      have hHw : H z' ≤ w := hw z' (latticeBox_mono (by omega) z hz')
      have hprice : price (B z') (cellVolt (cutoff z) z') 0 ≤ M := by
        refine ((hB z').voltage _ 1 zero_le_one (hasLipBound_cutoff hd z z')).trans ?_
        rw [one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hH z']) hHw
          (zero_le_one.trans hc₁)) (zero_le_one.trans hc₁)
      have := sq_dotProduct_mulVec_le (hnet z') (hirr z') (h := cellVolt h z') hprice
      rw [← Real.sqrt_mul (mul_nonneg two_pos.le hM0)]
      exact Real.abs_le_sqrt (this.trans_eq (by rw [cellE]; ring))
    have hce : ∀ z', 0 ≤ cellE B z' h := fun z' => (hnet z').energy_nonneg _
    have hsum : ∑ z' ∈ Bx, cellE B z' h ≤ E := by
      have h2 : ENNReal.ofReal (∑ z' ∈ Bx, cellE B z' h) ≤ (globalNet B).energySum h := by
        rw [ENNReal.ofReal_sum_of_nonneg fun z' _ => hce z']
        simp only [← cellEnergy_globalNet _ (hnet _)]
        exact ENNReal.sum_le_tsum _
      rw [← ENNReal.ofReal_toReal hfinE, ← hE] at h2
      exact (ENNReal.ofReal_le_ofReal_iff (hE ▸ ENNReal.toReal_nonneg)).1 h2
    have hcard : (Bx.card : ℝ) = N := by
      have : Bx.card = (2 * (100 * d) + 1) ^ d := by
        rw [hBx, latticeBox, Pi.card_Icc]
        simp only [Int.card_Icc]
        rw [Finset.prod_congr rfl (g := fun _ => 2 * (100 * d) + 1) fun i _ => by omega,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [this, hN]
    have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
    have hmain : E ≤ √(2 * M * N) * √E := by
      calc E ≤ ∑ z' ∈ Bx, √(2 * M) * √(cellE B z' h) := by
            conv_lhs => rw [hE2]
            exact Finset.sum_le_sum fun z' hz' => (le_abs_self _).trans (hcell z' hz')
        _ = √(2 * M) * ∑ z' ∈ Bx, √1 * √(cellE B z' h) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by rw [Real.sqrt_one, one_mul]
        _ ≤ √(2 * M) * (√(∑ _z' ∈ Bx, (1 : ℝ)) * √(∑ z' ∈ Bx, cellE B z' h)) :=
            mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Bx (fun _ => zero_le_one) hce)
              (Real.sqrt_nonneg _)
        _ ≤ √(2 * M) * (√N * √E) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
            gcongr
        _ = √(2 * M * N) * √E := by
            rw [Real.sqrt_mul (mul_nonneg two_pos.le hM0), mul_assoc]
    have hfinal : E ≤ 2 * M * N := by
      rcases hE0.eq_or_lt with he | he
      · rw [← he]; exact mul_nonneg (mul_nonneg two_pos.le hM0) (zero_le_one.trans hN1)
      refine Real.sqrt_le_sqrt_iff (mul_nonneg (mul_nonneg two_pos.le hM0)
        (zero_le_one.trans hN1)) |>.1 ?_
      refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 he)
      rwa [Real.mul_self_sqrt hE0]
    rw [← ENNReal.ofReal_toReal hfinE, ← hE]
    refine ENNReal.ofReal_le_ofReal (hfinal.trans ?_)
    have hpow : w ^ c₁ ≤ w ^ (2 * c₁ * N) := by
      refine Real.rpow_le_rpow_of_exponent_le hw1 ?_
      have := mul_le_mul_of_nonneg_left hN1 (zero_le_one.trans hc₁)
      linarith only [this, hc₁]
    calc 2 * M * N = 2 * c₁ * N * w ^ c₁ := by rw [hM]; ring
      _ ≤ 2 * c₁ * N * w ^ (2 * c₁ * N) := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (mul_nonneg two_pos.le (zero_le_one.trans hc₁)) (zero_le_one.trans hN1))
  · -- locality
    refine ⟨h1, h0', fun x hx hx' => ?_⟩
    rw [op_globalNet hB', glueSum_eq]
    have hcells : ∀ (z' : Fin d → ℤ) (a : Terminal d n), glue z' a = x → B' z' = B z' := by
      intro z' a ha
      refine hBB z' (latticeBox_mono (by omega) z (mem_box_of_near (a := a) ?_))
      rwa [ha]
    rw [hcells _ _ (glue_posTerm x), hcells _ _ (glue_negTerm x), ← glueSum_eq
      (fun z' => B z' *ᵥ cellVolt h z') x, ← op_globalNet hnet]
    exact hharm x ⟨hx', not_le.2 hx⟩

end HDHC
