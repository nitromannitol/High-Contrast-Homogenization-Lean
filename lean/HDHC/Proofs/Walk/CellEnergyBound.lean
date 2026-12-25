module

public import HDHC.Proofs.Walk.PairMass.Network
public import HDHC.Statements.Walk.CellEnergyBound
public import HDHC.Proofs.Walk.SquareIdentity

/-!
# The energy of one cell

Target `CellEnergyBound.Stmt`.

The square identity (5.9) for the plate of the transposed field with `a = 0`: the plate is one on
the cell, so the left side bounds its energy, and `2 Γ(h) ≤ m` near the plate by (M2), which applies
because the plate is unique.

It uses `GlobalNetwork` and `PlateVoltage`, both from another packet, as hypotheses.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

/-- The energy of one cell is at most the sum of `Γ(v)` over its terminals. -/
private theorem cellE_le_sum_gamma (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) (z : Fin d → ℤ)
    (v : Contact d n → ℝ) :
    cellE A z v ≤ ∑ x ∈ cellContacts n {z}, (globalNet A).gamma v x := by
  have hreg := isRegular_globalNet hG hd hA
  have h1 : (globalNet A).cellEnergy z v = ENNReal.ofReal (cellE A z v) :=
    (hG d n hd A hA).2.2.2.1 v z
  refine (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun x _ => rate_gamma_nonneg v x)).1 ?_
  rw [← h1, ENNReal.ofReal_sum_of_nonneg fun x _ => rate_gamma_nonneg v x,
    RateNetwork.cellEnergy, ENNReal.tsum_prod', tsum_eq_sum (s := cellContacts n {z})]
  · refine Finset.sum_le_sum fun x _ => ?_
    have hs : Summable fun e : (Fin d → ℤ) × Contact d n =>
        1 / 2 * (((globalNet A).rate e.1 x e.2 : ℝ) * (v x - v e.2) ^ 2) :=
      (summable_rate_mul hreg x _).mul_left _
    have h0 : ∀ e : (Fin d → ℤ) × Contact d n,
        0 ≤ 1 / 2 * (((globalNet A).rate e.1 x e.2 : ℝ) * (v x - v e.2) ^ 2) := fun e =>
      mul_nonneg (by norm_num) (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
    rw [RateNetwork.gamma, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg h0 hs]
    refine le_of_eq_of_le (tsum_congr fun y => ?_)
      (ENNReal.tsum_comp_le_tsum_of_injective (f := fun y : Contact d n => (z, y))
        (fun a b h => (Prod.ext_iff.1 h).2) _)
    rw [mul_assoc]
  · intro x hx
    refine ENNReal.tsum_eq_zero.2 fun y => ?_
    have h0 : (globalNet A).rate z x y = 0 := by
      by_contra h0
      obtain ⟨⟨a, ha⟩, _⟩ := exists_of_globalNet_rate_ne_zero h0
      exact hx (ha ▸ glue_mem_cellContacts (Finset.mem_singleton_self z) a)
    simp [h0]

end WalkW5

open WalkW5 in
theorem CellEnergyBound.proof_of (hG : GlobalNetwork.Stmt) (hP : PlateVoltage.Stmt) :
    CellEnergyBound.Stmt := by
  intro d n k U κ₀ c₁ c₂ A H m hd hA hm z h hh v
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hnetT : ∀ z, IsNetwork ((A z)ᵀ) := fun z => (hnet z).transpose
  set L := globalNet fun z' => (A z')ᵀ with hL
  have hreg : L.IsRegular := isRegular_globalNet hG hd hnetT
  have hLT : L.transpose = globalNet A := by
    rw [hL, transpose_globalNet hG hd hnetT]
    simp only [transpose_transpose]
  obtain ⟨cP, _, hPV⟩ := hP d (|c₁| + 1) hd (by linarith [abs_nonneg c₁])
  obtain ⟨h₀, _, huniq, hsign, _⟩ := hPV n (fun z' => (A z')ᵀ) H hA.one_le_H
    (fun z' => (isPlateMap_of_regular (hA.one_le_H z') (hA.regular z')).transpose) z
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm.area_le x)
  have hΓm : ∀ x, 2 * L.gamma h x ≤ m x := by
    intro x
    obtain ⟨h', hh', hsum⟩ := hm.plates_transpose
    have e : h' z = h := (huniq _ (hh' z)).trans (huniq _ hh).symm
    have h1 := (ENNReal.le_tsum z).trans (hsum x)
    rw [e] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (hm0 x)).1 h1
  have hsq := (SquareIdentity.proof (Fin d → ℤ) (Contact d n) L hreg h v 0
    (Or.inr (by simpa using plate_finite_support hh))).2.2.1 fun x _ => by
      rw [sub_zero, huniq _ hh]
      exact (hsign x).2.2.1
  simp only [sub_zero, hLT] at hsq
  have hfin : ∀ f : Contact d n → ℝ, Summable fun x => h x ^ 2 * f x := fun f => by
    refine summable_of_hasFiniteSupport ((plate_finite_support hh).subset fun x hx h0 => hx ?_)
    simp [h0]
  have hsplit : ∑' x, h x ^ 2 * ((globalNet A).gamma v x - v x * (globalNet A).op v x) =
      ∑' x, h x ^ 2 * (globalNet A).gamma v x -
        ∑' x, h x ^ 2 * v x * (globalNet A).op v x := by
    have h2 : Summable fun x => h x ^ 2 * v x * (globalNet A).op v x := by
      simpa only [mul_assoc] using hfin fun x => v x * (globalNet A).op v x
    rw [← (hfin _).tsum_sub h2]
    exact tsum_congr fun x => by ring
  have hone : ∀ x ∈ cellContacts n {z}, h x = 1 := by
    intro x hx
    obtain ⟨w, hw, a, rfl⟩ := mem_cellContacts.1 hx
    rw [Finset.mem_singleton] at hw
    subst hw
    refine hh.one _ ((norm_glue_point_sub_le w a).trans ?_)
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcell : cellE A z v ≤ ∑' x, h x ^ 2 * (globalNet A).gamma v x := by
    refine (cellE_le_sum_gamma hG hd hnet z v).trans ?_
    refine le_of_eq_of_le (Finset.sum_congr rfl fun x hx => by rw [hone x hx]; ring)
      ((hfin _).sum_le_tsum _ fun x _ => mul_nonneg (sq_nonneg _) (rate_gamma_nonneg v x))
  have hfar : ∑' x, v x ^ 2 * L.gamma h x ≤
      1 / 2 * ∑ z' ∈ latticeBox (101 * d) z, faceSum z' fun x => m x * v x ^ 2 := by
    rw [tsum_eq_sum (s := latticeBox (101 * d) z ×ˢ Finset.univ), Finset.sum_product,
      Finset.mul_sum]
    · refine Finset.sum_le_sum fun z' _ => ?_
      rw [faceSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 := mul_le_mul_of_nonneg_left (hΓm (z', s)) (sq_nonneg (v (z', s)))
      linear_combination (1 / 2 : ℝ) * h1
    · intro x hx
      rw [hL, plate_gamma_eq_zero hd hh (fst_mem_contactCells x) (fun h1 => hx
        (Finset.mem_product.2 ⟨h1, Finset.mem_univ _⟩)), mul_zero]
  have hmain : cellE A z v ≤
      1 / 2 * ∑ z' ∈ latticeBox (101 * d) z, faceSum z' (fun x => m x * v x ^ 2) +
        ∑' x, h x ^ 2 * v x * (globalNet A).op v x := by
    linarith
  refine ⟨hmain, fun μ hμ heq => hmain.trans (add_le_of_nonpos_right (tsum_nonpos fun x => ?_))⟩
  rcases eq_or_ne (h x) 0 with h0 | h0
  · simp [h0]
  · have h1 : (globalNet A).op v x = -(μ * m x * v x) := eq_neg_of_add_eq_zero_left (heq x h0)
    have h2 : 0 ≤ μ * m x * (h x * v x) ^ 2 := mul_nonneg (mul_nonneg hμ (hm0 x)) (sq_nonneg _)
    rw [h1]
    linear_combination h2

end HDHC
