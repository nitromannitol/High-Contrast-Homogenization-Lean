module

public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Defs.Network.CellFacts

/-!
# The local contraction (7.9)

It is samplewise and holds for both orientations: a voltage that solves the massive equation on a
box has on a concentric smaller box, at distance `D₀ √t`, at most the fraction `C H^C / D₀` of its
energy.

The cutoff is piecewise linear in the maximum distance; a smooth one is not needed.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

variable {d n : ℕ}

/-! ## The energy of a box -/

/-- The terminals incident to the cells of `B`, each counted once. -/
def boxContacts (B : Finset (Fin d → ℤ)) : Finset (Contact d n) :=
  B.biUnion fun z => Finset.univ.image (glue z)

/-- `H(w, B) = Σ_{z ∈ B} E_{C_z}(w) + t⁻¹ Σ_{x incident to B} m_x w(x)²`, C6a. -/
noncomputable def boxEnergy (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (t : ℝ)
    (w : Contact d n → ℝ) (B : Finset (Fin d → ℤ)) : ℝ :=
  ∑ z ∈ B, cellE A z w + t⁻¹ * ∑ x ∈ boxContacts B, m x * w x ^ 2

theorem glue_mem_boxContacts {B : Finset (Fin d → ℤ)} {z : Fin d → ℤ} (hz : z ∈ B)
    (a : Terminal d n) : glue z a ∈ boxContacts B :=
  Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩

theorem cellE_transpose (A : (Fin d → ℤ) → CellMap d n) (z : Fin d → ℤ) (w : Contact d n → ℝ) :
    cellE (fun z => (A z)ᵀ) z w = cellE A z w :=
  energy_transpose _ _

theorem boxEnergy_transpose (A : (Fin d → ℤ) → CellMap d n) (m : Contact d n → ℝ) (t : ℝ)
    (w : Contact d n → ℝ) (B : Finset (Fin d → ℤ)) :
    boxEnergy (fun z => (A z)ᵀ) m t w B = boxEnergy A m t w B := by
  simp only [boxEnergy, cellE_transpose]

/-- A terminal lies in at most two cells. -/
theorem sum_cells_le_two_mul_sum_boxContacts (B : Finset (Fin d → ℤ)) {f : Contact d n → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ z ∈ B, ∑ a : Terminal d n, f (glue z a) ≤ 2 * ∑ x ∈ boxContacts B, f x := by
  classical
  have h1 : ∀ z ∈ B, ∀ a : Terminal d n,
      f (glue z a) = ∑ x ∈ boxContacts B, if glue z a = x then f x else 0 := by
    intro z hz a
    rw [Finset.sum_ite_eq, ite_eq_left (glue_mem_boxContacts hz a)]
  rw [Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun a _ => h1 z hz a,
    Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h2 : ∀ z, (∑ a : Terminal d n, if glue z a = x then f x else 0) =
      (if z = x.1 then f x else 0) + (if z = W3.nextCell x then f x else 0) := by
    intro z
    have h3 : ∀ a : Terminal d n, (if glue z a = x then f x else 0) =
        (if a = W3.posTerm x then (if z = x.1 then f x else 0) else 0) +
          (if a = W3.negTerm x then (if z = W3.nextCell x then f x else 0) else 0) := by
      intro a
      simp only [W3.glue_eq_iff]
      have h4 := W3.ne_nextCell x
      by_cases hz : z = x.1
      · subst hz
        by_cases ha : a = W3.posTerm x <;> simp [ha, h4]
      · by_cases hz' : z = W3.nextCell x
        · by_cases ha : a = W3.negTerm x <;> simp [hz', ha, h4.symm]
        · simp [hz, hz']
    simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have := hf x
  split_ifs <;> linarith

/-- Summation by cells of the operator of the joined network against a test function that lives on
the cells of `B`. -/
theorem sum_boxContacts_mul_op {A : (Fin d → ℤ) → CellMap d n} (hd : 1 ≤ d)
    (hA : ∀ z, IsNetwork (A z)) (w ψ : Contact d n → ℝ) (B : Finset (Fin d → ℤ))
    (hψ : ∀ z ∉ B, ∀ a : Terminal d n, ψ (glue z a) = 0) :
    ∑ x ∈ boxContacts B, ψ x * (globalNet A).op w x =
      ∑ z ∈ B, ∑ a, ψ (glue z a) * (A z *ᵥ cellVolt w z) a := by
  classical
  set f : (Fin d → ℤ) → Terminal d n → ℝ := fun z => A z *ᵥ cellVolt w z with hf
  set B' : Finset (Fin d → ℤ) := B ∪ (boxContacts (n := n) B).biUnion fun x =>
    {x.1, W3.nextCell x} with hB'
  have hop : ∀ x ∈ boxContacts (n := n) B,
      (globalNet A).op w x = ∑ z ∈ B', ∑ a, if glue z a = x then f z a else 0 := by
    intro x hx
    rw [(GlobalNetwork.proof d n hd A hA).2.2.1 w x]
    refine tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hz ?_
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, ?_⟩)
    rcases (W3.glue_eq_iff z a x).1 h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]
  calc ∑ x ∈ boxContacts B, ψ x * (globalNet A).op w x
      = ∑ z ∈ B', ∑ a, ∑ x ∈ boxContacts B,
          if glue z a = x then ψ x * f z a else 0 := by
        rw [Finset.sum_congr rfl fun x hx => by rw [hop x hx, Finset.mul_sum],
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by
          rw [mul_ite, mul_zero]
    _ = ∑ z ∈ B', ∑ a, if glue z a ∈ boxContacts B then ψ (glue z a) * f z a else 0 :=
        Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => Finset.sum_ite_eq _ _ _
    _ = ∑ z ∈ B, ∑ a, if glue z a ∈ boxContacts B then ψ (glue z a) * f z a else 0 := by
        refine (Finset.sum_subset Finset.subset_union_left fun z _ hz => ?_).symm
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hψ z hz a, zero_mul, ite_self]
    _ = ∑ z ∈ B, ∑ a, ψ (glue z a) * f z a :=
        Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun a _ =>
          ite_eq_left (glue_mem_boxContacts hz a)

/-! ## One cell -/

namespace Contraction

theorem zeroTotal_mulVec {A : CellMap d n} (hA : IsNetwork A) (v : Terminal d n → ℝ) :
    IsZeroTotal (A *ᵥ v) := by
  simp only [IsZeroTotal, mulVec, dotProduct]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun y _ => by rw [← Finset.sum_mul, hA.col_sum y, zero_mul]

/-- Cauchy-Schwarz for the symmetric part. -/
theorem sq_symm_le {A : CellMap d n} (hA : IsNetwork A) (u v : Terminal d n → ℝ) :
    ((u ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ u) / 2) ^ 2 ≤ energy A u * energy A v := by
  have h : ∀ s : ℝ, 0 ≤ energy A v * (s * s) + (u ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ u) * s +
      energy A u := by
    intro s
    have h1 := hA.energy_nonneg (s • v + u)
    simp only [energy, pairing_eq_dotProduct, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1 ⊢
    linarith
  have h2 := discrim_le_zero h
  rw [discrim] at h2
  linarith

/-- The two error terms of one cell: the oscillation part and the constant part of the voltage. -/
theorem cell_bound {A : CellMap d n} {U c M lam b : ℝ} (hn : IsNetwork A) (hi : IsIrreducible A)
    (hbd : HasCellBounds U c M A) (hc : 0 ≤ c) (hcM : c ≤ M) (hM : 1 ≤ M) (hU : 1 ≤ U)
    (hlam : 0 ≤ lam) (w θ : Terminal d n → ℝ) (hθ : HasLipBound θ lam) (hθs : ∀ x, |θ x| ≤ lam)
    (hb : b = areaMean w) :
    -(4 * M ^ 2 * lam * √U * energy A w) - |b| * √(2 * M * lam ^ 2 * energy A w) ≤
      (θ * w) ⬝ᵥ (A *ᵥ w) := by
  set v : Terminal d n → ℝ := fun x => w x - b with hv
  have hM0 : (0 : ℝ) ≤ M := zero_le_one.trans hM
  have hU0 : (0 : ℝ) ≤ U := zero_le_one.trans hU
  have hE : 0 ≤ energy A w := hn.energy_nonneg w
  have hconst : A *ᵥ (fun _ => b) = 0 := PriceN2.mulVec_const_of_row_sum hn.row_sum b
  have hAv : A *ᵥ v = A *ᵥ w := by
    have : v = w - fun _ => b := rfl
    rw [this, mulVec_sub, hconst, sub_zero]
  have hEv : energy A v = energy A w := by
    have h0 : (fun _ => b) ⬝ᵥ (A *ᵥ w) = 0 := by
      have h1 := zeroTotal_mulVec hn w
      simp only [IsZeroTotal] at h1
      simp only [dotProduct]
      rw [← Finset.mul_sum, h1, mul_zero]
    have : v = w - fun _ => b := rfl
    rw [energy, energy, pairing_eq_dotProduct, pairing_eq_dotProduct, hAv, this,
      sub_dotProduct, h0, sub_zero]
  have hnorm : areaNormSq v ≤ M * U * energy A w := by
    have := hbd.mean w
    rwa [← hb] at this
  have hnorm0 : 0 ≤ areaNormSq v := areaNormSq_nonneg v
  -- the product with the oscillation
  have hprod : energy A (θ * v) ≤ 3 * M ^ 2 * lam ^ 2 * U * energy A w := by
    have h1 := hbd.product θ v lam lam hlam hθ hθs
    rw [hEv] at h1
    refine h1.trans ?_
    have h2 : M * lam ^ 2 * (U * energy A w + areaNormSq v) ≤
        M * lam ^ 2 * (U * energy A w + M * U * energy A w) := by gcongr
    have h3 : c * lam ^ 2 * energy A w ≤ M * lam ^ 2 * energy A w := by gcongr
    have h4 : (0 : ℝ) ≤ lam ^ 2 * energy A w := by positivity
    have h5 : M + M * U + M ^ 2 * U ≤ 3 * M ^ 2 * U := by
      nlinarith [mul_le_mul hM hU zero_le_one hM0, mul_nonneg hM0 hU0,
        mul_nonneg (mul_nonneg hM0 hU0) (sub_nonneg.2 hM)]
    nlinarith [mul_le_mul_of_nonneg_right h5 h4]
  have hsym : |((θ * v) ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ (θ * v)) / 2| ≤
      2 * M ^ 2 * lam * √U * energy A w := by
    refine abs_le_of_sq_le_sq ((sq_symm_le hn _ _).trans ?_) (by positivity)
    rw [hEv]
    refine (mul_le_mul_of_nonneg_right hprod hE).trans ?_
    rw [show (2 * M ^ 2 * lam * √U * energy A w) ^ 2 =
      4 * M ^ 2 * M ^ 2 * lam ^ 2 * U * energy A w * energy A w by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hU0]; ring]
    have h1 : 3 * M ^ 2 ≤ 4 * M ^ 2 * M ^ 2 := by
      nlinarith [one_le_pow₀ (n := 2) hM, sq_nonneg M]
    gcongr
  have hcomm : |commutator A θ v ⬝ᵥ v| ≤ 3 * M ^ 2 * lam * √U * energy A w := by
    refine (hbd.comm θ v v lam hlam hθ).trans ?_
    rw [hEv]
    have h1 : √(U * energy A w * energy A w) = √U * energy A w := by
      rw [mul_assoc, Real.sqrt_mul hU0, Real.sqrt_mul_self hE]
    have h2 : √(areaNormSq v) * √(energy A w) ≤ √M * √U * energy A w := by
      refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnorm) (Real.sqrt_nonneg _)).trans ?_
      rw [Real.sqrt_mul (mul_nonneg hM0 hU0), Real.sqrt_mul hM0, mul_assoc,
        Real.mul_self_sqrt hE]
    rw [h1]
    have h3 : √M ≤ M := Real.sqrt_le_iff.2 ⟨hM0, by nlinarith⟩
    have h4 : (0 : ℝ) ≤ √U * energy A w := by positivity
    have h5 : √U * energy A w + √M * √U * energy A w + √M * √U * energy A w ≤
        3 * M * (√U * energy A w) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 h4, mul_le_mul_of_nonneg_right hM h4]
    calc M * lam * (√U * energy A w + √(areaNormSq v) * √(energy A w) +
          √(areaNormSq v) * √(energy A w))
        ≤ M * lam * (3 * M * (√U * energy A w)) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h5) (mul_nonneg hM0 hlam)
          gcongr
      _ = 3 * M ^ 2 * lam * √U * energy A w := by ring
  have hsplit : (θ * v) ⬝ᵥ (A *ᵥ v) = ((θ * v) ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ (θ * v)) / 2 -
      (commutator A θ v ⬝ᵥ v) / 2 := by
    have h1 : commutator A θ v ⬝ᵥ v = v ⬝ᵥ A *ᵥ (θ * v) - (θ * v) ⬝ᵥ (A *ᵥ v) := by
      rw [commutator, sub_dotProduct, dotProduct_comm]
      congr 1
      simp only [dotProduct, Pi.mul_apply]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h1]
    ring
  have hflat : (θ ⬝ᵥ (A *ᵥ w)) ^ 2 ≤ 2 * M * lam ^ 2 * energy A w := by
    have h0 : IsZeroTotal (0 : Terminal d n → ℝ) := by simp [IsZeroTotal]
    have h1 := (PriceDuality.proof (Terminal d n) A hn hi θ 0 h0).2.2.2 w (A *ᵥ w)
      (zeroTotal_mulVec hn w)
    have h2 : price A w (A *ᵥ w) = 2 * energy A w := ((PriceValues.proof _ A hn hi).1 w).1
    have h3 : pairPairing θ 0 w (A *ᵥ w) = θ ⬝ᵥ (A *ᵥ w) := by
      simp [pairPairing]
    rw [h2, h3] at h1
    refine h1.trans ?_
    have h4 := hbd.voltage θ lam hlam hθ
    exact (mul_le_mul_of_nonneg_right h4 (mul_nonneg zero_le_two hE)).trans_eq (by ring)
  have hdec : (θ * w) ⬝ᵥ (A *ᵥ w) = (θ * v) ⬝ᵥ (A *ᵥ v) + b * (θ ⬝ᵥ (A *ᵥ w)) := by
    rw [hAv]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.mul_apply, hv]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h5 : |b * (θ ⬝ᵥ (A *ᵥ w))| ≤ |b| * √(2 * M * lam ^ 2 * energy A w) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt hflat) (abs_nonneg b)
  rw [hdec, hsplit]
  have h6 := abs_le.1 hsym
  have h7 := abs_le.1 hcomm
  have h8 := abs_le.1 h5
  have h9 : (0 : ℝ) ≤ M ^ 2 * lam * √U * energy A w := by positivity
  linarith [h6.1, h7.2, h8.1]

/-! ## The cutoff -/

/-- The cutoff: one at maximum distance at most `R - L` from `o`, zero from distance `R` on. -/
noncomputable def cutoff (o : Vec d) (R L : ℝ) (y : Vec d) : ℝ :=
  max 0 (min 1 ((R - ‖y - o‖) / L))

theorem cutoff_nonneg (o : Vec d) (R L : ℝ) (y : Vec d) : 0 ≤ cutoff o R L y := le_max_left _ _

theorem cutoff_eq_one {o : Vec d} {R L : ℝ} {y : Vec d} (hL : 0 < L) (h : ‖y - o‖ ≤ R - L) :
    cutoff o R L y = 1 := by
  have h1 : 1 ≤ (R - ‖y - o‖) / L := by rw [le_div_iff₀ hL]; linarith
  rw [cutoff, min_eq_left h1, max_eq_right zero_le_one]

theorem cutoff_eq_zero {o : Vec d} {R L : ℝ} {y : Vec d} (hL : 0 < L) (h : R ≤ ‖y - o‖) :
    cutoff o R L y = 0 := by
  have h1 : (R - ‖y - o‖) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  exact max_eq_left ((min_le_right _ _).trans h1)

theorem abs_cutoff_sub_le (o : Vec d) (R : ℝ) {L : ℝ} (hL : 0 < L) (y y' : Vec d) :
    |cutoff o R L y - cutoff o R L y'| ≤ ‖y - y'‖ / L := by
  have h1 : |(R - ‖y - o‖) / L - (R - ‖y' - o‖) / L| ≤ ‖y - y'‖ / L := by
    rw [← sub_div, abs_div, abs_of_pos hL]
    gcongr
    have := abs_norm_sub_norm_le (y' - o) (y - o)
    rw [sub_sub_sub_cancel_right, norm_sub_rev y' y] at this
    rwa [show R - ‖y - o‖ - (R - ‖y' - o‖) = ‖y' - o‖ - ‖y - o‖ by ring]
  refine le_trans ?_ h1
  unfold cutoff
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

theorem norm_le_eucDist (x y : Vec d) : ‖x - y‖ ≤ eucDist x y := by
  refine (pi_norm_le_iff_of_nonneg (eucDist_nonneg x y)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => (x - y) j * (x - y) j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem norm_point_le (a : Terminal d n) : ‖a.point‖ ≤ 1 / 2 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  exact a.point_mem i

end Contraction

/-! ## The contraction -/

open Contraction in
/-- (7.9), C6a. `A` is a network field, `m` is at least the area measure, `t ≥ U`, and `w` solves
`(𝖠 + t⁻¹ m) w = 0` at all terminals of the cube of radius `r₁`. Then the energy of the concentric
cube of radius `r₀`, where `r₀ + D₀ √t + 2 ≤ r₁`, is at most `C h^C / D₀` times that of the large
one; `h` bounds the weights there. -/
theorem globalNet_contraction (d : ℕ) (c₁ : ℝ) (hd : 1 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (U κ₀ t D₀ h : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m w : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → (∀ x, contactArea d n ≤ m x) →
      U ≤ t → 1 ≤ D₀ → ∀ (z₀ : Fin d → ℤ) (r₀ r₁ : ℕ), (r₀ : ℝ) + D₀ * √t + 2 ≤ r₁ →
      (∀ z ∈ latticeBox r₁ z₀, H z ≤ h) →
      (∀ x ∈ boxContacts (latticeBox r₁ z₀),
        (globalNet A).op w x + t⁻¹ * m x * w x = 0) →
      boxEnergy A m t w (latticeBox r₀ z₀) ≤
        C * h ^ C / D₀ * boxEnergy A m t w (latticeBox r₁ z₀) := by
  have hc0 := abs_nonneg c₁
  refine ⟨6 * (|c₁| + 1) ^ 2 + 2 * |c₁|, by nlinarith, ?_⟩
  intro n U κ₀ t D₀ h A H m w hF hm hUt hD z₀ r₀ r₁ hr hh heq
  have hU := hF.one_le_U
  have ht : 1 ≤ t := hU.trans hUt
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
  have hD0 : (0 : ℝ) < D₀ := zero_lt_one.trans_le hD
  have hst : 1 ≤ √t := Real.one_le_sqrt.2 ht
  set L : ℝ := D₀ * √t with hL
  have hL1 : 1 ≤ L := one_le_mul_of_one_le_of_one_le hD hst
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hz₀ : z₀ ∈ latticeBox r₁ z₀ := by
    rw [W3.mem_latticeBox]; intro i; omega
  have hh1 : 1 ≤ h := (hF.one_le_H z₀).trans (hh z₀ hz₀)
  set M : ℝ := (|c₁| + 1) * h ^ |c₁| with hMdef
  have hhc : 1 ≤ h ^ |c₁| := Real.one_le_rpow hh1 hc0
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) hhc
  have hcM : |c₁| ≤ M := by
    have := mul_le_mul_of_nonneg_left hhc (by positivity : (0 : ℝ) ≤ |c₁| + 1)
    linarith
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hF.regular z).isNetwork
  set lam : ℝ := L⁻¹ with hlam
  have hlam0 : 0 ≤ lam := inv_nonneg.2 hL0.le
  set o : Vec d := intVec z₀ with ho
  set η : Vec d → ℝ := cutoff o (r₁ - 1) L with hη
  set B₀ := latticeBox r₀ z₀ with hB₀
  set B := latticeBox r₁ z₀ with hB
  -- the cutoff on the two boxes
  have hin : ∀ z ∈ B₀, ∀ y : Vec d, ‖y‖ ≤ 1 / 2 → η (intVec z + y) = 1 := by
    intro z hz y hy
    refine cutoff_eq_one hL0 ?_
    have h1 : ‖intVec z - o‖ ≤ (r₀ : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i => ?_
      have h2 := (W3.mem_latticeBox.1 hz) i
      have h3 : |z i - z₀ i| ≤ (r₀ : ℤ) := abs_le.2 ⟨by omega, by omega⟩
      simpa [ho, intVec, Real.norm_eq_abs] using (by exact_mod_cast h3 :
        |(z i : ℝ) - z₀ i| ≤ r₀)
    have h4 : ‖intVec z + y - o‖ ≤ ‖intVec z - o‖ + ‖y‖ := by
      rw [add_sub_right_comm]; exact norm_add_le _ _
    linarith
  have hout : ∀ z ∉ B, ∀ a : Terminal d n, η (glue z a).point = 0 := by
    intro z hz a
    refine cutoff_eq_zero hL0 ?_
    rw [hB, W3.mem_latticeBox] at hz
    obtain ⟨i, hi⟩ := not_forall.1 hz
    have h1 : (r₁ : ℤ) + 1 ≤ |z i - z₀ i| := by
      rw [le_abs]; omega
    have h2 : (r₁ : ℝ) + 1 ≤ |(z i : ℝ) - z₀ i| := by exact_mod_cast h1
    have h3 : |a.point i| ≤ 1 / 2 := a.point_mem i
    have h4 : |((glue z a).point - o) i| ≤ ‖(glue z a).point - o‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ((glue z a).point - o) i
    have h5 : ((glue z a).point - o) i = ((z i : ℝ) - z₀ i) + a.point i := by
      rw [glue_point]
      simp only [ho, intVec, Pi.sub_apply, Pi.add_apply]
      ring
    have h6 := abs_sub_abs_le_abs_add ((z i : ℝ) - z₀ i) (a.point i)
    rw [h5] at h4
    linarith
  -- one cell
  set E : (Fin d → ℤ) → ℝ := fun z => cellE A z w with hE
  set b : (Fin d → ℤ) → ℝ := fun z => areaMean (cellVolt w z) with hb
  have hE0 : ∀ z, 0 ≤ E z := fun z => (hnet z).energy_nonneg _
  have hcell : ∀ z ∈ B, η (intVec z) * E z - (4 * M ^ 2 * lam * √U * E z) -
      |b z| * √(2 * M * lam ^ 2 * E z) ≤
      ∑ a, η (glue z a).point * w (glue z a) * (A z *ᵥ cellVolt w z) a := by
    intro z hz
    set θ : Terminal d n → ℝ := fun a => η (glue z a).point - η (intVec z) with hθ
    have hθlip : HasLipBound θ lam := by
      intro x y
      have h1 := abs_cutoff_sub_le o (r₁ - 1) hL0 (glue z x).point (glue z y).point
      rw [← hη] at h1
      simp only [hθ, sub_sub_sub_cancel_right]
      refine h1.trans ?_
      rw [glue_point, glue_point, add_sub_add_left_eq_sub, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_eucDist _ _) hlam0
    have hθs : ∀ x, |θ x| ≤ lam := by
      intro x
      have h1 := abs_cutoff_sub_le o (r₁ - 1) hL0 (glue z x).point (intVec z)
      rw [← hη] at h1
      refine h1.trans ?_
      rw [glue_point, add_sub_cancel_left, div_eq_inv_mul]
      exact mul_le_of_le_one_right hlam0 ((norm_point_le x).trans (by norm_num))
    have hbd : HasCellBounds U |c₁| M (A z) := by
      refine (hF.regular z).bounds.mono (hnet z) (zero_le_one.trans hU) (le_abs_self _) ?_
      have hHz := hF.one_le_H z
      have hH0 : (0 : ℝ) ≤ H z := zero_le_one.trans hHz
      refine (mul_le_mul_of_nonneg_right (le_abs_self c₁) (Real.rpow_nonneg hH0 _)).trans ?_
      refine mul_le_mul (by linarith) ?_ (Real.rpow_nonneg hH0 _) (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le hHz (le_abs_self c₁)).trans
        (Real.rpow_le_rpow hH0 (hh z hz) hc0)
    have h1 := cell_bound (hnet z) (hF.regular z).isIrreducible hbd hc0 hcM hM1 hU hlam0
      (cellVolt w z) θ hθlip hθs rfl
    have h2 : ∑ a, η (glue z a).point * w (glue z a) * (A z *ᵥ cellVolt w z) a =
        η (intVec z) * E z + (θ * cellVolt w z) ⬝ᵥ (A z *ᵥ cellVolt w z) := by
      rw [hE]
      simp only [cellE, energy, pairing_eq_dotProduct]
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.mul_apply, hθ]
      exact Finset.sum_congr rfl fun a _ => by simp only [cellVolt]; ring
    rw [h2]
    change _ ≤ _
    simp only [hE, cellE, hb] at h1 ⊢
    linarith
  -- the equation tested with the cutoff
  set N : ℝ := ∑ x ∈ boxContacts B, m x * w x ^ 2 with hN
  have hmw : ∀ x : Contact d n, 0 ≤ m x * w x ^ 2 := fun x =>
    mul_nonneg ((contactArea_pos d n).le.trans (hm x)) (sq_nonneg _)
  have htest : ∑ z ∈ B, ∑ a, η (glue z a).point * w (glue z a) * (A z *ᵥ cellVolt w z) a =
      -(t⁻¹ * ∑ x ∈ boxContacts B, η x.point * (m x * w x ^ 2)) := by
    have h1 := sum_boxContacts_mul_op hd hnet w (fun x => η x.point * w x) B
      (fun z hz a => by rw [hout z hz a, zero_mul])
    rw [← h1, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [show (globalNet A).op w x = -(t⁻¹ * m x * w x) by linarith [heq x hx]]
    ring
  set F : ℝ := boxEnergy A m t w B with hFdef
  have hFsum : F = ∑ z ∈ B, E z + t⁻¹ * N := rfl
  have hsumE : ∑ z ∈ B, E z ≤ F := by
    have : 0 ≤ t⁻¹ * N :=
      mul_nonneg (inv_nonneg.2 ht0.le) (Finset.sum_nonneg fun x _ => hmw x)
    linarith
  have hF0 : 0 ≤ F := (Finset.sum_nonneg fun z _ => hE0 z).trans hsumE
  have hsumb : ∑ z ∈ B, b z ^ 2 ≤ 2 * t * F := by
    have h1 : ∀ z ∈ B, b z ^ 2 ≤ ∑ a : Terminal d n, m (glue z a) * w (glue z a) ^ 2 := by
      intro z _
      have h2 := norm_areaMean_sq_le hd (cellVolt w z)
      rw [Real.norm_eq_abs, sq_abs] at h2
      refine h2.trans (Finset.sum_le_sum fun a _ => ?_)
      rw [Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)
    refine (Finset.sum_le_sum h1).trans ?_
    refine (sum_cells_le_two_mul_sum_boxContacts B hmw).trans ?_
    rw [← hN, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h3 : t⁻¹ * N ≤ F := by
      have := Finset.sum_nonneg (s := B) fun z _ => hE0 z
      linarith
    rwa [inv_mul_le_iff₀ ht0] at h3
  have herr1 : ∑ z ∈ B, 4 * M ^ 2 * lam * √U * E z ≤ 4 * M ^ 2 * D₀⁻¹ * F := by
    rw [← Finset.mul_sum]
    have h1 : lam * √U ≤ D₀⁻¹ := by
      rw [hlam, hL, mul_inv, mul_assoc]
      refine mul_le_of_le_one_right (inv_nonneg.2 hD0.le) ?_
      rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hst), mul_one]
      exact Real.sqrt_le_sqrt hUt
    calc 4 * M ^ 2 * lam * √U * ∑ z ∈ B, E z
        = 4 * M ^ 2 * (lam * √U) * ∑ z ∈ B, E z := by ring
      _ ≤ 4 * M ^ 2 * D₀⁻¹ * F := by
          gcongr
          exact Finset.sum_nonneg fun z _ => hE0 z
  have herr2 : ∑ z ∈ B, |b z| * √(2 * M * lam ^ 2 * E z) ≤ 2 * M ^ 2 * D₀⁻¹ * F := by
    have hM0 : 0 ≤ M := zero_le_one.trans hM1
    have h1 : ∀ z, |b z| * √(2 * M * lam ^ 2 * E z) =
        √(2 * M) * lam * (√(b z ^ 2) * √(E z)) := by
      intro z
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hlam0,
        Real.sqrt_sq_eq_abs]
      ring
    rw [Finset.sum_congr rfl fun z _ => h1 z, ← Finset.mul_sum]
    have h2 : ∑ z ∈ B, √(b z ^ 2) * √(E z) ≤ √(2 * t * F) * √F := by
      refine (Real.sum_sqrt_mul_sqrt_le B (fun z => sq_nonneg _) hE0).trans ?_
      gcongr
    have h3 : √(2 * t * F) * √F = √2 * √t * F := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, mul_assoc,
        Real.mul_self_sqrt hF0]
    have h4 : √(2 * M) * lam * (√2 * √t * F) = 2 * √M * D₀⁻¹ * F := by
      have h5 : √t ≠ 0 := (zero_lt_one.trans_le hst).ne'
      rw [Real.sqrt_mul zero_le_two, hlam, hL, mul_inv]
      field_simp
      rw [Real.sq_sqrt zero_le_two]
      ring
    refine (mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)).trans ?_
    rw [h4]
    have h6 : √M ≤ M ^ 2 := (Real.sqrt_le_iff.2 ⟨hM0, by nlinarith⟩).trans
      (le_self_pow₀ hM1 two_ne_zero)
    gcongr
  have hmain : ∑ z ∈ B, η (intVec z) * E z +
      t⁻¹ * ∑ x ∈ boxContacts B, η x.point * (m x * w x ^ 2) ≤ 6 * M ^ 2 * D₀⁻¹ * F := by
    have h1 := Finset.sum_le_sum hcell
    rw [htest, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1
    linarith
  -- the small box
  have hsub : B₀ ⊆ B := by
    intro z hz
    have h1 : r₀ ≤ r₁ := by
      have : (r₀ : ℝ) ≤ r₁ := by linarith
      exact_mod_cast this
    rw [hB, W3.mem_latticeBox]
    intro i
    have := (W3.mem_latticeBox.1 hz) i
    omega
  have hsmall : boxEnergy A m t w B₀ ≤ ∑ z ∈ B, η (intVec z) * E z +
      t⁻¹ * ∑ x ∈ boxContacts B, η x.point * (m x * w x ^ 2) := by
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht0.le))
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun z hz => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
          mul_nonneg (cutoff_nonneg _ _ _ _) (hE0 z))
      have h1 := hin z hz 0 (by simp)
      rw [add_zero] at h1
      rw [h1, one_mul]
    · have hsub' : boxContacts (n := n) B₀ ⊆ boxContacts B :=
        Finset.biUnion_subset_biUnion_of_subset_left _ hsub
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun x _ _ =>
          mul_nonneg (cutoff_nonneg _ _ _ _) (hmw x))
      obtain ⟨z, hz, hx'⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx'
      rw [glue_point, hin z hz a.point (norm_point_le a), one_mul]
  -- the constants
  refine (hsmall.trans hmain).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hD0.le)) hF0
  have hM2 : M ^ 2 = (|c₁| + 1) ^ 2 * h ^ (2 * |c₁|) := by
    rw [hMdef, mul_pow, mul_comm 2, Real.rpow_mul (zero_le_one.trans hh1), Real.rpow_two]
  rw [hM2, ← mul_assoc]
  refine mul_le_mul (by linarith)
    (Real.rpow_le_rpow_of_exponent_le hh1 (by nlinarith)) (Real.rpow_nonneg
    (zero_le_one.trans hh1) _) (by positivity)

/-- (7.9) for the reversed walk, `(𝖠ᵀ + t⁻¹ m) w = 0`, with the same constant: the form in which
the paper states it. The energies of a box are those of `A`. -/
theorem globalNet_contraction_transpose (d : ℕ) (c₁ : ℝ) (hd : 1 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (n : ℕ) (U κ₀ t D₀ h : ℝ) (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ)
      (m w : Contact d n → ℝ), IsNetworkField U c₁ κ₀ A H → (∀ x, contactArea d n ≤ m x) →
      U ≤ t → 1 ≤ D₀ → ∀ (z₀ : Fin d → ℤ) (r₀ r₁ : ℕ), (r₀ : ℝ) + D₀ * √t + 2 ≤ r₁ →
      (∀ z ∈ latticeBox r₁ z₀, H z ≤ h) →
      (∀ x ∈ boxContacts (latticeBox r₁ z₀),
        (globalNet fun z => (A z)ᵀ).op w x + t⁻¹ * m x * w x = 0) →
      boxEnergy A m t w (latticeBox r₀ z₀) ≤
        C * h ^ C / D₀ * boxEnergy A m t w (latticeBox r₁ z₀) := by
  obtain ⟨C, hC, H'⟩ := globalNet_contraction d c₁ hd
  refine ⟨C, hC, fun n U κ₀ t D₀ h A H m w hF hm hUt hD z₀ r₀ r₁ hr hh heq => ?_⟩
  have := H' n U κ₀ t D₀ h (fun z => (A z)ᵀ) H m w hF.transpose hm hUt hD z₀ r₀ r₁ hr hh heq
  rwa [boxEnergy_transpose, boxEnergy_transpose] at this

end HDHC
