module

public import HDHC.Proofs.Exterior.FarSumCells

/-!
# The costs and energies near a cell far from the data

For one sample: the cost and the energy near a cell at distance `L` from the centre, with the
powers of the weights and of the distance, is at most a high negative power of `L` times sums of
weights and, for the costs, the total cost.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

namespace FarSum

/-- All cells near a cell far from the centre are far from the cells of the data. -/
theorem far_of_near {x₀ : Vec 4} {B : Finset (Fin 4 → ℤ)} {R L : ℝ} {ρ : ℕ} {z : Fin 4 → ℤ}
    (hB : ∀ v ∈ B, ‖intVec v - x₀‖ ≤ R) (hL : L = ‖intVec z - x₀‖) (hR : 4 * R ≤ L)
    (hρ : 4 * ((ρ : ℝ) + 404) ≤ L) :
    ∀ z' ∈ latticeBox ρ z, ∀ z'' ∈ latticeBox 404 z', ∀ v ∈ B,
      L / 2 ≤ latticeSize (z'' - v) := by
  intro z' hz' z'' hz'' v hv
  have h1 : ‖intVec z - intVec z'‖ ≤ ρ :=
    (norm_intVec_sub_le _ _).trans (by exact_mod_cast latticeSize_sub_le_of_mem hz')
  have h2 : ‖intVec z' - intVec z''‖ ≤ (404 : ℕ) :=
    (norm_intVec_sub_le _ _).trans (by exact_mod_cast latticeSize_sub_le_of_mem hz'')
  have h3 := norm_intVec_sub_le z'' v
  have h4 := hB v hv
  have h5 : L ≤ ‖intVec z - intVec z'‖ + ‖intVec z' - intVec z''‖ +
      ‖intVec z'' - intVec v‖ + ‖intVec v - x₀‖ := by
    have t1 := norm_sub_le_norm_sub_add_norm_sub (intVec z) (intVec z') x₀
    have t2 := norm_sub_le_norm_sub_add_norm_sub (intVec z') (intVec z'') x₀
    have t3 := norm_sub_le_norm_sub_add_norm_sub (intVec z'') (intVec v) x₀
    rw [hL]
    linarith
  push_cast at h2
  linarith

private theorem two_div_le {L : ℝ} (hL : 4 ≤ L) : 2 / L ≤ 4 / (1 + L) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The costs near one cell far from the data. -/
theorem nearCost_far_le {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S) {ρ : ℕ}
    {w w' a c₁ cA : ℝ} {J p a' : ℕ} (x : Sample 4 S) {B : Finset (Fin 4 → ℤ)} (hU : 0 ≤ D.F.U)
    (ht : 0 ≤ D.t) (hcA : 0 ≤ cA)
    (hxn : IsNetworkField D.F.U c₁ D.κ₀ (D.env.field x) (fun z => D.V.weight (x z)))
    (hm0 : ∀ y, 0 ≤ D.m x y)
    (hadj : ∀ r, cA ≤ r → ∑' z : farCells (↑B : Set (Fin 4 → ℤ)) r,
        ENNReal.ofReal (cellE (D.env.field x) z
            ((Observation.flux D.slopes D.loads).adjoint D.κ₀ D.F.U D.t (D.env.field x) (D.m x)) +
          D.t⁻¹ * faceSum z fun y => D.m x y *
            (Observation.flux D.slopes D.loads).adjoint D.κ₀ D.F.U D.t (D.env.field x)
              (D.m x) y ^ 2) ≤
      ENNReal.ofReal (cA * D.t * (D.t / r) ^ J) *
        (Observation.flux D.slopes D.loads).adjointEnergy D.κ₀ D.F.U D.t (D.env.field x) (D.m x))
    (hslope : ∀ z ∉ B, D.slopes z = 0 ∧ D.loads z = 0) (hw : 0 ≤ w) (hww : w ≤ w')
    (haa : a ≤ (a' : ℝ)) (hpJ : p + 8 + a' = J) {z : Fin 4 → ℤ} {L : ℝ} (hL : 4 ≤ L)
    (hrA : cA ≤ L / 2)
    (hfar : ∀ z' ∈ latticeBox ρ z, ∀ v ∈ B, L / 2 ≤ latticeSize (z' - v)) :
    ENNReal.ofReal ((1 + L) ^ a) * D.nearCost ρ w x z ≤
      ENNReal.ofReal (cA * D.t * (4 * D.t) ^ J * (((2 * ρ + 1) ^ 4 : ℕ) : ℝ)) *
        (ENNReal.ofReal (((1 + L) ^ (p + 8))⁻¹) *
          (∑ y ∈ latticeBox ρ z, ENNReal.ofReal (D.V.weight (x y) ^ w')) *
          ∑' y, ENNReal.ofReal (D.cost x y)) := by
  set Nρ : ℕ := (2 * ρ + 1) ^ 4 with hNρ
  set Ds : ℝ≥0∞ := ∑' y, ENNReal.ofReal (D.cost x y) with hDs
  set Wf : ℝ≥0∞ := ∑ y ∈ latticeBox ρ z, ENNReal.ofReal (D.V.weight (x y) ^ w') with hWf
  have h1L : 1 ≤ 1 + L := by linarith
  have hL0 : 0 < L := by linarith
  have hr2 : 2 ≤ L / 2 := by linarith
  have hW : D.boxWeight ρ x z ^ w ≤ Wf := boxWeight_rpow_le D ρ x hxn.one_le_H hw hww z
  set γ : ℝ := cA * D.t * (4 * D.t) ^ J * ((1 + L) ^ J)⁻¹ with hγ
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hc : ∀ z' ∈ latticeBox ρ z, ENNReal.ofReal (D.cost x z') ≤ ENNReal.ofReal γ * Ds := by
    intro z' hz'
    have h1 := cost_le_far (J := J) (cA := cA) hU ht hm0
      (fun y => (hxn.regular y).isNetwork) z' hr2 (hadj (L / 2) hrA) hslope (hfar z' hz')
    refine h1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h2 : (D.t / (L / 2)) ^ J ≤ (4 * D.t) ^ J * ((1 + L) ^ J)⁻¹ := by
      have h3 : D.t / (L / 2) ≤ 4 * D.t / (1 + L) := by
        have h4 := mul_le_mul_of_nonneg_left (two_div_le hL) ht
        have e1 : D.t / (L / 2) = D.t * (2 / L) := by field_simp
        have e2 : 4 * D.t / (1 + L) = D.t * (4 / (1 + L)) := by ring
        rw [e1, e2]
        exact h4
      rw [← div_eq_mul_inv, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) h3 J
    rw [hγ, mul_assoc (cA * D.t)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsum : ∑ z' ∈ latticeBox ρ z, ENNReal.ofReal (D.cost x z') ≤
      (Nρ : ℝ≥0∞) * (ENNReal.ofReal γ * Ds) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hc).trans_eq ?_
    rw [W8.card_latticeBox, nsmul_eq_mul]
  have hco : ENNReal.ofReal ((1 + L) ^ a) * ((Nρ : ℝ≥0∞) * ENNReal.ofReal γ) ≤
      ENNReal.ofReal (cA * D.t * (4 * D.t) ^ J * Nρ) *
        ENNReal.ofReal (((1 + L) ^ (p + 8))⁻¹) := by
    have hα0 : 0 ≤ cA * D.t * (4 * D.t) ^ J * Nρ := by positivity
    rw [← ENNReal.ofReal_natCast Nρ, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hα0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := rpow_mul_inv_pow_le h1L haa hpJ
    have e : (1 + L) ^ a * ((Nρ : ℝ) * γ) =
        cA * D.t * (4 * D.t) ^ J * Nρ * ((1 + L) ^ a * ((1 + L) ^ J)⁻¹) := by
      rw [hγ]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hα0
  unfold ThinData.nearCost
  refine (mul_le_mul_right (mul_le_mul' hW hsum) _).trans ?_
  have e1 : ENNReal.ofReal ((1 + L) ^ a) * (Wf * ((Nρ : ℝ≥0∞) * (ENNReal.ofReal γ * Ds))) =
      ENNReal.ofReal ((1 + L) ^ a) * ((Nρ : ℝ≥0∞) * ENNReal.ofReal γ) * (Wf * Ds) := by ring
  have e2 : ENNReal.ofReal (cA * D.t * (4 * D.t) ^ J * Nρ) *
        (ENNReal.ofReal (((1 + L) ^ (p + 8))⁻¹) * Wf * Ds) =
      ENNReal.ofReal (cA * D.t * (4 * D.t) ^ J * Nρ) *
        ENNReal.ofReal (((1 + L) ^ (p + 8))⁻¹) * (Wf * Ds) := by ring
  rw [e1, e2]
  exact mul_le_mul_left hco _

/-- The energies near one cell far from the data. -/
theorem nearEnergy_far_le {n : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S) {ρ k : ℕ}
    {w w' a c₁ cr : ℝ} {J p a' : ℕ} (x : Sample 4 S) {B : Finset (Fin 4 → ℤ)} (hc₁ : 1 ≤ c₁)
    (ht : 1 ≤ D.t)
    (hxn : IsNetworkField D.F.U c₁ D.κ₀ (D.env.field x) (fun z => D.V.weight (x z)))
    (hxs : IsSpeedMass c₁ k (D.env.field x) (fun z => D.V.weight (x z)) (D.m x))
    (hb : ∀ y, |D.datum y| ≤ D.datumBound)
    (hdat : ∀ y : Contact 4 n, y.1 ∉ B → D.datum y = 0) (hcr : 0 ≤ cr)
    (hrange : ∀ y, (fieldWalk D.κ₀ (D.env.field x) (D.m x) D.t).lexpectLifetimes 1 y (fun l =>
      ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst y l).ncard +
        Metric.diam (WalkPath.visited Prod.fst y l)) ^ J)) ≤ ENNReal.ofReal (cr * D.t ^ J))
    (hu : D.volt x = (fieldWalk D.κ₀ (D.env.field x) (D.m x) D.t).resolvent D.datum)
    (hw : 0 ≤ w) (hww : w ≤ w') (haa : a ≤ (a' : ℝ)) (hpJ : p + 8 + a' = 2 * J)
    {z : Fin 4 → ℤ} {L : ℝ} (hL : 4 ≤ L) (hρ : 4 * ((ρ : ℝ) + 404) ≤ L)
    (hfar : ∀ z' ∈ latticeBox ρ z, ∀ z'' ∈ latticeBox 404 z', ∀ v ∈ B,
      L / 2 ≤ latticeSize (z'' - v)) :
    ENNReal.ofReal ((1 + L) ^ a) * D.nearEnergy ρ w x z ≤
      ENNReal.ofReal (2 * c₁ * D.datumBound ^ 2 * cr ^ 2 * D.t ^ (2 * J) * 4 ^ (2 * J)) *
        (ENNReal.ofReal (((1 + L) ^ (p + 8))⁻¹) *
          ((∑ y ∈ latticeBox ρ z, ENNReal.ofReal (D.V.weight (x y) ^ w')) *
            ∑ z' ∈ latticeBox ρ z, ∑ z'' ∈ latticeBox 404 z', ∑ y ∈ latticeBox k z'',
              ENNReal.ofReal (D.V.weight (x y) ^ c₁))) := by
  set Wf : ℝ≥0∞ := ∑ y ∈ latticeBox ρ z, ENNReal.ofReal (D.V.weight (x y) ^ w') with hWf
  set Tf : ℝ≥0∞ := ∑ z' ∈ latticeBox ρ z, ∑ z'' ∈ latticeBox 404 z', ∑ y ∈ latticeBox k z'',
    ENNReal.ofReal (D.V.weight (x y) ^ c₁) with hTf
  have h1L : 1 ≤ 1 + L := by linarith
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < D.t := by linarith
  have hc₁0 : 0 ≤ c₁ := by linarith
  have hW : D.boxWeight ρ x z ^ w ≤ Wf := boxWeight_rpow_le D ρ x hxn.one_le_H hw hww z
  have hself : ∀ z' : Fin 4 → ℤ, z' ∈ latticeBox 404 z' := fun z' =>
    W3.mem_latticeBox.2 fun i => by omega
  set γ : ℝ := 2 * c₁ * D.datumBound ^ 2 * cr ^ 2 * D.t ^ (2 * J) * 4 ^ (2 * J) *
    ((1 + L) ^ (2 * J))⁻¹ with hγ
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hwt0 : ∀ y (b : ℝ), 0 ≤ D.V.weight (x y) ^ b := fun y _ =>
    Real.rpow_nonneg (zero_le_one.trans (hxn.one_le_H y)) _
  have hb0 : 0 ≤ D.datumBound := (abs_nonneg _).trans (hb (0, default))
  have hc : ∀ z' ∈ latticeBox ρ z, ENNReal.ofReal (D.energy ρ x z') ≤
      ENNReal.ofReal γ * ∑ z'' ∈ latticeBox 404 z', ∑ y ∈ latticeBox k z'',
        ENNReal.ofReal (D.V.weight (x y) ^ c₁) := by
    intro z' hz'
    have hfz : ∀ z'' ∈ latticeBox 404 z', ∀ v ∈ B, L / 2 ≤ latticeSize (z'' - v) :=
      hfar z' hz'
    have hsize : D.datumSize ρ z' = 0 := by
      refine ite_eq_right fun ⟨y, hy, hne⟩ => ?_
      have h1 : y.1 ∈ B := by
        by_contra hc
        exact hne (hdat y hc)
      have h2 := hfz z' (hself z') y.1 h1
      have h3 : (latticeSize (z' - y.1) : ℝ) ≤ ρ := by
        exact_mod_cast latticeSize_sub_le_of_mem hy
      linarith
    have hz'B : z' ∉ B := by
      intro hc
      have h2 := hfz z' (hself z') z' hc
      have h3 : latticeSize (z' - z') = 0 := by simp [latticeSize]
      rw [h3, Nat.cast_zero] at h2
      linarith
    have he : D.energy ρ x z' = cellE (D.env.field x) z' (D.volt x) +
        D.t⁻¹ * faceSum z' (fun y => D.m x y * D.volt x y ^ 2) := by
      unfold ThinData.energy datumEnergy
      have e1 : (faceSum z' fun y => D.m x y * (D.volt x y ^ 2 + D.datum y ^ 2)) =
          faceSum z' fun y => D.m x y * D.volt x y ^ 2 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        have h1 : D.datum (z', f) = 0 := hdat (z', f) hz'B
        simp only [h1, zero_pow two_ne_zero, add_zero]
      rw [e1, hsize, zero_pow two_ne_zero, mul_zero, add_zero]
    have h1 := energy_le_far (J := J) (cr := cr) (b := D.datumBound) hc₁ ht hxn hxs hb0
      hb hdat hcr hrange z' (by positivity : 0 < L / 2) hfz
    rw [← hu, ← he] at h1
    have h2 : D.t ^ J / (L / 2) ^ J ≤ D.t ^ J * 4 ^ J * ((1 + L) ^ J)⁻¹ := by
      have h3 : D.t / (L / 2) ≤ D.t * 4 / (1 + L) := by
        have h4 := mul_le_mul_of_nonneg_left (two_div_le hL) ht0.le
        have e1 : D.t / (L / 2) = D.t * (2 / L) := by field_simp
        have e2 : D.t * 4 / (1 + L) = D.t * (4 / (1 + L)) := by ring
        rw [e1, e2]
        exact h4
      rw [← div_pow, ← mul_pow, ← div_eq_mul_inv, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) h3 J
    have h5 : (D.datumBound * (cr * D.t ^ J / (L / 2) ^ J)) ^ 2 ≤
        (D.datumBound * (cr * (D.t ^ J * 4 ^ J * ((1 + L) ^ J)⁻¹))) ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg hb0 (by positivity)) ?_ 2
      refine mul_le_mul_of_nonneg_left ?_ hb0
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 hcr
    have h6 : 2 * (D.datumBound * (cr * D.t ^ J / (L / 2) ^ J)) ^ 2 * c₁ ≤ γ := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 zero_le_two)
        hc₁0).trans_eq ?_
      rw [hγ, two_mul J, pow_add, pow_add, pow_add, mul_inv]
      ring
    have h7 : D.energy ρ x z' ≤ γ * ∑ z'' ∈ latticeBox 404 z',
        ∑ y ∈ latticeBox k z'', D.V.weight (x y) ^ c₁ :=
      h1.trans (mul_le_mul_of_nonneg_right h6
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun y _ => hwt0 y c₁))
    refine (ENNReal.ofReal_le_ofReal h7).trans_eq ?_
    rw [ENNReal.ofReal_mul hγ0, ENNReal.ofReal_sum_of_nonneg
      fun _ _ => Finset.sum_nonneg fun y _ => hwt0 y c₁]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_sum_of_nonneg fun y _ => hwt0 y c₁
  have hsum : ∑ z' ∈ latticeBox ρ z, ENNReal.ofReal (D.energy ρ x z') ≤
      ENNReal.ofReal γ * Tf := by
    refine (Finset.sum_le_sum hc).trans_eq ?_
    rw [← Finset.mul_sum]
  have hα0 : 0 ≤ 2 * c₁ * D.datumBound ^ 2 * cr ^ 2 * D.t ^ (2 * J) * 4 ^ (2 * J) := by
    positivity
  have hco : ENNReal.ofReal ((1 + L) ^ a) * ENNReal.ofReal γ ≤
      ENNReal.ofReal (2 * c₁ * D.datumBound ^ 2 * cr ^ 2 * D.t ^ (2 * J) * 4 ^ (2 * J)) *
        ENNReal.ofReal (((1 + L) ^ (p + 8))⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hα0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := rpow_mul_inv_pow_le h1L haa hpJ
    have e : (1 + L) ^ a * γ =
        2 * c₁ * D.datumBound ^ 2 * cr ^ 2 * D.t ^ (2 * J) * 4 ^ (2 * J) *
          ((1 + L) ^ a * ((1 + L) ^ (2 * J))⁻¹) := by
      rw [hγ]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hα0
  unfold ThinData.nearEnergy
  refine (mul_le_mul_right (mul_le_mul' hW hsum) _).trans ?_
  have e1 : ENNReal.ofReal ((1 + L) ^ a) * (Wf * (ENNReal.ofReal γ * Tf)) =
      ENNReal.ofReal ((1 + L) ^ a) * ENNReal.ofReal γ * (Wf * Tf) := by ring
  have e2 : ENNReal.ofReal (2 * c₁ * D.datumBound ^ 2 * cr ^ 2 * D.t ^ (2 * J) * 4 ^ (2 * J)) *
        (ENNReal.ofReal (((1 + L) ^ (p + 8))⁻¹) * (Wf * Tf)) =
      ENNReal.ofReal (2 * c₁ * D.datumBound ^ 2 * cr ^ 2 * D.t ^ (2 * J) * 4 ^ (2 * J)) *
        ENNReal.ofReal (((1 + L) ^ (p + 8))⁻¹) * (Wf * Tf) := by ring
  rw [e1, e2]
  exact mul_le_mul_left hco _

end FarSum

end HDHC.ExtE
