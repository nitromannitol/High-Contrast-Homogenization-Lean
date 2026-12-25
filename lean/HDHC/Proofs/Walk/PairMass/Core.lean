module

public import HDHC.Proofs.Walk.AffineResolvent.Geometry
public import HDHC.Proofs.Walk.PairMass.Cutoff
public import HDHC.Proofs.Walk.SquareIdentity

/-!
# The mass norm of one cell

The core of (5.6), (5.7): for an admissible mass, one cell `z₀`, a voltage `y` and currents `k` on
the neighbors of `z₀`, with a bound `Φ` for the pairing of the currents with the localized voltages,
`‖y‖²_{m, P_{z₀}} ≤ c K² (Σ_{N₁(z₀)} T + Φ²)`, where `K = c₁ h^{c₁}`.

One plate at a time: `plate_bound`. Then the three parts of the mass.

It uses `GlobalNetwork` and `PlateVoltage`, both from another packet.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

/-- The plate term of the mass is bounded through the energies of the cells near `z₀`. -/
private theorem plate_identity (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    {B B₁ : (Fin d → ℤ) → CellMap d n} (hB : ∀ z, IsNetwork (B z))
    (hB₁ : B₁ = B ∨ B₁ = fun z => (B z)ᵀ) {c : Fin d → ℤ} {p : Contact d n → ℝ}
    (hp : IsPlate (globalNet B₁) c p) (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    {T : Finset (Fin d → ℤ)} {v : Contact d n → ℝ} (hv : ∀ z ∉ T, ∀ a, v (glue z a) = 0)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hharm : ∀ x, v x ≠ 0 → (p x - a) * (globalNet B₁).op p x = 0) :
    ∑' x, v x ^ 2 * (globalNet B₁).gamma p x ≤
      (∑ z ∈ T, energy (B z) (cellVolt v z)) +
        2 * |∑ z ∈ T, cellVolt (fun x => (p x - a) ^ 2 * v x) z ⬝ᵥ
          (symPart (B z) *ᵥ cellVolt v z)| +
        |∑ z ∈ T, cellVolt (fun x => (p x - a) ^ 2 * v x) z ⬝ᵥ (B z *ᵥ cellVolt v z)| := by
  set g : Contact d n → ℝ := fun x => (p x - a) ^ 2 with hg
  have hB1n : ∀ z, IsNetwork (B₁ z) := by
    rcases hB₁ with rfl | rfl
    · exact hB
    · exact fun z => (hB z).transpose
  have hB1T : ∀ z, IsNetwork ((B₁ z)ᵀ) := fun z => (hB1n z).transpose
  have hreg := isRegular_globalNet hG hd hB1n
  have hLT := transpose_globalNet hG hd hB1n
  have hvfin : v.support.Finite := by
    refine (cellContacts n T).finite_toSet.subset fun x hx => ?_
    obtain ⟨y, hy⟩ := exists_glue_eq (fst_mem_contactCells x)
    by_cases h : x.1 ∈ T
    · exact hy ▸ glue_mem_cellContacts h y
    · exact absurd (hy ▸ hv _ h y) hx
  have hid := (SquareIdentity.proof (Fin d → ℤ) (Contact d n) (globalNet B₁) hreg p v a
    (Or.inl hvfin)).2.2.2 hharm
  rw [hLT] at hid
  rw [← hid]
  have hg0 : ∀ x, 0 ≤ g x := fun x => sq_nonneg _
  have hg1 : ∀ x, g x ≤ 1 := by
    intro x
    have h1 := hp01 x
    rw [hg]
    simp only [sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hfin : ∀ f : Contact d n → ℝ, (∀ x, v x = 0 → f x = 0) → Summable f := fun f hf =>
    summable_of_hasFiniteSupport (hvfin.subset fun x hx h0 => hx (hf x h0))
  have hΓ := hasSum_globalNet_gamma hG hd hB1T hv
  have hE : ∑ z ∈ T, energy ((B₁ z)ᵀ) (cellVolt v z) = ∑ z ∈ T, energy (B z) (cellVolt v z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases hB₁ with rfl | rfl
    · exact PriceN2.energy_transpose _ _
    · simp only [transpose_transpose]
  rw [hE] at hΓ
  have hgv : ∀ z ∉ T, ∀ y, (g (glue z y) * v (glue z y)) *
      ((B₁ z)ᵀ *ᵥ cellVolt v z) y = 0 := fun z hz y => by rw [hv z hz, mul_zero, zero_mul]
  have hs2 : Summable fun x => g x * v x * glueSum (fun z => (B₁ z)ᵀ *ᵥ cellVolt v z) x :=
    hfin _ fun x h => by rw [h, mul_zero, zero_mul]
  have hs1 : Summable fun x => g x * (globalNet fun z => (B₁ z)ᵀ).gamma v x :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hg0 x) (rate_gamma_nonneg _ _))
      (fun x => mul_le_of_le_one_left (rate_gamma_nonneg _ _) (hg1 x)) hΓ.summable
  have hsplit : ∑' x, (p x - a) ^ 2 * ((globalNet fun z => (B₁ z)ᵀ).gamma v x -
        v x * (globalNet fun z => (B₁ z)ᵀ).op v x) =
      (∑' x, g x * (globalNet fun z => (B₁ z)ᵀ).gamma v x) -
        ∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ ((B₁ z)ᵀ *ᵥ cellVolt v z) := by
    have h1 : ∑' x, g x * v x * glueSum (fun z => (B₁ z)ᵀ *ᵥ cellVolt v z) x =
        ∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ ((B₁ z)ᵀ *ᵥ cellVolt v z) :=
      tsum_mul_glueSum (φ := fun x => g x * v x) hgv
    rw [← h1, ← hs1.tsum_sub hs2]
    refine tsum_congr fun x => ?_
    rw [op_globalNet hG hd hB1T, hg]
    ring
  rw [hsplit]
  have h1 : ∑' x, g x * (globalNet fun z => (B₁ z)ᵀ).gamma v x ≤
      ∑ z ∈ T, energy (B z) (cellVolt v z) := by
    rw [← hΓ.tsum_eq]
    exact hs1.tsum_le_tsum (fun x => mul_le_of_le_one_left (rate_gamma_nonneg _ _) (hg1 x))
      hΓ.summable
  have h2 : -(∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ ((B₁ z)ᵀ *ᵥ cellVolt v z)) ≤
      2 * |∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ (symPart (B z) *ᵥ cellVolt v z)| +
        |∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ (B z *ᵥ cellVolt v z)| := by
    rcases hB₁ with rfl | rfl
    · have h3 : ∀ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ ((B₁ z)ᵀ *ᵥ cellVolt v z) =
          2 * (cellVolt (fun x => g x * v x) z ⬝ᵥ (symPart (B₁ z) *ᵥ cellVolt v z)) -
            cellVolt (fun x => g x * v x) z ⬝ᵥ (B₁ z *ᵥ cellVolt v z) := by
        intro z _
        have h4 : (B₁ z)ᵀ *ᵥ cellVolt v z =
            (2 : ℝ) • (symPart (B₁ z) *ᵥ cellVolt v z) - B₁ z *ᵥ cellVolt v z := by
          rw [PriceN2.transpose_mulVec_eq_parts, PriceN2.mulVec_eq_parts (B₁ z), two_smul]
          abel
        rw [h4, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h5 := neg_le_abs (∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ
        (symPart (B₁ z) *ᵥ cellVolt v z))
      have h6 := le_abs_self (∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ
        (B₁ z *ᵥ cellVolt v z))
      linarith
    · simp only [transpose_transpose]
      have h5 := neg_le_abs (∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ
        (B z *ᵥ cellVolt v z))
      have h6 := abs_nonneg (∑ z ∈ T, cellVolt (fun x => g x * v x) z ⬝ᵥ
        (symPart (B z) *ᵥ cellVolt v z))
      linarith
  linarith

/-- One plate: `Σ v² Γ(p) ≤ 2 M + (4 + √K) √M √(4 V + 2 M) + Φ √V`, `v = χ y`, `M = 9 K Σ T`. -/
private theorem plate_bound (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    {U c₁ K : ℝ} (hc₁ : 1 ≤ c₁) (hU : 1 ≤ U) (hK : 1 ≤ K) (hc₁K : c₁ ≤ K)
    {A B B₁ : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (hA : ∀ z, IsRegularCellMap U c₁ (H z) (A z)) (hB : ∀ z, IsNetwork (B z))
    (hB₁ : B₁ = B ∨ B₁ = fun z => (B z)ᵀ) (z₀ : Fin d → ℤ)
    (hcomp : ∀ z ∈ latticeBox 1 z₀, IsCompanion U c₁ (H z) (A z) (B z))
    (hHK : ∀ z ∈ latticeBox 1 z₀, c₁ * H z ^ c₁ ≤ K)
    {c : Fin d → ℤ} {p : Contact d n → ℝ} (hp : IsPlate (globalNet B₁) c p)
    (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    {y : Contact d n → ℝ} {k : (Fin d → ℤ) → Terminal d n → ℝ}
    (hk : ∀ z ∈ latticeBox 1 z₀, IsZeroTotal (k z)) {T : (Fin d → ℤ) → ℝ}
    (hT1 : ∀ z ∈ latticeBox 1 z₀, localNormSq U (A z) (cellVolt y z) ≤ T z)
    (hT2 : ∀ z ∈ latticeBox 1 z₀, √U * price (A z) (cellVolt y z) (k z) ≤ T z)
    {Φ V : ℝ}
    (hksum : ∀ w : Contact d n → ℝ, (∀ x, |w x| ≤ |cutoff z₀ x * y x|) →
      |∑ z ∈ latticeBox 1 z₀, cellVolt w z ⬝ᵥ k z| ≤ Φ * √V)
    (hΓV : ∀ w : Contact d n → ℝ, (∀ x, |w x| ≤ |cutoff z₀ x * y x|) →
      ∑' x, w x ^ 2 * (2 * (globalNet B₁).gamma p x) ≤ V) :
    ∑' x, (cutoff z₀ x * y x) ^ 2 * (globalNet B₁).gamma p x ≤
      2 * (9 * K * ∑ z ∈ latticeBox 1 z₀, T z) +
        (4 + √K) * √(9 * K * ∑ z ∈ latticeBox 1 z₀, T z) *
          √(4 * V + 2 * (9 * K * ∑ z ∈ latticeBox 1 z₀, T z)) + Φ * √V := by
  set N1 := latticeBox 1 z₀ with hN1
  set τ := ∑ z ∈ N1, T z with hτ
  set M := 9 * K * τ with hM
  set v : Contact d n → ℝ := fun x => cutoff z₀ x * y x with hv
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hAn : ∀ z, IsNetwork (A z) := fun z => (hA z).isNetwork
  have hv0 : ∀ z ∉ N1, ∀ a, v (glue z a) = 0 := fun z hz a => by
    rw [hv]
    simp only [cutoff_eq_zero_of_notMem (mem_contactCells_glue z a) hz, zero_mul]
  have hN0 : ∀ z, 0 ≤ localNormSq U (A z) (cellVolt y z) := fun z =>
    add_nonneg (mul_nonneg hU0 ((hAn z).energy_nonneg _)) (areaNormSq_nonneg _)
  have hT0 : ∀ z ∈ N1, 0 ≤ T z := fun z hz => (hN0 z).trans (hT1 z hz)
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg hT0
  have hKτ : 0 ≤ K * τ := mul_nonneg hK0 hτ0
  have hM0 : 0 ≤ M := by rw [hM, mul_assoc]; exact mul_nonneg (by norm_num) hKτ
  -- the energies of `χ y` and `χ² y`
  have hprod : ∀ z ∈ N1, ∀ (ℓ : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → b ≤ 2 → HasLipBound ℓ b →
      (∀ x, |ℓ x| ≤ 1) → energy (B z) (ℓ * cellVolt y z) ≤ 9 * K * T z := by
    intro z hz ℓ b hb hb2 hℓ hℓ1
    refine ((hcomp z hz).product ℓ (cellVolt y z) b 1 hb hℓ hℓ1).trans ?_
    have h1 : (1 + b) ^ 2 ≤ 9 := by nlinarith
    have h2 : c₁ * H z ^ c₁ * (1 + b) ^ 2 ≤ K * 9 :=
      mul_le_mul (hHK z hz) h1 (sq_nonneg _) hK0
    refine (mul_le_mul h2 (hT1 z hz) (hN0 z) (mul_nonneg hK0 (by norm_num))).trans
      (le_of_eq (by ring))
  have hχ1 : ∀ z, ∀ x : Terminal d n, |cellVolt (cutoff z₀) z x| ≤ 1 := fun z x => by
    rw [cellVolt, abs_of_nonneg (cutoff_nonneg _ _)]
    exact cutoff_le_one _ _
  have hvc : ∀ z, cellVolt v z = cellVolt (cutoff z₀) z * cellVolt y z := fun z => rfl
  have hEv : ∑ z ∈ N1, energy (B z) (cellVolt v z) ≤ M := by
    rw [hM, hτ, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [hvc]
    exact hprod z hz _ 1 zero_le_one one_le_two (hasLipBound_cutoff z₀ z) (hχ1 z)
  have hEχv : ∑ z ∈ N1, energy (B z) (cellVolt (fun x => cutoff z₀ x * v x) z) ≤ M := by
    rw [hM, hτ, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have h1 : cellVolt (fun x => cutoff z₀ x * v x) z =
        (cellVolt (cutoff z₀) z * cellVolt (cutoff z₀) z) * cellVolt y z := by
      funext a
      simp only [cellVolt, hv, Pi.mul_apply]
      ring
    rw [h1]
    refine hprod z hz _ 2 zero_le_two le_rfl (hasLipBound_cutoff_sq z₀ z) fun x => ?_
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 z x)).trans (hχ1 z x)
  -- the value `a` of the plate at the support
  obtain ⟨a, ha, ha1, hharm⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧
      ∀ x, v x ≠ 0 → (p x - a) * (globalNet B₁).op p x = 0 := by
    have hchi : ∀ x, v x ≠ 0 → ‖x.point - intVec z₀‖ < 3 / 2 := fun x hx =>
      norm_lt_of_cutoff_ne_zero fun h => hx (by simp [hv, h])
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    by_cases h : ∃ x, v x ≠ 0 ∧ ‖x.point - intVec c‖ ≤ 10 * d
    · obtain ⟨x₁, hx₁, h1⟩ := h
      refine ⟨1, zero_le_one, le_rfl, fun x hx => ?_⟩
      rcases le_or_gt ‖x.point - intVec c‖ (10 * d) with h2 | h2
      · rw [hp.one x h2, sub_self, zero_mul]
      · have h3 : ‖x.point - intVec c‖ < 100 * d := by
          have e : x.point - intVec c = (x.point - intVec z₀) - (x₁.point - intVec z₀) +
              (x₁.point - intVec c) := by abel
          rw [e]
          refine lt_of_le_of_lt ((norm_add_le _ _).trans
            (add_le_add (norm_sub_le _ _) h1)) ?_
          have := hchi x hx
          have := hchi x₁ hx₁
          linarith
        rw [hp.harmonic x h2 h3, mul_zero]
    · push Not at h
      refine ⟨0, le_rfl, zero_le_one, fun x hx => ?_⟩
      rcases lt_or_ge ‖x.point - intVec c‖ (100 * d) with h2 | h2
      · rw [hp.harmonic x (h x hx) h2, mul_zero]
      · rw [hp.zero x h2, sub_zero, zero_mul]
  have hid := plate_identity hG hd hB hB₁ hp hp01 hv0 ha ha1 hharm
  set g : Contact d n → ℝ := fun x => (p x - a) ^ 2 with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => sq_nonneg _
  have hg1 : ∀ x, g x ≤ 1 := by
    intro x
    have h1 := hp01 x
    rw [hg]
    simp only [sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hgle : ∀ x (t : ℝ), |g x * t| ≤ |t| := fun x t => by
    rw [abs_mul, abs_of_nonneg (hg0 x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg1 x)
  -- the energies of `g w'`
  have hB1n : ∀ z, IsNetwork (B₁ z) := by
    rcases hB₁ with rfl | rfl
    · exact hB
    · exact fun z => (hB z).transpose
  have hreg := isRegular_globalNet hG hd hB1n
  have hEg : ∀ w : Contact d n → ℝ, (∀ z ∉ N1, ∀ a, w (glue z a) = 0) →
      (∀ x, |w x| ≤ |v x|) → ∑ z ∈ N1, energy (B z) (cellVolt w z) ≤ M →
      ∑ z ∈ N1, energy (B z) (cellVolt (fun x => g x * w x) z) ≤ 4 * V + 2 * M := by
    intro w hw hwv hEw
    have hEB : ∀ u : Contact d n → ℝ, ∑ z ∈ N1, energy (B₁ z) (cellVolt u z) =
        ∑ z ∈ N1, energy (B z) (cellVolt u z) := fun u => by
      refine Finset.sum_congr rfl fun z _ => ?_
      rcases hB₁ with rfl | rfl
      · rfl
      · exact PriceN2.energy_transpose _ _
    have hgw : ∀ z ∉ N1, ∀ a, g (glue z a) * w (glue z a) = 0 := fun z hz a => by
      rw [hw z hz, mul_zero]
    have h1 := hasSum_globalNet_gamma hG hd hB1n (w := fun x => g x * w x) hgw
    have h2 := hasSum_globalNet_gamma hG hd hB1n hw
    rw [hEB] at h1 h2
    have h3 : Summable fun x => w x ^ 2 * (2 * (globalNet B₁).gamma p x) := by
      refine summable_of_ne_finset_zero (s := cellContacts n N1) fun x hx => ?_
      obtain ⟨u, hu⟩ := exists_glue_eq (fst_mem_contactCells x)
      have h4 : w x = 0 := by
        rw [← hu]
        refine hw _ (fun h => hx ?_) u
        exact hu ▸ glue_mem_cellContacts h u
      rw [h4]
      ring
    have h5 := hasSum_le (fun x => gamma_cut_le hreg ha ha1 hp01 w x) h1
      (((h3.hasSum.mul_left 4)).add (h2.mul_left 2) |>.congr_fun fun x => by ring)
    have h6 := hΓV w fun x => hwv x
    linarith
  have hχv0 : ∀ z ∉ N1, ∀ a, cutoff z₀ (glue z a) * v (glue z a) = 0 := fun z hz a => by
    rw [hv0 z hz, mul_zero]
  have hχvv : ∀ x, |cutoff z₀ x * v x| ≤ |v x| := fun x => by
    rw [abs_mul, abs_of_nonneg (cutoff_nonneg _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ _)
  have hEgv := hEg v hv0 (fun x => le_rfl) hEv
  have hEgχv := hEg _ hχv0 hχvv hEχv
  set R := √(4 * V + 2 * M) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hsM : 0 ≤ √M := Real.sqrt_nonneg _
  -- the symmetric part
  have h1 : |∑ z ∈ N1, cellVolt (fun x => g x * v x) z ⬝ᵥ (symPart (B z) *ᵥ cellVolt v z)| ≤
      R * √M := by
    refine (sum_le_sqrt_mul_sqrt N1 (fun z _ => (hB z).energy_nonneg _)
      (fun z _ => (hB z).energy_nonneg _)
      (fun z _ => PriceN2.sq_dot_symPart_le (hB z) _ _)).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt hEgv) (Real.sqrt_le_sqrt hEv) (Real.sqrt_nonneg _) hR0
  -- the term `⟨g v, B v⟩`
  set w : Contact d n → ℝ := fun x => g x * (cutoff z₀ x * v x) with hw
  have h2 : |∑ z ∈ N1, cellVolt (fun x => g x * v x) z ⬝ᵥ (B z *ᵥ cellVolt v z)| ≤
      √(2 * M) * R + Φ * √V + (√K * √M * R + M) := by
    have hsplit : ∀ z ∈ N1, cellVolt (fun x => g x * v x) z ⬝ᵥ (B z *ᵥ cellVolt v z) =
        cellVolt w z ⬝ᵥ (B z *ᵥ cellVolt y z - k z) + cellVolt w z ⬝ᵥ k z +
          commutator (B z) (cellVolt (cutoff z₀) z) (cellVolt y z) ⬝ᵥ
            cellVolt (fun x => g x * v x) z := by
      intro z _
      have e1 : B z *ᵥ cellVolt v z = cellVolt (cutoff z₀) z * (B z *ᵥ cellVolt y z) +
          commutator (B z) (cellVolt (cutoff z₀) z) (cellVolt y z) := by
        rw [commutator, hvc]
        abel
      have e2 : cellVolt (fun x => g x * v x) z ⬝ᵥ
            (cellVolt (cutoff z₀) z * (B z *ᵥ cellVolt y z)) =
          cellVolt w z ⬝ᵥ (B z *ᵥ cellVolt y z) := by
        simp only [dotProduct, Pi.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [cellVolt, hw]
        ring
      rw [e1, dotProduct_add, e2, dotProduct_sub,
        dotProduct_comm (commutator (B z) (cellVolt (cutoff z₀) z) (cellVolt y z))]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · have h3 : ∑ z ∈ N1, 2 * c₁ * T z ≤ 2 * M := by
        rw [← Finset.mul_sum, ← hτ, hM]
        have h4 : c₁ * τ ≤ 9 * K * τ :=
          mul_le_mul_of_nonneg_right (by linarith) hτ0
        linarith
      refine (sum_le_sqrt_mul_sqrt N1 (f := fun z => 2 * c₁ * T z)
        (g := fun z => energy (B z) (cellVolt w z))
        (fun z hz => mul_nonneg (by linarith) (hT0 z hz))
        (fun z _ => (hB z).energy_nonneg _) fun z hz => ?_).trans ?_
      · refine (sq_dot_mulVec_sub_le (hB z) (hcomp z hz).isIrreducible _ _ (hk z hz)).trans ?_
        have h4 := (hcomp z hz).price_le (cellVolt y z) (k z) (hk z hz)
        have h5 : price (B z) (cellVolt y z) (k z) ≤ c₁ * T z := by
          refine h4.trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hT2 z hz) (zero_le_one.trans hc₁)
        have h6 := mul_le_mul_of_nonneg_left h5
          (mul_nonneg zero_le_two ((hB z).energy_nonneg (cellVolt w z)))
        linear_combination h6
      · exact mul_le_mul (Real.sqrt_le_sqrt h3) (Real.sqrt_le_sqrt hEgχv) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    · refine hksum w fun x => ?_
      exact (hgle x _).trans (hχvv x)
    · have h3 : ∀ z ∈ N1, |commutator (B z) (cellVolt (cutoff z₀) z) (cellVolt y z) ⬝ᵥ
            cellVolt (fun x => g x * v x) z| ≤
          K * (√(T z) * √(energy (B z) (cellVolt (fun x => g x * v x) z))) + K * T z := by
        intro z hz
        have h4 := (hcomp z hz).comm _ (cellVolt y z) (cellVolt (fun x => g x * v x) z) 1
          zero_le_one (hasLipBound_cutoff z₀ z)
        rw [mul_one] at h4
        have h5 : areaNormSq (cellVolt (fun x => g x * v x) z) ≤ T z := by
          refine le_trans ?_ ((le_add_of_nonneg_left
            (mul_nonneg hU0 ((hAn z).energy_nonneg (cellVolt y z)))).trans (hT1 z hz))
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
            (contactArea_pos d n).le
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          refine (hgle (glue z a) _).trans ?_
          rw [hv]
          simp only [cellVolt, abs_mul, abs_of_nonneg (cutoff_nonneg _ _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ _)
        refine h4.trans ?_
        have h6 : c₁ * H z ^ c₁ * √(localNormSq U (A z) (cellVolt y z)) ≤ K * √(T z) :=
          mul_le_mul (hHK z hz) (Real.sqrt_le_sqrt (hT1 z hz)) (Real.sqrt_nonneg _) hK0
        refine (mul_le_mul h6 (add_le_add le_rfl (Real.sqrt_le_sqrt h5))
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg hK0 (Real.sqrt_nonneg _))).trans (le_of_eq ?_)
        have h7 := Real.mul_self_sqrt (hT0 z hz)
        linear_combination K * h7
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h3).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hτ]
      have h4 : ∑ z ∈ N1, √(T z) * √(energy (B z) (cellVolt (fun x => g x * v x) z)) ≤
          √τ * R := by
        refine (le_abs_self _).trans ((sum_le_sqrt_mul_sqrt N1 (f := T)
          (g := fun z => energy (B z) (cellVolt (fun x => g x * v x) z)) hT0
          (fun z _ => (hB z).energy_nonneg _) fun z hz => le_of_eq ?_).trans ?_)
        · rw [mul_pow, Real.sq_sqrt (hT0 z hz), Real.sq_sqrt ((hB z).energy_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEgv) (Real.sqrt_nonneg _)
      have h5 : K * √τ ≤ √K * √M := by
        rw [← Real.sqrt_mul hK0]
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt hτ0, hM]
        have h6 : 0 ≤ K * (K * τ) := mul_nonneg hK0 hKτ
        linear_combination 8 * h6
      have h6 : K * τ ≤ M := by rw [hM, mul_assoc]; linarith
      have h7 := mul_le_mul_of_nonneg_left h4 hK0
      have h8 := mul_le_mul_of_nonneg_right h5 hR0
      linear_combination h7 + h8 + h6
  have h3 : √(2 * M) ≤ 2 * √M := by
    rw [Real.sqrt_le_left (mul_nonneg zero_le_two hsM), mul_pow, Real.sq_sqrt hM0]
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 hR0
  linear_combination hid + hEv + 2 * h1 + h2 + h4

/-- The constant of `faceSum_mass_le`: it depends on `d` and on the number `N` of plate maps. -/
noncomputable def plateCount (d N : ℕ) : ℝ := 4 * (2 * (103 * d) + 1) ^ d * N

/-- The constant of `faceSum_mass_le`. -/
noncomputable def massConst (d N : ℕ) : ℝ :=
  36 * (3 + 2 * plateCount d N + 68 * plateCount d N ^ 2)

theorem one_le_massConst (d N : ℕ) : 1 ≤ massConst d N := by
  have h : 0 ≤ plateCount d N := by unfold plateCount; positivity
  unfold massConst
  nlinarith

/-- The mass norm of `y` on `P_{z₀}` for an admissible mass, (5.6)-(5.7) for one cell. -/
theorem faceSum_mass_le (hG : GlobalNetwork.Stmt)
    (hP : PlateVoltage.Stmt) (hd : 1 ≤ d) {N : ℕ} {U c₁ κ₀ h : ℝ} (hc₁ : 1 ≤ c₁)
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} (hA : IsNetworkField U c₁ κ₀ A H)
    {D : MassData d n N} (hD : D.IsAdmissible U c₁ A H) {z₀ : Fin d → ℤ}
    (hh : ∀ z ∈ latticeBox 1 z₀, H z ≤ h)
    {y : Contact d n → ℝ} {k : (Fin d → ℤ) → Terminal d n → ℝ}
    (hk : ∀ z ∈ latticeBox 1 z₀, IsZeroTotal (k z)) {T : (Fin d → ℤ) → ℝ}
    (hT1 : ∀ z ∈ latticeBox 1 z₀, localNormSq U (A z) (cellVolt y z) ≤ T z)
    (hT2 : ∀ z ∈ latticeBox 1 z₀, √U * price (A z) (cellVolt y z) (k z) ≤ T z)
    {Φ : ℝ}
    (hksum : ∀ w : Contact d n → ℝ, (∀ x, |w x| ≤ |cutoff z₀ x * y x|) →
      |∑ z ∈ latticeBox 1 z₀, cellVolt w z ⬝ᵥ k z| ≤
        Φ * √(∑ x ∈ cellContacts n (latticeBox 1 z₀), D.mass x * (cutoff z₀ x * y x) ^ 2)) :
    faceSum z₀ (fun x => D.mass x * y x ^ 2) ≤
      massConst d N * (c₁ * h ^ c₁) ^ 2 * ((∑ z ∈ latticeBox 1 z₀, T z) + Φ ^ 2) := by
  set N1 := latticeBox 1 z₀ with hN1
  set X := cellContacts n N1 with hX
  set v : Contact d n → ℝ := fun x => cutoff z₀ x * y x with hv
  set V := ∑ x ∈ X, D.mass x * v x ^ 2 with hV
  set τ := ∑ z ∈ N1, T z with hτ
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁
  have hU : 1 ≤ U := hA.one_le_U
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have hz₀ : z₀ ∈ N1 := by
    refine Finset.mem_Icc.2 ⟨fun i => ?_, fun i => ?_⟩
    · change z₀ i - ((1 : ℕ) : ℤ) ≤ z₀ i
      omega
    · change z₀ i ≤ z₀ i + ((1 : ℕ) : ℤ)
      omega
  have hh1 : 1 ≤ h := (hA.one_le_H z₀).trans (hh z₀ hz₀)
  set K := c₁ * h ^ c₁ with hK
  have hc₁K : c₁ ≤ K := le_mul_of_one_le_right hc₁0 (Real.one_le_rpow hh1 hc₁0)
  have hK1 : 1 ≤ K := hc₁.trans hc₁K
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hHK : ∀ z ∈ N1, c₁ * H z ^ c₁ ≤ K := fun z hz =>
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans (hA.one_le_H z)) (hh z hz) hc₁0) hc₁0
  have hAn : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hN0 : ∀ z, 0 ≤ localNormSq U (A z) (cellVolt y z) := fun z =>
    add_nonneg (mul_nonneg hU0 ((hAn z).energy_nonneg _)) (areaNormSq_nonneg _)
  have hT0 : ∀ z ∈ N1, 0 ≤ T z := fun z hz => (hN0 z).trans (hT1 z hz)
  have hτ0 : 0 ≤ τ := Finset.sum_nonneg hT0
  -- the parts of the mass
  set Γ₁ : (Fin d → ℤ) → Fin N → Contact d n → ℝ := fun c α x =>
    (globalNet (D.map α c)).gamma (D.plate α c) x with hΓ₁
  set Γ₂ : (Fin d → ℤ) → Fin N → Contact d n → ℝ := fun c α x =>
    (globalNet fun z => (D.map α c z)ᵀ).gamma (D.plateT α c) x with hΓ₂
  have hΓ0 : ∀ c α x, 0 ≤ Γ₁ c α x ∧ 0 ≤ Γ₂ c α x := fun c α x =>
    ⟨rate_gamma_nonneg _ _, rate_gamma_nonneg _ _⟩
  have hbase0 : ∀ x, 0 ≤ glueSum D.base x := glueSum_nonneg hD.base_nonneg
  have hmass : ∀ x, D.mass x = contactArea d n + glueSum D.base x +
      2 * ∑' c, ∑ α, (Γ₁ c α x + Γ₂ c α x) := fun x => rfl
  have hm0 : ∀ x, 0 ≤ D.mass x := fun x => by
    rw [hmass]
    have h1 : 0 ≤ ∑' c, ∑ α, (Γ₁ c α x + Γ₂ c α x) := tsum_nonneg fun c =>
      Finset.sum_nonneg fun α _ => add_nonneg (hΓ0 c α x).1 (hΓ0 c α x).2
    have := hbase0 x
    have := contactArea_pos d n
    linarith
  have hsummable : ∀ x, Summable fun c => ∑ α, (Γ₁ c α x + Γ₂ c α x) := by
    intro x
    refine summable_of_ne_finset_zero (s := latticeBox (101 * d) x.1) fun c hc => ?_
    refine Finset.sum_eq_zero fun α _ => ?_
    have h1 : x.1 ∉ latticeBox (101 * d) c := by
      refine fun h => hc (Finset.mem_Icc.2 ?_)
      have h' := Finset.mem_Icc.1 h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have : x.1 i ≤ c i + ((101 * d : ℕ) : ℤ) := h'.2 i
        change x.1 i - ((101 * d : ℕ) : ℤ) ≤ c i
        omega
      · have : c i - ((101 * d : ℕ) : ℤ) ≤ x.1 i := h'.1 i
        change c i ≤ x.1 i + ((101 * d : ℕ) : ℤ)
        omega
    simp only [hΓ₁, hΓ₂,
      plate_gamma_eq_zero hd (hD.plate α c) (fst_mem_contactCells x) h1,
      plate_gamma_eq_zero hd (hD.plateT α c) (fst_mem_contactCells x) h1, add_zero]
  have hΓle : ∀ c α x, 2 * Γ₁ c α x ≤ D.mass x ∧ 2 * Γ₂ c α x ≤ D.mass x := by
    intro c α x
    have h1 : Γ₁ c α x + Γ₂ c α x ≤ ∑' c, ∑ α, (Γ₁ c α x + Γ₂ c α x) := by
      refine le_trans ?_ ((hsummable x).le_tsum c fun j _ =>
        Finset.sum_nonneg fun α _ => add_nonneg (hΓ0 j α x).1 (hΓ0 j α x).2)
      exact Finset.single_le_sum (f := fun α => Γ₁ c α x + Γ₂ c α x)
        (fun α _ => add_nonneg (hΓ0 c α x).1 (hΓ0 c α x).2) (Finset.mem_univ α)
    have h2 := (hΓ0 c α x).1
    have h3 := (hΓ0 c α x).2
    have h4 := hbase0 x
    have h5 := contactArea_pos d n
    rw [hmass]
    exact ⟨by linarith, by linarith⟩
  have hv0 : ∀ z ∉ N1, ∀ a, v (glue z a) = 0 := fun z hz a => by
    rw [hv]
    simp only [cutoff_eq_zero_of_notMem (mem_contactCells_glue z a) hz, zero_mul]
  have hvX : ∀ x ∉ X, v x = 0 := by
    intro x hx
    obtain ⟨u, hu⟩ := exists_glue_eq (fst_mem_contactCells x)
    rw [← hu]
    exact hv0 _ (fun h => hx (hu ▸ glue_mem_cellContacts h u)) u
  have hvy : ∀ z a, v (glue z a) ^ 2 ≤ cellVolt y z a ^ 2 := fun z a => by
    rw [hv, cellVolt]
    simp only [mul_pow]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    exact pow_le_one₀ (cutoff_nonneg _ _) (cutoff_le_one _ _)
  -- the area part
  have harea : ∑ x ∈ X, contactArea d n * v x ^ 2 ≤ τ := by
    refine (sum_cellContacts_le fun x =>
      mul_nonneg (contactArea_pos d n).le (sq_nonneg _)).trans (Finset.sum_le_sum fun z hz => ?_)
    refine le_trans ?_ ((le_add_of_nonneg_left
      (mul_nonneg hU0 ((hAn z).energy_nonneg (cellVolt y z)))).trans (hT1 z hz))
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (contactArea_pos d n).le
    rw [Real.norm_eq_abs, sq_abs]
    exact hvy z a
  -- the additional local terms
  have hbase : ∑ x ∈ X, v x ^ 2 * glueSum D.base x ≤ K * τ := by
    have h1 : ∀ z ∉ N1, ∀ a, v (glue z a) ^ 2 * D.base z a = 0 := fun z hz a => by
      rw [hv0 z hz, zero_pow two_ne_zero, zero_mul]
    have h2 : ∑' x, v x ^ 2 * glueSum D.base x = ∑ x ∈ X, v x ^ 2 * glueSum D.base x :=
      tsum_eq_sum fun x hx => by rw [hvX x hx, zero_pow two_ne_zero, zero_mul]
    rw [← h2, tsum_mul_glueSum (φ := fun x => v x ^ 2) h1, hτ, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    refine (Finset.sum_le_sum (g := fun a => D.base z a * cellVolt y z a ^ 2)
      fun a _ => ?_).trans ((hD.base_le z (cellVolt y z)).trans ?_)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hvy z a) (hD.base_nonneg z a)
    · exact mul_le_mul (hHK z hz) (hT1 z hz) (hN0 z) hK0
  -- one plate
  set M := 9 * K * τ with hM
  set W := 2 * M + (4 + √K) * √M * √(4 * V + 2 * M) + Φ * √V with hW
  have hΓV : ∀ (L : RateNetwork (Fin d → ℤ) (Contact d n)) (p : Contact d n → ℝ),
      (∀ x, 2 * L.gamma p x ≤ D.mass x) → ∀ w : Contact d n → ℝ, (∀ x, |w x| ≤ |v x|) →
      ∑' x, w x ^ 2 * (2 * L.gamma p x) ≤ V := by
    intro L p hL w hw
    have hwX : ∀ x ∉ X, w x = 0 := fun x hx => by
      have h1 := hw x
      rw [hvX x hx, abs_zero] at h1
      exact abs_nonpos_iff.1 h1
    rw [tsum_eq_sum (s := X) fun x hx => by rw [hwX x hx, zero_pow two_ne_zero, zero_mul]]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm (D.mass x)]
    exact mul_le_mul (sq_le_sq.2 (hw x)) (hL x)
      (mul_nonneg zero_le_two (rate_gamma_nonneg _ _)) (sq_nonneg _)
  obtain ⟨cP, _, hPV⟩ := hP d c₁ hd hc₁
  have h01 : ∀ (B : (Fin d → ℤ) → CellMap d n), (∀ z, IsPlateMap (c₁ * H z ^ c₁) (B z)) →
      ∀ (c : Fin d → ℤ) (p : Contact d n → ℝ), IsPlate (globalNet B) c p →
        ∀ x, 0 ≤ p x ∧ p x ≤ 1 := by
    intro B hB c p hp x
    obtain ⟨p₀, _, huniq, hsign, _⟩ := hPV n B H hA.one_le_H hB c
    rw [huniq p hp]
    exact ⟨(hsign x).1, (hsign x).2.1⟩
  have hplate : ∀ (c : Fin d → ℤ) (α : Fin N),
      ∑ x ∈ X, v x ^ 2 * Γ₁ c α x ≤ W ∧ ∑ x ∈ X, v x ^ 2 * Γ₂ c α x ≤ W := by
    intro c α
    have hBn : ∀ z, IsNetwork (D.map α c z) := fun z => (hD.plateMap α c z).isNetwork
    have hsum : ∀ (L : RateNetwork (Fin d → ℤ) (Contact d n)) (p : Contact d n → ℝ),
        ∑' x, v x ^ 2 * L.gamma p x = ∑ x ∈ X, v x ^ 2 * L.gamma p x := fun L p =>
      tsum_eq_sum fun x hx => by rw [hvX x hx, zero_pow two_ne_zero, zero_mul]
    have hcomp : ∀ z ∈ N1, IsCompanion U c₁ (H z) (A z) (D.map α c z) := fun z _ =>
      hD.companion α c z
    constructor
    · rw [hΓ₁, ← hsum]
      exact plate_bound hG hd hc₁ hU hK1 hc₁K hA.regular hBn (Or.inl rfl) z₀ hcomp hHK
        (hD.plate α c) (h01 _ (fun z => hD.plateMap α c z) c _ (hD.plate α c)) hk hT1 hT2 hksum
        (hΓV _ _ fun x => (hΓle c α x).1)
    · rw [hΓ₂, ← hsum]
      exact plate_bound hG hd hc₁ hU hK1 hc₁K hA.regular hBn (Or.inr rfl) z₀ hcomp hHK
        (hD.plateT α c)
        (h01 _ (fun z => (hD.plateMap α c z).transpose) c _ (hD.plateT α c)) hk hT1 hT2 hksum
        (hΓV _ _ fun x => (hΓle c α x).2)
  -- all plates which meet the support
  set Z := latticeBox (103 * d) z₀ with hZ
  have htsum : ∀ x ∈ X, ∑' c, ∑ α, (Γ₁ c α x + Γ₂ c α x) =
      ∑ c ∈ Z, ∑ α, (Γ₁ c α x + Γ₂ c α x) := by
    intro x hx
    obtain ⟨z, hz, u, hu⟩ := mem_cellContacts.1 hx
    refine tsum_eq_sum fun c hc => Finset.sum_eq_zero fun α _ => ?_
    have h1 : z ∉ latticeBox (101 * d) c := by
      intro h1
      refine hc (Finset.mem_Icc.2 ?_)
      have h2 := Finset.mem_Icc.1 h1
      have h3 := Finset.mem_Icc.1 hz
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have : z i ≤ c i + ((101 * d : ℕ) : ℤ) := h2.2 i
        have : z₀ i - ((1 : ℕ) : ℤ) ≤ z i := h3.1 i
        change z₀ i - ((103 * d : ℕ) : ℤ) ≤ c i
        omega
      · have : c i - ((101 * d : ℕ) : ℤ) ≤ z i := h2.1 i
        have : z i ≤ z₀ i + ((1 : ℕ) : ℤ) := h3.2 i
        change c i ≤ z₀ i + ((103 * d : ℕ) : ℤ)
        omega
    have hzx : z ∈ contactCells x := hu ▸ mem_contactCells_glue z u
    simp only [hΓ₁, hΓ₂, plate_gamma_eq_zero hd (hD.plate α c) hzx h1,
      plate_gamma_eq_zero hd (hD.plateT α c) hzx h1, add_zero]
  have hplates : ∑ x ∈ X, v x ^ 2 * (2 * ∑' c, ∑ α, (Γ₁ c α x + Γ₂ c α x)) ≤
      4 * (Z.card : ℝ) * N * W := by
    have h1 : ∑ x ∈ X, v x ^ 2 * (2 * ∑' c, ∑ α, (Γ₁ c α x + Γ₂ c α x)) =
        2 * ∑ c ∈ Z, ∑ α, (∑ x ∈ X, v x ^ 2 * Γ₁ c α x + ∑ x ∈ X, v x ^ 2 * Γ₂ c α x) := by
      have h2 : ∀ x ∈ X, v x ^ 2 * (2 * ∑' c, ∑ α, (Γ₁ c α x + Γ₂ c α x)) =
          ∑ c ∈ Z, ∑ α, 2 * (v x ^ 2 * Γ₁ c α x + v x ^ 2 * Γ₂ c α x) := by
        intro x hx
        rw [htsum x hx, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      rw [Finset.sum_congr rfl h2, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [h1]
    have h3 : ∑ c ∈ Z, ∑ α : Fin N, (∑ x ∈ X, v x ^ 2 * Γ₁ c α x + ∑ x ∈ X, v x ^ 2 * Γ₂ c α x) ≤
        ∑ _c ∈ Z, ∑ _α : Fin N, (W + W) :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun α _ =>
        add_le_add (hplate c α).1 (hplate c α).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    linear_combination 2 * h3
  have hPN : 4 * (Z.card : ℝ) * N = plateCount d N := by
    rw [hZ, WalkW7.card_latticeBox, plateCount]
    push_cast
    ring
  rw [hPN] at hplates
  -- the whole mass norm
  have hVle : V ≤ 2 * M + plateCount d N * W := by
    have h1 : V = ∑ x ∈ X, contactArea d n * v x ^ 2 + ∑ x ∈ X, v x ^ 2 * glueSum D.base x +
        ∑ x ∈ X, v x ^ 2 * (2 * ∑' c, ∑ α, (Γ₁ c α x + Γ₂ c α x)) := by
      rw [hV, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hmass]
      ring
    have h2 : τ + K * τ ≤ 2 * M := by
      have h3 : τ ≤ K * τ := le_mul_of_one_le_left hτ0 hK1
      have h4 : 0 ≤ K * τ := mul_nonneg hK0 hτ0
      rw [hM, mul_assoc]
      linarith
    linarith
  -- absorption
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun x _ => mul_nonneg (hm0 x) (sq_nonneg _)
  have hM0 : 0 ≤ M := by
    rw [hM, mul_assoc]
    exact mul_nonneg (by norm_num) (mul_nonneg hK0 hτ0)
  have hP0 : 0 ≤ plateCount d N := by unfold plateCount; positivity
  have hfinal : V ≤ massConst d N * K ^ 2 * (τ + Φ ^ 2) := by
    set P := plateCount d N with hPdef
    set Q := 4 + √K with hQ
    have hR2 : √(4 * V + 2 * M) ^ 2 = 4 * V + 2 * M := Real.sq_sqrt (by linarith)
    have hsM : √M ^ 2 = M := Real.sq_sqrt hM0
    have hsV : √V ^ 2 = V := Real.sq_sqrt hV0
    have hQ2 : Q ^ 2 ≤ 34 * K := by
      have h1 : √K ^ 2 = K := Real.sq_sqrt hK0
      have h2 := sq_nonneg (4 - √K)
      rw [hQ]
      linear_combination h2 + 2 * h1 + 32 * hK1
    have h1 : P * (Q * √M * √(4 * V + 2 * M)) ≤
        (4 * V + 2 * M) / 8 + 2 * P ^ 2 * Q ^ 2 * M := by
      have h2 := sq_nonneg (√(4 * V + 2 * M) - 4 * (P * Q * √M))
      linear_combination (1 / 8 : ℝ) * h2 + (1 / 8 : ℝ) * hR2 + 2 * P ^ 2 * Q ^ 2 * hsM
    have h3 : P * (Φ * √V) ≤ V / 4 + P ^ 2 * Φ ^ 2 := by
      have h2 := sq_nonneg (√V - 2 * (P * Φ))
      linear_combination (1 / 4 : ℝ) * h2 + (1 / 4 : ℝ) * hsV
    have h4 : 2 * P ^ 2 * Q ^ 2 * M ≤ 68 * P ^ 2 * (K * M) := by
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ2 hM0)
        (show 0 ≤ 2 * P ^ 2 by positivity)
      linear_combination h5
    have h6 : M ≤ K * M := le_mul_of_one_le_left hM0 hK1
    have h7 : V ≤ 4 * (3 + 2 * P + 68 * P ^ 2) * (K * M) + 4 * P ^ 2 * Φ ^ 2 := by
      have h8 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 3 + 2 * P by linarith)
      have h9 : V ≤ 2 * M + P * (2 * M + Q * √M * √(4 * V + 2 * M) + Φ * √V) := hVle
      linear_combination 4 * h9 + 4 * h1 + 4 * h3 + 4 * h4 + 4 * h8 + 3 * hM0
    have h10 : 4 * P ^ 2 * Φ ^ 2 ≤ massConst d N * K ^ 2 * Φ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h11 : 4 * P ^ 2 ≤ massConst d N := by
        rw [massConst, ← hPdef]
        nlinarith
      exact h11.trans (le_mul_of_one_le_right (zero_le_one.trans (one_le_massConst d N))
        (one_le_pow₀ hK1))
    have h12 : 4 * (3 + 2 * P + 68 * P ^ 2) * (K * M) = massConst d N * K ^ 2 * τ := by
      rw [massConst, ← hPdef, hM]
      ring
    linear_combination h7 + h10 + h12
  refine le_trans ?_ hfinal
  refine le_trans (le_of_eq ?_) (faceSum_le_sum_cellContacts hz₀
    (f := fun x => D.mass x * v x ^ 2) fun x => mul_nonneg (hm0 x) (sq_nonneg _))
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : cutoff z₀ ((z₀, s) : Contact d n) = 1 := by
    obtain ⟨i, s⟩ := s
    have h2 := cutoff_glue z₀ (⟨i, true, s⟩ : Terminal d n)
    simpa [glue] using h2
  simp only [hv, h1, one_mul]

end WalkW5

end HDHC
