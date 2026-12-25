module

public import HDHC.Proofs.Three.TransferPair.Skew
public import HDHC.Proofs.Three.TransferPair.Cells
public import HDHC.Proofs.Walk.ObservationDifference.Summation
public import HDHC.Proofs.Walk.AdjointObservation.Glue
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import HDHC.Proofs.Compact.TrialPrice
public import HDHC.Statements.Three.TransferPair

/-!
# `TransferPair.Stmt`: the transfer of two voltages between two samples

Target: `HDHC.TransferPair.Stmt` (`HDHC/Statements/Three/TransferPair.lean`). Theorem
`th:ac17`, the identity (th:onecell) of step 5, step 6 and step 7.

The identity of one cell splits the cross term into a commutator and the remainders, bounded cell by
cell (`TransferPair/Cells.lean`), the flat data with their corrections, bounded by duality, and the
skew terms, which cancel after the interpolation (`TransferPair/Skew.lean`).
-/

public section

open Matrix MeasureTheory
open scoped ENNReal ContDiff

namespace HDHC

namespace H12

open HDHC.Interp

variable {d n : ℕ}

/-! ## The cutoff and the identity of one cell -/

theorem sub_self_mem_closedCell (z : Fin d → ℤ) : intVec z - intVec z ∈ closedCell d := by
  intro i; simp

theorem subset_of_isCellCut {D N : Set (Fin d → ℤ)} {b : ℝ} {χ : Vec d → ℝ}
    (h : IsCellCut D N b χ) : D ⊆ N := by
  intro z hz
  by_contra hn
  have h1 := h.eq_one z hz _ (sub_self_mem_closedCell z)
  have h0 := h.eq_zero z hn _ (sub_self_mem_closedCell z)
  linarith

theorem vecGrad_eq_zero {χ : Vec d → ℝ} (h0 : ∀ y, 0 ≤ χ y) {y : Vec d} (hy : χ y = 0) :
    vecGrad χ y = 0 := by
  have hmin : IsLocalMin χ y := Filter.Eventually.of_forall fun x => hy ▸ h0 x
  funext i
  simp [vecGrad, hmin.fderiv_eq_zero]

/-- The multiplier `χ(z_C) - χ` on the terminals of the cell `z`. -/
noncomputable def ell (χ : Vec d → ℝ) (z : Fin d → ℤ) (a : Terminal d n) : ℝ :=
  χ (intVec z) - χ (intVec z + a.point)

/-- (th:onecell). -/
theorem cellVolt_cutVolt (χ s : Vec d → ℝ) (v y : Contact d n → ℝ) (z : Fin d → ℤ) :
    cellVolt (cutVolt χ s v y) z = fun a =>
      (1 - χ (intVec z)) * cellVolt v z a +
        ell χ z a * (cellVolt v z a - areaMean (cellVolt v z)) +
        (cellFlatVolt (cutSlope χ s v z) + cellVolt y z : Terminal d n → ℝ) a +
        cutError χ s v z a + χ (intVec z) * areaMean (cellVolt v z) := by
  funext a
  simp only [cellVolt, cutVolt, cutError, ell, glue_point, Pi.add_apply]
  ring

theorem cellVolt_cutVolt_off {D N : Set (Fin d → ℤ)} {b : ℝ} {χ s : Vec d → ℝ}
    (h : IsCellCut D N b χ) {v y : Contact d n → ℝ} {j : (Fin d → ℤ) → Terminal d n → ℝ}
    (hy : IsCorrection N y j) {z : Fin d → ℤ} (hz : z ∉ N) :
    cellVolt (cutVolt χ s v y) z = cellVolt v z := by
  funext a
  have h0 := h.eq_zero z hz (intVec z + a.point) (by simpa using a.point_mem)
  have h1 := congrFun (hy.volt_eq_zero z hz) a
  simp only [cellVolt, Pi.zero_apply] at h1
  simp [cellVolt, cutVolt, glue_point, h0, h1]

theorem hasLipBound_ell {D N : Set (Fin d → ℤ)} {b : ℝ} {χ : Vec d → ℝ} (h : IsCellCut D N b χ)
    (z : Fin d → ℤ) : HasLipBound (ell (n := n) χ z) b := by
  intro x y
  have e : ell χ z x - ell χ z y = χ (intVec z + y.point) - χ (intVec z + x.point) := by
    simp only [ell]; ring
  have e2 : eucDist (intVec z + y.point) (intVec z + x.point) = eucDist x.point y.point := by
    unfold eucDist
    congr 1
    rw [add_sub_add_left_eq_sub]
    simp only [vecNormSq, vecDot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ← e2]
  exact h.lipschitz _ _

theorem abs_ell_le {D N : Set (Fin d → ℤ)} {b : ℝ} {χ : Vec d → ℝ} (h : IsCellCut D N b χ)
    (z : Fin d → ℤ) (a : Terminal d n) : |ell χ z a| ≤ 1 := by
  have h1 := h.nonneg (intVec z)
  have h2 := h.le_one (intVec z)
  have h3 := h.nonneg (intVec z + a.point)
  have h4 := h.le_one (intVec z + a.point)
  rw [ell, abs_le]
  constructor <;> linarith

/-- On a cell of `D` the cutoff is one; off `D` the two samples agree. -/
theorem ell_cases {D N : Set (Fin d → ℤ)} {b : ℝ} {χ : Vec d → ℝ} (h : IsCellCut D N b χ)
    {A₁ A₂ : (Fin d → ℤ) → CellMap d n} {m₁ m₂ : Contact d n → ℝ}
    (hD : ContainsChanges D A₁ A₂ m₁ m₂) (z : Fin d → ℤ) :
    (χ (intVec z) = 1 ∧ ell (n := n) χ z = 0) ∨ A₁ z = A₂ z := by
  by_cases hz : z ∈ D
  · have h1 := h.eq_one z hz _ (sub_self_mem_closedCell z)
    refine Or.inl ⟨h1, funext fun a => ?_⟩
    rw [ell, h1, h.eq_one z hz (intVec z + a.point) (by simpa using a.point_mem), sub_self,
      Pi.zero_apply]
  · exact Or.inr (hD z hz).1

theorem energy_le_unitPrice (hd : 1 ≤ d) {U c H : ℝ} (hU : 1 ≤ U) (hH : 1 ≤ H) {A : CellMap d n}
    (hA : IsRegularCellMap U c H A) (v : Terminal d n → ℝ) {h : Terminal d n → ℝ}
    (hh : IsZeroTotal h) : energy A v ≤ unitPrice U A v h := by
  obtain ⟨_, -, hP⟩ := UnitPriceBounds.proof d c hd
  exact (hP n U H hU hH A hA).2.2.1 v h hh

/-! ## From sums in `[0, ∞]` to finite sums -/

theorem sum_le_of_tsum_le {ι : Type*} (S : Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {P : ℝ}
    (hP : 0 ≤ P) (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal P) : ∑ i ∈ S, f i ≤ P := by
  refine (ENNReal.ofReal_le_ofReal_iff hP).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hf i]
  exact (ENNReal.sum_le_tsum S).trans h

theorem mass_sum_le (S : Finset (Fin d → ℤ)) {f : (Fin d → ℤ) → ℝ} (hf : ∀ i, 0 ≤ f i)
    {t P : ℝ} (ht : 0 < t) (hP : 0 ≤ P)
    (h : ENNReal.ofReal t⁻¹ * ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal P) :
    t⁻¹ * ∑ i ∈ S, f i ≤ P := by
  have hti : 0 ≤ t⁻¹ := (inv_pos.2 ht).le
  rw [Finset.mul_sum]
  refine sum_le_of_tsum_le S (fun i => mul_nonneg hti (hf i)) hP ?_
  simpa only [ENNReal.ofReal_mul hti, ENNReal.tsum_mul_left] using h

/-! ## The mass of a transferred voltage -/

/-- The mass of `v' - p · x` in the receiving sample: where `χ ≠ 1` the masses agree. -/
theorem mass_cutVolt_le {D N : Set (Fin d → ℤ)} {b : ℝ} {χ s : Vec d → ℝ}
    (h : IsCellCut D N b χ) {m m' v y : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x)
    (hm' : ∀ x, 0 ≤ m' x) (heq : ∀ z ∉ D, ∀ q, m' (z, q) = m (z, q)) (p : Vec d)
    (S : Finset (Fin d → ℤ)) {t P : ℝ} (ht : 0 < t)
    (h1 : t⁻¹ * ∑ z ∈ S, faceSum z (fun x => m x * (v x - vecDot p x.point) ^ 2) ≤ P)
    (h2 : t⁻¹ * ∑ z ∈ S, faceSum z (fun x =>
      m' x * (χ x.point * (s x.point - vecDot p x.point)) ^ 2) ≤ P)
    (h3 : t⁻¹ * ∑ z ∈ S, faceSum z (fun x => m' x * y x ^ 2) ≤ P) :
    t⁻¹ * ∑ z ∈ S, faceSum z (fun x => m' x * (cutVolt χ s v y x - vecDot p x.point) ^ 2) ≤
      9 * P := by
  have hti : 0 ≤ t⁻¹ := (inv_pos.2 ht).le
  have key : ∑ z ∈ S, faceSum z (fun x => m' x * (cutVolt χ s v y x - vecDot p x.point) ^ 2) ≤
      3 * (∑ z ∈ S, faceSum z (fun x => m x * (v x - vecDot p x.point) ^ 2) +
        ∑ z ∈ S, faceSum z (fun x =>
          m' x * (χ x.point * (s x.point - vecDot p x.point)) ^ 2) +
        ∑ z ∈ S, faceSum z (fun x => m' x * y x ^ 2)) := by
    simp only [faceSum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun q _ => ?_
    set x : Contact d n := (z, q) with hx
    have hsplit : cutVolt χ s v y x - vecDot p x.point =
        (1 - χ x.point) * (v x - vecDot p x.point) +
          χ x.point * (s x.point - vecDot p x.point) + y x := by
      simp only [cutVolt]; ring
    have hfirst : m' x * ((1 - χ x.point) * (v x - vecDot p x.point)) ^ 2 ≤
        m x * (v x - vecDot p x.point) ^ 2 := by
      by_cases hz : z ∈ D
      · rw [h.eq_one z hz _ (Transfer.face_point z q), sub_self, zero_mul, zero_pow two_ne_zero,
          mul_zero]
        exact mul_nonneg (hm _) (sq_nonneg _)
      · rw [show m' x = m x from heq z hz q, mul_pow]
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ?_) (hm _)
        exact pow_le_one₀ (by linarith [h.le_one x.point]) (by linarith [h.nonneg x.point])
    have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    rw [hsplit]
    refine (mul_le_mul_of_nonneg_left (h3sq _ _ _) (hm' x)).trans ?_
    linarith
  refine (mul_le_mul_of_nonneg_left key hti).trans ?_
  linarith

/-! ## The corrections -/

/-- A correction with price at most `P`, on the finitely many cells `N`. -/
theorem correction_sums {U t P : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ}
    {a c : (Fin d → ℤ) → Vec d} {N : Finset (Fin d → ℤ)} {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (hc : IsSlopeCorrection U t P A m a c N y h)
    (hA : ∀ z, IsNetwork (A z)) (hI : ∀ z, IsIrreducible (A z)) (hm : ∀ x, 0 ≤ m x)
    (ht : 0 < t) (hP : 0 ≤ P) :
    (∀ z, IsZeroTotal (flatCurrent (c z) + h z : Terminal d n → ℝ)) ∧
      (∀ z, 0 ≤ unitPrice U (A z) (cellFlatVolt (a z) + cellVolt y z) (flatCurrent (c z) + h z)) ∧
      ∑ z ∈ N, unitPrice U (A z) (cellFlatVolt (a z) + cellVolt y z) (flatCurrent (c z) + h z) ≤
        P ∧
      t⁻¹ * ∑ z ∈ N, faceSum z (fun x => m x * y x ^ 2) ≤ P := by
  have h0 : ∀ z, IsZeroTotal (flatCurrent (c z) + h z : Terminal d n → ℝ) := fun z => by
    have h1 : IsZeroTotal (flatCurrent (c z) : Terminal d n → ℝ) := WalkW10.sum_flatCurrent _
    have h2 := hc.isCorrection.isCurrentField.1 z
    unfold IsZeroTotal at h1 h2 ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
  have hQ := fun z => unitPrice_nonneg (hA z) (hI z) U (cellFlatVolt (a z) + cellVolt y z) (h0 z)
  refine ⟨h0, hQ, sum_le_of_tsum_le N hQ hP hc.price_le, ?_⟩
  exact mass_sum_le N (fun z => Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _))
    ht hP hc.mass_le

/-- `Σ_C ⟨h_C, v⟩ = 0` for currents that are compatible and have finite support. -/
theorem sum_current_dot_eq_zero {N : Finset (Fin d → ℤ)} {y : Contact d n → ℝ}
    {h : (Fin d → ℤ) → Terminal d n → ℝ} (hc : IsCorrection N y h) (v : Contact d n → ℝ) :
    ∑ z ∈ N, h z ⬝ᵥ cellVolt v z = 0 := by
  have h1 := AdjointObservation.hasSum_glueSum_mul (s := N)
    (fun z hz => hc.current_eq_zero z hz) v
  simp only [hc.isCurrentField.2, zero_mul] at h1
  exact h1.unique hasSum_zero

theorem sum_dual_le (hd : 1 ≤ d) {U c t : ℝ} (hU : 1 ≤ U) (N : Finset (Fin d → ℤ))
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    (hA : ∀ z, IsRegularCellMap U c (H z) (A z))
    (hH : ∀ z, 1 ≤ H z) (v l k : (Fin d → ℤ) → Terminal d n → ℝ) (hk : ∀ z, IsZeroTotal (k z))
    (hQ : ∀ z, 0 ≤ unitPrice U (A z) (l z) (k z)) {E Q : ℝ}
    (hE : ∑ z ∈ N, energy (A z) (v z) ≤ E) (hQs : ∑ z ∈ N, unitPrice U (A z) (l z) (k z) ≤ Q)
    (hP : t = 2 * E * Q) :
    |∑ z ∈ N, ((A z *ᵥ v z) ⬝ᵥ l z + (√U)⁻¹ * (k z ⬝ᵥ v z))| ≤ √t := by
  have e0 : ∀ z, 0 ≤ energy (A z) (v z) := fun z => (hA z).isNetwork.energy_nonneg _
  refine (EllChange.abs_sum_le_sqrt N (a := fun z => 2 * energy (A z) (v z))
    (b := fun z => unitPrice U (A z) (l z) (k z)) (fun z _ => mul_nonneg zero_le_two (e0 z))
    (fun z _ => hQ z) fun z _ => EllChange.abs_dual_le hd hU (hH z) (hA z) _ _ (hk z)).trans ?_
  refine Real.sqrt_le_sqrt ?_
  rw [hP, ← Finset.mul_sum]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hE zero_le_two) hQs
    (Finset.sum_nonneg fun z _ => hQ z)
    (mul_nonneg zero_le_two ((Finset.sum_nonneg fun z _ => e0 z).trans hE))

theorem sum_sqrt_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {P Q : ℝ} (hP : ∑ i ∈ s, a i ≤ P) (hQ : ∑ i ∈ s, b i ≤ Q) :
    ∑ i ∈ s, √(a i * b i) ≤ √(P * Q) := by
  have h := Real.sum_sqrt_mul_sqrt_le s (f := a) (g := b) ha hb
  simp only [← Real.sqrt_mul (ha _)] at h
  refine h.trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => ha i)]
  exact Real.sqrt_le_sqrt (mul_le_mul hP hQ (Finset.sum_nonneg fun i _ => hb i)
    ((Finset.sum_nonneg fun i _ => ha i).trans hP))

/-! ## The skew terms -/

/-- Step 6 (E): the two skew terms together are small. The number `cI` is the constant of the
oscillation bound of the interpolation. -/
theorem abs_skew_le {U cI η P₁ P₂ : ℝ} (hU : 0 ≤ U) (hcI : 0 ≤ cI) (hη : 0 ≤ η)
    {A₁ A₂ : (Fin d → ℤ) → CellMap d n} (hA₁ : ∀ z, IsNetwork (A₁ z))
    (hA₂ : ∀ z, IsNetwork (A₂ z)) {K : Mat d} (hK : IsSkewMat K) (N : Finset (Fin d → ℤ))
    {D : Set (Fin d → ℤ)} {b : ℝ} {χ su sw : Vec d → ℝ} (hχ : IsCellCut D N b χ)
    (hsu : ContDiff ℝ ∞ su) (hsw : ContDiff ℝ ∞ sw) (u w : Contact d n → ℝ)
    (ρu ρw : (Fin d → ℤ) → ℝ) (hρu : ∀ z, 0 ≤ ρu z) (hρw : ∀ z, 0 ≤ ρw z)
    (hρuP : ∑ z ∈ N.biUnion (latticeBox 1), ρu z ^ 2 ≤ P₁)
    (hρwP : ∑ z ∈ N.biUnion (latticeBox 1), ρw z ^ 2 ≤ P₂)
    (hou : ∀ z, (∀ y, y - intVec z ∈ closedCell d →
        vecNormSq (K *ᵥ (cutGrad χ su u y - cutSlope χ su u z)) ≤ ρu z ^ 2) ∧
      ∀ z' ∈ latticeBox 1 z, vecNormSq (K *ᵥ (cutSlope χ su u z - cutSlope χ su u z')) ≤ ρu z ^ 2)
    (how : ∀ z, (∀ y, y - intVec z ∈ closedCell d →
        vecNormSq (K *ᵥ (cutGrad χ sw w y - cutSlope χ sw w z)) ≤ ρw z ^ 2) ∧
      ∀ z' ∈ latticeBox 1 z, vecNormSq (K *ᵥ (cutSlope χ sw w z - cutSlope χ sw w z')) ≤ ρw z ^ 2)
    (hIu : ∀ z ∈ N.biUnion (latticeBox 1), ∃ c : ℝ,
      (∀ y ∈ cellBox z, |interp u y - c| ≤
        cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u)) ∧
      (∀ y ∈ cellBox z, ∀ y' ∈ cellBox z, |interp u y - interp u y'| ≤
        cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u) * eucDist y y') ∧
      √(areaNormSq fun a => cellVolt u z a - c) ≤
        cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u))
    (hIw : ∀ z ∈ N.biUnion (latticeBox 1), ∃ c : ℝ,
      (∀ y ∈ cellBox z, |interp w y - c| ≤
        cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₁ z' w)) ∧
      (∀ y ∈ cellBox z, ∀ y' ∈ cellBox z, |interp w y - interp w y'| ≤
        cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₁ z' w) * eucDist y y') ∧
      √(areaNormSq fun a => cellVolt w z a - c) ≤
        cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A₁ z' w))
    (hEu : ∑ z ∈ N.biUnion (latticeBox 3), cellE A₂ z u ≤ P₁)
    (hEw : ∑ z ∈ N.biUnion (latticeBox 3), cellE A₁ z w ≤ P₂) :
    |∑ z ∈ N, ((K *ᵥ cutSlope χ su u z) ⬝ᵥ gmom w z +
        (K *ᵥ cutSlope χ sw w z) ⬝ᵥ gmom u z)| ≤
      6 * d * 5 ^ d * cI * η * √U * √(P₁ * P₂) := by
  set M := N.biUnion (latticeBox 1) with hM
  set B := N.biUnion (latticeBox 3) with hB
  set pu := interp (trunc B u) with hpu
  set pw := interp (trunc B w) with hpw
  obtain ⟨⟨Cu, hCu⟩, hcu⟩ := lipschitz_interp_trunc B u
  obtain ⟨⟨Cw, hCw⟩, hcw⟩ := lipschitz_interp_trunc B w
  rw [← hpu] at hCu hcu
  rw [← hpw] at hCw hcw
  -- the cutoff vanishes off the cells of `N`
  have hχ0 : ∀ y, (∀ z ∈ N, y ∉ cellBox z) → χ y = 0 := by
    intro y hy
    obtain ⟨z, hz⟩ := exists_mem_closedCell y
    have hzN : z ∉ N := fun h => hy z h (mem_cellBox.2 hz)
    exact hχ.eq_zero z (by simpa using hzN) y hz
  have hχc : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (K := ⋃ z ∈ N, cellBox z)
      (N.isCompact_biUnion fun z _ => isCompact_cellBox z) fun y hy => ?_
    by_contra h
    exact hy (hχ0 y fun z hz hm => h (Set.mem_iUnion₂.2 ⟨z, hz, hm⟩))
  have hslope : ∀ (s : Vec d → ℝ) (v : Contact d n → ℝ), ∀ z ∉ N,
      K *ᵥ cutSlope χ s v z = 0 := by
    intro s v z hz
    have h0 := hχ.eq_zero z (by simpa using hz) _ (sub_self_mem_closedCell z)
    rw [cutSlope, h0, vecGrad_eq_zero hχ.nonneg h0, zero_smul, smul_zero, add_zero, mulVec_zero]
  have hcomp : ∀ (x : Vec d) (ρ : ℝ), 0 ≤ ρ → vecNormSq x ≤ ρ ^ 2 → ∀ i, |x i| ≤ ρ := by
    intro x ρ hρ h i
    refine abs_le_of_sq_le_sq (le_trans ?_ h) hρ
    rw [vecNormSq, vecDot, sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hNB : ∀ z ∈ N, latticeBox 2 z ⊆ B := fun z hz c hc =>
    Finset.mem_biUnion.2 ⟨z, hz, latticeBox_mono (by omega) z hc⟩
  have hMB : ∀ z ∈ M, latticeBox 2 z ⊆ B := by
    intro z hz c hc
    obtain ⟨z₀, hz₀, h1⟩ := Finset.mem_biUnion.1 hz
    refine Finset.mem_biUnion.2 ⟨z₀, hz₀, mem_latticeBox.2 fun i => ?_⟩
    have a := mem_latticeBox.1 h1 i
    have b := mem_latticeBox.1 hc i
    push_cast at a b ⊢
    omega
  -- one side
  have side : ∀ (s : Vec d → ℝ), ContDiff ℝ ∞ s → ∀ (v v' : Contact d n → ℝ)
      (A : (Fin d → ℤ) → CellMap d n), (∀ z, IsNetwork (A z)) → ∀ (ρ : (Fin d → ℤ) → ℝ),
      (∀ z, 0 ≤ ρ z) → ∀ P P' : ℝ, ∑ z ∈ M, ρ z ^ 2 ≤ P →
      (∀ z, (∀ y, y - intVec z ∈ closedCell d →
          vecNormSq (K *ᵥ (cutGrad χ s v y - cutSlope χ s v z)) ≤ ρ z ^ 2) ∧
        ∀ z' ∈ latticeBox 1 z, vecNormSq (K *ᵥ (cutSlope χ s v z - cutSlope χ s v z')) ≤ ρ z ^ 2) →
      (∀ z ∈ M, ∃ c : ℝ,
        (∀ y ∈ cellBox z, |interp v' y - c| ≤
          cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v')) ∧
        (∀ y ∈ cellBox z, ∀ y' ∈ cellBox z, |interp v' y - interp v' y'| ≤
          cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v') * eucDist y y') ∧
        √(areaNormSq fun a => cellVolt v' z a - c) ≤
          cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v')) →
      ∑ z ∈ B, cellE A z v' ≤ P' → ∀ ps : Vec d → ℝ, Continuous ps →
      (∀ z ∈ N, ∀ y ∈ cellBox z, ps y = interp v y) →
      let κ : Vec d → Vec d := fun y => K *ᵥ (χ y • vecGrad s y + (s y - ps y) • vecGrad χ y)
      (∀ i, Integrable fun y => κ y i) ∧
        |∑ z ∈ N, (K *ᵥ cutSlope χ s v z) ⬝ᵥ gmom v' z -
            ∫ y, dotGrad (κ y) (interp (trunc B v')) y| ≤
          3 * d * 5 ^ d * cI * η * √U * √(P * P') := by
    intro s hs v v' A hA ρ hρ P P' hρP ho hI hE ps hps hpsv κ
    have hcont : ∀ i, Continuous fun y => κ y i := by
      intro i
      have h1 : Continuous fun y => vecGrad s y := continuous_pi fun j =>
        (hs.continuous_fderiv (by simp)).clm_apply continuous_const
      have h2 : Continuous fun y => vecGrad χ y := continuous_pi fun j =>
        (hχ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
      have h3 : Continuous κ :=
        (continuous_const (y := K)).matrix_mulVec
          ((hχ.contDiff.continuous.smul h1).add ((hs.continuous.sub hps).smul h2))
      exact (continuous_apply i).comp h3
    have hκ0 : ∀ y, (∀ z ∈ N, y ∉ cellBox z) → κ y = 0 := by
      intro y hy
      have h0 := hχ0 y hy
      simp only [κ]
      rw [h0, vecGrad_eq_zero hχ.nonneg h0, zero_smul, smul_zero, add_zero, mulVec_zero]
    have hκi : ∀ i, Integrable fun y => κ y i := by
      intro i
      refine (hcont i).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (K := ⋃ z ∈ N, cellBox z)
        (N.isCompact_biUnion fun z _ => isCompact_cellBox z) fun y hy => ?_
      by_contra h
      refine hy ?_
      change κ y i = 0
      rw [hκ0 y fun z hz hm => h (Set.mem_iUnion₂.2 ⟨z, hz, hm⟩), Pi.zero_apply]
    refine ⟨hκi, ?_⟩
    set e : (Fin d → ℤ) → ℝ := fun z => cI * η * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v')
      with he
    have he0 : ∀ z, 0 ≤ e z := fun z => mul_nonneg (mul_nonneg hcI hη) (Real.sqrt_nonneg _)
    have key := abs_sum_gmom_sub_integral_le N v' (fun z => K *ᵥ cutSlope χ s v z) κ ρ e
      (hslope s v) hκi hκ0 hρ he0
      (fun z hz y hy i => by
        have h := (ho z).1 y (mem_cellBox.1 hy)
        have e1 : (K *ᵥ cutSlope χ s v z) i - κ y i =
            -((K *ᵥ (cutGrad χ s v y - cutSlope χ s v z)) i) := by
          have e2 : κ y = K *ᵥ cutGrad χ s v y := by
            simp only [κ, cutGrad, hpsv z hz y hy]
          rw [e2, mulVec_sub, Pi.sub_apply]; ring
        rw [e1, abs_neg]
        exact hcomp _ _ (hρ z) h i)
      (fun z i => by
        have hmem : z + Pi.single i 1 ∈ latticeBox 1 z := mem_latticeBox.2 fun j => by
          rw [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega
        have h := (ho z).2 _ hmem
        rw [← Pi.sub_apply, ← mulVec_sub]
        exact hcomp _ _ (hρ z) h i)
      hI
    refine key.trans ?_
    have hE0 : ∀ z, 0 ≤ cellE A z v' := fun z => (hA z).energy_nonneg _
    have hsum : ∑ z ∈ M, e z ^ 2 ≤ (cI * η) ^ 2 * U * (5 ^ d * P') := by
      have e1 : ∀ z, e z ^ 2 = (cI * η) ^ 2 * U * ∑ z' ∈ latticeBox 2 z, cellE A z' v' := by
        intro z
        simp only [he]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hU (Finset.sum_nonneg fun z' _ => hE0 z'))]
        ring
      rw [Finset.sum_congr rfl fun z _ => e1 z, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hU)
      have h := sum_sum_latticeBox_le M B 2 hMB hE0
      have h5 : ((2 * ((2 : ℕ) : ℝ) + 1) : ℝ) = 5 := by norm_num
      rw [h5] at h
      exact h.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    have hCS : ∑ z ∈ M, ρ z * e z ≤ 5 ^ d * cI * η * √U * √(P * P') := by
      have hP0 : 0 ≤ P := (Finset.sum_nonneg fun z _ => sq_nonneg _).trans hρP
      have hP'0 : 0 ≤ P' := (Finset.sum_nonneg fun z _ => hE0 z).trans hE
      have h := Real.sum_mul_le_sqrt_mul_sqrt M ρ e
      refine h.trans ?_
      have h5 : (1 : ℝ) ≤ 5 ^ d := one_le_pow₀ (by norm_num)
      have h1 : √(∑ z ∈ M, e z ^ 2) ≤ 5 ^ d * (cI * η) * √U * √P' := by
        refine (Real.sqrt_le_sqrt hsum).trans ?_
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hU), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (mul_nonneg hcI hη), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 5 ^ d)]
        have h6 : √((5 : ℝ) ^ d) ≤ 5 ^ d :=
          (Real.sqrt_le_left (by positivity)).2 (le_self_pow₀ h5 two_ne_zero)
        have h7 : 0 ≤ cI * η * √U := mul_nonneg (mul_nonneg hcI hη) (Real.sqrt_nonneg _)
        calc cI * η * √U * (√(5 ^ d) * √P') ≤ cI * η * √U * (5 ^ d * √P') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)) h7
          _ = 5 ^ d * (cI * η) * √U * √P' := by ring
      refine (mul_le_mul (Real.sqrt_le_sqrt hρP) h1 (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [Real.sqrt_mul hP0]
      ring
    refine (mul_le_mul_of_nonneg_left hCS (by positivity)).trans_eq ?_
    ring
  have hsame : ∀ v : Contact d n → ℝ, ∀ z ∈ N, ∀ y ∈ cellBox z,
      interp (trunc B v) y = interp v y := by
    intro v z hz y hy
    refine interp_eq_of_eqOn (z := z) (fun c hc => ?_) hy
    exact ite_eq_left (hNB z hz hc)
  obtain ⟨iu, su1⟩ := side su hsu u w A₁ hA₁ ρu hρu P₁ P₂ hρuP hou hIw hEw pu hCu.continuous
    (hsame u)
  obtain ⟨iw, sw1⟩ := side sw hsw w u A₂ hA₂ ρw hρw P₂ P₁ hρwP how hIu hEu pw hCw.continuous
    (hsame w)
  have hzero := integral_skew_cancel hK hχ.contDiff hχc hsu hsw hCu hCw hcu hcw
  rw [integral_add (integrable_dotGrad iu hCw) (integrable_dotGrad iw hCu)] at hzero
  rw [← hpw] at su1
  rw [← hpu] at sw1
  rw [mul_comm P₂] at sw1
  rw [Finset.sum_add_distrib]
  have h1 := abs_le.1 su1
  have h2 := abs_le.1 sw1
  have e : 6 * d * 5 ^ d * cI * η * √U * √(P₁ * P₂) =
      3 * d * 5 ^ d * cI * η * √U * √(P₁ * P₂) + 3 * d * 5 ^ d * cI * η * √U * √(P₁ * P₂) := by
    ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end H12

open H12 HDHC.Interp

theorem TransferPair.proof : TransferPair.Stmt := by
  intro d c₁ hd hc₁
  obtain ⟨_, -, -, -, hI⟩ := InterpolationBounds.proof_of AreaOscillation.proof d hd
  obtain ⟨cI, hcI, hI⟩ := hI c₁ hc₁
  set c : ℝ := max (24 * c₁ ^ 2 + 6 * d * 5 ^ d * cI) (max (2 * c₁ + 2) cI) with hcdef
  have hcI0 : 0 ≤ cI := zero_le_one.trans hcI
  have hskewC : 0 ≤ 6 * (d : ℝ) * 5 ^ d * cI := mul_nonneg (by positivity) hcI0
  have hca : 24 * c₁ ^ 2 + 6 * d * 5 ^ d * cI ≤ c := le_max_left _ _
  have hcb : 2 * c₁ + 2 ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcc : cI ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hc₁2 : 1 ≤ c₁ ^ 2 := one_le_pow₀ hc₁
  have hc24 : 24 ≤ c := by linarith
  refine ⟨c, by linarith, ?_⟩
  intro n U κ₀ t η P₁ P₂ A₁ A₂ H₁ H₂ m₁ m₂ K p hA₁ hA₂ hm₁ hm₂ hK ht hη hP₁ hP₂ D N hD hH χ hχ
    u w y y' su sw h h' hsu hsw hcu hcw hEu hMu hEw hMw u' w'
  have hη0 : 0 ≤ η := zero_le_one.trans hη
  have hU1 := hA₁.one_le_U
  have hU : 0 ≤ U := zero_le_one.trans hU1
  have hsU : 0 < √U := Real.sqrt_pos.2 (zero_lt_one.trans_le hU1)
  have hb0 : 0 ≤ η / √U := div_nonneg hη0 hsU.le
  have hbU : η / √U * √U = η := div_mul_cancel₀ η hsU.ne'
  have hbU2 : (η / √U) ^ 2 * U = η ^ 2 := by
    rw [div_pow, Real.sq_sqrt hU]
    exact div_mul_cancel₀ _ (zero_lt_one.trans_le hU1).ne'
  have m0₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (hm₁ x)
  have m0₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (hm₂ x)
  set B := N.biUnion (latticeBox 3) with hB
  have hNB : N ⊆ B := fun z hz => Finset.mem_biUnion.2 ⟨z, hz, self_mem_latticeBox 3 z⟩
  have hn₁ : ∀ z, IsNetwork (A₁ z) := fun z => (hA₁.regular z).isNetwork
  have hn₂ : ∀ z, IsNetwork (A₂ z) := fun z => (hA₂.regular z).isNetwork
  have hi₁ : ∀ z, IsIrreducible (A₁ z) := fun z => (hA₁.regular z).isIrreducible
  have hi₂ : ∀ z, IsIrreducible (A₂ z) := fun z => (hA₂.regular z).isIrreducible
  have e₁ : ∀ z, 0 ≤ cellE A₁ z w := fun z => (hn₁ z).energy_nonneg _
  have e₂ : ∀ z, 0 ≤ cellE A₂ z u := fun z => (hn₂ z).energy_nonneg _
  -- the constant of the cell bounds on `N`
  set M : ℝ := c₁ * η ^ c₁ with hMdef
  have hηc : 1 ≤ η ^ c₁ := Real.one_le_rpow hη (by linarith)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hc₁ hηc
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hcM : c₁ ≤ M := le_mul_of_one_le_right (by linarith) hηc
  have hbounds : ∀ (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
      IsNetworkField U c₁ κ₀ A H → ∀ z, H z ≤ η → HasCellBounds U c₁ M (A z) := by
    intro A H hA z hz
    refine (hA.regular z).bounds.mono (hA.regular z).isNetwork hU le_rfl ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans (hA.one_le_H z)) hz
      (by linarith)) (by linarith)
  have hHN : ∀ z ∈ N, H₁ z ≤ η ∧ H₂ z ≤ η := fun z hz => hH z (hNB hz)
  -- the oscillation and the masses of the smoothings
  obtain ⟨ρu, hρu, hρuP, hou⟩ := hsu.oscillation
  obtain ⟨ρw, hρw, hρwP, how⟩ := hsw.oscillation
  have sρu : ∀ S : Finset (Fin d → ℤ), ∑ z ∈ S, ρu z ^ 2 ≤ P₁ := fun S =>
    sum_le_of_tsum_le S (fun z => sq_nonneg _) hP₁ hρuP
  have sρw : ∀ S : Finset (Fin d → ℤ), ∑ z ∈ S, ρw z ^ 2 ≤ P₂ := fun S =>
    sum_le_of_tsum_le S (fun z => sq_nonneg _) hP₂ hρwP
  have msu := mass_sum_le N (fun z => Finset.sum_nonneg fun _ _ => mul_nonneg (m0₁ _)
    (sq_nonneg _)) ht hP₁ hsu.mass_le
  have msw := mass_sum_le N (fun z => Finset.sum_nonneg fun _ _ => mul_nonneg (m0₂ _)
    (sq_nonneg _)) ht hP₂ hsw.mass_le
  -- the corrections
  have hn₁T : ∀ z, IsNetwork (A₁ z)ᵀ := fun z => (hn₁ z).transpose
  have hi₁T : ∀ z, IsIrreducible (A₁ z)ᵀ := fun z => (hi₁ z).transpose
  obtain ⟨zu, qu, squ, myu⟩ := correction_sums hcu hn₁T hi₁T m0₁ ht hP₁
  obtain ⟨zw, qw, sqw, myw⟩ := correction_sums hcw hn₂ hi₂ m0₂ ht hP₂
  have hsub : ∀ S : Finset (Fin d → ℤ), S = N → (S : Set (Fin d → ℤ)) = N := fun S h => by rw [h]
  refine ⟨fun z hz => ⟨cellVolt_cutVolt_off hχ hcu.isCorrection (by simpa using hz),
    cellVolt_cutVolt_off hχ hcw.isCorrection (by simpa using hz)⟩, ?_, ?_, ?_, ?_⟩
  -- the energy of `u'`
  · have hcell : ∀ z ∈ N, cellE A₁ z u' ≤
        4 * (cellE A₂ z u + (c₁ + M * (1 + M) * η ^ 2) * cellE A₂ z u +
          unitPrice U (A₁ z)ᵀ (cellFlatVolt (cutSlope χ su u z) + cellVolt y z)
            (flatCurrent (-(K *ᵥ cutSlope χ su u z)) + h z) + M * ρu z ^ 2) := by
      intro z hz
      rw [cellE, show cellVolt u' z = _ from cellVolt_cutVolt χ su u y z]
      refine energy_cell_le (hn₁ z) (hi₁ z) (hbounds A₁ H₁ hA₁ z (hHN z hz).1) (hn₂ z)
        (by linarith) hM hb0 hbU2 (hχ.nonneg _) (hχ.le_one _) (hasLipBound_ell hχ z)
        (abs_ell_le hχ z) (ell_cases hχ hD z) ?_ (hρu z) (hou z).1
      rw [← energy_transpose]
      exact energy_le_unitPrice hd hU1 (hA₁.one_le_H z) (hA₁.regular z).transpose _ (zu z)
    refine (Finset.sum_le_sum hcell).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hE : ∑ z ∈ N, cellE A₂ z u ≤ P₁ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hNB fun z _ _ => e₂ z).trans hEu
    have h1 : 1 ≤ η ^ 2 := one_le_pow₀ hη
    have hMη : 1 ≤ M ^ 2 * η ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) h1
    have hM2 : M ≤ M ^ 2 * η ^ 2 :=
      (le_self_pow₀ hM two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg _) h1)
    have hk0 : 0 ≤ c₁ + M * (1 + M) * η ^ 2 := by
      have : 0 ≤ M * (1 + M) * η ^ 2 := mul_nonneg (mul_nonneg hM0 (by linarith)) (sq_nonneg _)
      linarith
    have hk : c₁ + M * (1 + M) * η ^ 2 ≤ 3 * (M ^ 2 * η ^ 2) := by
      have h2 : M * (1 + M) * η ^ 2 ≤ 2 * (M ^ 2 * η ^ 2) := by
        have : M * (1 + M) ≤ 2 * M ^ 2 := by nlinarith
        exact (mul_le_mul_of_nonneg_right this (sq_nonneg _)).trans_eq (by ring)
      linarith
    have hfin : 4 * (6 * (M ^ 2 * η ^ 2)) * P₁ ≤ c * η ^ c * P₁ := by
      refine mul_le_mul_of_nonneg_right ?_ hP₁
      have e : M ^ 2 * η ^ 2 = c₁ ^ 2 * η ^ (2 * c₁ + 2) := by
        rw [hMdef, mul_pow, Real.rpow_add (zero_lt_one.trans_le hη), Real.rpow_two,
          mul_comm 2 c₁, Real.rpow_mul hη0, Real.rpow_two]
        ring
      rw [e]
      calc 4 * (6 * (c₁ ^ 2 * η ^ (2 * c₁ + 2))) = 24 * c₁ ^ 2 * η ^ (2 * c₁ + 2) := by ring
        _ ≤ c * η ^ c := mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hη hcb)
            (Real.rpow_nonneg hη0 _) (by linarith)
    refine le_trans ?_ hfin
    have t1 := mul_le_mul hk hE (Finset.sum_nonneg fun z _ => e₂ z) (by positivity)
    have t2 := mul_le_mul_of_nonneg_left (sρu N) hM0
    have t3 := mul_le_mul_of_nonneg_right hMη hP₁
    have t4 := mul_le_mul_of_nonneg_right hM2 hP₁
    linarith
  -- the mass of `u'`
  · have h9 := mass_cutVolt_le (s := su) (y := y) hχ m0₂ m0₁ (fun z hz q => (hD z hz).2 q) p N ht
      hMu msu myu
    refine h9.trans (mul_le_mul_of_nonneg_right ?_ hP₁)
    exact (show (9 : ℝ) ≤ c by linarith).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hη (by linarith)))
  -- the mass of `w'`
  · have hv0 : ∀ x : Vec d, vecDot (0 : Vec d) x = 0 := fun x => by simp [vecDot]
    have h9 := mass_cutVolt_le (s := sw) (y := y') (v := w) hχ m0₁ m0₂
      (fun z hz q => ((hD z hz).2 q).symm) 0 N ht (P := P₂)
      (by simp only [hv0, sub_zero]; exact hMw)
      (by simp only [faceSum, hv0, sub_zero] at msw ⊢; exact msw) myw
    simp only [hv0, sub_zero] at h9
    refine h9.trans (mul_le_mul_of_nonneg_right ?_ hP₂)
    exact (show (9 : ℝ) ≤ c by linarith).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hη (by linarith)))
  -- the cross term
  · set au := fun z => cutSlope χ su u z with hau
    set aw := fun z => cutSlope χ sw w z with haw
    set U₂ := fun z => cellVolt u z with hU₂
    set W₁ := fun z => cellVolt w z with hW₁
    set Fu : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellFlatVolt (au z) + cellVolt y z with hFu
    set Fw : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellFlatVolt (aw z) + cellVolt y' z
      with hFw
    set ku : (Fin d → ℤ) → Terminal d n → ℝ := fun z => flatCurrent (-(K *ᵥ au z)) + h z with hku
    set kw : (Fin d → ℤ) → Terminal d n → ℝ := fun z => flatCurrent (K *ᵥ aw z) + h' z with hkw
    set d₁ := fun z => ((A₁ z)ᵀ *ᵥ W₁ z) ⬝ᵥ Fu z + (√U)⁻¹ * (ku z ⬝ᵥ W₁ z) with hd₁
    set d₂ := fun z => (A₂ z *ᵥ U₂ z) ⬝ᵥ Fw z + (√U)⁻¹ * (kw z ⬝ᵥ U₂ z) with hd₂
    set X := fun z => (K *ᵥ au z) ⬝ᵥ gmom w z + (K *ᵥ aw z) ⬝ᵥ gmom u z with hX
    set Dc := fun z => (A₁ z *ᵥ cellVolt u' z) ⬝ᵥ cellVolt w z -
      (A₂ z *ᵥ cellVolt u z) ⬝ᵥ cellVolt w' z with hDc
    set R := √(P₁ * P₂) with hR
    have hR0 : 0 ≤ R := Real.sqrt_nonneg _
    have hEu' : ∑ z ∈ N, cellE A₂ z u ≤ P₁ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hNB fun z _ _ => e₂ z).trans hEu
    have hEw' : ∑ z ∈ N, cellE A₁ z w ≤ P₂ :=
      (Finset.sum_le_sum_of_subset_of_nonneg hNB fun z _ _ => e₁ z).trans hEw
    have hcell : ∀ z ∈ N, |Dc z - (d₁ z - d₂ z + (√U)⁻¹ * X z - (√U)⁻¹ * (h z ⬝ᵥ W₁ z) +
          (√U)⁻¹ * (h' z ⬝ᵥ U₂ z))| ≤
        3 * M ^ 2 * η * √(cellE A₂ z u * cellE A₁ z w) +
          √(2 * M) * √(ρu z ^ 2 * cellE A₁ z w) + √(2 * M) * √(cellE A₂ z u * ρw z ^ 2) := by
      intro z hz
      have eaff : (A₁ z *ᵥ Fu z) ⬝ᵥ W₁ z - (A₂ z *ᵥ U₂ z) ⬝ᵥ Fw z =
          d₁ z - d₂ z + (√U)⁻¹ * X z - (√U)⁻¹ * (h z ⬝ᵥ W₁ z) +
            (√U)⁻¹ * (h' z ⬝ᵥ U₂ z) := by
        have e := affine_cell_eq U (A₁ z) (A₂ z) (U₂ z) (W₁ z) (Fu z) (Fw z)
          (flatCurrent (K *ᵥ au z)) (flatCurrent (K *ᵥ aw z)) (h z) (h' z)
        have en : (flatCurrent (-(K *ᵥ au z)) : Terminal d n → ℝ) =
            -flatCurrent (K *ᵥ au z) := by
          funext a
          simp [flatCurrent, vecDot]
        rw [e]
        simp only [hd₁, hd₂, hku, hkw, hX, en, hW₁, hU₂, flatCurrent_dot_cellVolt]
      have key := abs_cross_cell_le (V := U₂ z) (W := W₁ z) (Fu := Fu z) (Fw := Fw z)
        (κu := χ (intVec z) * areaMean (cellVolt u z))
        (κw := χ (intVec z) * areaMean (cellVolt w z))
        (hn₁ z) (hi₁ z) (hbounds A₁ H₁ hA₁ z (hHN z hz).1) (hn₂ z) (hi₂ z)
        (hbounds A₂ H₂ hA₂ z (hHN z hz).2) hM hU hb0 hη0 hbU (hasLipBound_ell hχ z)
        (ell_cases hχ hD z) (hρu z) (hρw z) (hou z).1 (how z).1
      rw [eaff] at key
      have eD : Dc z = (A₁ z *ᵥ fun a => (1 - χ (intVec z)) * U₂ z a +
            ell χ z a * (U₂ z a - areaMean (U₂ z)) + Fu z a + cutError χ su u z a +
            χ (intVec z) * areaMean (cellVolt u z)) ⬝ᵥ W₁ z -
          (A₂ z *ᵥ U₂ z) ⬝ᵥ fun a => (1 - χ (intVec z)) * W₁ z a +
            ell χ z a * (W₁ z a - areaMean (W₁ z)) + Fw z a + cutError χ sw w z a +
            χ (intVec z) * areaMean (cellVolt w z) := by
        rw [hDc]
        simp only [u', w']
        rw [cellVolt_cutVolt χ su u y z, cellVolt_cutVolt χ sw w y' z]
      rw [eD]
      refine key.trans (le_of_eq ?_)
      have r1 : ρu z * √(2 * M * energy (A₁ z) (W₁ z)) =
          √(2 * M) * √(ρu z ^ 2 * cellE A₁ z w) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * M), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (hρu z)]
        simp only [hW₁, cellE]; ring
      have r2 : ρw z * √(2 * M * energy (A₂ z) (U₂ z)) =
          √(2 * M) * √(cellE A₂ z u * ρw z ^ 2) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * M), Real.sqrt_mul (e₂ z),
          Real.sqrt_sq (hρw z)]
        simp only [hU₂, cellE]; ring
      rw [r1, r2]
      rfl
    -- the sum of the cell errors
    have herr : |∑ z ∈ N, (Dc z - (d₁ z - d₂ z + (√U)⁻¹ * X z - (√U)⁻¹ * (h z ⬝ᵥ W₁ z) +
          (√U)⁻¹ * (h' z ⬝ᵥ U₂ z)))| ≤ (3 * M ^ 2 * η + 4 * M) * R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum]
      have a1 := sum_sqrt_le N e₂ e₁ hEu' hEw'
      have a2 := sum_sqrt_le N (fun z => sq_nonneg (ρu z)) e₁ (sρu N) hEw'
      have a3 := sum_sqrt_le N e₂ (fun z => sq_nonneg (ρw z)) hEu' (sρw N)
      have hs : √(2 * M) ≤ 2 * M :=
        (Real.sqrt_le_left (by positivity)).2 (le_self_pow₀ (by linarith) two_ne_zero)
      have t1 := mul_le_mul_of_nonneg_left a1
        (mul_nonneg (by positivity : 0 ≤ 3 * M ^ 2) hη0)
      have t2 := mul_le_mul hs a2 (Finset.sum_nonneg fun z _ => Real.sqrt_nonneg _)
        (by positivity)
      have t3 := mul_le_mul hs a3 (Finset.sum_nonneg fun z _ => Real.sqrt_nonneg _)
        (by positivity)
      rw [← hR] at t1 t2 t3
      linarith
    -- the dual terms
    have hroot : ∀ a b : ℝ, a * b = P₁ * P₂ → √(2 * a * b) ≤ 2 * R := by
      intro a b hab
      rw [mul_assoc, hab, Real.sqrt_mul zero_le_two, ← hR]
      exact mul_le_mul_of_nonneg_right
        ((Real.sqrt_le_left zero_le_two).2 (by norm_num)) hR0
    have hdual₁ : |∑ z ∈ N, d₁ z| ≤ 2 * R :=
      (sum_dual_le hd hU1 N (fun z => (hA₁.regular z).transpose) hA₁.one_le_H W₁ Fu ku zu qu
        (E := P₂) (Q := P₁) (by simp only [energy_transpose]; exact hEw') squ rfl).trans
        (hroot _ _ (mul_comm _ _))
    have hdual₂ : |∑ z ∈ N, d₂ z| ≤ 2 * R :=
      (sum_dual_le hd hU1 N hA₂.regular hA₂.one_le_H U₂ Fw kw zw qw (E := P₁) (Q := P₂)
        hEu' sqw rfl).trans (hroot _ _ rfl)
    -- the skew terms
    have hosc : ∀ (A : (Fin d → ℤ) → CellMap d n) (H : (Fin d → ℤ) → ℝ),
        IsNetworkField U c₁ κ₀ A H → (∀ z ∈ B, H z ≤ η) → ∀ v : Contact d n → ℝ,
        ∀ z ∈ N.biUnion (latticeBox 1), ∃ b : ℝ,
          (∀ x ∈ cellBox z, |interp v x - b| ≤
            cI * η ^ cI * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v)) ∧
          (∀ x ∈ cellBox z, ∀ x' ∈ cellBox z, |interp v x - interp v x'| ≤
            cI * η ^ cI * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v) * eucDist x x') ∧
          √(areaNormSq fun a => cellVolt v z a - b) ≤
            cI * η ^ cI * √(U * ∑ z' ∈ latticeBox 2 z, cellE A z' v) := by
      intro A H hA hHB v z hz
      obtain ⟨z₀, hz₀, hz1⟩ := Finset.mem_biUnion.1 hz
      have hW : WeightBound H 2 z η := by
        intro z' hz'
        refine hHB z' (Finset.mem_biUnion.2 ⟨z₀, hz₀, mem_latticeBox.2 fun i => ?_⟩)
        have a := mem_latticeBox.1 hz1 i
        have b := mem_latticeBox.1 hz' i
        push_cast at a b ⊢
        omega
      have h := hI n U κ₀ A H hA v z η hW
      dsimp only at h
      refine ⟨boxMean (latticeBox 2 z) v, fun x hx => (h.1 x (mem_cellBox.1 hx)).1,
        fun x hx x' hx' => (h.1 x (mem_cellBox.1 hx)).2 x' (mem_cellBox.1 hx'), h.2⟩
    have hskew : |∑ z ∈ N, X z| ≤ 6 * d * 5 ^ d * cI * η ^ cI * √U * R :=
      abs_skew_le hU hcI0 (Real.rpow_nonneg hη0 _) hn₁ hn₂ hK N hχ hsu.contDiff hsw.contDiff u w
        ρu ρw hρu hρw (sρu _) (sρw _) (fun z => (hou z).2) (fun z => (how z).2)
        (hosc A₂ H₂ hA₂ (fun z hz => (hH z hz).2) u)
        (hosc A₁ H₁ hA₁ (fun z hz => (hH z hz).1) w) hEu hEw
    have hskew' : |(√U)⁻¹ * ∑ z ∈ N, X z| ≤ 6 * d * 5 ^ d * cI * η ^ cI * R := by
      rw [abs_mul, abs_inv, abs_of_pos hsU, inv_mul_le_iff₀ hsU]
      exact hskew.trans_eq (by ring)
    -- the total
    have hsum : ∑ z ∈ N, Dc z =
        ∑ z ∈ N, (Dc z - (d₁ z - d₂ z + (√U)⁻¹ * X z - (√U)⁻¹ * (h z ⬝ᵥ W₁ z) +
          (√U)⁻¹ * (h' z ⬝ᵥ U₂ z))) +
        (∑ z ∈ N, d₁ z) - (∑ z ∈ N, d₂ z) + (√U)⁻¹ * ∑ z ∈ N, X z := by
      have z1 : ∑ z ∈ N, h z ⬝ᵥ W₁ z = 0 := sum_current_dot_eq_zero hcu.isCorrection w
      have z2 : ∑ z ∈ N, h' z ⬝ᵥ U₂ z = 0 := sum_current_dot_eq_zero hcw.isCorrection u
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, z1, z2]
      ring
    change |∑ z ∈ N, Dc z| ≤ c * η ^ c * R
    rw [hsum]
    have hfin : (3 * M ^ 2 * η + 4 * M) * R + 2 * R + 2 * R +
        6 * d * 5 ^ d * cI * η ^ cI * R ≤ c * η ^ c * R := by
      have hηe : 0 ≤ η ^ c := Real.rpow_nonneg hη0 _
      have h1 : M ^ 2 * η ≤ c₁ ^ 2 * η ^ c := by
        have e : M ^ 2 * η = c₁ ^ 2 * η ^ (2 * c₁ + 1) := by
          rw [hMdef, mul_pow, Real.rpow_add (zero_lt_one.trans_le hη), Real.rpow_one,
            mul_comm 2 c₁, Real.rpow_mul hη0, Real.rpow_two]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hη (by linarith)) (sq_nonneg _)
      have h2 : M ≤ M ^ 2 * η :=
        (le_self_pow₀ hM two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg _) hη)
      have h3 : 1 ≤ M ^ 2 * η := hM.trans h2
      have h4 : 6 * d * 5 ^ d * cI * η ^ cI ≤ 6 * d * 5 ^ d * cI * η ^ c :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hη hcc) hskewC
      have h5 : 3 * M ^ 2 * η + 4 * M + 4 ≤ 11 * (c₁ ^ 2 * η ^ c) := by linarith
      have h6 : 11 * (c₁ ^ 2 * η ^ c) + 6 * d * 5 ^ d * cI * η ^ c ≤ c * η ^ c := by
        have : 11 * c₁ ^ 2 + 6 * d * 5 ^ d * cI ≤ c := by linarith
        exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right this hηe)
      have h7 := mul_le_mul_of_nonneg_right
        (show 3 * M ^ 2 * η + 4 * M + 4 + 6 * d * 5 ^ d * cI * η ^ cI ≤ c * η ^ c by linarith) hR0
      linarith
    refine le_trans ?_ hfin
    refine (abs_add_le _ _).trans (add_le_add ?_ hskew')
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add herr hdual₁)) hdual₂)

end HDHC
