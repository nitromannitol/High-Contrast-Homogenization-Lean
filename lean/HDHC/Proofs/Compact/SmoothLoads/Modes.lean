module

public import HDHC.Proofs.Compact.LoadModes
public import HDHC.Proofs.Compact.SmoothLoads.Basis
public import HDHC.Proofs.Compact.SmoothLoads.Cutoff
public import HDHC.Proofs.Compact.SmoothLoads.Form
public import HDHC.Defs.Compact.SanityCarrier
public import HDHC.Defs.Cube.Sanity
public import HDHC.Defs.Network.Facts

/-!
# The corrections of the modes at one level

Helper of `SmoothLoads.Stmt` (node C2) and `LowerLevelLoads.Stmt` (node C3a): the local minimizers
(`LocalMinimizer.Stmt`) for the modes of the patches of a level, and the bound of their normalized
costs by the local minimum for the mode divided by a constant.
-/

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.LoadK6

variable {d n : ℕ} {S : Type*} [MeasurableSpace S]

omit [MeasurableSpace S] in
/-- On currents of total zero and irreducible networks, `loadCost` is the cost of the forms
`priceQ`. -/
theorem loadCost_eq_formCost (F : Level d n S) (x : Sample d S) {s : ℝ} (hs : 0 ≤ s)
    (hgood : ∀ z, IsGoodCell (F.field x z)) (b : Vec d → BlockVec d) (y : Contact d n → ℝ)
    (j : (Fin d → ℤ) → Terminal d n → ℝ) (hj : ∀ z, IsZeroTotal (j z)) :
    loadCost F x s b y j =
      formCost (fun z => priceQ F.U (F.field x z) fun _ => s * contactArea d n) b y j := by
  unfold loadCost formCost loadPrice
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun z => ?_
  have hz : IsZeroTotal (flatCurrent (b (intVec z)).2 + j z : Terminal d n → ℝ) := by
    have h1 : ∑ a, flatCurrent (n := n) (b (intVec z)).2 a = 0 :=
      isZeroTotal_flatCurrent (b (intVec z)).2
    have h2 : ∑ a, j z a = 0 := hj z
    simp [IsZeroTotal, Finset.sum_add_distrib, h1, h2]
  have harea : 0 ≤ areaNormSq (cellVolt y z) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (contactArea_pos d n).le (sq_nonneg _)
  have hmass : ∑ a, s * contactArea d n * cellVolt y z a ^ 2 = s * areaNormSq (cellVolt y z) := by
    rw [areaNormSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs, mul_assoc]
  have hX : cellPair b y j z ∈ zeroPairs d n :=
    ⟨isZeroTotal_flatCurrent _, hj z⟩
  rw [priceQ_apply (hgood z) hX, ← ENNReal.ofReal_mul hs]
  change _ = ENNReal.ofReal (unitPrice F.U (F.field x z)
    (cellFlatVolt (b (intVec z)).1 + cellVolt y z) (flatCurrent (b (intVec z)).2 + j z) +
    ∑ a, s * contactArea d n * cellVolt y z a ^ 2)
  rw [hmass, ENNReal.ofReal_add (unitPrice_nonneg_of_good (hgood z) hz) (mul_nonneg hs harea)]

omit [MeasurableSpace S] in
/-- For a correction on `Z` and a load that vanishes off `Z`, the cost of the forms is the cost on
the region. -/
theorem formCost_eq_regionCost (Z : Finset (Fin d → ℤ)) (F : Level d n S) (x : Sample d S)
    {s : ℝ} (hs : 0 ≤ s) (hgood : ∀ z, IsGoodCell (F.field x z)) (b : Vec d → BlockVec d)
    (y : Contact d n → ℝ) (j : (Fin d → ℤ) → Terminal d n → ℝ)
    (hc : IsCorrection (Z : Set (Fin d → ℤ)) y j) (hb : ∀ z ∉ Z, b (intVec z) = 0) :
    formCost (fun z => priceQ F.U (F.field x z) fun _ => s * contactArea d n) b y j =
      ENNReal.ofReal (regionCost Z F.U s (F.field x) (fun z => b (intVec z)) y j) := by
  set 𝒬 := fun z => priceQ F.U (F.field x z) fun _ : Terminal d n => s * contactArea d n with h𝒬
  have hX : ∀ z, cellPair b y j z ∈ zeroPairs d n := fun z =>
    ⟨isZeroTotal_flatCurrent _, hc.isCurrentField.1 z⟩
  have h0 : ∀ z, 0 ≤ 𝒬 z (cellPair b y j z) := fun z =>
    priceQ_nonneg (fun _ => mul_nonneg hs (contactArea_pos d n).le) (hX z)
  have hout : ∀ z ∉ Z, ENNReal.ofReal (𝒬 z (cellPair b y j z)) = 0 := by
    intro z hz
    have h1 := hc.volt_eq_zero z hz
    have h2 := hc.current_eq_zero z hz
    have h3 : cellPair b y j z = 0 := by
      rw [cellPair, hb z hz, h1, h2]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · funext a
        simp [cellFlatVolt, vecDot]
      · funext a
        simp [flatCurrent, vecDot]
    rw [h3, map_zero, ENNReal.ofReal_zero]
  unfold formCost regionCost
  rw [tsum_eq_sum hout, ← Finset.sum_coe_sort,
    ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
    rw [h𝒬]
    dsimp only
    rw [priceQ_apply (hgood z) (hX z)]
    change unitPrice F.U (F.field x z) (cellFlatVolt (b (intVec z)).1 + cellVolt y z)
      (flatCurrent (b (intVec z)).2 + j z) +
      ∑ a, s * contactArea d n * cellVolt y z a ^ 2 = _
    congr 1
    rw [areaNormSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs, mul_assoc]
  · intro z _
    have h1 := h0 z
    rw [h𝒬] at h1
    dsimp only at h1
    rw [priceQ_apply (hgood z) (hX z)] at h1
    refine h1.trans_eq ?_
    change unitPrice F.U (F.field x z) (cellFlatVolt (b (intVec z)).1 + cellVolt y z)
      (flatCurrent (b (intVec z)).2 + j z) +
      ∑ a, s * contactArea d n * cellVolt y z a ^ 2 = _
    congr 1
    rw [areaNormSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs, mul_assoc]

/-- Almost every cell of a level is an irreducible network. -/
theorem ae_isGoodCell {V : CellEnv d S} {c : ℝ} {F : Level d n S} (hF : IsLevel V c F) :
    ∀ᵐ x ∂V.law, ∀ z, IsGoodCell (F.field x z) := by
  have hU : 0 < √F.U := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hF.one_le)
  filter_upwards [hF.inClass] with x hx z
  have h1 := (hx z).isNetwork hU
  have h2 := (hx z).isIrreducible
  refine ⟨h1.smul (inv_nonneg.2 hU.le), fun f hf => h2 f ?_⟩
  unfold Level.field at hf
  rw [energy_smul] at hf
  exact (mul_eq_zero.1 hf).resolve_left (inv_ne_zero hU.ne')

omit [MeasurableSpace S] in
/-- The sum over all patches of the currents has total zero on each cell. -/
theorem isZeroTotal_sumCurrent {L : Mat d} {Γ : ℝ} (Y : LoadFamily d n S)
    (b : Vec d → BlockVec d) (x : Sample d S)
    (hc : ∀ k, IsCorrection (patchCells L Γ k) (Y.volt k b x) (Y.current k b x))
    (z : Fin d → ℤ) (F : Finset (Fin d → ℤ)) (hF : ∀ k, z ∈ patchCells L Γ k → k ∈ F) :
    IsZeroTotal (Y.sumCurrent b x z) := by
  have h1 : ∀ a, Y.sumCurrent b x z a = ∑ k ∈ F, Y.current k b x z a := fun a =>
    tsum_eq_sum fun k hk => congrFun ((hc k).current_eq_zero z fun h => hk (hF k h)) a
  change ∑ a, Y.sumCurrent b x z a = 0
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => (hc k).isCurrentField.1 z

omit [MeasurableSpace S] in
theorem level_radius_pos {F : Level d n S} {β e E K : ℝ} (hd : 1 ≤ d) (hK : 0 < K)
    (hU : 0 < F.U) (h : HasRadiusGE (F.L β e E K) 1) : 0 < F.radius β e E K := by
  have h0 : 0 ≤ F.radius β e E K := by
    have h1 : 0 ≤ opNorm F.M := norm_nonneg _
    unfold Level.radius
    positivity
  refine h0.lt_of_ne fun h1 => ?_
  have h2 := h (Pi.single ⟨0, hd⟩ 1)
  rw [Level.L, ← h1, zero_smul, zero_mulVec] at h2
  simp [vecNormSq, vecDot, Pi.single_apply] at h2
  linarith

theorem level_posDef_A {V : CellEnv d S} {c : ℝ} {F : Level d n S} (hF : IsLevel V c F) :
    F.A.PosDef := by
  have hM : F.M.PosDef :=
    hF.isMeanMatrix.posDef.smul (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos hF.one_le))
  refine (psdSqrt_posSemidef F.M).posDef_iff_isUnit.2 ?_
  have h : F.A * F.A = F.M := psdSqrt_mul_self hM.posSemidef
  exact isUnit_of_mul_isUnit_left (h ▸ hM.isUnit)


/-- The load of a mode vanishes at the centres of the cells outside `Cells(x_k + Γ L B)`. -/
theorem modeLoad_eq_zero {L : Mat d} (hL : L.PosDef) {Γ : ℝ} (hΓ : 1 ≤ Γ) (k : Fin d → ℤ)
    (e : Fin (2 * d) → BlockVec d) (ν : ModeIndex d) {z : Fin d → ℤ}
    (hz : z ∉ patchCells L Γ k) : modeLoad L k e ν (intVec z) = 0 := by
  have h1 : loadPlateau (patchCoord L k (intVec z)) = 0 := by
    by_contra hne
    refine hz (mem_patchCells_of_coord hL hΓ ?_)
    exact lt_trans (vecNormSq_lt_of_loadPlateau_ne_zero hne) (by norm_num)
  change (loadPlateau (patchCoord L k (intVec z)) * _) • e ν.2.2 = 0
  rw [h1, zero_mul, zero_smul]

/-- **The corrections of the modes** at a level: the properties that `GeneralLoads` asks for, and
the bound of the normalized cost of a mode by the local minimum of D7. -/
theorem exists_level_modes (hmin : LocalMinimizer.Stmt) (hd : 1 ≤ d) {V : CellEnv d S} {c : ℝ}
    {F : Level d n S} (hF : IsLevel V c F) {r Γ : ℝ} (hr : 0 < r) (L : Mat d)
    (hLr : L = r • F.A) (hL : L.PosDef) (hΓ : 1 ≤ Γ) :
    ∃ (en : Fin (2 * d) → BlockVec d) (βc : BlockVec d →L[ℝ] (Fin (2 * d) → ℝ)),
      (∀ v, ∑ l, βc v l • en l = v) ∧ (∀ v, F.form v = ∑ l, βc v l ^ 2) ∧
      (∀ l, F.form (en l) = 1) ∧
      ∃ (y : (Fin d → ℤ) → ModeIndex d → Sample d S → Contact d n → ℝ)
        (j : (Fin d → ℤ) → ModeIndex d → Sample d S → (Fin d → ℤ) → Terminal d n → ℝ),
        (∀ k ν y', Measurable fun x => y k ν x y') ∧
        (∀ k ν z a, Measurable fun x => j k ν x z a) ∧
        (∀ k ν x, IsCorrection (patchCells L Γ k) (y k ν x) (j k ν x)) ∧
        (∀ k x, ∃ M : ℝ, ∀ ν, (∀ y', |y k ν x y'| ≤ M) ∧ ∀ z a, |j k ν x z a| ≤ M) ∧
        (∀ k ν (x x' : Sample d S), (∀ z ∈ patchCells L Γ k, F.net (x z) = F.net (x' z)) →
          y k ν x = y k ν x' ∧ j k ν x = j k ν x') ∧
        ∀ (k m : Fin d → ℤ) (p : Bool × Fin (2 * d)) (x : Sample d S),
          (∀ z, IsGoodCell (F.field x z)) → ∀ (θ : Vec d → ℝ) (c' : ℝ),
          (∀ v, θ v * c' = patchMode loadPlateau L k m p.1 v) → ∀ Γ₀ : ℝ, 0 ≤ Γ₀ → Γ₀ ≤ Γ →
            (volume (ellipsoid (0 : Vec d) L))⁻¹ *
              formCost (fun z => priceQ F.U (F.field x z) fun _ =>
                  (F.U * r ^ 2)⁻¹ * contactArea d n)
                (modeLoad L k en (m, p.1, p.2)) (y k (m, p.1, p.2) x) (j k (m, p.1, p.2) x) ≤
            localMin F x r (patchCenter L k) θ (c' • en p.2) Γ₀ := by
  have hU : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  obtain ⟨en, hen⟩ := exists_form_basis F hF.isMeanMatrix.posDef hU
  obtain ⟨βc, hβ, hβf⟩ := exists_basis_coords F.form en hen
  have hen1 : ∀ l, F.form (en l) = 1 := by
    intro l
    have h1 := hen (Pi.single l 1)
    have h2 : ∑ j, (Pi.single l (1 : ℝ) : Fin (2 * d) → ℝ) j • en j = en l := by
      rw [Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
        (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same, one_smul]
    have h3 : ∑ j, (Pi.single l (1 : ℝ) : Fin (2 * d) → ℝ) j ^ 2 = 1 := by
      rw [Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_pow two_ne_zero])
        (fun h => absurd (Finset.mem_univ l) h), Pi.single_eq_same, one_pow]
    rwa [h2, h3] at h1
  refine ⟨en, βc, hβ, hβf, hen1, ?_⟩
  set Zs : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun k => (finite_patchCells L Γ k).toFinset
    with hZs
  have hZc : ∀ k, (Zs k : Set (Fin d → ℤ)) = patchCells L Γ k := fun k =>
    (finite_patchCells L Γ k).coe_toFinset
  set s : ℝ := (F.U * r ^ 2)⁻¹ with hsdef
  have hs : 0 < s := inv_pos.2 (mul_pos hU (pow_pos hr 2))
  have hD : ∀ k, ∃ M : ℝ, ∀ ν : ModeIndex d, ∀ z ∈ Zs k,
      ‖modeLoad L k en ν (intVec z)‖ ≤ M := by
    refine fun k => ⟨∑ l, ‖en l‖, fun ν z _ => ?_⟩
    have h1 : |patchMode loadPlateau L k ν.1 ν.2.1 (intVec z)| ≤ 1 := by
      change |loadPlateau (patchCoord L k (intVec z)) *
        trig ν.2.1 ν.1 (patchCoord L k (intVec z))| ≤ 1
      rw [abs_mul, abs_of_nonneg (loadPlateau_nonneg _)]
      exact (mul_le_mul (loadPlateau_le_one _) (abs_trig_le _ _ _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    refine le_trans ?_ (Finset.single_le_sum (fun l _ => norm_nonneg (en l))
      (Finset.mem_univ ν.2.2))
    rw [modeLoad, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  obtain ⟨y, j, hym, hjm, hcorr, hbd, hloc, hopt⟩ := exists_loadModes hmin hd F hU
    hF.measurable_net hs Zs (fun k ν z => modeLoad L k en ν (intVec z)) hD
  refine ⟨y, j, hym, hjm, fun k ν x => ?_, hbd, fun k ν x x' h => ?_,
    fun k m p x hx θ c' hθ Γ₀ hΓ₀ hΓ₀Γ => ?_⟩
  · rw [← hZc]
    exact hcorr k ν x
  · exact hloc k ν x x' fun z hz => h z (by rwa [← hZc])
  set ν : ModeIndex d := (m, p.1, p.2) with hν
  have hload : (fun v => θ v • (c' • en p.2)) = modeLoad L k en ν := by
    funext v
    rw [smul_smul, hθ]
    rfl
  have hzero : ∀ z ∉ Zs k, modeLoad L k en ν (intVec z) = 0 := fun z hz =>
    modeLoad_eq_zero hL hΓ k en ν fun h => hz ((finite_patchCells L Γ k).mem_toFinset.2 h)
  have hvol : volume (ellipsoid (patchCenter L k) (r • F.A)) =
      volume (ellipsoid (0 : Vec d) L) := by
    rw [volume_ellipsoid, volume_ellipsoid (0 : Vec d) L, hLr]
  refine le_trans ?_ (localMin_anti F x hr.le (Γ := Γ₀) (Γ' := Γ) hΓ₀ hΓ₀Γ _ _ _)
  unfold localMin
  rw [hvol]
  refine mul_le_mul' le_rfl (le_iInf fun y' => le_iInf fun j' => le_iInf fun hc' => ?_)
  have hreg : cellsMeeting (ellipsoid (patchCenter L k) ((Γ * r) • F.A)) =
      patchCells L Γ k := by
    rw [← smul_smul, ← hLr]
    rfl
  rw [hreg, ← hZc] at hc'
  rw [hload, loadCost_eq_formCost F x (inv_nonneg.2 (mul_nonneg hU.le (sq_nonneg r)))
    hx _ y' j' hc'.isCurrentField.1,
    formCost_eq_regionCost (Zs k) F x hs.le hx _ _ _ (hcorr k ν x) hzero,
    formCost_eq_regionCost (Zs k) F x hs.le hx _ _ _ hc' hzero]
  exact ENNReal.ofReal_le_ofReal (hopt k ν x (fun z _ => hx z) y' j' hc')

/-- A level whose ellipsoid has shortest radius `10 d U^β` has radius at least one. -/
theorem hasRadiusGE_one {L : Mat d} {U β : ℝ} (hd : 1 ≤ d) (hU : 1 ≤ U) (hβ : 0 ≤ β)
    (h : HasRadiusGE L (10 * d * U ^ β)) : HasRadiusGE L 1 := by
  intro w
  have h0 : 0 ≤ vecNormSq w := by
    simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have h1 : 1 ≤ U ^ β := Real.one_le_rpow hU hβ
  have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : (1 : ℝ) ≤ 10 * d * U ^ β := one_le_mul_of_one_le_of_one_le (by linarith) h1
  have h4 : (1 : ℝ) ^ 2 ≤ (10 * d * U ^ β) ^ 2 := pow_le_pow_left₀ zero_le_one h3 2
  exact (mul_le_mul_of_nonneg_right h4 h0).trans (h w)

end HDHC.LoadK6
