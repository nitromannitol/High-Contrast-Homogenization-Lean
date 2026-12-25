module

public import HDHC.Proofs.Exterior.PathRecord.Walk
public import HDHC.Proofs.ThreeStart.AdjointFar.Source
import HDHC.Proofs.ThreeStart.AdjointFar.Paths
import HDHC.Proofs.Three.Samples
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.WalkInvariance
import HDHC.Proofs.Walk.WalkResolvent.FirstStep
import HDHC.Proofs.Walk.AdjointObservation.Glue
import HDHC.Proofs.Walk.ChangeEstimate.Flux

/-!
# The mark of one path

For a fixed array `X` the mark `Y° = N m'(P_z) t^{-1} f_0(x) Z'` of a path from `x ∈ P_z` has mean
`F' = 𝓕(v')` by the duality of the primed walk and its reverse, and `𝔼 Y°² ≤ 8 U^{4τ} N max_z
m'(P_z) e`, where `e` is at most the sum of the costs `d'_z`. Cutting the path at the exit changes
the mean by at most the square root of this bound times the probability of the exit.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

noncomputable section

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} (C : ThinCut D)

/-- The mark `Z'` of a path of the reversed primed walk. -/
def pathMark (X : C.Input) (x : Contact 4 n) (l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) :
    ℝ :=
  (pathWalk C X).mark (T4.dataVolt D.slopes) (T4.dataCurrent D.F.U D.loads) x l

/-- The solution `w` of the adjoint equation. -/
def pathMean (X : C.Input) : Contact 4 n → ℝ :=
  (Observation.flux D.slopes D.loads).adjoint C.κ₁ D.F.U D.t (C.field X) (C.mass X)

/-- What is used about the array `X`. -/
structure ArrayOK (X : C.Input) (c : ℝ) (k : ℕ) : Prop where
  net : IsNetworkField D.F.U c C.κ₁ (C.field X) (C.weights X)
  mass : IsSpeedMass c k (C.field X) (C.weights X) (C.mass X)
  time : 0 < D.t

variable {C} {X : C.Input} {c : ℝ} {k : ℕ}

theorem ArrayOK.admissible (h : ArrayOK C X c k) : (pathWalk C X).IsAdmissible :=
  AdjointObservation.isAdmissible_fieldWalk_transpose GlobalNetwork.proof (by norm_num) h.net
    h.time h.mass.area_le

theorem ArrayOK.forward (h : ArrayOK C X c k) :
    (fieldWalk C.κ₁ (C.field X) (C.mass X) D.t).IsAdmissible :=
  AdjointObservation.isAdmissible_fieldWalk GlobalNetwork.proof (by norm_num) h.net
    h.time h.mass.area_le

theorem ArrayOK.transpose (h : ArrayOK C X c k) :
    pathWalk C X = (fieldWalk C.κ₁ (C.field X) (C.mass X) D.t).transpose :=
  AdjointObservation.fieldWalk_transpose GlobalNetwork.proof (by norm_num) h.net

theorem ArrayOK.mass_pos (h : ArrayOK C X c k) (x : Contact 4 n) : 0 < C.mass X x :=
  h.admissible.mass_pos x

/-- The datum has support in finitely many cells. -/
theorem exists_dataSupport {q : ThinConst} (h : IsThinSetting q D) :
    ∃ F : Finset (Fin 4 → ℤ), ∀ z ∉ F, D.slopes z = 0 ∧ D.loads z = 0 := by
  have hkernel : IsKernel 0 D.χ :=
    ⟨h.kernel.contDiff, h.kernel.hasCompactSupport, h.kernel.support,
      fun k hk => h.kernel.deriv_le k (hk.trans (Nat.zero_le _))⟩
  have hzero : ∀ z, sampleWeight D.χ (D.l • D.W.A) D.x₀ z = 0 →
      D.slopes z = 0 ∧ D.loads z = 0 := fun z hz => by
    simp only [ThinData.slopes, ThinData.loads, hz, zero_smul, and_self]
  by_cases hdet : (D.l • D.W.A).det = 0
  · refine ⟨∅, fun z _ => hzero z ?_⟩
    simp [sampleWeight, hdet]
  have hpos : (D.l • D.W.A).PosDef := by
    have hW : D.W.A.PosSemidef := psdSqrt_posSemidef D.W.M
    have hl : 0 ≤ D.l := by
      refine le_trans ?_ h.radius_le
      have h2K : (0 : ℝ) ≤ 2 * D.K := by linarith [h.one_lt]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg h2K _)
        (Real.rpow_nonneg (zero_le_one.trans h.lower.one_le) _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    exact (hW.smul hl).posDef_iff_det_ne_zero.2 hdet
  obtain ⟨lo, hi, hbox⟩ := exists_box_sampleWeight hkernel hpos D.x₀
  exact ⟨Finset.Icc lo hi, fun z hz => hzero z (hbox z (by simpa using hz))⟩

section Support

variable (h : ArrayOK C X c k) {F : Finset (Fin 4 → ℤ)}
  (hF : ∀ z ∉ F, D.slopes z = 0 ∧ D.loads z = 0)

include h hF

/-- The moments of the mark, from `WalkMark`. -/
theorem mark_moments :
    (∀ x, (pathWalk C X).Integrable x (pathMark C X x) ∧
      (pathWalk C X).expect x (pathMark C X x) = pathMean C X x) ∧
    ∃ e : ℝ, 0 ≤ e ∧ ENNReal.ofReal e ≤ ∑' z, ENNReal.ofReal (C.cost X z) ∧
      ∑' x, ENNReal.ofReal (C.mass X x) *
          (pathWalk C X).lexpect x (fun l => ENNReal.ofReal (pathMark C X x l ^ 2)) ≤
        ENNReal.ofReal (2 * D.t * e) := by
  classical
  have hW := h.admissible
  set W := pathWalk C X with hWdef
  have hnet : ∀ z, IsNetwork (C.field X z) := fun z => (h.net.regular z).isNetwork
  have hfin : {e : (Fin 4 → ℤ) × Contact 4 n × Contact 4 n |
      W.net.rate e.1 e.2.1 e.2.2 ≠ 0 ∧
        T4.dataVolt D.slopes e.1 e.2.1 ≠ T4.dataVolt D.slopes e.1 e.2.2}.Finite := by
    refine (F.finite_toSet.biUnion fun z _ => ((Set.finite_range (glue (n := n) z)).prod
      (Set.finite_range (glue (n := n) z))).image fun p => (z, p)).subset ?_
    rintro ⟨z, x, y⟩ ⟨hr, ha⟩
    have hz : z ∈ F := by
      by_contra hz
      exact ha (by rw [T4.dataVolt_eq_zero (hF z hz).1, T4.dataVolt_eq_zero (hF z hz).1])
    obtain ⟨b₁, b₂, h1, h2⟩ := W3.exists_glue_of_rate_ne_zero (A := fun z => (C.field X z)ᵀ) hr
    exact Set.mem_biUnion (x := z) hz ⟨(x, y), ⟨⟨b₁, h1⟩, ⟨b₂, h2⟩⟩, rfl⟩
  have hk : (T4.dataCurrent (n := n) D.F.U D.loads).support.Finite := by
    refine (F.finite_toSet.biUnion fun z _ => Set.finite_range (glue (n := n) z)).subset
      fun x hx => ?_
    obtain ⟨z, hz, b, hb⟩ := T4.exists_cell_of_dataCurrent_ne_zero
      (B := (F : Set (Fin 4 → ℤ))) (fun z hz => (hF z hz).2) hx
    exact Set.mem_biUnion (x := z) hz ⟨b, hb⟩
  have hmark := WalkMark.proof _ _ W hW (T4.dataVolt D.slopes)
    (T4.dataCurrent D.F.U D.loads) hfin hk
  have hmean : W.markMean (T4.dataVolt D.slopes) (T4.dataCurrent D.F.U D.loads) =
      pathMean C X := by
    funext x
    have h1 : W.markSource (T4.dataVolt D.slopes) (T4.dataCurrent D.F.U D.loads) =
        (Observation.flux D.slopes D.loads).source D.F.U (C.field X) (C.mass X) :=
      T4.markSource_eq_source hnet _ _ _ _ _ _
    rw [KilledWalk.markMean, h1]
    rfl
  refine ⟨fun x => ⟨(hmark.1 x).1, (hmark.1 x).2.trans (congrFun hmean x)⟩, ?_⟩
  set B : ℝ≥0∞ := ∑' z, W.net.cellEnergy z (fun x =>
      W.markMean (T4.dataVolt D.slopes) (T4.dataCurrent D.F.U D.loads) x -
        T4.dataVolt D.slopes z x) +
    ENNReal.ofReal (1 / W.time) *
      massNormSq W.mass (W.markMean (T4.dataVolt D.slopes) (T4.dataCurrent D.F.U D.loads)) with hB
  have hBtop : B ≠ ∞ := hmark.2.2.1.ne
  have hBle : B ≤ ∑' z, ENNReal.ofReal (C.cost X z) := by
    set w := pathMean C X with hw
    have hcell : ∀ z, W.net.cellEnergy z (fun x => w x - T4.dataVolt D.slopes z x) =
        ENNReal.ofReal (energy (C.field X z)
          (cellVolt w z - cellFlatVolt (D.slopes z))) := by
      intro z
      have h1 := W3.cellEnergy_globalNet (A := fun z => (C.field X z)ᵀ) z (hnet z).transpose
        (fun x => w x - T4.dataVolt D.slopes z x)
      rw [show W.net = globalNet fun z => (C.field X z)ᵀ from rfl, h1, cellE, energy_transpose]
      have h2 : cellVolt (fun x => w x - T4.dataVolt D.slopes z x) z =
          cellVolt w z - cellFlatVolt (D.slopes z) := by
        rw [← T4.cellVolt_dataVolt (n := n) D.slopes z]
        rfl
      rw [h2]
    have hmass : massNormSq W.mass w =
        ∑' z, ENNReal.ofReal (faceSum z fun x => C.mass X x * w x ^ 2) := by
      rw [massNormSq, ENNReal.tsum_prod']
      refine tsum_congr fun z => ?_
      rw [tsum_fintype]
      exact (ENNReal.ofReal_sum_of_nonneg fun s _ =>
        mul_nonneg (h.mass_pos _).le (sq_nonneg _)).symm
    have htime : W.time = D.t := rfl
    rw [hB, hmean, hmass, htime, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have h1 : 0 ≤ 1 / D.t := one_div_nonneg.2 h.time.le
    have h2 : 0 ≤ faceSum z fun x => C.mass X x * w x ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (h.mass_pos _).le (sq_nonneg _)
    have h3 : 0 ≤ energy (C.field X z) (cellVolt w z - cellFlatVolt (D.slopes z)) :=
      (hnet z).energy_nonneg _
    rw [hcell, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add h3 (mul_nonneg h1 h2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := Change.dataCost_nonneg (U := D.F.U) (t := D.t)
      (zero_le_one.trans h.net.one_le_U) h.time.le (Observation.flux D.slopes D.loads) z
    have h5 : C.cost X z = energy (C.field X z) (cellVolt w z - cellFlatVolt (D.slopes z)) +
        D.t⁻¹ * faceSum z (fun x => C.mass X x * w x ^ 2) +
        (Observation.flux D.slopes D.loads).dataCost D.F.U D.t z := rfl
    rw [h5, one_div]
    linarith
  refine ⟨B.toReal, ENNReal.toReal_nonneg, by rw [ENNReal.ofReal_toReal hBtop]; exact hBle, ?_⟩
  have h2t : (0 : ℝ) ≤ 2 * D.t := by linarith [h.time]
  rw [ENNReal.ofReal_mul h2t, ENNReal.ofReal_toReal hBtop]
  exact le_trans le_self_add hmark.2.1.le

/-- `F' = t^{-1} Σ_x m'_x f_0(x) w_x`, by the duality of the walk and its reverse. -/
theorem value_eq (Z : Finset (Fin 4 → ℤ)) (hZ : ∀ x : Contact 4 n, D.datum x ≠ 0 → x.1 ∈ Z) :
    C.value X = D.t⁻¹ * ∑ x ∈ Z ×ˢ Finset.univ, C.mass X x * D.datum x * pathMean C X x := by
  classical
  have hfw := h.forward
  have hbw := h.admissible
  set W := fieldWalk C.κ₁ (C.field X) (C.mass X) D.t with hWdef
  set G : (Fin 4 → ℤ) → Terminal 4 n → ℝ := fun z =>
    (C.field X z)ᵀ *ᵥ cellFlatVolt (D.slopes z) +
      (√D.F.U)⁻¹ • flatCurrent (D.loads z) with hG
  have hG0 : ∀ z ∉ F, G z = 0 := fun z hz => by
    obtain ⟨ha, hc⟩ := hF z hz
    have h1 : (cellFlatVolt (0 : Vec 4) : Terminal 4 n → ℝ) = 0 := by
      funext x; simp [cellFlatVolt, vecDot]
    have h2 : (flatCurrent (0 : Vec 4) : Terminal 4 n → ℝ) = 0 := by
      funext x; simp [flatCurrent, vecDot]
    simp [hG, ha, hc, h1, h2]
  set g : Contact 4 n → ℝ := glueSum G with hg
  have hgfin : g.support.Finite := AdjointObservation.finite_support_glueSum hG0
  have hsrc : (Observation.flux D.slopes D.loads).source D.F.U (C.field X) (C.mass X) = g := rfl
  have hval : C.value X = ∑' x, g x * C.volt X x := by
    have e : ∀ z, (C.field X z *ᵥ cellVolt (C.volt X) z) ⬝ᵥ cellFlatVolt (D.slopes z) +
        (√D.F.U)⁻¹ * (flatCurrent (D.loads z) ⬝ᵥ cellVolt (C.volt X) z) =
        G z ⬝ᵥ cellVolt (C.volt X) z := fun z => by
      rw [hG, add_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose,
        ← dotProduct_mulVec, dotProduct_comm]
    change ∑' z, _ = _
    rw [tsum_congr e, AdjointObservation.tsum_dotProduct_eq hG0,
      (AdjointObservation.hasSum_glueSum_mul hG0 (C.volt X)).tsum_eq]
  set g' : Contact 4 n → ℝ := fun x => g x / C.mass X x with hg'
  have hg'fin : g'.support.Finite :=
    hgfin.subset fun x hx h0 => hx (by simp [hg', h0])
  have hg'b : ∀ y, |g' y| ≤ ∑ x ∈ hg'fin.toFinset, |g' x| := by
    intro y
    by_cases hy : g' y = 0
    · rw [hy, abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact Finset.single_le_sum (f := fun x => |g' x|) (fun _ _ => abs_nonneg _)
      (hg'fin.mem_toFinset.2 hy)
  have hzero : ∀ x : Contact 4 n, x ∉ Z ×ˢ (Finset.univ : Finset (FacePlace 4 n)) →
      D.datum x = 0 := fun x hx => by
    by_contra h0
    exact hx (Finset.mem_product.2 ⟨hZ x h0, Finset.mem_univ _⟩)
  have htr : W.transpose = pathWalk C X := h.transpose.symm
  have hcond : ∑' x, ENNReal.ofReal (W.mass x) *
      (ENNReal.ofReal |D.datum x| *
        W.transpose.lresolvent (fun y => ENNReal.ofReal |g' y|) x) < ∞ := by
    rw [tsum_eq_sum (s := Z ×ˢ (Finset.univ : Finset (FacePlace 4 n)))
      fun x hx => by simp [hzero x hx]]
    refine ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [htr]
    exact (WalkW2.lresolvent_abs_le hbw hg'b x).trans_lt ENNReal.ofReal_lt_top
  have hdual := ((WalkInvariance.proof _ _ W hfw).2.2.2.2.2 D.datum g' hcond).2.2
  have hL : ∀ x, W.mass x * (W.resolvent D.datum x * g' x) = g x * C.volt X x := fun x => by
    have hm : C.mass X x ≠ 0 := (h.mass_pos x).ne'
    change C.mass X x * (C.volt X x * (g x / C.mass X x)) = _
    field_simp
  have hR : ∀ x, W.mass x * (D.datum x * W.transpose.resolvent g' x) =
      D.t⁻¹ * (C.mass X x * D.datum x * pathMean C X x) := fun x => by
    have h1 : pathMean C X x = D.t * (pathWalk C X).resolvent g' x := by
      rw [hg', ← hsrc]
      rfl
    rw [htr, h1]
    change C.mass X x * _ = _
    field_simp [h.time.ne']
  rw [hval, ← tsum_congr hL, hdual, tsum_congr hR, tsum_mul_left]
  congr 1
  exact tsum_eq_sum fun x hx => by simp [hzero x hx]

end Support

/-! ## The mark of the path cut at the exit -/

/-- `Y°(x, l) = N m'(P_z) t^{-1} f_0(x) Z'(x, l)` for `x ∈ P_z`. -/
def markValue (N : ℕ) (X : C.Input) (x : Contact 4 n)
    (l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) : ℝ :=
  N * faceSum x.1 (C.mass X) * D.t⁻¹ * D.datum x * pathMark C X x l

open Classical in
/-- `Y°` on the paths that stay in `Dx`, and zero on the others. -/
def stayValue (Dx : Set (Contact 4 n)) (N : ℕ) (X : C.Input) (x : Contact 4 n)
    (l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) : ℝ :=
  if ∀ y ∈ WalkPath.positions x l, y ∈ Dx then markValue N X x l else 0

theorem stayValue_exitCut (Dx : Set (Contact 4 n)) (N : ℕ) (x : Contact 4 n)
    (l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) :
    stayValue Dx N X x (WalkPath.exitCut Dx x l) = stayValue Dx N X x l := by
  classical
  by_cases h : ∀ y ∈ WalkPath.positions x l, y ∈ Dx
  · rw [WalkPath.exitCut_eq_self h]
  have h1 : WalkPath.endpoint x (WalkPath.exitCut Dx x l) ∉ Dx := by
    rw [WalkPath.endpoint_exitCut_notMem_iff]
    push Not at h
    exact h
  have h2 : ¬∀ y ∈ WalkPath.positions x (WalkPath.exitCut Dx x l), y ∈ Dx := fun h0 => by
    refine h1 (h0 _ ?_)
    generalize WalkPath.exitCut Dx x l = l'
    clear h h1 h0
    induction l' generalizing x with
    | nil => simp [WalkPath.positions, WalkPath.endpoint]
    | cons s l' ih => exact List.mem_cons_of_mem _ (ih s.2)
  unfold stayValue
  rw [ite_eq_right h, ite_eq_right h2]

/-- `Y°` depends on the masses of the starting face and of the positions of the path. -/
theorem stayValue_congr {X X' : C.Input} (Dx : Set (Contact 4 n)) (N : ℕ) (x : Contact 4 n)
    (l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n)))
    (hface : faceSum x.1 (C.mass X) = faceSum x.1 (C.mass X'))
    (hmass : ∀ y ∈ WalkPath.positions x l, y ∈ Dx → C.mass X y = C.mass X' y) :
    stayValue Dx N X x l = stayValue Dx N X' x l := by
  classical
  unfold stayValue
  split_ifs with h
  swap
  · rfl
  have h1 : WalkPath.occupation
        (fun y => T4.dataCurrent D.F.U D.loads y / (pathWalk C X).mass y) x l =
      WalkPath.occupation
        (fun y => T4.dataCurrent D.F.U D.loads y / (pathWalk C X').mass y) x l := by
    unfold WalkPath.occupation
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    change _ / C.mass X y = _ / C.mass X' y
    rw [hmass y hy (h y hy)]
  have h2 : pathMark C X x l = pathMark C X' x l := by
    unfold pathMark KilledWalk.mark KilledWalk.timeIntegral
    rw [h1]
    rfl
  unfold markValue
  rw [hface, h2]

/-! ## The second moment and the error of the mean -/

/-- The start is in `Z`, so a sum against the start is a sum over the faces of `Z`. -/
theorem tsum_startWeight (Z : Finset (Fin 4 → ℤ)) (X : C.Input) (f : Contact 4 n → ℝ≥0∞) :
    ∑' x, startWeight C Z X x * f x =
      ∑ x ∈ Z ×ˢ Finset.univ, startWeight C Z X x * f x := by
  refine tsum_eq_sum fun x hx => ?_
  have : x.1 ∉ Z := fun h => hx (Finset.mem_product.2 ⟨h, Finset.mem_univ _⟩)
  simp [startWeight, this]

theorem second_moment (h : ArrayOK C X c k) (Dx : Set (Contact 4 n)) (Z : Finset (Fin 4 → ℤ))
    (hZ : Z.Nonempty) {Mb Df e : ℝ} (hMb : ∀ z ∈ Z, faceSum z (C.mass X) ≤ Mb) (hMb0 : 0 ≤ Mb)
    (hDf : ∀ x : Contact 4 n, |D.datum x| ≤ Df)
    (he : ∑' x, ENNReal.ofReal (C.mass X x) *
        (pathWalk C X).lexpect x (fun l => ENNReal.ofReal (pathMark C X x l ^ 2)) ≤
      ENNReal.ofReal (2 * D.t * e)) :
    ∑' x, startWeight C Z X x * (pathWalk C X).lexpect x
        (fun l => ENNReal.ofReal (stayValue Dx Z.card X x l ^ 2)) ≤
      ENNReal.ofReal (Z.card * Mb * Df ^ 2 * (D.t⁻¹) ^ 2 * (2 * D.t * e)) := by
  classical
  set N := Z.card with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Finset.card_pos.2 hZ
  have hT : 0 ≤ (N : ℝ) * Mb * Df ^ 2 * (D.t⁻¹) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hN0.le hMb0) (sq_nonneg _)) (sq_nonneg _)
  rw [ENNReal.ofReal_mul hT]
  refine le_trans ?_ (mul_le_mul_right he _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x.1 ∈ Z
  swap
  · simp [startWeight, hx]
  set M := faceSum x.1 (C.mass X) with hM
  have hM0 : 0 < M := faceSum_pos C h.mass_pos x.1
  have hm0 := (h.mass_pos x).le
  have h1 : (pathWalk C X).lexpect x (fun l => ENNReal.ofReal (stayValue Dx N X x l ^ 2)) ≤
      ENNReal.ofReal ((N * M * D.t⁻¹ * Df) ^ 2) *
        (pathWalk C X).lexpect x (fun l => ENNReal.ofReal (pathMark C X x l ^ 2)) := by
    rw [KilledWalk.lexpect, KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    unfold stayValue
    split_ifs
    swap
    · rw [zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2 : D.datum x ^ 2 ≤ Df ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hDf x) 2
    have h3 : markValue N X x l ^ 2 =
        (N * M * D.t⁻¹) ^ 2 * D.datum x ^ 2 * pathMark C X x l ^ 2 := by
      unfold markValue
      rw [← hM]
      ring
    rw [h3, mul_pow (N * M * D.t⁻¹) Df]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (sq_nonneg _)
  refine (mul_le_mul_right h1 _).trans ?_
  have h4 : startWeight C Z X x = ENNReal.ofReal ((N : ℝ)⁻¹ * (C.mass X x / M)) := by
    rw [startWeight, ite_eq_left hx, ENNReal.ofReal_mul (inv_nonneg.2 hN0.le),
      ENNReal.ofReal_inv_of_pos hN0, ENNReal.ofReal_natCast]
  rw [h4, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hN0.le) (div_nonneg hm0 hM0.le)),
    ← ENNReal.ofReal_mul hT]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h5 : (N : ℝ)⁻¹ * (C.mass X x / M) * (N * M * D.t⁻¹ * Df) ^ 2 =
      N * M * Df ^ 2 * (D.t⁻¹) ^ 2 * C.mass X x := by
    field_simp
  rw [h5]
  refine mul_le_mul_of_nonneg_right ?_ hm0
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hMb _ hx) hN0.le) (sq_nonneg _)) (sq_nonneg _)

/-- A square integrable function of the path is integrable. -/
theorem integrable_of_sq {W : KilledWalk (Fin 4 → ℤ) (Contact 4 n)} (hW : W.IsAdmissible)
    (x : Contact 4 n) {f : List (WalkStep (Fin 4 → ℤ) (Contact 4 n)) → ℝ}
    (h : W.lexpect x (fun l => ENNReal.ofReal (f l ^ 2)) < ∞) : W.Integrable x f := by
  have h1 : W.lexpect x (fun l => ENNReal.ofReal |f l|) ≤
      W.lexpect x (fun _ => 1) + W.lexpect x (fun l => ENNReal.ofReal (f l ^ 2)) := by
    rw [KilledWalk.lexpect, KilledWalk.lexpect, KilledWalk.lexpect, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [← mul_add, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    nlinarith [sq_abs (f l), sq_nonneg (|f l| - 1), abs_nonneg (f l)]
  have h2 : W.lexpect x (fun _ => 1) ≤ 1 :=
    WalkW2.lresolvent_le_const hW (g := fun _ => 1) (fun _ => le_rfl) x
  exact h1.trans_lt (ENNReal.add_lt_top.2 ⟨h2.trans_lt ENNReal.one_lt_top, h⟩)

/-- Cauchy--Schwarz for the part of an expectation on an event. -/
theorem sq_expect_indicator_le {W : KilledWalk (Fin 4 → ℤ) (Contact 4 n)} (hW : W.IsAdmissible)
    (x : Contact 4 n) (f g : List (WalkStep (Fin 4 → ℤ) (Contact 4 n)) → ℝ)
    (E : Set (List (WalkStep (Fin 4 → ℤ) (Contact 4 n)))) (hg : ∀ l, |g l| ≤ |f l|)
    (hE : ∀ l ∉ E, g l = 0) {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hf : W.lexpect x (fun l => ENNReal.ofReal (f l ^ 2)) ≤ ENNReal.ofReal a)
    (hEp : W.lexpect x (E.indicator 1) ≤ ENNReal.ofReal p) :
    (W.expect x g) ^ 2 ≤ a * p := by
  have h1 : (W.lexpect x fun l => ENNReal.ofReal |g l|) ^ 2 ≤
      (W.lexpect x fun l => ENNReal.ofReal (f l ^ 2)) * W.lexpect x (E.indicator 1) := by
    have h2 : (W.lexpect x fun l => ENNReal.ofReal |g l|) ^ 2 ≤
        (W.lexpect x fun l => ENNReal.ofReal |g l| ^ 2) * W.lexpect x (E.indicator 1) := by
      refine T4.sq_tsum_mul_le _ _ _ fun l _ hF => ?_
      by_contra hl
      exact hF (by simp [hE l hl])
    refine h2.trans (mul_le_mul_left (ENNReal.tsum_le_tsum fun l => mul_le_mul_right ?_ _) _)
    rw [← ENNReal.ofReal_pow (abs_nonneg _), ← sq_abs (f l)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hg l) 2)
  have h3 : (W.lexpect x fun l => ENNReal.ofReal |g l|) ^ 2 ≤ ENNReal.ofReal (a * p) := by
    rw [ENNReal.ofReal_mul ha]
    exact h1.trans (mul_le_mul' hf hEp)
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg ha hp)] at h4
  refine le_trans ?_ h4
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (WalkW2.abs_expect_le hW x g) 2

theorem mean_error (h : ArrayOK C X c k) {F : Finset (Fin 4 → ℤ)}
    (hF : ∀ z ∉ F, D.slopes z = 0 ∧ D.loads z = 0) (Dx : Set (Contact 4 n))
    (Z : Finset (Fin 4 → ℤ)) (hZ : Z.Nonempty)
    (hZd : ∀ x : Contact 4 n, D.datum x ≠ 0 → x.1 ∈ Z) {Mb Df e p : ℝ}
    (hMb : ∀ z ∈ Z, faceSum z (C.mass X) ≤ Mb)
    (hDf : ∀ x : Contact 4 n, |D.datum x| ≤ Df) (he0 : 0 ≤ e)
    (he : ∑' x, ENNReal.ofReal (C.mass X x) *
        (pathWalk C X).lexpect x (fun l => ENNReal.ofReal (pathMark C X x l ^ 2)) ≤
      ENNReal.ofReal (2 * D.t * e)) (hp0 : 0 ≤ p)
    (hp : ∀ x : Contact 4 n, x.1 ∈ Z → (pathWalk C X).lexpect x
      (Set.indicator {l | ∃ y ∈ WalkPath.positions x l, y ∉ Dx} 1) ≤ ENNReal.ofReal p) :
    (C.value X - ∑ x ∈ Z ×ˢ Finset.univ, (startWeight C Z X x).toReal *
        (pathWalk C X).expect x (stayValue Dx Z.card X x)) ^ 2 ≤
      Z.card * Mb * Df ^ 2 * (D.t⁻¹) ^ 2 * (2 * D.t * e) * p := by
  classical
  have hW := h.admissible
  set W := pathWalk C X with hWdef
  set N := Z.card with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Finset.card_pos.2 hZ
  have ht := h.time
  set T : Finset (Contact 4 n) := Z ×ˢ Finset.univ with hT
  have hTZ : ∀ x ∈ T, x.1 ∈ Z := fun x hx => (Finset.mem_product.1 hx).1
  have hmom := (mark_moments h hF).1
  have h2te : 0 ≤ 2 * D.t * e := mul_nonneg (by linarith) he0
  -- the second moment of the mark, contact by contact
  set a : Contact 4 n → ℝ := fun x =>
    (W.lexpect x (fun l => ENNReal.ofReal (pathMark C X x l ^ 2))).toReal with ha
  have hfin : ∀ x, W.lexpect x (fun l => ENNReal.ofReal (pathMark C X x l ^ 2)) ≠ ∞ := by
    intro x htop
    have h1 := (ENNReal.le_tsum x).trans he
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (h.mass_pos x)).ne'] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
  have hasum : ∑ x ∈ T, C.mass X x * a x ≤ 2 * D.t * e := by
    have h1 : ENNReal.ofReal (∑ x ∈ T, C.mass X x * a x) ≤ ENNReal.ofReal (2 * D.t * e) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ =>
        mul_nonneg (h.mass_pos x).le ENNReal.toReal_nonneg]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
        ((ENNReal.sum_le_tsum T).trans he)
      rw [ENNReal.ofReal_mul (h.mass_pos x).le]
      exact congrArg _ (ENNReal.ofReal_toReal (hfin x))
    exact (ENNReal.ofReal_le_ofReal_iff h2te).1 h1
  -- the part of the mean on the exit
  set exitPart : Contact 4 n → List (WalkStep (Fin 4 → ℤ) (Contact 4 n)) → ℝ := fun x l =>
    if ∀ y ∈ WalkPath.positions x l, y ∈ Dx then 0 else pathMark C X x l with hex
  have hexit : ∀ x ∈ T, (W.expect x (exitPart x)) ^ 2 ≤ a x * p := by
    intro x hx
    refine sq_expect_indicator_le hW x (pathMark C X x) (exitPart x)
      {l | ∃ y ∈ WalkPath.positions x l, y ∉ Dx} (fun l => ?_) (fun l hl => ?_)
      ENNReal.toReal_nonneg hp0 (le_of_eq (ENNReal.ofReal_toReal (hfin x)).symm)
      (hp x (hTZ x hx))
    · simp only [hex]
      split_ifs
      · simp
      · exact le_rfl
    · simp only [hex]
      refine ite_eq_left fun y hy => ?_
      by_contra h0
      exact hl ⟨y, hy, h0⟩
  have hterm : ∀ x ∈ T, (startWeight C Z X x).toReal * W.expect x (stayValue Dx N X x) =
      D.t⁻¹ * (C.mass X x * D.datum x * pathMean C X x) -
        D.t⁻¹ * (C.mass X x * D.datum x * W.expect x (exitPart x)) := by
    intro x hx
    set M := faceSum x.1 (C.mass X) with hM
    have hM0 : 0 < M := faceSum_pos C h.mass_pos x.1
    have h1 : (startWeight C Z X x).toReal = (N : ℝ)⁻¹ * (C.mass X x / M) := by
      rw [startWeight, ite_eq_left (hTZ x hx), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_ofReal (div_nonneg (h.mass_pos x).le hM0.le)]
    have h2 : W.expect x (stayValue Dx N X x) = (N * M * D.t⁻¹ * D.datum x) *
        (pathMean C X x - W.expect x (exitPart x)) := by
      have hi := (hmom x).1
      have hie : W.Integrable x (exitPart x) := by
        refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun l => mul_le_mul_right
          (ENNReal.ofReal_le_ofReal ?_) _) hi
        simp only [hex]
        split_ifs
        · simp
        · exact le_rfl
      have h3 : stayValue Dx N X x = fun l => (N * M * D.t⁻¹ * D.datum x) *
          (pathMark C X x l - exitPart x l) := by
        funext l
        unfold stayValue markValue
        simp only [hex, ← hM]
        split_ifs <;> ring
      rw [← (hmom x).2, ← WalkW2.expect_sub hW x hi hie, h3, KilledWalk.expect,
        KilledWalk.expect, ← tsum_mul_left]
      exact tsum_congr fun l => mul_left_comm _ _ _
    rw [h1, h2]
    field_simp
  have hdiff : C.value X - ∑ x ∈ T, (startWeight C Z X x).toReal *
        W.expect x (stayValue Dx N X x) =
      D.t⁻¹ * ∑ x ∈ T, C.mass X x * D.datum x * W.expect x (exitPart x) := by
    rw [value_eq h hF Z hZd, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hdiff]
  -- Cauchy--Schwarz over the contacts
  have hcs : (∑ x ∈ T, C.mass X x * |W.expect x (exitPart x)|) ^ 2 ≤
      (∑ x ∈ T, C.mass X x * a x) * ∑ x ∈ T, C.mass X x * p := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T
      (fun x _ => mul_nonneg (h.mass_pos x).le ENNReal.toReal_nonneg)
      (fun x _ => mul_nonneg (h.mass_pos x).le hp0) fun x hx => ?_
    rw [mul_pow, sq_abs]
    calc C.mass X x ^ 2 * (W.expect x (exitPart x)) ^ 2 ≤ C.mass X x ^ 2 * (a x * p) :=
          mul_le_mul_of_nonneg_left (hexit x hx) (sq_nonneg _)
      _ = _ := by ring
  have hmT : ∑ x ∈ T, C.mass X x ≤ N * Mb := by
    rw [hT, Finset.sum_product]
    refine (Finset.sum_le_sum fun z hz => (show ∑ s, C.mass X (z, s) ≤ Mb from hMb z hz)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum : |∑ x ∈ T, C.mass X x * D.datum x * W.expect x (exitPart x)| ≤
      Df * ∑ x ∈ T, C.mass X x * |W.expect x (exitPart x)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_mul, abs_of_pos (h.mass_pos x), mul_comm (C.mass X x), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hDf x)
      (mul_nonneg (h.mass_pos x).le (abs_nonneg _))
  have hsq : (∑ x ∈ T, C.mass X x * D.datum x * W.expect x (exitPart x)) ^ 2 ≤
      Df ^ 2 * ((2 * D.t * e) * (N * Mb * p)) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hsum 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg _)
    refine mul_le_mul hasum ?_ (Finset.sum_nonneg fun x _ => mul_nonneg (h.mass_pos x).le hp0)
      h2te
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hmT hp0
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans (le_of_eq ?_)
  ring

end

end HDHC.ExtG
