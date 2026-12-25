module

public import HDHC.Proofs.Walk.MarkPairing.Source
public import HDHC.Proofs.Walk.WalkProjection.Ingredients
public import HDHC.Proofs.Walk.Closing
public import HDHC.Defs.Walk.Companion

/-!
# The mark of a flux observation for one sample

Helpers for node (6.6). For a fixed sample: the adjoint solution is the mean of the mark, the second
moments of the mark summed with the mass are at most `2 t Σ d_z`, and the mark vanishes unless the
path comes next to the support. -/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.W8

variable {d n : ℕ}

/-- A path of positive weight that stays away from the support has mark zero. -/
theorem mark_parts_eq_zero {M : (Fin d → ℤ) → CellMap d n}
    {W : KilledWalk (Fin d → ℤ) (Contact d n)} (hW : W.net = globalNet M)
    {B : Finset (Fin d → ℤ)} {a : (Fin d → ℤ) → Vec d} (ha : ∀ z ∉ B, a z = 0)
    {g : Contact d n → ℝ}
    (hg : ∀ v, g v ≠ 0 → ∃ z ∈ B, ∃ b : Terminal d n, glue z b = v)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) (x : Contact d n)
    (h : W.pathWeight x l ≠ 0)
    (hfar : ∀ v ∈ WalkPath.positions x l, ∀ z ∈ B, ∃ i, 1 < |v.1 i - z i|) :
    WalkPath.jumpSum (slopeData a) x l = 0 ∧ WalkPath.occupation g x l = 0 := by
  have hg0 : ∀ v : Contact d n, (∀ z ∈ B, ∃ i, 1 < |v.1 i - z i|) → g v = 0 := fun v hv => by
    by_contra hne
    obtain ⟨z, hz, b, rfl⟩ := hg v hne
    obtain ⟨i, hi⟩ := hv z hz
    exact absurd (abs_glue_sub_le z b i) (not_le.2 hi)
  induction l generalizing x with
  | nil =>
    refine ⟨rfl, ?_⟩
    have h1 := hg0 x (hfar x (by simp [WalkPath.positions]))
    simp [WalkPath.occupation, WalkPath.positions, h1]
  | cons s l ih =>
    have hocc : WalkPath.occupation g x (s :: l) = g x + WalkPath.occupation g s.2 l := by
      simp [WalkPath.occupation, WalkPath.positions]
    have hjs : WalkPath.jumpSum (slopeData a) x (s :: l) =
        s.1.elim 0 (fun c => slopeData a c x - slopeData a c s.2) +
          WalkPath.jumpSum (slopeData a) s.2 l := rfl
    rw [KilledWalk.pathWeight, mul_ne_zero_iff, mul_ne_zero_iff] at h
    obtain ⟨⟨-, hs⟩, hl⟩ := h
    have hx := hfar x (by simp [WalkPath.positions])
    have htail : ∀ v ∈ WalkPath.positions s.2 l, ∀ z ∈ B, ∃ i, 1 < |v.1 i - z i| :=
      fun v hv => hfar v (List.mem_cons_of_mem _ hv)
    obtain ⟨h1, h2⟩ := ih s.2 hl htail
    have hstep : s.1.elim 0 (fun c => slopeData a c x - slopeData a c s.2) = 0 := by
      obtain ⟨o, y⟩ := s
      cases o with
      | none => rfl
      | some c =>
        have hr : (globalNet M).rate c x y ≠ 0 := by
          rw [← hW]
          intro h0
          refine hs ?_
          change (W.net.rate c x y : ℝ≥0∞) / _ = 0
          rw [h0, ENNReal.coe_zero, ENNReal.zero_div]
        obtain ⟨b, b', hb, -⟩ := exists_glue_of_rate_ne_zero hr
        have hc : c ∉ B := fun hc => by
          obtain ⟨i, hi⟩ := hx c hc
          have h3 := abs_glue_sub_le c b i
          rw [hb] at h3
          exact absurd h3 (not_le.2 hi)
        change slopeData a c x - slopeData a c y = 0
        simp [slopeData, ha c hc, vecDot]
    exact ⟨by rw [hjs, hstep, h1, add_zero], by rw [hocc, hg0 x hx, h2, add_zero]⟩

/-- The energy and the mass norm of one cell are at most the cost of the cell. -/
theorem energy_add_le_cost {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ}
    {U κ t : ℝ} (hU : 0 ≤ U) {a c : (Fin d → ℤ) → Vec d} (w : Contact d n → ℝ)
    (hw : ∀ y, w y = (Observation.flux a c).adjoint κ U t A m y) (z : Fin d → ℤ) :
    cellE A z (w - slopeData a z) + t⁻¹ * faceSum z (fun x => m x * w x ^ 2) ≤
      (Observation.flux a c).cost κ U t A m z := by
  have hw' : (Observation.flux a c).adjoint κ U t A m = w := funext fun y => (hw y).symm
  have h1 : cellVolt (w - slopeData a z) z = cellVolt w z - cellFlatVolt (a z) := by
    funext b
    simp only [cellVolt, Pi.sub_apply, slopeData_glue]
  have h2 : (Observation.flux a c).cost κ U t A m z = cellE A z (w - slopeData a z) +
      t⁻¹ * faceSum z (fun x => m x * w x ^ 2) + (Observation.flux a c).dataCost U t z := by
    simp only [Observation.cost, Observation.slope, hw', cellE, h1]
  have h3 : 0 ≤ (Observation.flux a c).dataCost U t z := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => ?_
    exact add_nonneg (vecNormSq_nonneg _) (mul_nonneg (inv_nonneg.2 hU) (vecNormSq_nonneg _))
  rw [h2]
  exact le_add_of_nonneg_right h3

/-- The energy and the mass norm of the adjoint solution are at most the total cost. -/
theorem energy_norm_le_cost {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    {m : Contact d n → ℝ} {U c1 κ t : ℝ} (ht : 0 < t) (hU : 0 ≤ U)
    (hN : IsNetworkField U c1 κ A H) (hm0 : ∀ y, 0 ≤ m y) {a c : (Fin d → ℤ) → Vec d}
    (w : Contact d n → ℝ) (hw : ∀ y, w y = (Observation.flux a c).adjoint κ U t A m y) :
    (∑' z, ENNReal.ofReal (cellE A z (w - slopeData a z))) +
        ENNReal.ofReal (1 / t) * massNormSq m w ≤
      ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ U t A m z) ∧
    ∑' y, ENNReal.ofReal (t⁻¹ * m y * w y ^ 2) ≤
      ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ U t A m z) := by
  have hE0 : ∀ z, 0 ≤ cellE A z (w - slopeData a z) := fun z =>
    (hN.regular z).isNetwork.energy_nonneg _
  have hM0 : ∀ z, 0 ≤ faceSum z (fun x => m x * w x ^ 2) := fun z =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)
  have hcell := energy_add_le_cost (κ := κ) (t := t) (m := m) (A := A) hU w hw
  have hsplit : ∀ v : Contact d n → ℝ, (∀ x, 0 ≤ v x) → ∑' x, ENNReal.ofReal (v x) =
      ∑' z, ENNReal.ofReal (faceSum z v) := fun v hv => by
    rw [ENNReal.tsum_prod' (f := fun x : Contact d n => ENNReal.ofReal (v x))]
    exact tsum_congr fun z => by
      rw [tsum_fintype, faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => hv _]
  have h1 : ∑' y, ENNReal.ofReal (t⁻¹ * m y * w y ^ 2) =
      ENNReal.ofReal (1 / t) * massNormSq m w := by
    rw [massNormSq, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by
      rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_assoc]
  have hnorm : ENNReal.ofReal (1 / t) * massNormSq m w =
      ∑' z, ENNReal.ofReal (t⁻¹ * faceSum z (fun x => m x * w x ^ 2)) := by
    rw [massNormSq, hsplit _ fun x => mul_nonneg (hm0 _) (sq_nonneg _), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by
      rw [← ENNReal.ofReal_mul (by positivity), one_div]
  refine ⟨?_, ?_⟩
  · rw [hnorm, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [← ENNReal.ofReal_add (hE0 z) (mul_nonneg (inv_nonneg.2 ht.le) (hM0 z))]
    exact ENNReal.ofReal_le_ofReal (hcell z)
  · rw [h1, hnorm]
    refine ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal ?_
    exact le_trans (le_add_of_nonneg_left (hE0 z)) (hcell z)

/-- The cell energy of the walk of the transposed field is the energy of the field. -/
theorem cellEnergy_transposed (hd : 1 ≤ d) {A : (Fin d → ℤ) → CellMap d n}
    (hA : ∀ z, IsNetwork ((A z)ᵀ)) (L : RateNetwork (Fin d → ℤ) (Contact d n))
    (hL : L = globalNet fun z => (A z)ᵀ) (z : Fin d → ℤ) (v : Contact d n → ℝ) :
    L.cellEnergy z v = ENNReal.ofReal (cellE A z v) := by
  have hGN := GlobalNetwork.proof d n hd (fun z => (A z)ᵀ) hA
  rw [hL, hGN.2.2.2.1]
  change ENNReal.ofReal (energy (A z)ᵀ (cellVolt v z)) = ENNReal.ofReal (energy (A z) _)
  rw [energy_transpose]

/-- A flux observation changes the slope on finitely many rates only. -/
theorem finite_slope_rates {M : (Fin d → ℤ) → CellMap d n}
    (L : RateNetwork (Fin d → ℤ) (Contact d n)) (hL : L = globalNet M)
    {B : Finset (Fin d → ℤ)} {a : (Fin d → ℤ) → Vec d} (ha : ∀ z ∉ B, a z = 0) :
    {e : (Fin d → ℤ) × Contact d n × Contact d n |
      L.rate e.1 e.2.1 e.2.2 ≠ 0 ∧ slopeData a e.1 e.2.1 ≠ slopeData a e.1 e.2.2}.Finite := by
  refine Set.Finite.subset (s := (fun q : (Fin d → ℤ) × Terminal d n × Terminal d n =>
    (q.1, glue q.1 q.2.1, glue q.1 q.2.2)) '' (↑B ×ˢ Set.univ))
    ((B.finite_toSet.prod Set.finite_univ).image _) ?_
  rintro ⟨z, v, v'⟩ ⟨h1, h2⟩
  rw [hL] at h1
  obtain ⟨b, b', hb, hb'⟩ := exists_glue_of_rate_ne_zero h1
  have hz : z ∈ B := by
    by_contra hz
    exact h2 (by simp [slopeData, ha z hz, vecDot])
  exact ⟨(z, b, b'), ⟨hz, Set.mem_univ _⟩, by simp [hb, hb']⟩

theorem current_zero {c : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)}
    (hc : ∀ z ∉ B, c z = 0) (U : ℝ) :
    ∀ z ∉ B, (√U)⁻¹ • flatCurrent (n := n) (c z) = 0 := fun z hz => by
  funext i
  simp [hc z hz, flatCurrent, vecDot]

theorem finite_currentData {c : (Fin d → ℤ) → Vec d} {B : Finset (Fin d → ℤ)}
    (hc : ∀ z ∉ B, c z = 0) (U : ℝ) : (Function.support (currentData (n := n) U c)).Finite := by
  refine Set.Finite.subset (s := (fun q : (Fin d → ℤ) × Terminal d n => glue q.1 q.2) ''
    (↑B ×ˢ Set.univ)) ((B.finite_toSet.prod Set.finite_univ).image _) fun v hv => ?_
  obtain ⟨z, hz, b, hb⟩ := exists_of_glueSum_ne_zero (current_zero hc U) hv
  exact ⟨(z, b), ⟨hz, Set.mem_univ _⟩, hb⟩

/-- The facts on the mark for one sample. -/
theorem mark_facts (hd : 1 ≤ d) {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    {m : Contact d n → ℝ} {U c1 κ t : ℝ} {k : ℕ} (ht : 1 ≤ t) (hU : 0 ≤ U)
    (hN : IsNetworkField U c1 κ A H) (hS : IsSpeedMass c1 k A H m)
    (hN' : IsNetworkField U c1 κ (fun z => (A z)ᵀ) H)
    {B : Finset (Fin d → ℤ)} {a c : (Fin d → ℤ) → Vec d} (ha : ∀ z ∉ B, a z = 0)
    (hc : ∀ z ∉ B, c z = 0) (W : KilledWalk (Fin d → ℤ) (Contact d n))
    (hWdef : W = fieldWalk κ (fun z => (A z)ᵀ) m t)
    (Z : Contact d n → List (WalkStep (Fin d → ℤ) (Contact d n)) → ℝ)
    (hZ : ∀ y l, Z y l = W.mark (slopeData a) (currentData U c) y l)
    (w : Contact d n → ℝ) (hw : ∀ y, w y = (Observation.flux a c).adjoint κ U t A m y) :
    W.IsAdmissible ∧ (∀ y, W.Integrable y (Z y)) ∧ (∀ y, w y = W.expect y (Z y)) ∧
      ∑' y, ENNReal.ofReal (m y) * W.lexpect y (fun l => ENNReal.ofReal (Z y l ^ 2)) ≤
        ENNReal.ofReal (2 * t) *
          ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ U t A m z) ∧
      ∑' y, ENNReal.ofReal (t⁻¹ * m y * w y ^ 2) ≤
        ∑' z, ENNReal.ofReal ((Observation.flux a c).cost κ U t A m z) ∧
      ∀ y l, W.pathWeight y l ≠ 0 → Z y l ≠ 0 →
        ∃ v ∈ WalkPath.positions y l, ∃ z ∈ B, ∀ i, |v.1 i - z i| ≤ 1 := by
  classical
  have ht0 : 0 < t := by linarith
  have hGN := GlobalNetwork.proof d n hd (fun z => (A z)ᵀ) fun z => (hN'.regular z).isNetwork
  have hW : W.IsAdmissible := by
    rw [hWdef]
    exact (hGN.2.2.2.2.2.2 U c1 κ t H m hN' ht0 hS.area_le).1
  have hnet : W.net = globalNet (fun z => (A z)ᵀ) := by rw [hWdef, fieldWalk]
  have htime : W.time = t := by rw [hWdef, fieldWalk]
  have hmass : W.mass = m := by rw [hWdef, fieldWalk]
  have hmk := WalkMark.proof (Fin d → ℤ) (Contact d n) W hW (slopeData a) (currentData U c)
    (finite_slope_rates W.net hnet ha) (finite_currentData hc U)
  have hZf : Z = fun y l => W.mark (slopeData a) (currentData U c) y l :=
    funext fun y => funext fun l => hZ y l
  have hsrc : ∀ v, W.markSource (slopeData a) (currentData U c) v =
      (Observation.flux a c).source U A m v := fun v =>
    markSource_eq_source (fun z => (hN.regular z).isNetwork) W hnet hW.regular ha hc U m v
  have hmean : W.markMean (slopeData a) (currentData U c) = w := by
    funext v
    have h1 : w v = t * (fieldWalk κ (fun z => (A z)ᵀ) m t).resolvent
        (fun u => (Observation.flux a c).source U A m u / m u) v := by
      rw [hw, Observation.adjoint]
    rw [h1, ← hWdef, KilledWalk.markMean, htime, hmass]
    simp only [hsrc]
  have hm0 : ∀ y, 0 ≤ m y := fun y => (contactArea_pos d n).le.trans (hS.area_le y)
  have hcost := energy_norm_le_cost ht0 hU hN hm0 w hw
  refine ⟨hW, fun y => ?_, fun y => ?_, ?_, hcost.2, fun y l hl hz => ?_⟩
  · rw [hZf]
    exact (hmk.1 y).1
  · rw [hZf, ← hmean]
    exact (hmk.1 y).2.symm
  · have h2 : ∑' y, ENNReal.ofReal (m y) * W.lexpect y (fun l => ENNReal.ofReal (Z y l ^ 2)) ≤
        ENNReal.ofReal (2 * t) * (∑' z, W.net.cellEnergy z (fun x =>
          W.markMean (slopeData a) (currentData U c) x - slopeData a z x) +
          ENNReal.ofReal (1 / t) *
            massNormSq m (W.markMean (slopeData a) (currentData U c))) := by
      have h1 := hmk.2.1
      rw [htime, hmass] at h1
      rw [hZf, ← h1]
      exact le_self_add
    refine h2.trans ?_
    have h4 : ∀ z, W.net.cellEnergy z (fun x => w x - slopeData a z x) =
        ENNReal.ofReal (cellE A z (w - slopeData a z)) := fun z =>
      cellEnergy_transposed hd (fun z => (hN'.regular z).isNetwork) W.net hnet z _
    rw [hmean, tsum_congr h4]
    exact mul_le_mul' le_rfl hcost.1
  · by_contra h
    push Not at h
    have hf' : ∀ v, currentData (n := n) U c v / W.mass v ≠ 0 → ∃ z ∈ B, ∃ b : Terminal d n,
        glue z b = v := fun v hv =>
      exists_of_glueSum_ne_zero (current_zero hc U)
        (left_ne_zero_of_mul (div_eq_mul_inv _ (W.mass v) ▸ hv))
    obtain ⟨h1, h2⟩ := mark_parts_eq_zero hnet ha hf' l y hl h
    refine hz ?_
    rw [hZ, KilledWalk.mark, KilledWalk.timeIntegral, h1, h2, mul_zero, add_zero]

end HDHC.W8
