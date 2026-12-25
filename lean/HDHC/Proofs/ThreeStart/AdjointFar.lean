module

public import HDHC.Statements.ThreeStart.AdjointFar
public import HDHC.Proofs.ThreeStart.AdjointFar.Paths
public import HDHC.Proofs.ThreeStart.AdjointFar.Reverse
public import HDHC.Proofs.ThreeStart.AdjointFar.Source
public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.VisitedCells.Paths
public import HDHC.Proofs.Walk.WalkInvariance.Paths
public import HDHC.Proofs.Walk.WalkResolvent

/-!
# The adjoint solution far from its data

Target `AdjointFar.Stmt`.

With the mark `Z` of (6.13) on the reversed walk, `w(x) = 𝔼_x Z` and
`Σ_x m_x 𝔼_x Z² ≤ 2 t 𝓑`. The mark vanishes on a path that stays away from the cells of the data,
and by (5.5) a path from a far contact comes near them with probability at most `c (t / r)^j`. So
`Σ_far m w² ≤ c t (t / r)^j 𝓑`, and (5.8) for the reversed walk gives the energy of the far cells.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace T4

variable {d n : ℕ}

/-- The paths from `x` that visit a cell next to a cell of `B`. -/
private def nearPaths (B : Set (Fin d → ℤ)) (x : Contact d n) :
    Set (List (WalkStep (Fin d → ℤ) (Contact d n))) :=
  {l | ∃ y ∈ WalkPath.positions x l, ∃ z ∈ B, y.1 ∈ latticeBox 1 z}

/-- A far contact reaches the data with small probability, by the moment of the range. -/
private theorem lexpect_nearPaths_le {W : KilledWalk (Fin d → ℤ) (Contact d n)}
    {B : Set (Fin d → ℤ)} {x : Contact d n} {j : ℕ} {cr t r : ℝ} (hr : 4 ≤ r)
    (hx : ∀ z ∈ B, r / 2 ≤ latticeSize (x.1 - z))
    (hrange : W.lexpectLifetimes 1 x (fun l =>
        ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst x l).ncard +
          Metric.diam (WalkPath.visited Prod.fst x l)) ^ j)) ≤ ENNReal.ofReal (cr * t ^ j)) :
    W.lexpect x ((nearPaths B x).indicator 1) ≤ ENNReal.ofReal (cr * t ^ j / (r / 4) ^ j) := by
  have hr4 : 0 < (r / 4) ^ j := pow_pos (by linarith) j
  have h1 : ENNReal.ofReal ((r / 4) ^ j) * W.lexpect x ((nearPaths B x).indicator 1) ≤
      ENNReal.ofReal (cr * t ^ j) := by
    refine le_trans ?_ hrange
    rw [W3.lexpectLifetimes_one, KilledWalk.lexpect, KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [mul_left_comm]
    refine mul_le_mul_right ?_ _
    by_cases hl : l ∈ nearPaths B x
    swap
    · simp [hl]
    rw [Set.indicator_of_mem hl, Pi.one_apply, mul_one]
    obtain ⟨y, hy, z, hz, hyz⟩ := hl
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) ?_ j)
    have hfin : (WalkPath.visited Prod.fst x l).Finite := by
      refine ((WalkPath.positions x l).finite_toSet.image Prod.fst).subset ?_
      rintro w ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    have h2 : dist x.1 y.1 ≤ Metric.diam (WalkPath.visited Prod.fst x l) :=
      Metric.dist_le_diam_of_mem hfin.isBounded ⟨x, List.mem_cons_self, rfl⟩ ⟨y, hy, rfl⟩
    have h3 := latticeSize_le_dist_add (x := x.1) hyz
    rw [Nat.cast_one] at h3
    have h4 := hx z hz
    have h5 : (0 : ℝ) ≤ (WalkPath.visited Prod.fst x l).ncard := Nat.cast_nonneg _
    linarith
  rw [ENNReal.ofReal_div_of_pos hr4, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.2 hr4).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h1

/-- The mark vanishes on a path of positive weight that stays away from the data. -/
private theorem mem_nearPaths_of_mark_ne_zero (hM : WalkMark.Stmt)
    {A : (Fin d → ℤ) → CellMap d n} {κ₀ U t : ℝ}
    {m : Contact d n → ℝ}
    (hW : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).IsAdmissible) {B : Set (Fin d → ℤ)}
    {a c' : (Fin d → ℤ) → Vec d} (ho : (Observation.flux a c').SupportedIn B)
    (hfin : {e : (Fin d → ℤ) × Contact d n × Contact d n |
      (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).net.rate e.1 e.2.1 e.2.2 ≠ 0 ∧
        dataVolt a e.1 e.2.1 ≠ dataVolt a e.1 e.2.2}.Finite)
    (hk : (dataCurrent (n := n) U c').support.Finite) (x : Contact d n)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n)))
    (hp : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).pathWeight x l ≠ 0)
    (hZ : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).mark (dataVolt a) (dataCurrent U c') x l ≠ 0) :
    l ∈ nearPaths B x := by
  by_contra hl
  refine hZ ((hM _ _ _ hW _ _ hfin hk).2.2.2 x l ?_ ?_)
  · intro l₁ l₂ c y h
    have hstep := stepWeight_ne_zero_of_pathWeight (fieldWalk κ₀ (fun z => (A z)ᵀ) m t) l₁ x
      (h ▸ hp)
    have hrate := rate_ne_zero_of_stepWeight _ hstep
    obtain ⟨b₁, b₂, _, h2⟩ := W3.exists_glue_of_rate_ne_zero
      (A := fun z => (A z)ᵀ) hrate
    have hc : c ∉ B := by
      intro hc
      refine hl ⟨y, ?_, c, hc, h2 ▸ W3.glue_fst_mem c b₂⟩
      rw [h]
      simp [WalkPath.positions]
    rw [dataVolt_eq_zero (ho c hc).1, dataVolt_eq_zero (ho c hc).1]
  · intro y hy
    by_contra hk0
    obtain ⟨z, hz, b, hb⟩ := exists_cell_of_dataCurrent_ne_zero (fun z hz => (ho z hz).2) hk0
    exact hl ⟨y, hy, z, hz, hb ▸ W3.glue_fst_mem z b⟩

/-- The weighted square of `w` on the contacts far from the data. -/
private theorem tsum_far_sq_le (hM : WalkMark.Stmt) {A : (Fin d → ℤ) → CellMap d n}
    (hA : ∀ z, IsNetwork (A z)) {κ₀ U t : ℝ} {m : Contact d n → ℝ}
    (hW : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).IsAdmissible) {B : Set (Fin d → ℤ)}
    (hB : B.Finite) {a c' : (Fin d → ℤ) → Vec d} (ho : (Observation.flux a c').SupportedIn B)
    {j : ℕ} {cr r : ℝ} (hr : 4 ≤ r)
    (hrange : ∀ x : Contact d n, (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).lexpectLifetimes 1 x (fun l =>
        ENNReal.ofReal ((1 + (WalkPath.visited Prod.fst x l).ncard +
          Metric.diam (WalkPath.visited Prod.fst x l)) ^ j)) ≤ ENNReal.ofReal (cr * t ^ j)) :
    ∑' x : Contact d n, (farCells B (r / 2)).indicator (fun _ => ENNReal.ofReal
        (m x * (Observation.flux a c').adjoint κ₀ U t A m x ^ 2)) x.1 ≤
      ENNReal.ofReal (cr * t ^ j / (r / 4) ^ j) *
        (ENNReal.ofReal (2 * t) *
          (Observation.flux a c').adjointEnergy κ₀ U t A m) := by
  classical
  set W := fieldWalk κ₀ (fun z => (A z)ᵀ) m t with hWdef
  set w := (Observation.flux a c').adjoint κ₀ U t A m with hwdef
  have hfin : {e : (Fin d → ℤ) × Contact d n × Contact d n |
      W.net.rate e.1 e.2.1 e.2.2 ≠ 0 ∧ dataVolt a e.1 e.2.1 ≠ dataVolt a e.1 e.2.2}.Finite := by
    refine (hB.biUnion fun z _ => ((Set.finite_range (glue (n := n) z)).prod
      (Set.finite_range (glue (n := n) z))).image fun p => (z, p)).subset ?_
    rintro ⟨z, x, y⟩ ⟨hr', ha⟩
    have hz : z ∈ B := by
      by_contra hz
      exact ha (by rw [dataVolt_eq_zero (ho z hz).1, dataVolt_eq_zero (ho z hz).1])
    obtain ⟨b₁, b₂, h1, h2⟩ := W3.exists_glue_of_rate_ne_zero (A := fun z => (A z)ᵀ) hr'
    exact Set.mem_biUnion (x := z) hz ⟨(x, y), ⟨⟨b₁, h1⟩, ⟨b₂, h2⟩⟩, rfl⟩
  have hk : (dataCurrent (n := n) U c').support.Finite := by
    refine (hB.biUnion fun z _ => Set.finite_range (glue (n := n) z)).subset fun x hx => ?_
    obtain ⟨z, hz, b, hb⟩ := exists_cell_of_dataCurrent_ne_zero (fun z hz => (ho z hz).2) hx
    exact Set.mem_biUnion (x := z) hz ⟨b, hb⟩
  have hmark := hM _ _ W hW (dataVolt a) (dataCurrent U c') hfin hk
  have hmean : ∀ x, W.markMean (dataVolt a) (dataCurrent U c') x = w x := by
    intro x
    rw [KilledWalk.markMean, hWdef, markSource_eq_source hA]
    rfl
  -- the sum identity bounds the second moment of the mark
  have hsum : ∑' x, ENNReal.ofReal (m x) *
        W.lexpect x (fun l => ENNReal.ofReal (W.mark (dataVolt a) (dataCurrent U c') x l ^ 2)) ≤
      ENNReal.ofReal (2 * t) * (Observation.flux a c').adjointEnergy κ₀ U t A m := by
    refine le_trans le_self_add (hmark.2.1.le.trans (le_of_eq ?_))
    have hmean' : W.markMean (dataVolt a) (dataCurrent U c') = w := funext hmean
    have hcell : ∀ z, W.net.cellEnergy z (fun x => w x - dataVolt a z x) =
        ENNReal.ofReal (energy (A z)
          (cellVolt w z - cellFlatVolt ((Observation.flux a c').slope z))) := by
      intro z
      have h1 := W3.cellEnergy_globalNet (A := fun z => (A z)ᵀ) z (hA z).transpose
        (fun x => w x - dataVolt a z x)
      rw [show W.net = globalNet fun z => (A z)ᵀ from rfl, h1, cellE, energy_transpose]
      have h2 : cellVolt (fun x => w x - dataVolt a z x) z =
          cellVolt w z - cellFlatVolt (a z) := by
        rw [← cellVolt_dataVolt (n := n) a z]
        rfl
      rw [h2]
      rfl
    rw [hmean']
    simp only [hcell, Observation.adjointEnergy, one_div, ← hwdef]
    rfl
  have hpt : ∀ x : Contact d n, x.1 ∈ farCells B (r / 2) →
      ENNReal.ofReal (w x ^ 2) ≤ ENNReal.ofReal (cr * t ^ j / (r / 4) ^ j) *
        W.lexpect x (fun l => ENNReal.ofReal (W.mark (dataVolt a) (dataCurrent U c') x l ^ 2)) := by
    intro x hx
    set Z := W.mark (dataVolt a) (dataCurrent U c') x with hZ
    have h1 : w x = W.expect x Z := by
      rw [← hmean, (hmark.1 x).2]
    have h2 : ENNReal.ofReal |w x| ≤ W.lexpect x fun l => ENNReal.ofReal |Z l| := by
      rw [h1]
      exact (ENNReal.ofReal_le_ofReal (WalkW2.abs_expect_le hW x Z)).trans
        ENNReal.ofReal_toReal_le
    have h3 : (W.lexpect x fun l => ENNReal.ofReal |Z l|) ^ 2 ≤
        (W.lexpect x fun l => ENNReal.ofReal (Z l ^ 2)) *
          W.lexpect x ((nearPaths B x).indicator 1) := by
      have hs : ∀ l, ENNReal.ofReal |Z l| ^ 2 = ENNReal.ofReal (Z l ^ 2) := fun l => by
        rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      simp only [KilledWalk.lexpect, ← hs]
      refine sq_tsum_mul_le _ _ _ fun l hp hF => ?_
      refine mem_nearPaths_of_mark_ne_zero hM hW ho hfin hk x l hp fun h0 => hF ?_
      rw [← hZ] at h0
      simp [h0]
    have h4 := lexpect_nearPaths_le (W := W) hr hx (hrange x)
    calc ENNReal.ofReal (w x ^ 2) = ENNReal.ofReal |w x| ^ 2 := by
          rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      _ ≤ _ := (pow_le_pow_left' h2 2).trans (h3.trans (mul_le_mul_right h4 _))
      _ = _ := mul_comm _ _
  refine le_trans (ENNReal.tsum_le_tsum (g := fun x => ENNReal.ofReal (cr * t ^ j / (r / 4) ^ j) *
    (ENNReal.ofReal (m x) *
      W.lexpect x (fun l => ENNReal.ofReal (W.mark (dataVolt a) (dataCurrent U c') x l ^ 2))))
    fun x => ?_) ?_
  · by_cases hx : x.1 ∈ farCells B (r / 2)
    swap
    · simp [hx]
    have hm0 : 0 ≤ m x := (hW.mass_pos x).le
    rw [Set.indicator_of_mem hx, ENNReal.ofReal_mul hm0, mul_left_comm]
    exact mul_le_mul_right (hpt x hx) _
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hsum _

end T4

open T4 in
theorem AdjointFar.proof : AdjointFar.Stmt := by
  have hM := WalkMark.proof
  have hC := CellEnergyBound.proof
  intro d j k c₁ hd _ hc₁
  have hd1 : 1 ≤ d := by omega
  obtain ⟨cr, hcr⟩ := (WalkRange.proof d 1 hd1).1 j
  set N : ℕ := (latticeBox (101 * d) (0 : Fin d → ℤ)).card with hN
  set c : ℝ := 3 * N * 4 ^ j * max cr 0 + 202 * d + 1 with hc
  have hcr0 : 0 ≤ max cr 0 := le_max_right _ _
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hC0 : 0 ≤ 3 * (N : ℝ) * 4 ^ j * max cr 0 := by positivity
  refine ⟨c, by rw [hc]; linarith, ?_⟩
  intro n U κ₀ t A H m hA hm ht a c' B hB o ho r hr
  have hr202 : 202 * (d : ℝ) ≤ r := by rw [hc] at hr; linarith
  have hr4 : 4 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hAt := hA.transpose
  have hmt := speedMass_reverse hm
  have hW : (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).IsAdmissible :=
    W3.isAdmissible_fieldWalk hd1 hAt ht0 hm.area_le
  have hfar := tsum_far_sq_le hM hnet (U := U) hW hB ho (j := j) (cr := max cr 0) hr4
    fun x => (hcr n k U κ₀ c₁ c₁ _ H m hAt hmt t ht x).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  set w := o.adjoint κ₀ U t A m with hw
  have hm0 : ∀ x, 0 ≤ m x := fun x => (hW.mass_pos x).le
  set g : (Fin d → ℤ) → ℝ := fun z => faceSum z fun x => m x * w x ^ 2 with hg
  have hg0 : ∀ z, 0 ≤ g z := fun z =>
    Finset.sum_nonneg fun s _ => mul_nonneg (hm0 _) (sq_nonneg _)
  set G : (Fin d → ℤ) → ℝ≥0∞ :=
    (farCells B (r / 2)).indicator (fun z => ENNReal.ofReal (g z)) with hG
  -- the sum over the far contacts, by cells
  have hGsum : ∑' z, G z = ∑' x : Contact d n, (farCells B (r / 2)).indicator
      (fun _ => ENNReal.ofReal (m x * w x ^ 2)) x.1 := by
    rw [ENNReal.tsum_prod' (f := fun x : Contact d n => (farCells B (r / 2)).indicator
      (fun _ => ENNReal.ofReal (m x * w x ^ 2)) x.1)]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ farCells B (r / 2)
    · simp only [hG, Set.indicator_of_mem hz, hg, faceSum]
      rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun s _ =>
        mul_nonneg (hm0 _) (sq_nonneg _)]
    · simp [hG, hz]
  -- one far cell
  have hcellbound : ∀ z ∈ farCells B r,
      ENNReal.ofReal (cellE A z w + t⁻¹ * faceSum z fun x => m x * w x ^ 2) ≤
        ENNReal.ofReal (3 / 2) * ∑ z' ∈ latticeBox (101 * d) z, G z' := by
    intro z hz
    have hGz : ∀ z' ∈ latticeBox (101 * d) z, G z' = ENNReal.ofReal (g z') := by
      intro z' hz'
      refine Set.indicator_of_mem (s := farCells B (r / 2)) (fun b hb => ?_) _
      have h1 := hz b hb
      have h2 := latticeSize_sub_le z z' b
      have h3 := latticeSize_sub_le_of_mem hz'
      have h4 : (latticeSize (z - b) : ℝ) ≤ 101 * d + latticeSize (z' - b) := by
        exact_mod_cast h2.trans (Nat.add_le_add_right h3 _)
      linarith
    rw [Finset.sum_congr rfl hGz, ← ENNReal.ofReal_sum_of_nonneg fun z' _ => hg0 z',
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨h, hplate, _⟩ := hm.plates
    have htr : (fun z' => ((A z')ᵀ)ᵀ) = A := by
      funext z'
      exact transpose_transpose _
    have hplate' : IsPlate (globalNet fun z' => ((A z')ᵀ)ᵀ) z (h z) := by
      rw [htr]
      exact hplate z
    have h1 := (hC d n k U κ₀ c₁ c₁ _ H m hd1 hAt hmt z (h z) hplate' w).2 t⁻¹
      (inv_nonneg.2 ht0.le) fun x hx => by
        have hsrc : o.source U A m x = 0 := by
          by_contra hne
          obtain ⟨z', hz', b, hb⟩ := exists_cell_of_source_ne_zero ho hne
          refine hx ((hplate z).zero x ?_)
          have h2 := hz z' hz'
          have h3 : (latticeSize (z - z') : ℝ) ≤ ‖intVec z - intVec z'‖ := by
            have : latticeSize (z - z') ≤ ⌊‖intVec z - intVec z'‖⌋₊ := by
              refine Finset.sup_le fun i _ => Nat.le_floor ?_
              have h4 := norm_le_pi_norm (intVec z - intVec z') i
              rw [Nat.cast_natAbs]
              simpa [intVec, Real.norm_eq_abs] using h4
            exact (Nat.cast_le.2 this).trans (Nat.floor_le (norm_nonneg _))
          have h5 : ‖x.point - intVec z'‖ ≤ 1 / 2 := by
            refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
            have := W3.abs_point_le z' b i
            rw [hb] at this
            simpa [intVec, Real.norm_eq_abs] using this
          have h6 := norm_sub_le_norm_sub_add_norm_sub (intVec z) x.point (intVec z')
          rw [norm_sub_rev (intVec z) x.point] at h6
          linarith
        have hres := (WalkResolvent.proof _ _ _ hW).1
          (fun y => o.source U A m y / m y) (fun y => by
            have hsupp : (Function.support fun y => o.source U A m y / m y).Finite := by
              refine (hB.biUnion fun z _ => Set.finite_range (glue (n := n) z)).subset
                fun y hy => ?_
              obtain ⟨z', hz', b, hb⟩ := exists_cell_of_source_ne_zero ho
                (left_ne_zero_of_mul (a := o.source U A m y) (b := (m y)⁻¹) hy)
              exact Set.mem_biUnion (x := z') hz' ⟨b, hb⟩
            obtain ⟨M, hM'⟩ := (hsupp.image fun y => |o.source U A m y / m y|).bddAbove
            refine lt_of_le_of_lt (WalkW2.lresolvent_abs_le hW (b := max M 0) (fun y' => ?_) y)
              ENNReal.ofReal_lt_top
            by_cases hy' : o.source U A m y' / m y' = 0
            · rw [hy', abs_zero]
              exact le_max_right _ _
            · exact (hM' ⟨y', hy', rfl⟩).trans (le_max_left _ _)) x
        set R := (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).resolvent
          fun y => o.source U A m y / m y with hR
        have hwR : w = fun y => t * R y := rfl
        have hop : (globalNet fun z => (A z)ᵀ).op w x =
            t * (globalNet fun z => (A z)ᵀ).op R x := by
          rw [hwR, RateNetwork.op, RateNetwork.op, ← tsum_mul_left]
          exact tsum_congr fun e => by ring
        change (globalNet fun z => (A z)ᵀ).op R x + 1 / t * m x * R x =
          1 / t * m x * (o.source U A m x / m x) at hres
        rw [hsrc, zero_div, mul_zero] at hres
        rw [hop, hwR]
        have h7 : t * (globalNet fun z => (A z)ᵀ).op R x + t⁻¹ * m x * (t * R x) =
            t * ((globalNet fun z => (A z)ᵀ).op R x + 1 / t * m x * R x) := by ring
        rw [h7, hres, mul_zero]
    have hE : cellE (fun z => (A z)ᵀ) z w = cellE A z w := energy_transpose _ _
    rw [hE] at h1
    have h8 : g z ≤ ∑ z' ∈ latticeBox (101 * d) z, g z' := by
      refine Finset.single_le_sum (fun z' _ => hg0 z') ?_
      simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
      exact ⟨fun i => by omega, fun i => by omega⟩
    have h9 : t⁻¹ * g z ≤ 1 * g z :=
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ ht) (hg0 z)
    change cellE A z w + t⁻¹ * g z ≤ _
    change cellE A z w ≤ 1 / 2 * ∑ z' ∈ latticeBox (101 * d) z, g z' at h1
    linarith
  calc ∑' z : farCells B r, ENNReal.ofReal (cellE A z w +
          t⁻¹ * faceSum z fun x => m x * w x ^ 2)
      ≤ ∑' z : farCells B r, ENNReal.ofReal (3 / 2) *
          ∑ z' ∈ latticeBox (101 * d) (z : Fin d → ℤ), G z' :=
        ENNReal.tsum_le_tsum fun z => hcellbound z z.2
    _ ≤ ∑' z, ENNReal.ofReal (3 / 2) * ∑ z' ∈ latticeBox (101 * d) z, G z' :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := (Subtype.val : farCells B r → Fin d → ℤ))
          Subtype.val_injective
          fun z => ENNReal.ofReal (3 / 2) * ∑ z' ∈ latticeBox (101 * d) z, G z'
    _ ≤ ENNReal.ofReal (3 / 2) * (N * ∑' z, G z) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (tsum_sum_latticeBox_le _ G) _
    _ ≤ ENNReal.ofReal (3 / 2) * (N * (ENNReal.ofReal (max cr 0 * t ^ j / (r / 4) ^ j) *
          (ENNReal.ofReal (2 * t) * o.adjointEnergy κ₀ U t A m))) := by
        rw [hGsum]
        exact mul_le_mul_right (mul_le_mul_right hfar _) _
    _ ≤ ENNReal.ofReal (c * t * (t / r) ^ j) * o.adjointEnergy κ₀ U t A m := by
        have h1 : 0 ≤ max cr 0 * t ^ j / (r / 4) ^ j :=
          div_nonneg (mul_nonneg hcr0 (by positivity)) (pow_nonneg (by linarith) _)
        have h2 : ENNReal.ofReal (3 / 2) * ((N : ℝ≥0∞) *
              (ENNReal.ofReal (max cr 0 * t ^ j / (r / 4) ^ j) * ENNReal.ofReal (2 * t))) =
            ENNReal.ofReal (3 / 2 * (N * (max cr 0 * t ^ j / (r / 4) ^ j * (2 * t)))) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
            ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_mul h1,
            ENNReal.ofReal_natCast]
        rw [← mul_assoc (ENNReal.ofReal (max cr 0 * t ^ j / (r / 4) ^ j)),
          ← mul_assoc (N : ℝ≥0∞), ← mul_assoc (ENNReal.ofReal (3 / 2)), h2]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h3 : 3 / 2 * ((N : ℝ) * (max cr 0 * t ^ j / (r / 4) ^ j * (2 * t))) =
            (3 * N * 4 ^ j * max cr 0) * t * (t / r) ^ j := by
          rw [div_pow, div_pow]
          field_simp
        rw [h3]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ht0.le)
          (pow_nonneg (div_nonneg ht0.le hr0.le) _)
        rw [hc]
        linarith

end HDHC
