module

public import HDHC.Proofs.Compact.EllipsoidCells
public import HDHC.Defs.Three.Tests
public import HDHC.Proofs.Three.LongRecord.Constants
import HDHC.Proofs.Compact.ShapeAxioms.Forms
import HDHC.Proofs.Three.DeterminantRatio.LevelComparison
import HDHC.Proofs.Walk.EnvironmentTranspose

/-!
# Cells of ellipsoids, good trips and levels, for the targets on long walks

Helpers of the targets `TripVolume.Stmt`, `TripExit.Stmt` and `TestMoments.Stmt`: the sum of two
ellipsoidal sets of cells and a box, the number of cells, the positions of a path of trips, and the
facts on a level that follow from the threshold.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H3

variable {d n : ℕ} {S : Type*}

/-! ## Cells with center in an ellipsoid -/

/-- The cells with center in `a L B(0,1)`. -/
@[expose] def centerCells (L : Mat d) (a : ℝ) : Set (Fin d → ℤ) :=
  {z | intVec z ∈ ellipsoid 0 (a • L)}

theorem mem_cellsMeeting_iff (M : Mat d) (z : Fin d → ℤ) :
    z ∈ cellsMeeting (ellipsoid 0 M) ↔
      ∃ v ∈ closedCell d, ∃ w, vecNormSq w < 1 ∧ intVec z + v = M *ᵥ w := by
  simp only [cellsMeeting, ellipsoid, Set.mem_ofPred_eq, zero_add]

theorem zero_mem_cellsMeeting (M : Mat d) : (0 : Fin d → ℤ) ∈ cellsMeeting (ellipsoid 0 M) := by
  rw [mem_cellsMeeting_iff]
  refine ⟨0, fun i => by norm_num, 0, by simp [vecNormSq, vecDot], ?_⟩
  funext i
  simp [intVec]

/-- A vector of small maximum norm is in the unit ball of `L`, if `L B(0,1)` is large. -/
theorem exists_small_preimage {L : Mat d} (hd : 1 ≤ d) (hL : L.PosDef)
    (hr : HasRadiusGE L (10 * d)) {u : Vec d} {s : ℝ} (hs : 0 ≤ s) (hu : ∀ i, |u i| ≤ s) :
    ∃ w : Vec d, L *ᵥ w = u ∧ ‖WithLp.toLp 2 w‖ ≤ s / 10 := by
  refine ⟨L⁻¹ *ᵥ u, ?_, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (hL.det_pos.ne'.isUnit), one_mulVec]
  have h1 := hr (L⁻¹ *ᵥ u)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (hL.det_pos.ne'.isUnit), one_mulVec] at h1
  have h2 := h1.trans (vecNormSq_le_of_abs_le hu)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_toLp_sq]
  refine le_of_mul_le_mul_left (a := (10 * (d : ℝ)) ^ 2) (h2.trans ?_) (by positivity)
  have h3 : (d : ℝ) * s ^ 2 ≤ (d : ℝ) ^ 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hd1 two_ne_zero) (sq_nonneg s)
  exact h3.trans_eq (by ring)

theorem norm_toLp_lt_one {w : Vec d} (h : vecNormSq w < 1) : ‖WithLp.toLp 2 w‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_toLp_sq]
  exact h

/-- Two cells that meet ellipsoids of the sizes `a`, `b`, and a box, add to a cell of size
`a + b + ρ + 1`. -/
theorem add_mem_centerCells {L : Mat d} (hd : 1 ≤ d) (hL : L.PosDef)
    (hr : HasRadiusGE L (10 * d)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ρ : ℕ}
    {z₁ z₂ e : Fin d → ℤ} (h₁ : z₁ ∈ cellsMeeting (ellipsoid 0 (a • L)))
    (h₂ : z₂ ∈ cellsMeeting (ellipsoid 0 (b • L))) (he : ∀ i, |e i| ≤ (ρ : ℤ)) :
    z₁ + e + z₂ ∈ centerCells L (a + b + ρ + 1) := by
  obtain ⟨v₁, hv₁, w₁, hw₁, e₁⟩ := (mem_cellsMeeting_iff _ _).1 h₁
  obtain ⟨v₂, hv₂, w₂, hw₂, e₂⟩ := (mem_cellsMeeting_iff _ _).1 h₂
  obtain ⟨u, hu, hun⟩ := exists_small_preimage hd hL hr (u := intVec e - v₁ - v₂)
    (s := (ρ : ℝ) + 1) (by positivity) fun i => by
      have h3 : |(e i : ℝ)| ≤ ρ := by exact_mod_cast he i
      have h4 := abs_le.1 (hv₁ i)
      have h5 := abs_le.1 (hv₂ i)
      have h6 := abs_le.1 h3
      simp only [Pi.sub_apply, intVec, abs_le]
      constructor <;> linarith
  set lam : ℝ := a + b + ρ + 1 with hlam
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hl : 0 < lam := by linarith
  refine ⟨lam⁻¹ • (a • w₁ + b • w₂ + u), ?_, ?_⟩
  · have h3 : ‖WithLp.toLp 2 (lam⁻¹ • (a • w₁ + b • w₂ + u))‖ < 1 := by
      have e3 : WithLp.toLp 2 (lam⁻¹ • (a • w₁ + b • w₂ + u)) =
          lam⁻¹ • (a • WithLp.toLp 2 w₁ + b • WithLp.toLp 2 w₂ + WithLp.toLp 2 u) := rfl
      rw [e3, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hl, mul_one]
      refine lt_of_le_of_lt (norm_add₃_le) ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h4 := mul_le_of_le_one_right ha (norm_toLp_lt_one hw₁).le
      have h5 := mul_le_of_le_one_right hb (norm_toLp_lt_one hw₂).le
      linarith
    rw [← norm_toLp_sq]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).2 h3
  · rw [zero_add, mulVec_smul, smul_mulVec, smul_smul, inv_mul_cancel₀ hl.ne', one_smul,
      mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hu, ← smul_mulVec, ← smul_mulVec, ← e₁,
      ← e₂]
    funext i
    simp only [intVec, Pi.add_apply, Pi.sub_apply, Int.cast_add]
    ring

theorem volume_eucBall_le : volume (eucBall d) ≤ ENNReal.ofReal (2 ^ d) := by
  have h : eucBall d ⊆ Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1 := by
    intro w hw i _
    have h1 : w i * w i ≤ vecNormSq w :=
      Finset.single_le_sum (f := fun i => w i * w i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (h1.trans (le_of_lt hw)))
  refine (measure_mono h).trans_eq ?_
  rw [volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num [ENNReal.ofReal_pow]

/-- The number of cells with center in `a L B(0,1)`. -/
theorem ncard_centerCells_le {L : Mat d} (hL : L.PosDef) (hr : HasRadiusGE L 1) {a : ℝ}
    (ha : 0 < a) : (centerCells L a).Finite ∧
      ((centerCells L a).ncard : ℝ) ≤ (2 * (a + d)) ^ d * L.det := by
  have h1 := tsum_cells_le (x₀ := 0) hL hr ha (centerCells L a) fun z hz => hz
  rw [ENNReal.tsum_set_one, volume_ellipsoid, abs_of_pos hL.det_pos] at h1
  have h2 : ((centerCells L a).encard : ℝ≥0∞) ≤
      ENNReal.ofReal ((2 * (a + d)) ^ d * L.det) := by
    refine h1.trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl volume_eucBall_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hL.det_pos.le, ← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 1
    ring
  have hfin : (centerCells L a).Finite := by
    rw [← Set.encard_ne_top_iff]
    intro htop
    rw [htop] at h2
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h2)
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by have := hL.det_pos; positivity)).1 h2

theorem abs_le_of_mem_centerCells {L : Mat d} {a : ℝ} (ha : 0 ≤ a) {z : Fin d → ℤ}
    (hz : z ∈ centerCells L a) (i : Fin d) : |(z i : ℝ)| ≤ a * opNorm L := by
  obtain ⟨w, hw, h⟩ := hz
  have h1 := congrFun h i
  rw [zero_add, smul_mulVec, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (z i : ℝ) = a * (L *ᵥ w) i := h1
  rw [h2, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (LongRecord.abs_mulVec_le L w hw i) ha

/-! ## The positions of a path of trips -/

variable {ι V : Type*}

theorem endpoint_append (x : V) (l l' : List (WalkStep ι V)) :
    WalkPath.endpoint x (l ++ l') = WalkPath.endpoint (WalkPath.endpoint x l) l' := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => exact ih s.2

theorem mem_positions_append {x y : V} {l l' : List (WalkStep ι V)}
    (h : y ∈ WalkPath.positions x (l ++ l')) :
    y ∈ WalkPath.positions x l ∨ y ∈ WalkPath.positions (WalkPath.endpoint x l) l' := by
  induction l generalizing x with
  | nil => exact Or.inr h
  | cons s l ih =>
    have e : ∀ m : List (WalkStep ι V),
        WalkPath.positions x (s :: m) = x :: WalkPath.positions s.2 m := fun m => rfl
    rw [List.cons_append, e, List.mem_cons] at h
    rw [e, List.mem_cons]
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases ih h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'

theorem endpoint_mem_positions (x : V) (l : List (WalkStep ι V)) :
    WalkPath.endpoint x l ∈ WalkPath.positions x l := by
  induction l generalizing x with
  | nil => exact List.mem_singleton.2 rfl
  | cons s l ih => exact List.mem_cons_of_mem _ (ih s.2)

/-- A position of the joined trips is the start, or a position of one of the trips. -/
theorem mem_positions_flatten {x y : V} {L : List (List (WalkStep ι V))}
    (h : y ∈ WalkPath.positions x L.flatten) :
    y = x ∨ ∃ i < L.length, y ∈ WalkPath.positions (WalkPath.tripStart x L i) (L.getD i []) := by
  induction L generalizing x with
  | nil => exact Or.inl (List.mem_singleton.1 h)
  | cons l L ih =>
    rw [List.flatten_cons] at h
    have hstart : ∀ i, WalkPath.tripStart x (l :: L) (i + 1) =
        WalkPath.tripStart (WalkPath.endpoint x l) L i := fun i => by
      rw [WalkPath.tripStart, List.take_succ_cons, List.flatten_cons, endpoint_append]
      rfl
    have h0 : y ∈ WalkPath.positions x l →
        ∃ i < (l :: L).length,
          y ∈ WalkPath.positions (WalkPath.tripStart x (l :: L) i) ((l :: L).getD i []) :=
      fun hy => ⟨0, by simp, hy⟩
    rcases mem_positions_append h with h | h
    · exact Or.inr (h0 h)
    rcases ih h with h | ⟨i, hi, h⟩
    · exact Or.inr (h0 (h ▸ endpoint_mem_positions x l))
    · refine Or.inr ⟨i + 1, by simpa using hi, ?_⟩
      rw [hstart]
      exact h

/-- On good trips every visited cell is in (cell of the start of one of the trips) + `Q`. -/
theorem visited_of_isGoodTrips {G : Type*} [AddCommGroup G] {cell : V → G} {N : ℕ}
    {Q : Finset G} (h0 : 0 ∈ Q) (hN : 1 ≤ N) {x : V} {L : List (List (WalkStep ι V))}
    (h : WalkPath.IsGoodTrips cell N Q x L) {z : G}
    (hz : z ∈ WalkPath.visited cell x L.flatten) :
    ∃ i < N, z - cell (WalkPath.tripStart x L i) ∈ Q := by
  obtain ⟨y, hy, rfl⟩ := hz
  rcases mem_positions_flatten hy with hy | ⟨i, hi, hy⟩
  · refine ⟨0, hN, ?_⟩
    have e : WalkPath.tripStart x L 0 = x := rfl
    rwa [e, hy, sub_self]
  · exact ⟨i, lt_of_lt_of_le hi h.1, h.2 i hi _ ⟨y, hy, rfl⟩⟩

/-! ## Levels -/

/-- The radius is at least one and `L_U B(0,1)` contains the ball of radius `10 d`. -/
theorem level_shape {d : ℕ} {𝔟 : CompactBase} {E₀ : ℝ → ℝ → ℝ} {β e c E : ℝ} (hd : 3 ≤ d)
    (hE : IsThreshold d 𝔟 E₀) (hβ : IsShape β e) (hc : 1 ≤ c) (hEE : E₀ e c ≤ E)
    {n : ℕ} {S : Type} [MeasurableSpace S] [StandardBorelSpace S] {V : CellEnv d S} {K : ℝ}
    (hn : 1 ≤ n) (hK : 1 < K) (hV : IsCellEnv 𝔟 K V) {F : Level d n S} (hF : IsLevel V c F) :
    1 ≤ F.radius β e E K ∧ (F.L β e E K).PosDef ∧ HasRadiusGE (F.L β e E K) (10 * d) := by
  have h := hE.one_level β e c E hβ hc hEE n S V K hn hK hV F hF
  have hβ0 : 0 ≤ β := by linarith [hβ.half_lt]
  have h1 : 1 ≤ F.U ^ β := Real.one_le_rpow hF.one_le hβ0
  have hr : 1 ≤ F.radius β e E K := h1.trans h.1
  have hA : F.A.PosDef := by
    have hM := ThreeRatio.posDef_M hF
    have h2 : F.A.PosSemidef := psdSqrt_posSemidef F.M
    exact h2.posDef_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (CompactK1.isUnit_det_psdSqrt hM))
  refine ⟨hr, hA.smul (lt_of_lt_of_le one_pos hr), fun w => le_trans ?_ (h.2.1 w)⟩
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) ?_
  · exact le_mul_of_one_le_right (by positivity) h1
  · simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

theorem hasRadiusGE_one {d : ℕ} (hd : 1 ≤ d) {L : Mat d} (h : HasRadiusGE L (10 * d)) :
    HasRadiusGE L 1 := by
  intro w
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one ?_ 2) ?_) (h w)
  · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  · simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

/-- A level with a mass is an environment in both orientations. -/
theorem isEnvironment_side {d n : ℕ} {S : Type} [MeasurableSpace S]
    {s : WalkConst} {K : ℝ} {V : CellEnv d S} {F : Level d n S}
    {m : Sample d S → Contact d n → ℝ} {κ₀ : ℝ}
    (h : (F.walkEnv V m κ₀).IsEnvironment s K F.U) (side : Bool) :
    (F.sideEnv V m κ₀ side).IsEnvironment s K F.U ∧ (F.sideEnv V m κ₀ side).law = V.law ∧
      (F.sideEnv V m κ₀ side).mass = m := by
  cases side
  · exact ⟨h, rfl, rfl⟩
  · exact ⟨(EnvironmentTranspose.proof d n s S _ K F.U h).1, rfl, rfl⟩

end HDHC.H3
