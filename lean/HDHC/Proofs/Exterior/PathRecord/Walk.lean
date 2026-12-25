module

public import HDHC.Defs.Exterior.Cut
public import HDHC.Proofs.Walk.WalkRecordStart
public import HDHC.Proofs.Walk.RecordLocality.Sequences

/-!
# The reversed walk of a cut as an adaptive procedure

The walk of the mark is the reversed primed walk, with the rates `𝖠'^T` and the mass `m'`. Its rates
and masses at a contact are functions of the data in the cells near the contact. So
`WalkRecordStart` reads one lifetime of it, from a start chosen in a face `P_z`, and stops it when
it leaves a box. The law of the record is then a sum over the contact at which the path starts.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

noncomputable section

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} (C : ThinCut D)

/-- The walk of the mark: the rates `𝖠'^T`, the mass `m'` and the mean lifetime `t`. -/
def pathWalk (X : C.Input) : KilledWalk (Fin 4 → ℤ) (Contact 4 n) :=
  fieldWalk C.κ₁ (fun z => (C.field X z)ᵀ) (C.mass X) D.t

theorem measurable_cutField (hF : ∀ a b, Measurable fun s => D.F.net s a b)
    (hG : ∀ a b, Measurable fun s => D.G.net s a b) (z : Fin 4 → ℤ) (a b : Terminal 4 n) :
    Measurable fun X : C.Input => C.field X z a b := by
  have hF' : ∀ (i : D.CutIndex C.lam C.r₀) a b, Measurable fun X : C.Input => D.F.net (X i) a b :=
    fun i a b => (hF a b).comp (measurable_pi_apply i)
  have hG' : ∀ (i : D.CutIndex C.lam C.r₀) a b, Measurable fun X : C.Input => D.G.net (X i) a b :=
    fun i a b => (hG a b).comp (measurable_pi_apply i)
  by_cases h : z ∈ D.gaps C.lam C.r₀
  · simp only [ThinCut.field, dite_eq_left h]
    exact measurable_const
  simp only [ThinCut.field, dite_eq_right h]
  by_cases h2 : z ∈ latticeNbhd C.r₁ (D.gaps C.lam C.r₀)
  · simp only [ite_eq_left h2, ThinData.companion]
    cases D.side
    · exact (hG' _ a b).const_mul _
    · exact (hG' _ b a).const_mul _
  simp only [ite_eq_right h2, ThinData.env]
  cases D.side
  · exact (hF' _ a b).const_mul _
  · exact (hF' _ b a).const_mul _

theorem cutField_congr {X X' : C.Input} {z : Fin 4 → ℤ}
    (h : ∀ hz : z ∉ D.gaps C.lam C.r₀, X ⟨z, hz⟩ = X' ⟨z, hz⟩) : C.field X z = C.field X' z := by
  by_cases hz : z ∈ D.gaps C.lam C.r₀
  · simp only [ThinCut.field, dite_eq_left hz]
  · simp only [ThinCut.field, dite_eq_right hz, h hz]

theorem measurable_pathRate (hF : ∀ a b, Measurable fun s => D.F.net s a b)
    (hG : ∀ a b, Measurable fun s => D.G.net s a b) (c : Fin 4 → ℤ) (x y : Contact 4 n) :
    Measurable fun X : C.Input => (pathWalk C X).net.rate c x y := by
  change Measurable fun X : C.Input => ∑ a, ∑ b,
    if glue c a = x ∧ glue c b = y ∧ a ≠ b then (-((C.field X c)ᵀ a b)).toNNReal else 0
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  split_ifs
  · exact (measurable_cutField C hF hG c b a).neg.real_toNNReal
  · exact measurable_const

/-- The cells outside the gaps at distance at most `k` from the cell `z`. -/
def cellsNear (k : ℕ) (z : Fin 4 → ℤ) : Finset (D.CutIndex C.lam C.r₀) := by
  classical exact (latticeBox k z).subtype fun w => w ∉ D.gaps C.lam C.r₀

theorem mem_cellsNear {k : ℕ} {z : Fin 4 → ℤ} {i : D.CutIndex C.lam C.r₀} :
    i ∈ cellsNear C k z ↔ i.1 ∈ latticeBox k z := by
  classical
  simp [cellsNear]

theorem mem_latticeBox_iff {k : ℕ} {z w : Fin 4 → ℤ} :
    w ∈ latticeBox k z ↔ ∀ i, z i - k ≤ w i ∧ w i ≤ z i + k := by
  simp only [latticeBox, Finset.mem_Icc, Pi.le_def]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

/-- A cell of a contact is at distance at most one from the cell of the contact. -/
theorem glue_mem_latticeBox {k : ℕ} (hk : 1 ≤ k) (c : Fin 4 → ℤ) (a : Terminal 4 n) :
    c ∈ latticeBox k (glue c a).1 := by
  refine mem_latticeBox_iff.2 fun i => ?_
  unfold glue
  dsimp only
  split_ifs
  · constructor <;> omega
  · have h1 : 0 ≤ (Pi.single a.dir 1 : Fin 4 → ℤ) i ∧ (Pi.single a.dir 1 : Fin 4 → ℤ) i ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs <;> omega
    simp only [Pi.sub_apply]
    constructor <;> omega

theorem pathWalk_local {c : ℝ} {k : ℕ} (hc : IsCut c k C) (x : Contact 4 n) (X X' : C.Input)
    (h : ∀ i ∈ cellsNear C (k + 1) x.1, X i = X' i) :
    (pathWalk C X).mass x = (pathWalk C X').mass x ∧
      ∀ z y, (pathWalk C X).net.rate z x y = (pathWalk C X').net.rate z x y := by
  refine ⟨hc.mass_local X X' x fun z hz => h z ((mem_cellsNear C).2 ?_), fun z y => ?_⟩
  · rw [mem_latticeBox_iff] at hz ⊢
    intro i
    have := hz i
    omega
  change (∑ a, ∑ b, if glue z a = x ∧ glue z b = y ∧ a ≠ b then
      (-((C.field X z)ᵀ a b)).toNNReal else 0) =
    ∑ a, ∑ b, if glue z a = x ∧ glue z b = y ∧ a ≠ b then
      (-((C.field X' z)ᵀ a b)).toNNReal else 0
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with ha
  swap
  · rfl
  have hz : z ∈ latticeBox (k + 1) x.1 := by
    rw [← ha.1]
    exact glue_mem_latticeBox (by omega) z a
  rw [cutField_congr C fun hg => h ⟨z, hg⟩ ((mem_cellsNear C).2 hz)]

/-! ## The start -/

open Classical in
/-- The probability of the start: a face `P_z`, `z ∈ Z`, uniformly, then a contact of `P_z` with
the probabilities `m'_x / m'(P_z)`. -/
def startWeight (Z : Finset (Fin 4 → ℤ)) (X : C.Input) (x : Contact 4 n) : ℝ≥0∞ :=
  if x.1 ∈ Z then
    (Z.card : ℝ≥0∞)⁻¹ * ENNReal.ofReal (C.mass X x / faceSum x.1 (C.mass X)) else 0

open Classical in
/-- The contacts of the face `P_z` with the probabilities `m'_x / m'(P_z)`. -/
def faceWeight (X : C.Input) (z : Fin 4 → ℤ) (x : Contact 4 n) : ℝ≥0∞ :=
  if x.1 = z then ENNReal.ofReal (C.mass X x / faceSum z (C.mass X)) else 0

theorem tsum_face (f : Contact 4 n → ℝ≥0∞) (z : Fin 4 → ℤ) (h : ∀ x, x.1 ≠ z → f x = 0) :
    ∑' x, f x = ∑ s : FacePlace 4 n, f (z, s) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image fun s : FacePlace 4 n => (z, s))]
  · exact Finset.sum_image fun a _ b _ hab => (Prod.mk.inj hab).2
  · intro x hx
    refine h x fun h1 => hx (Finset.mem_image.2 ⟨x.2, Finset.mem_univ _, ?_⟩)
    rw [← h1]

theorem faceSum_pos {X : C.Input} (hn : ∀ x : Contact 4 n, 0 < C.mass X x) (z : Fin 4 → ℤ) :
    0 < faceSum z (C.mass X) := by
  have : Nonempty (FacePlace 4 n) := ⟨⟨0, fun _ => ⟨0, by positivity⟩⟩⟩
  exact Finset.sum_pos (fun s _ => hn _) Finset.univ_nonempty

theorem tsum_faceWeight {X : C.Input} (hm : ∀ x : Contact 4 n, 0 < C.mass X x)
    (z : Fin 4 → ℤ) : ∑' x, faceWeight C X z x = 1 := by
  have h0 := faceSum_pos C hm z
  rw [tsum_face (faceWeight C X z) z fun x hx => ite_eq_right hx]
  simp only [faceWeight, ite_eq_left]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => div_nonneg (hm _).le h0.le,
    ← Finset.sum_div]
  change ENNReal.ofReal (faceSum z (C.mass X) / faceSum z (C.mass X)) = 1
  rw [div_self h0.ne', ENNReal.ofReal_one]

theorem measurable_faceSum_mass {c : ℝ} {k : ℕ} (hc : IsCut c k C) (z : Fin 4 → ℤ) :
    Measurable fun X => faceSum z (C.mass X) :=
  Finset.measurable_sum _ fun _ _ => hc.measurable_mass _

theorem measurable_faceWeight {c : ℝ} {k : ℕ} (hc : IsCut c k C) (z : Fin 4 → ℤ)
    (x : Contact 4 n) : Measurable fun X => faceWeight C X z x := by
  unfold faceWeight
  split_ifs
  · exact ((hc.measurable_mass x).div (measurable_faceSum_mass C hc z)).ennreal_ofReal
  · exact measurable_const

theorem faceWeight_local {c : ℝ} {k : ℕ} (hc : IsCut c k C) (z : Fin 4 → ℤ) (X X' : C.Input)
    (h : ∀ i ∈ cellsNear C k z, X i = X' i) : faceWeight C X z = faceWeight C X' z := by
  have hm : ∀ s : FacePlace 4 n, C.mass X (z, s) = C.mass X' (z, s) := fun s =>
    hc.mass_local X X' (z, s) fun i hi => h i ((mem_cellsNear C).2 hi)
  have hs : faceSum z (C.mass X) = faceSum z (C.mass X') := Finset.sum_congr rfl fun s _ => hm s
  funext x
  unfold faceWeight
  split_ifs with hx
  swap
  · rfl
  obtain ⟨w, s⟩ := x
  dsimp only at hx
  subst hx
  rw [hm, hs]

/-! ## The record -/

/-- What the procedure reports about a path: the start and the stopped path. -/
structure PathReader (Z : Finset (Fin 4 → ℤ)) (Dx : Set (Contact 4 n)) (k : ℕ) where
  Ξ : Type
  [mΞ : MeasurableSpace Ξ]
  [sΞ : StandardBorelSpace Ξ]
  ν : Measure Ξ
  prob : IsProbabilityMeasure ν
  P : Procedure Ξ fun _ : D.CutIndex C.lam C.r₀ => S
  start : Record Ξ (fun _ : D.CutIndex C.lam C.r₀ => S) → Option ((Fin 4 → ℤ) × Contact 4 n)
  path : Record Ξ (fun _ : D.CutIndex C.lam C.r₀ => S) →
    List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n)))
  measurable_start : ∀ s, MeasurableSet (start ⁻¹' {s})
  measurable_path : ∀ L, MeasurableSet (path ⁻¹' {L})
  transfer : ∀ X, (pathWalk C X).IsAdmissible → ∀ G : Contact 4 n →
    List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) → ℝ≥0∞,
    ∫⁻ ξ, (start (P.record ξ X)).elim 0 (fun a => G a.2 (path (P.record ξ X))) ∂ν =
      ∑' x, startWeight C Z X x *
        (pathWalk C X).lexpect x fun l => G x [WalkPath.exitCut Dx x l]
  reads : ∀ X, (pathWalk C X).IsAdmissible → ∀ᵐ ξ ∂ν, P.Stops ξ X ∧ ∃ x : Contact 4 n,
    x.1 ∈ Z ∧ start (P.record ξ X) = some (x.1, x) ∧ (P.record ξ X).queried =
      (cellsNear C k x.1 : Set (D.CutIndex C.lam C.r₀)) ∪
        ⋃ y ∈ {y | y ∈ WalkPath.positions x (path (P.record ξ X)).flatten ∧ y ∈ Dx},
          (cellsNear C (k + 1) y.1 : Set (D.CutIndex C.lam C.r₀))

/-- The sum over one lifetime, cut at the exit from `Dx`. -/
theorem tsum_oneLifetime (W : KilledWalk (Fin 4 → ℤ) (Contact 4 n)) (Dx : Set (Contact 4 n))
    (x : Contact 4 n) (g : List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) → ℝ≥0∞) :
    ∑' L, (if L.length = 1 then 1 else 0) * W.lifetimesWeight L.length x L *
        g (WalkPath.exitCutTrips Dx x L) =
      W.lexpect x fun l => g [WalkPath.exitCut Dx x l] := by
  classical
  have hinj : Function.Injective fun l : List (WalkStep (Fin 4 → ℤ) (Contact 4 n)) => [l] :=
    fun a b h => (List.cons.inj h).1
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun l => ?_
    have h1 : WalkPath.exitCutTrips Dx x [l] = [WalkPath.exitCut Dx x l] := by
      simp only [WalkPath.exitCutTrips]
      split_ifs with h
      · rw [WalkPath.exitCut_eq_self h]
      · rfl
    simp [h1, KilledWalk.lifetimesWeight]
  · intro L hL
    by_cases h : L.length = 1
    · obtain ⟨l, rfl⟩ := List.length_eq_one_iff.1 h
      exact ⟨l, rfl⟩
    · exact absurd (by simp [h]) hL

theorem exists_pathReader [Countable (D.CutIndex C.lam C.r₀)] {c : ℝ} {k : ℕ} (hc : IsCut c k C)
    (hF : ∀ a b, Measurable fun s => D.F.net s a b)
    (hG : ∀ a b, Measurable fun s => D.G.net s a b)
    (Z : Finset (Fin 4 → ℤ)) (hZ : Z.Nonempty) (Dx : Set (Contact 4 n)) :
    Nonempty (PathReader C Z Dx k) := by
  classical
  set α : (Fin 4 → ℤ) → ℝ≥0∞ := fun z => if z ∈ Z then (Z.card : ℝ≥0∞)⁻¹ else 0 with hα
  set ρ : ℕ → ℝ≥0∞ := fun q => if q = 1 then 1 else 0 with hρ
  have hZc : (Z.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 hZ).ne'
  have hρ1 : ∑' q, ρ q = 1 := tsum_ite_eq 1 fun _ => 1
  have hα1 : ∑' z, α z = 1 := by
    rw [tsum_eq_sum (s := Z) fun z hz => ite_eq_right hz]
    rw [Finset.sum_congr rfl fun z hz => (show α z = (Z.card : ℝ≥0∞)⁻¹ from ite_eq_left hz),
      Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hZc (ENNReal.natCast_ne_top _)
  obtain ⟨Ξ, mΞ, sΞ, ν, P, start, path, hprob, hms, hmp, hlaw, hae⟩ :=
    WalkRecordStart.proof (Fin 4 → ℤ) (Contact 4 n) (D.CutIndex C.lam C.r₀) (Fin 4 → ℤ)
      (fun _ => S) (pathWalk C) (fun x => cellsNear C (k + 1) x.1) (2 * C.κ₁) D.t
      (fun _ => ⟨rfl, rfl⟩) (measurable_pathRate C hF hG) (fun x => hc.measurable_mass x)
      (pathWalk_local C hc) ρ α (cellsNear C k) (fun z X => faceWeight C X z) (fun _ => Dx)
      hρ1 hα1 (measurable_faceWeight C hc)
      (fun z X hX => tsum_faceWeight C hX.mass_pos z) (faceWeight_local C hc)
  have hα0 : ∀ z, α z ≠ 0 → z ∈ Z := fun z hz => by
    by_contra h
    exact hz (ite_eq_right h)
  have htr : ∀ X, (pathWalk C X).IsAdmissible → ∀ G : (Fin 4 → ℤ) → Contact 4 n →
      List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) → ℝ≥0∞,
      ∫⁻ ξ, (start (P.record ξ X)).elim 0 (fun a => G a.1 a.2 (path (P.record ξ X))) ∂ν =
        ∑' a : (Fin 4 → ℤ) × Contact 4 n, α a.1 * faceWeight C X a.1 a.2 *
          (pathWalk C X).lexpect a.2 fun l => G a.1 a.2 [WalkPath.exitCut Dx a.2 l] := by
    intro X hX G
    have hrec : Measurable fun ξ => P.record ξ X :=
      (RecordW1.measurable_recordMap P).comp (measurable_id.prodMk measurable_const)
    set E : ((Fin 4 → ℤ) × Contact 4 n) × List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) →
        Set Ξ := fun p => {ξ | start (P.record ξ X) = some p.1 ∧ path (P.record ξ X) = p.2} with hE
    have hEm : ∀ p, MeasurableSet (E p) := fun p =>
      (hrec (hms (some p.1))).inter (hrec (hmp p.2))
    have hdec : ∀ ξ, (start (P.record ξ X)).elim 0 (fun a => G a.1 a.2 (path (P.record ξ X))) =
        ∑' p, (E p).indicator (fun _ => G p.1.1 p.1.2 p.2) ξ := by
      intro ξ
      cases hs : start (P.record ξ X) with
      | none =>
        rw [Option.elim_none, eq_comm, ENNReal.tsum_eq_zero]
        exact fun p => Set.indicator_of_notMem (fun h => by simp [hE, hs] at h) _
      | some a =>
        rw [Option.elim_some, tsum_eq_single (a, path (P.record ξ X))]
        · rw [Set.indicator_of_mem (show ξ ∈ E (a, path (P.record ξ X)) from ⟨hs, rfl⟩)]
        · intro p hp
          refine Set.indicator_of_notMem (fun h => hp ?_) _
          have h1 : a = p.1 := Option.some_inj.1 (hs.symm.trans h.1)
          exact Prod.ext h1.symm h.2.symm
    simp only [hdec]
    rw [lintegral_tsum fun p => (aemeasurable_const.indicator (hEm p))]
    simp only [lintegral_indicator_const (hEm _)]
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun a => ?_
    set w : List (List (WalkStep (Fin 4 → ℤ) (Contact 4 n))) → ℝ≥0∞ := fun L' =>
      ρ L'.length * (pathWalk C X).lifetimesWeight L'.length a.2 L' with hw
    set f := WalkPath.exitCutTrips (ι := Fin 4 → ℤ) Dx a.2 with hf
    have hν : ∀ L, ν (E (a, L)) =
        α a.1 * faceWeight C X a.1 a.2 * ∑' L' : {L' // f L' = L}, w L'.1 := fun L =>
      hlaw X hX a.1 a.2 L
    have hfib : ∑' L, G a.1 a.2 L * ∑' L' : {L' // f L' = L}, w L'.1 =
        ∑' L', w L' * G a.1 a.2 (f L') := by
      rw [← (Equiv.sigmaFiberEquiv f).tsum_eq fun L' => w L' * G a.1 a.2 (f L'),
        ENNReal.tsum_sigma']
      refine tsum_congr fun L => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun L' => ?_
      rw [Equiv.sigmaFiberEquiv_apply, L'.2, mul_comm]
    have hone := tsum_oneLifetime (pathWalk C X) Dx a.2 (G a.1 a.2)
    simp only [hν]
    rw [← hone]
    change ∑' L, G a.1 a.2 L * (α a.1 * faceWeight C X a.1 a.2 *
      ∑' L' : {L' // f L' = L}, w L'.1) = α a.1 * faceWeight C X a.1 a.2 *
        ∑' L', w L' * G a.1 a.2 (f L')
    rw [← hfib, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun L => mul_left_comm _ _ _
  -- the start is in a face of `Z`
  have hgood : ∀ X, (pathWalk C X).IsAdmissible → ∀ᵐ ξ ∂ν, ∀ a, start (P.record ξ X) = some a →
      a.1 ∈ Z ∧ a.2.1 = a.1 := by
    intro X hX
    set bad : (Fin 4 → ℤ) × Contact 4 n → ℝ≥0∞ := fun a =>
      if a.1 ∈ Z ∧ a.2.1 = a.1 then 0 else 1 with hbad
    have h0 : ∫⁻ ξ, (start (P.record ξ X)).elim 0 bad ∂ν = 0 := by
      rw [htr X hX fun z x _ => bad (z, x), ENNReal.tsum_eq_zero]
      intro a
      by_cases h : a.1 ∈ Z ∧ a.2.1 = a.1
      · have : bad (a.1, a.2) = 0 := ite_eq_left h
        simp [this, KilledWalk.lexpect]
      rcases not_and_or.1 h with h | h
      · rw [show α a.1 = 0 from ite_eq_right h]
        simp
      · rw [show faceWeight C X a.1 a.2 = 0 from ite_eq_right h]
        simp
    have hrec : Measurable fun ξ => P.record ξ X :=
      (RecordW1.measurable_recordMap P).comp (measurable_id.prodMk measurable_const)
    have hm : Measurable fun ξ => (start (P.record ξ X)).elim 0 bad := by
      have hs : Measurable[_, ⊤] fun ξ => start (P.record ξ X) := by
        let : MeasurableSpace (Option ((Fin 4 → ℤ) × Contact 4 n)) := ⊤
        exact measurable_to_countable' fun s => hrec (hms s)
      exact (measurable_from_top (f := fun o : Option _ => o.elim 0 bad)).comp hs
    filter_upwards [(lintegral_eq_zero_iff hm).1 h0] with ξ hξ a ha
    by_contra h
    simp [ha, hbad, h] at hξ
  refine ⟨{ Ξ := Ξ, mΞ := mΞ, sΞ := sΞ, ν := ν, prob := hprob, P := P, start := start,
            path := path, measurable_start := hms, measurable_path := hmp,
            transfer := ?_, reads := ?_ }⟩
  · intro X hX G
    rw [htr X hX fun _ x L => G x L, ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun x => ?_
    dsimp only
    rw [tsum_eq_single x.1]
    · unfold faceWeight startWeight
      rw [ite_eq_left rfl]
      by_cases h : x.1 ∈ Z
      · rw [ite_eq_left h, show α x.1 = (Z.card : ℝ≥0∞)⁻¹ from ite_eq_left h]
      · rw [ite_eq_right h, show α x.1 = 0 from ite_eq_right h]
        simp
    · intro z hz
      rw [show faceWeight C X z x = 0 from ite_eq_right fun h => hz h.symm]
      simp
  · intro X hX
    filter_upwards [hae X hX, hgood X hX] with ξ ⟨hstop, z, x, hs, hq⟩ hg
    obtain ⟨hz, hx⟩ := hg (z, x) hs
    dsimp only at hz hx
    subst hx
    exact ⟨hstop, x, hz, hs, hq⟩

end

end HDHC.ExtG
