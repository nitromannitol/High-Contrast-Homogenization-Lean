module

public import HDHC.Proofs.Three.Tests
public import HDHC.Proofs.Walk.AssemblyProjection
public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Proofs.Walk.Redraw
public import HDHC.Proofs.Walk.WalkRecord.Weights
public import HDHC.Statements.Three.LongRecordProjection
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The projection inequality for the records of the walk with trips

`RecordProjection` for the records of `LongRecordProjection`.
-/

@[expose] public section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace HDHC.LongRecord

variable {d n : ℕ} {S : Type}

theorem containsChanges_redraw [MeasurableSpace S] (F : Level d n S)
    (m : Sample d S → Contact d n → ℝ) (k R : ℕ)
    (hloc : ∀ x x' y, (∀ z ∈ latticeBox k y.1, x z = x' z) → m x y = m x' y)
    (D : Set (Fin d → ℤ)) (x x' : Sample d S)
    (h : ∀ i, (∀ j ∈ latticeNbhd R D, ¬ latticeNear d 2 i j) → x' i = x i) :
    ContainsChanges (latticeNbhd (R + k + 1) D) (F.field x) (F.field x') (m x) (m x') := by
  have key : ∀ z ∉ latticeNbhd (R + k + 1) D, ∀ i ∈ latticeBox k z, x' i = x i := by
    intro z hz i hi
    apply h
    rintro j ⟨v, hv, hj⟩ hij
    apply hz
    refine ⟨v, hv, fun a => ?_⟩
    have h1 := hj a
    have h2 := hij a
    simp only [latticeBox, Finset.mem_Icc, Pi.le_def] at hi
    have h3 := hi.1 a
    have h4 := hi.2 a
    rw [abs_le] at h1 ⊢
    rw [abs_lt] at h2
    push_cast at h1 h2 ⊢
    constructor <;> omega
  intro z hz
  refine ⟨?_, fun a => ?_⟩
  · have := key z hz z (by simp [latticeBox, Pi.le_def])
    simp [Level.field, this]
  · exact hloc _ _ _ fun i hi => (key z hz i hi).symm

theorem queried_eq (R : ℕ) (y : Contact d n) (l : List (WalkStep (Fin d → ℤ) (Contact d n))) :
    (⋃ y' ∈ WalkPath.positions y l, (latticeBox R y'.1 : Set (Fin d → ℤ))) =
      latticeNbhd R (WalkPath.visited Prod.fst y l) := by
  ext z
  simp only [Set.mem_iUnion, latticeBox, Finset.coe_Icc, Set.mem_Icc, Pi.le_def, latticeNbhd,
    WalkPath.visited, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨y', hy', h1, h2⟩
    exact ⟨y'.1, ⟨y', hy', rfl⟩, fun i => by have := h1 i; have := h2 i; rw [abs_le]; omega⟩
  · rintro ⟨_, ⟨y', hy', rfl⟩, h⟩
    exact ⟨y', hy', fun i => by have := h i; rw [abs_le] at this; omega,
      fun i => by have := h i; rw [abs_le] at this; omega⟩

/-- The integral over the seed of a function of the recorded path is the expectation over trips. -/
theorem lintegral_path {ι V I Ξ : Type*} [Countable ι] [Countable V] [MeasurableSpace Ξ]
    {S : I → Type*} [∀ i, MeasurableSpace (S i)] (ν : Measure Ξ) (W : (∀ i, S i) → KilledWalk ι V)
    (t₀ t : ℝ) (W' : (∀ i, S i) → KilledWalk ι V)
    (hW : ∀ X, W X = { W' X with time := t₀ }) (ht : ∀ X, (W' X).time = t)
    (nbhd : V → Finset I) (x : V) (P : Procedure Ξ S)
    (path : Record Ξ S → List (List (WalkStep ι V)))
    (hr : RecordsWalk ν W nbhd (tripLaw (t₀ / t)) x P path)
    (X : ∀ i, S i) (hX : (W X).IsAdmissible) (hm : Measurable fun ξ => P.record ξ X)
    (Φ : List (List (WalkStep ι V)) → ℝ≥0∞) :
    ∫⁻ ξ, Φ (path (P.record ξ X)) ∂ν = (W' X).tripExpect t₀ x Φ := by
  classical
  let f : Ξ → List (List (WalkStep ι V)) := fun ξ => path (P.record ξ X)
  let _ : MeasurableSpace (List (List (WalkStep ι V))) := ⊤
  have : MeasurableSingletonClass (List (List (WalkStep ι V))) := ⟨fun _ => trivial⟩
  have hf : Measurable f := measurable_to_countable' fun L => hm (hr.measurable_path L)
  have h1 : ∫⁻ ξ, Φ (f ξ) ∂ν = ∫⁻ L, Φ L ∂(ν.map f) :=
    (lintegral_map (measurable_of_countable Φ) hf).symm
  change ∫⁻ ξ, Φ (f ξ) ∂ν = _
  rw [h1, lintegral_countable', KilledWalk.tripExpect_eq, ht, ← hW]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun L => ?_
  rw [tsum_eq_single L.length fun q hq => by simp [WalkRecord.lifetimesWeight_of_ne _ (Ne.symm hq)]]
  rw [Measure.map_apply hf (measurableSet_singleton L)]
  have := hr.law X hX L
  change Φ L * ν {ξ | path (P.record ξ X) = L} = _
  rw [this]; ring

theorem exists_measurable_full {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂μ, p x) : ∃ s : Set α, μ sᶜ = 0 ∧ MeasurableSet s ∧ ∀ x ∈ s, p x := by
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  exact ⟨tᶜ, by rwa [compl_compl], htm.compl, fun x hx => by_contra fun hc => hx (ht hc)⟩

/-- The main step: `RecordProjection` applies to the records of `LongRecordProjection` and gives its
left side, bounded by the main term and the exceptional term. -/
theorem main_step [MeasurableSpace S] [StandardBorelSpace S] (V : CellEnv d S) (F : Level d n S)
    (m : Sample d S → Contact d n → ℝ) (κ₀ : ℝ) (k R : ℕ) (t₀ t : ℝ) (side' : Bool)
    [hprob : IsProbabilityMeasure V.law] (hrange : IsRangeDependent (latticeNear d 2) V.law)
    (hloc : ∀ x x' y, (∀ z ∈ latticeBox k y.1, x z = x' z) → m x y = m x' y)
    (hmm : ∀ y, Measurable fun x => m x y)
    (hm0 : ∀ᵐ x ∂V.law, ∀ y, 0 ≤ m x y)
    (hadm : ∀ᵐ x ∂V.law, ((F.sideEnv V m κ₀ side').walk t₀ x).IsAdmissible)
    (f : Sample d S → ℝ) (hf : Measurable f) (hf2 : MemLp f 2 V.law) (lo hi : Fin d → ℤ)
    (good : Contact d n → List (List (WalkStep (Fin d → ℤ) (Contact d n))) → Prop)
    (near : Contact d n → List (List (WalkStep (Fin d → ℤ) (Contact d n))) → Set (Fin d → ℤ))
    (g : Set (Sample d S)) (G₁ G₂ : (Fin d → ℤ) → Sample d S → ℝ≥0∞) (N : ℝ) (Lam g₁ g₂ : ℝ≥0∞)
    (hg : MeasurableSet g) (hG₁ : ∀ z, Measurable (G₁ z)) (hG₂ : ∀ z, Measurable (G₂ z))
    (hg₁ : ∀ x ∈ g, ∑' z, G₁ z x ≤ g₁) (hg₂ : ∀ z, ∫⁻ x, G₂ z x ∂V.law ≤ g₂)
    (hcard : ∀ y L, good y L → (near y L).Finite ∧ ((near y L).ncard : ℝ) ≤ N)
    (hsum : ∀ᵐ x ∂V.law, x ∈ g → ∀ z : Fin d → ℤ,
      ∑' y : {y : Contact d n // y.1 ∈ Set.Icc lo hi}, ENNReal.ofReal (m x y) *
        ((F.sideEnv V m κ₀ side').walk t x).tripExpect t₀ y
          ({L | good y L ∧ z ∈ near y L}.indicator 1) ≤ ENNReal.ofReal N)
    (hchange : ∀ x₁ ∈ g, ∀ x₂ ∈ g, ∀ (y : Contact d n) L, y.1 ∈ Set.Icc lo hi → good y L →
      ContainsChanges (latticeNbhd (R + k + 1) (WalkPath.visited Prod.fst y L.flatten))
        (F.field x₁) (F.field x₂) (m x₁) (m x₂) →
      ENNReal.ofReal ((f x₂ - f x₁) ^ 2) ≤
        Lam * (∑' z : near y L, G₁ z x₁) * ∑' z : near y L, G₂ z x₂)
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (P : Contact d n → Procedure Ξ fun _ : Fin d → ℤ => S)
    (path : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) →
      List (List (WalkStep (Fin d → ℤ) (Contact d n))))
    (hrec : ∀ y, RecordsWalk ν ((F.sideEnv V m κ₀ side').walk t₀) (fun y' => latticeBox R y'.1)
      (tripLaw (t₀ / t)) y (P y) (path y))
    (mb : Contact d n → Record Ξ (fun _ : Fin d → ℤ => S) → ℝ≥0∞) (hmb : ∀ y, Measurable (mb y))
    (hmb' : ∀ y, ∀ᵐ x ∂V.law, ∀ᵐ ξ ∂ν, mb y ((P y).record ξ x) = ENNReal.ofReal (m x y)) :
    ∃ (κ : Contact d n → Kernel (Ξ × Sample d S) (Sample d S)) (g' : Set (Sample d S)),
      (∀ y, IsMarkovKernel (κ y)) ∧ g' ⊆ g ∧ MeasurableSet g' ∧ V.law (g \ g') = 0 ∧
      (∀ y, (((ν.prod V.law) ⊗ₘ κ y).map fun r => ((P y).recordMap r.1, r.2)) =
        ((ν.prod V.law).map (P y).recordMap).prod V.law) ∧
      ∑ z ∈ Finset.Icc lo hi, ∑ a : FacePlace d n,
        ∫⁻ x, ENNReal.ofReal (m x.2 (z, a) *
          ((ν.prod V.law)[fun x => f x.2 - ∫ x', f x' ∂V.law |
            MeasurableSpace.comap (P (z, a)).recordMap inferInstance] x) ^ 2) ∂ν.prod V.law ≤
        2 * Lam * ENNReal.ofReal N ^ 2 * g₁ * g₂ +
        2 * ∑' y : {y : Contact d n // y.1 ∈ Set.Icc lo hi}, ∫⁻ r,
          {r | ¬ (r.1.2 ∈ g' ∧ r.2 ∈ g' ∧ good y (path y ((P y).recordMap r.1)))}.indicator
            (fun r => mb y ((P y).recordMap r.1) * ENNReal.ofReal ((f r.1.2 - f r.2) ^ 2)) r
              ∂((ν.prod V.law) ⊗ₘ κ y) := by
  classical
  let 𝓑 := {y : Contact d n // y.1 ∈ Set.Icc lo hi}
  let Rec := Record Ξ fun _ : Fin d → ℤ => S
  have hmap : ∀ y, Measurable (P y).recordMap := fun y => (RecordLocality.proof _ Ξ _ (P y)).1
  -- every set of records described by the path is measurable
  have hpath : ∀ (y : Contact d n) (A : Set (List (List (WalkStep (Fin d → ℤ) (Contact d n))))),
      MeasurableSet (path y ⁻¹' A) := by
    intro y A
    have : path y ⁻¹' A = ⋃ L ∈ A, path y ⁻¹' {L} := by ext; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable A) fun L _ => (hrec y).measurable_path L
  -- the queries, almost surely
  have hq : ∀ y, ∀ᵐ p ∂ν.prod V.law, (P y).Stops p.1 p.2 ∧ ((P y).recordMap p).queried =
      latticeNbhd R (WalkPath.visited Prod.fst y (path y ((P y).recordMap p)).flatten) := by
    intro y
    have hms : MeasurableSet {p : Ξ × Sample d S | (P y).Stops p.1 p.2 ∧
        ((P y).recordMap p).queried =
        latticeNbhd R (WalkPath.visited Prod.fst y (path y ((P y).recordMap p)).flatten)} := by
      refine (RecordLocality.proof _ Ξ _ (P y)).2.1.inter ?_
      have h1 : MeasurableSet {w : Rec | w.queried =
          latticeNbhd R (WalkPath.visited Prod.fst y (path y w).flatten)} := by
        have : {w : Rec | w.queried =
            latticeNbhd R (WalkPath.visited Prod.fst y (path y w).flatten)} =
            ⋂ j, ({w : Rec | j ∈ w.queried} ∩ path y ⁻¹'
                {L | j ∈ latticeNbhd R (WalkPath.visited Prod.fst y L.flatten)}) ∪
              ({w : Rec | j ∈ w.queried}ᶜ ∩ (path y ⁻¹'
                {L | j ∈ latticeNbhd R (WalkPath.visited Prod.fst y L.flatten)})ᶜ) := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
            Set.mem_compl_iff, Set.mem_preimage, Set.ext_iff]
          exact forall_congr' fun j => by tauto
        rw [this]
        exact MeasurableSet.iInter fun j =>
          ((RecordW1.measurableSet_mem_queried j).inter (hpath y _)).union
            ((RecordW1.measurableSet_mem_queried j).compl.inter (hpath y _).compl)
      exact hmap y h1
    rw [Measure.ae_prod_iff_ae_ae hms, Measure.ae_ae_comm hms]
    filter_upwards [hadm] with x hx
    filter_upwards [(hrec y).queried x hx] with ξ hξ
    exact ⟨hξ.1, hξ.2.trans (queried_eq R y _)⟩
  -- the kernels
  have hκ := fun y => Redraw.proof (Fin d → ℤ) Ξ (fun _ => S) (latticeNear d 2) ν V.law hrange (P y)
    ((hq y).mono fun p hp => hp.1)
  choose κ hκm hκa _ hκi hκp using hκ
  have := hκm
  -- a measurable good set of full measure in `g`
  obtain ⟨g₀, hg₀, hg₀m, hg₀1⟩ : ∃ g₀ : Set (Sample d S), V.law g₀ᶜ = 0 ∧ MeasurableSet g₀ ∧
      ∀ x ∈ g₀, ((F.sideEnv V m κ₀ side').walk t₀ x).IsAdmissible ∧
        (∀ y, ∀ᵐ ξ ∂ν, mb y ((P y).record ξ x) = ENNReal.ofReal (m x y)) ∧
        (x ∈ g → ∀ z : Fin d → ℤ,
          ∑' y : {y : Contact d n // y.1 ∈ Set.Icc lo hi}, ENNReal.ofReal (m x y) *
            ((F.sideEnv V m κ₀ side').walk t x).tripExpect t₀ y
              ({L | good y L ∧ z ∈ near y L}.indicator 1) ≤ ENNReal.ofReal N) := by
    exact exists_measurable_full (hadm.and ((ae_all_iff.2 hmb').and hsum))
  refine ⟨κ, g ∩ g₀, hκm, Set.inter_subset_left, hg.inter hg₀m, ?_, hκp, ?_⟩
  · refine measure_mono_null (fun x hx => ?_) hg₀
    exact fun h => hx.2 ⟨hx.1, h⟩
  let T : 𝓑 → Set Rec := fun b => path b.1 ⁻¹' {L | good b.1 L}
  let Df : 𝓑 → List (List (WalkStep (Fin d → ℤ) (Contact d n))) → Finset (Fin d → ℤ) := fun b L =>
    if h : good b.1 L then (hcard b.1 L h).1.toFinset else ∅
  have hDf : ∀ b L, good b.1 L → ∀ j, j ∈ Df b L ↔ j ∈ near b.1 L := by
    intro b L h j; simp [Df, h]
  have hsumD : ∀ b L, good b.1 L → ∀ G : (Fin d → ℤ) → ℝ≥0∞,
      ∑ j ∈ Df b L, G j = ∑' z : near b.1 L, G z := by
    intro b L h G
    have e : (Df b L : Set (Fin d → ℤ)) = near b.1 L := by ext j; simpa using hDf b L h j
    rw [← Finset.tsum_subtype', e]
  have key := RecordProjection (Fin d → ℤ) (Fin d → ℤ) Ξ 𝓑 (fun _ => S) ν V.law (fun b => P b.1)
    (fun b => κ b.1) (fun b => hmap b.1) (fun b => hκm b.1) (fun b => hκp b.1)
    (fun b => mb b.1) T (fun b w => Df b (path b.1 w)) (fun b => hmb b.1) (fun b => hpath b.1 _)
    (fun b j => hpath b.1 {L | j ∈ Df b L}) f hf hf2 (g ∩ g₀) G₁ G₂ Lam g₂ (hg.inter hg₀m) hG₁ hG₂
    hg₂ ?_
  · obtain ⟨-, -, key⟩ := key
    have key := key (ENNReal.ofReal N) g₁ ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) key
      rw [← Finset.sum_product', ← Finset.tsum_subtype]
      have hset : ∀ y : Contact d n,
          y ∈ Finset.Icc lo hi ×ˢ (Finset.univ : Finset (FacePlace d n)) ↔ y.1 ∈ Set.Icc lo hi :=
        fun y => by simp [Finset.mem_product]
      rw [← (Equiv.subtypeEquivRight hset).tsum_eq]
      refine tsum_congr fun b => lintegral_congr_ae ?_
      have h1 : ∀ᵐ p ∂ν.prod V.law, mb b.1 ((P b.1).recordMap p) = ENNReal.ofReal (m p.2 b.1) := by
        have hms : MeasurableSet {p : Ξ × Sample d S |
            mb b.1 ((P b.1).recordMap p) = ENNReal.ofReal (m p.2 b.1)} :=
          measurableSet_eq_fun ((hmb b.1).comp (hmap b.1))
            ((hmm b.1).comp measurable_snd).ennreal_ofReal
        rw [Measure.ae_prod_iff_ae_ae hms, Measure.ae_ae_comm hms]
        exact hmb' b.1
      have h2 : ∀ᵐ p ∂ν.prod V.law, ∀ y, 0 ≤ m p.2 y :=
        Measure.quasiMeasurePreserving_snd.ae hm0
      filter_upwards [h1, h2] with p h1 h2
      change ENNReal.ofReal (m p.2 b.1 * _) = _
      rw [ENNReal.ofReal_mul (h2 _), ← h1]
      rfl
    · intro b w hw
      have h1 := hcard b.1 _ hw
      have e : (Df b (path b.1 w) : Set (Fin d → ℤ)) = near b.1 (path b.1 w) := by
        ext j; simpa using hDf b _ hw j
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Set.ncard_coe_finset, e]
      exact h1.2
    · intro x hx j
      obtain ⟨hxa, hxm, hxs⟩ := hg₀1 x hx.2
      refine le_trans (le_of_eq (tsum_congr fun b => ?_)) (hxs hx.1 j)
      have e1 : ∀ᵐ ξ ∂ν, {w | w ∈ T b ∧ j ∈ Df b (path b.1 w)}.indicator (mb b.1)
          ((P b.1).record ξ x) = ENNReal.ofReal (m x b.1) *
            ({L | good b.1 L ∧ j ∈ near b.1 L}.indicator 1 (path b.1 ((P b.1).record ξ x))) := by
        filter_upwards [hxm b.1] with ξ hξ
        by_cases h : good b.1 (path b.1 ((P b.1).record ξ x))
        · by_cases h' : j ∈ near b.1 (path b.1 ((P b.1).record ξ x))
          · have h'' := (hDf b _ h j).2 h'
            rw [Set.indicator_of_mem (show _ ∈ {w | w ∈ T b ∧ j ∈ Df b (path b.1 w)} from ⟨h, h''⟩),
              Set.indicator_of_mem (show _ ∈ {L | good b.1 L ∧ j ∈ near b.1 L} from ⟨h, h'⟩), hξ]
            simp
          · rw [Set.indicator_of_notMem fun hc => h' ((hDf b _ h j).1 hc.2),
              Set.indicator_of_notMem fun hc => h' hc.2, mul_zero]
        · rw [Set.indicator_of_notMem fun hc => h hc.1,
            Set.indicator_of_notMem fun hc => h hc.1, mul_zero]
      rw [lintegral_congr_ae e1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_path ν ((F.sideEnv V m κ₀ side').walk t₀) t₀ t
        ((F.sideEnv V m κ₀ side').walk t) (fun _ => rfl) (fun _ => rfl) _ b.1 (P b.1) (path b.1)
        (hrec b.1) x hxa ((hmap b.1).comp measurable_prodMk_right) _
    · calc _ ≤ ∫⁻ x, g₁ ∂V.law := lintegral_mono fun x => by
            by_cases h : x ∈ g ∩ g₀
            · simpa [h] using hg₁ x h.1
            · simp [h]
        _ = g₁ := by simp
  · intro b
    have hms : MeasurableSet {r : (Ξ × Sample d S) × Sample d S |
        ∀ i, (∀ j ∈ ((P b.1).recordMap r.1).queried, ¬ latticeNear d 2 i j) → r.2 i = r.1.2 i} := by
      have : {r : (Ξ × Sample d S) × Sample d S |
          ∀ i, (∀ j ∈ ((P b.1).recordMap r.1).queried, ¬ latticeNear d 2 i j) → r.2 i = r.1.2 i} =
          ⋂ i, (⋃ j, {r | j ∈ ((P b.1).recordMap r.1).queried ∧ latticeNear d 2 i j}) ∪
            {r | r.2 i = r.1.2 i} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion]
        refine forall_congr' fun i => ?_
        rw [← not_imp_not]
        push Not
        constructor
        · intro h
          by_cases h' : r.2 i = r.1.2 i
          · exact Or.inr h'
          · exact Or.inl (h h')
        · rintro (h | h) h'
          · exact h
          · exact absurd h h'
      rw [this]
      refine MeasurableSet.iInter fun i => (MeasurableSet.iUnion fun j => ?_).union
        (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
      by_cases h : latticeNear d 2 i j
      · simpa [h] using ((hmap b.1).comp measurable_fst) (RecordW1.measurableSet_mem_queried j)
      · simp [h]
    have h1 := Measure.ae_compProd_of_ae_ae (μ := ν.prod V.law) (κ := κ b.1) hms
      (Filter.Eventually.of_forall fun p => hκa b.1 p)
    have h2 : ∀ᵐ r ∂((ν.prod V.law) ⊗ₘ κ b.1), ((P b.1).recordMap r.1).queried =
        latticeNbhd R
          (WalkPath.visited Prod.fst b.1 (path b.1 ((P b.1).recordMap r.1)).flatten) := by
      have h3 : ((ν.prod V.law) ⊗ₘ κ b.1).map Prod.fst = ν.prod V.law := Measure.fst_compProd _ _
      have h4 := hq b.1
      rw [← h3] at h4
      exact (ae_of_ae_map measurable_fst.aemeasurable h4).mono fun r hr => hr.2
    filter_upwards [h1, h2] with r hr1 hr2 hg1 hg2 hT
    rw [hr2] at hr1
    have hch := hchange r.1.2 hg1.1 r.2 hg2.1 b.1 _ b.2 hT
      (containsChanges_redraw F m k R hloc _ r.1.2 r.2 hr1)
    rw [hsumD b _ hT, hsumD b _ hT]
    rwa [show (f r.1.2 - f r.2) ^ 2 = (f r.2 - f r.1.2) ^ 2 by ring]



end HDHC.LongRecord
