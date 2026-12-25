module

public import HDHC.Statements.Walk.RedrawBlocks
public import HDHC.Proofs.Walk.RecordLocality
public import HDHC.Proofs.Walk.RedrawBlocks.Independence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Proof of `RedrawBlocks`

Node R2-blocks; Lemmas R2 and R2-blocks. The redraw of one block is done directly, without an
enlarged seed. Let `s` be the queries in the block `j`, and `G` the indices of the block that are
not near `s`. The rest `F` of the block is drawn again from its conditional law given the values on
`G`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

namespace RecordW1

variable {I : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)]

/-- Replace the entries of an array on a set of indices. -/
private noncomputable def glue (F : Set I) (p : (∀ i, S i) × (∀ i : F, S i)) : ∀ i, S i := fun i =>
  open Classical in if h : i ∈ F then p.2 ⟨i, h⟩ else p.1 i

private theorem measurable_glue (F : Set I) : Measurable (glue (S := S) F) := by
  classical
  refine Measurable.of_eval fun i => ?_
  by_cases h : i ∈ F
  · simp only [glue, h, dite_true]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [glue, h, dite_false]
    exact (measurable_pi_apply _).comp measurable_fst

end RecordW1

open RecordW1

theorem RedrawBlocks.proof : RedrawBlocks.Stmt := by
  intro I J Ξ _ _ _ S _ _ b near ν _ Q _ hblocks hrange P hstop j
  classical
  have : Nonempty (∀ i, S i) := nonempty_of_isProbabilityMeasure Q
  have hne : ∀ A : Set I, Nonempty (∀ i : A, S i) := fun A => this.map (restrictTo A)
  set J₀ : Set I := b ⁻¹' {j} with hJ₀
  -- the redrawn and the retained part of the block, for the queries `t` in the block
  set F : Finset I → Set I := fun t => {i | b i = j ∧ ∃ i' ∈ t, near i i'}
  set G : Finset I → Set I := fun t => {i | b i = j ∧ ∀ i' ∈ t, ¬near i i'}
  have hG : ∀ t, G t ⊆ J₀ := fun t i hi => hi.1
  have hFG : ∀ t, ∀ i ∈ J₀, i ∉ F t → i ∈ G t := fun t i hi hF =>
    ⟨hi, fun i' hi' hn => hF ⟨hi, i', hi', hn⟩⟩
  let k : ∀ t : Finset I, Kernel (∀ i : G t, S i) (∀ i : F t, S i) := fun t =>
    have := hne (F t)
    condDistrib (restrictTo (F t)) (restrictTo (G t)) Q
  have hk : ∀ t, IsMarkovKernel (k t) := fun t => by
    have := hne (F t)
    exact inferInstanceAs (IsMarkovKernel (condDistrib _ _ _))
  let K : Finset I → Kernel (∀ i, S i) (∀ i, S i) := fun t =>
    (Kernel.id ×ₖ (k t).comap (restrictTo (G t)) (measurable_restrictTo _)).map (glue (F t))
  have hK : ∀ t x A, MeasurableSet A →
      K t x A = k t (restrictTo (G t) x) {y | glue (F t) (x, y) ∈ A} := by
    intro t x A hA
    have := hk t
    simp only [K]
    rw [Kernel.map_apply' _ (measurable_glue _) _ hA, Kernel.prod_apply, Kernel.id_apply,
      Kernel.comap_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left (measurable_glue _ hA)]
    rfl
  have hKm : ∀ t, IsMarkovKernel (K t) := fun t => by
    have := hk t
    exact Kernel.IsMarkovKernel.map _ (measurable_glue _)
  -- the queries in the block
  let sq : Ξ × (∀ i, S i) → Finset I := fun p =>
    ((P.recordMap p).finite_queried.toFinset).filter fun i => b i = j
  have hrec : Measurable P.recordMap := measurable_recordMap P
  let : MeasurableSpace (Finset I) := ⊤
  have hsq : Measurable sq := by
    refine measurable_to_countable' fun t => ?_
    have : sq ⁻¹' {t} = ⋂ i, {p | (i ∈ (P.recordMap p).queried ∧ b i = j) ↔ i ∈ t} := by
      ext p
      simp [sq, Finset.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have h1 : MeasurableSet {p | i ∈ (P.recordMap p).queried ∧ b i = j} := by
      by_cases h : b i = j
      · simp only [h, and_true]
        exact hrec (measurableSet_mem_queried i)
      · simp [h]
    by_cases h : i ∈ t
    · simpa only [h, iff_true] using h1
    · simp only [h, iff_false]
      exact h1.compl
  let Ktot : Kernel (Finset I × ∀ i, S i) (∀ i, S i) :=
    ⟨fun q => K q.1 q.2, measurable_from_prod_countable_right fun t => (K t).measurable⟩
  let κ : Kernel (Ξ × ∀ i, S i) (∀ i, S i) :=
    Ktot.comap (fun p => (sq p, p.2)) (hsq.prodMk measurable_snd)
  have hκ : IsMarkovKernel κ := ⟨fun p => (hKm (sq p)).isProbabilityMeasure p.2⟩
  have hret : ∀ p, ∀ᵐ x' ∂κ p, ∀ i,
      (b i = j → ∀ i' ∈ (P.recordMap p).queried, b i' = j → ¬near i i') → x' i = p.2 i := by
    intro p
    change ∀ᵐ x' ∂K (sq p) p.2, _
    have hm : MeasurableSet {x' : ∀ i, S i | ∀ i,
        (b i = j → ∀ i' ∈ (P.recordMap p).queried, b i' = j → ¬near i i') → x' i = p.2 i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurable_pi_apply i (measurableSet_singleton _)
    rw [ae_iff, ← Set.compl_ofPred, hK _ _ _ hm.compl]
    convert measure_empty (μ := k (sq p) (restrictTo (G (sq p)) p.2))
    refine Set.eq_empty_of_forall_notMem fun y hy => hy fun i hi => ?_
    have hiF : i ∉ F (sq p) := by
      rintro ⟨hb, i', hi', hn⟩
      simp only [sq, Finset.mem_filter, Set.Finite.mem_toFinset] at hi'
      exact hi hb i' hi'.1 hi'.2 hn
    exact dite_eq_right hiF
  -- the joint law
  have hC : Measurable (restrictTo (S := S) J₀ᶜ) := measurable_restrictTo _
  have hJ : Measurable (restrictTo (S := S) J₀) := measurable_restrictTo _
  set f : (Ξ × ∀ i, S i) × (∀ i, S i) → Record Ξ S × ∀ i : (J₀ᶜ : Set I), S i :=
    fun r => (P.recordMap r.1, restrictTo J₀ᶜ r.1.2) with hfdef
  set g : (Ξ × ∀ i, S i) × (∀ i, S i) → ∀ i : J₀, S i := fun r => restrictTo J₀ r.2 with hgdef
  have hf : Measurable f := (hrec.comp measurable_fst).prodMk
    (hC.comp (measurable_snd.comp measurable_fst))
  have hg : Measurable g := hJ.comp measurable_snd
  have hWC : Measurable fun p : Ξ × ∀ i, S i => (P.recordMap p, restrictTo J₀ᶜ p.2) :=
    hrec.prodMk (hC.comp measurable_snd)
  have hlaw : (((ν.prod Q) ⊗ₘ κ).map fun r => (f r, g r)) =
      ((ν.prod Q).map fun p => (P.recordMap p, restrictTo J₀ᶜ p.2)).prod
        (Q.map (restrictTo J₀)) := by
    refine (Measure.prod_eq fun T U hT hU => ?_).symm
    rw [Measure.map_apply (hf.prodMk hg) (hT.prod hU), Measure.map_apply hWC hT,
      Measure.map_apply hJ hU]
    set AT : Set (Ξ × ∀ i, S i) := (fun p => (P.recordMap p, restrictTo J₀ᶜ p.2)) ⁻¹' T
      with hAT
    have hATm : MeasurableSet AT := hWC hT
    have hUm : MeasurableSet (restrictTo (S := S) J₀ ⁻¹' U) := hJ hU
    have hL : ((ν.prod Q) ⊗ₘ κ) ((fun r => (f r, g r)) ⁻¹' T ×ˢ U) =
        ∫⁻ p in AT, κ p (restrictTo J₀ ⁻¹' U) ∂ν.prod Q := by
      rw [Measure.compProd_apply ((hf.prodMk hg) (hT.prod hU)), ← lintegral_indicator hATm]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ AT
      · rw [Set.indicator_of_mem hp]
        refine congrArg _ (Set.ext fun x' => ?_)
        exact and_iff_right hp
      · rw [Set.indicator_of_notMem hp]
        convert measure_empty (μ := κ p)
        exact Set.eq_empty_of_forall_notMem fun x' h => hp h.1
    -- the split over the full query sets
    set E : Finset I → Set (Ξ × ∀ i, S i) := fun t' =>
      {p | P.Stops p.1 p.2 ∧ (P.recordMap p).queried = ↑t'} with hE
    have hEm : ∀ t', MeasurableSet (E t') := fun t' =>
      (measurableSet_stops P).inter (hrec (measurableSet_queried_eq _))
    have hEd : Pairwise (Function.onFun Disjoint E) := fun t u htu =>
      Set.disjoint_left.2 fun p ht hu => htu (Finset.coe_injective (ht.2.symm.trans hu.2))
    have hsplit : ∀ h : Ξ × (∀ i, S i) → ℝ≥0∞, ∀ A : Set (Ξ × ∀ i, S i), MeasurableSet A →
        ∫⁻ p in A, h p ∂ν.prod Q = ∑' t', ∫⁻ p in E t' ∩ A, h p ∂ν.prod Q := by
      intro h A hA
      have hU : (⋃ t', E t' ∩ A : Set _) =ᵐ[ν.prod Q] A := by
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [hstop] with p hp
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨_, h⟩ := Set.mem_iUnion.1 h
          exact h.2
        · refine Set.mem_iUnion.2 ⟨(P.recordMap p).finite_queried.toFinset, ⟨hp, ?_⟩, h⟩
          exact (Set.Finite.coe_toFinset _).symm
      rw [← setLIntegral_congr hU, lintegral_iUnion fun t' => (hEm t').inter hA]
      exact fun t u htu => (hEd htu).mono Set.inter_subset_left Set.inter_subset_left
    have hterm : ∀ t', ∫⁻ p in E t' ∩ AT, κ p (restrictTo J₀ ⁻¹' U) ∂ν.prod Q =
        (ν.prod Q) (E t' ∩ AT) * Q (restrictTo J₀ ⁻¹' U) := by
      intro t'
      set t : Finset I := t'.filter fun i => b i = j with ht
      have htJ : (t : Set I) ⊆ J₀ := fun i hi => (Finset.mem_filter.1 hi).2
      have := hk t
      -- the new block as a function of the retained values and of the sample
      let h : (∀ i : G t, S i) × (∀ i : F t, S i) → ∀ i : J₀, S i := fun q i =>
        if hi : (i : I) ∈ F t then q.2 ⟨i, hi⟩ else q.1 ⟨i, hFG t i i.2 hi⟩
      have hh : Measurable h := by
        refine Measurable.of_eval fun i => ?_
        by_cases hi : (i : I) ∈ F t
        · simp only [h, hi, dite_true]
          exact (measurable_pi_apply _).comp measurable_snd
        · simp only [h, hi, dite_false]
          exact (measurable_pi_apply _).comp measurable_fst
      have hglue : ∀ x y, restrictTo J₀ (glue (F t) (x, y)) = h (restrictTo (G t) x, y) := by
        intro x y
        funext i
        by_cases hi : (i : I) ∈ F t
        · simp only [restrictTo, glue, h, hi, dite_true]
        · simp only [restrictTo, glue, h, hi, dite_false]
      set Φ : (∀ i : G t, S i) → ℝ≥0∞ := fun a => k t a (Prod.mk a ⁻¹' (h ⁻¹' U)) with hΦ
      have hΦm : Measurable Φ := Kernel.measurable_kernel_prodMk_left (hh hU)
      have hκΦ : ∀ p ∈ E t', κ p (restrictTo J₀ ⁻¹' U) = Φ (restrictTo (G t) p.2) := by
        intro p hp
        have hsqp : sq p = t := by
          ext i
          simp [sq, ht, hp.2]
        change K (sq p) p.2 _ = _
        rw [hsqp, hK _ _ _ hUm]
        exact congrArg _ (Set.ext fun y => by
          change restrictTo J₀ (glue (F t) (p.2, y)) ∈ U ↔ h (restrictTo (G t) p.2, y) ∈ U
          rw [hglue])
      have hmean : ∫⁻ x, Φ (restrictTo (G t) x) ∂Q = Q (restrictTo J₀ ⁻¹' U) := by
        have := hne (F t)
        have h1 : (Q.map (restrictTo (G t))) ⊗ₘ k t =
            Q.map fun x => (restrictTo (G t) x, restrictTo (F t) x) :=
          compProd_map_condDistrib (measurable_restrictTo (G t)).aemeasurable
            (measurable_restrictTo (F t)).aemeasurable
        have h2 := congrArg (fun m => m (h ⁻¹' U)) h1
        rw [Measure.compProd_apply (hh hU),
          lintegral_map hΦm (measurable_restrictTo _), Measure.map_apply
          ((measurable_restrictTo _).prodMk (measurable_restrictTo _)) (hh hU)] at h2
        refine h2.trans (congrArg _ (Set.ext fun x => ?_))
        have : h (restrictTo (G t) x, restrictTo (F t) x) = restrictTo J₀ x := by
          funext i
          by_cases hi : (i : I) ∈ F t <;> simp [h, hi, restrictTo]
        change h _ ∈ U ↔ _
        rw [this]
        rfl
      -- the event depends on the seed, the other blocks and the queried values
      obtain ⟨B, gW, hB, hgW, hBg⟩ :=
        (RecordLocality.proof I Ξ S P).2.2.2.2 (↑t') t'.finite_toSet
      let R : (∀ i : (J₀ᶜ : Set I), S i) × (∀ i : (t : Set I), S i) → ∀ i : (t' : Set I), S i :=
        fun q i => if hi : b i = j then
          q.2 ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨i.2, hi⟩)⟩ else q.1 ⟨i, hi⟩
      have hR : Measurable R := by
        refine Measurable.of_eval fun i => ?_
        by_cases hi : b i = j
        · simp only [R, hi, dite_true]
          exact (measurable_pi_apply _).comp measurable_snd
        · simp only [R, hi, dite_false]
          exact (measurable_pi_apply _).comp measurable_fst
      let V : Ξ × (∀ i, S i) → Ξ × ((∀ i : (J₀ᶜ : Set I), S i) × (∀ i : (t : Set I), S i)) :=
        fun p => (p.1, (restrictTo J₀ᶜ p.2, restrictTo (t : Set I) p.2))
      have hRV : ∀ x : ∀ i, S i, R (restrictTo J₀ᶜ x, restrictTo (t : Set I) x) =
          restrictTo (t' : Set I) x := by
        intro x
        funext i
        by_cases hi : b i = j <;> simp [R, hi, restrictTo]
      let D : Set (Ξ × ((∀ i : (J₀ᶜ : Set I), S i) × (∀ i : (t : Set I), S i))) :=
        {q | (q.1, R q.2) ∈ B ∧ (gW (q.1, R q.2), q.2.1) ∈ T}
      have hqR : Measurable fun q : Ξ × ((∀ i : (J₀ᶜ : Set I), S i) ×
          (∀ i : (t : Set I), S i)) => (q.1, R q.2) :=
        measurable_fst.prodMk (hR.comp measurable_snd)
      have hD : MeasurableSet D :=
        (hqR hB).inter (((hgW.comp hqR).prodMk (measurable_fst.comp measurable_snd)) hT)
      have hVm : Measurable V := measurable_fst.prodMk
        ((hC.comp measurable_snd).prodMk ((measurable_restrictTo _).comp measurable_snd))
      have hEV : E t' ∩ AT = V ⁻¹' D := by
        ext p
        have h1 := (hBg p.1 p.2).1
        have h2 := (hBg p.1 p.2).2
        change (P.Stops p.1 p.2 ∧ (P.record p.1 p.2).queried = ↑t') ∧
            (P.record p.1 p.2, restrictTo J₀ᶜ p.2) ∈ T ↔
          (p.1, R (restrictTo J₀ᶜ p.2, restrictTo (t : Set I) p.2)) ∈ B ∧
            (gW (p.1, R (restrictTo J₀ᶜ p.2, restrictTo (t : Set I) p.2)),
              restrictTo J₀ᶜ p.2) ∈ T
        rw [hRV]
        refine ⟨fun ⟨a, c⟩ => ?_, fun ⟨a, c⟩ => ?_⟩
        · rw [h2 (h1.1 a)] at c
          exact ⟨h1.1 a, c⟩
        · rw [← h2 a] at c
          exact ⟨h1.2 a, c⟩
      -- independence
      have hind : IndepFun V (fun p => restrictTo (G t) p.2) (ν.prod Q) := by
        have hCJ : IndepFun (restrictTo (S := S) J₀ᶜ) (restrictTo (S := S) J₀) Q := by
          have hle : ∀ l : J, MeasurableSpace.comap (restrictTo (S := S) (b ⁻¹' {l}))
              inferInstance ≤ (inferInstance : MeasurableSpace (∀ i, S i)) := fun l =>
            (measurable_restrictTo _).comap_le
          have h1 := indep_iSup_of_disjoint hle hblocks (S := {j}ᶜ) (T := {j})
            disjoint_compl_left
          rw [IndepFun_iff_Indep]
          refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h1 ?_) ?_
          · refine Measurable.comap_le (@Measurable.of_eval _ _ _ (_) _ _ fun i => ?_)
            have hi : b i ∈ ({j}ᶜ : Set J) := i.2
            have hm : Measurable[MeasurableSpace.comap (restrictTo (S := S) (b ⁻¹' {b i}))
                inferInstance] fun x : ∀ i, S i => x i :=
              (measurable_pi_apply (X := fun a : (b ⁻¹' {b i} : Set I) => S a)
                ⟨(i : I), rfl⟩).comp (comap_measurable (restrictTo (S := S) (b ⁻¹' {b i})))
            exact hm.mono (le_iSup₂ (f := fun l (_ : l ∈ ({j}ᶜ : Set J)) =>
              MeasurableSpace.comap (restrictTo (S := S) (b ⁻¹' {l})) inferInstance) (b i) hi)
              le_rfl
          · exact le_iSup₂ (f := fun l (_ : l ∈ ({j} : Set J)) =>
              MeasurableSpace.comap (restrictTo (S := S) (b ⁻¹' {l})) inferInstance) j rfl
        have hGt : IndepFun (restrictTo (S := S) (t : Set I)) (restrictTo (S := S) (G t)) Q :=
          (hrange j (G t) t (hG t) htJ fun i hi i' hi' => hi.2 i' hi').symm
        have h3 : IndepFun (restrictTo (S := S) J₀ᶜ)
            (fun x => (restrictTo (t : Set I) x, restrictTo (G t) x)) Q := by
          have hpair : Measurable fun y : ∀ i : J₀, S i =>
              ((fun i : (t : Set I) => y ⟨i, htJ i.2⟩), fun i : G t => y ⟨i, hG t i.2⟩) :=
            (Measurable.of_eval fun i => measurable_pi_apply _).prodMk
              (Measurable.of_eval fun i => measurable_pi_apply _)
          exact hCJ.comp measurable_id hpair
        have h4 := indepFun_prodMk_left_of_indepFun hC (measurable_restrictTo _)
          (measurable_restrictTo _) h3 hGt
        exact indepFun_prod_seed (hC.prodMk (measurable_restrictTo _))
          (measurable_restrictTo _) h4
      have hGm : Measurable fun p : Ξ × ∀ i, S i => restrictTo (G t) p.2 :=
        (measurable_restrictTo _).comp measurable_snd
      calc ∫⁻ p in E t' ∩ AT, κ p (restrictTo J₀ ⁻¹' U) ∂ν.prod Q
          = ∫⁻ p in E t' ∩ AT, Φ (restrictTo (G t) p.2) ∂ν.prod Q :=
            setLIntegral_congr_fun ((hEm t').inter hATm) fun p hp => hκΦ p hp.1
        _ = ∫⁻ p, D.indicator 1 (V p) * Φ (restrictTo (G t) p.2) ∂ν.prod Q := by
            rw [hEV, ← lintegral_indicator (hVm hD)]
            refine lintegral_congr fun p => ?_
            by_cases hp : V p ∈ D
            · rw [Set.indicator_of_mem (s := V ⁻¹' D) hp, Set.indicator_of_mem hp,
                Pi.one_apply, one_mul]
            · rw [Set.indicator_of_notMem (s := V ⁻¹' D) hp, Set.indicator_of_notMem hp,
                zero_mul]
        _ = (∫⁻ p, D.indicator 1 (V p) ∂ν.prod Q) *
              ∫⁻ p, Φ (restrictTo (G t) p.2) ∂ν.prod Q :=
            lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
              (f := fun p => D.indicator 1 (V p)) ((measurable_one.indicator hD).comp hVm)
              (hΦm.comp hGm)
              (hind.comp (measurable_one.indicator hD) hΦm)
        _ = (ν.prod Q) (E t' ∩ AT) * Q (restrictTo J₀ ⁻¹' U) := by
            congr 1
            · rw [hEV, ← lintegral_indicator_one (hVm hD)]
              rfl
            · rw [lintegral_prod (fun p : Ξ × (∀ i, S i) => Φ (restrictTo (G t) p.2))
                (hΦm.comp hGm).aemeasurable]
              simp only [hmean, lintegral_const, measure_univ, mul_one]
    rw [hL, hsplit _ _ hATm, tsum_congr hterm, ENNReal.tsum_mul_right]
    congr 1
    have := hsplit (fun _ => 1) AT hATm
    simpa only [setLIntegral_one] using this.symm
  have hfst : ((ν.prod Q) ⊗ₘ κ).map f =
      (ν.prod Q).map fun p => (P.recordMap p, restrictTo J₀ᶜ p.2) := by
    have h := congrArg Measure.fst hlaw
    rwa [Measure.fst_map_prodMk hf hg, Measure.fst_prod] at h
  have hsnd : ((ν.prod Q) ⊗ₘ κ).map g = Q.map (restrictTo J₀) := by
    have h := congrArg Measure.snd hlaw
    rwa [Measure.snd_map_prodMk hf hg, Measure.snd_prod] at h
  refine ⟨κ, hκ, hret, ?_, hlaw⟩
  refine (IndepFun_iff_Indep f g _).1 ?_
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable, hfst, hsnd]
  exact hlaw

end HDHC
