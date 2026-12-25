module

public import HDHC.Proofs.Walk.RecordLocality.Sequences
public import HDHC.Proofs.Walk.RedrawBlocks.Independence
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.ProductMeasure

/-!
# Drawing the values at a sequence of indices from separated blocks

Helper for `RecordSimulation.Stmt`. For a fixed sequence of indices `z` the values are drawn one
after the other: the value at `z n` from its conditional law given the values drawn before and the
blocks near `z 0, …, z n`, realized with a uniform variable. Together with all blocks they have the
law of the values of the array (`map_simVal`). The key is that this conditional law is the
conditional law given all blocks (`lintegral_markov`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC.SimW1

variable {I J : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)] (near : I → I → Prop)
  (B : J → Set I)

/-- The blocks near a set of indices. -/
def nearBlocks (s : Set I) : Set J := {j | ∃ i ∈ s, ∃ i' ∈ B j, near i' i}

/-- The array cut into blocks. -/
def blockData (x : ∀ i, S i) : ∀ j, ∀ i : B j, S i := fun j => restrictTo (B j) x

theorem nearBlocks_mono {s t : Set I} (h : s ⊆ t) : nearBlocks near B s ⊆ nearBlocks near B t :=
  fun _ ⟨i, hi, hj⟩ => ⟨i, h hi, hj⟩

theorem measurable_blockData : Measurable (blockData (S := S) B) :=
  Measurable.of_eval fun _ => RecordW1.measurable_restrictTo _

/-- What the value at `i` is drawn from: the values at `z` and the blocks near `z` and `i`. -/
abbrev Input {n : ℕ} (z : Fin n → I) (i : I) :=
  (∀ k, S (z k)) × (∀ j : nearBlocks near B (insert i (Set.range z)), ∀ a : B j, S a)

def inputOf {n : ℕ} (z : Fin n → I) (i : I) (v : ∀ k, S (z k)) (y : ∀ j, ∀ a : B j, S a) :
    Input (S := S) near B z i :=
  (v, fun j => y j)

theorem measurable_inputOf {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (z : Fin n → I) (i : I)
    {v : Ω → ∀ k, S (z k)} {y : Ω → ∀ j, ∀ a : B j, S a} (hv : Measurable v)
    (hy : Measurable y) : Measurable fun ω => inputOf near B z i (v ω) (y ω) :=
  hv.prodMk (Measurable.of_eval fun j => (measurable_pi_apply (j : J)).comp hy)

variable [Countable I] [Countable J] [∀ i, StandardBorelSpace (S i)] (Q : Measure (∀ i, S i))
  [IsProbabilityMeasure Q]

include Q in
omit [Countable I] [∀ i, StandardBorelSpace (S i)] in
theorem nonempty_value (i : I) : Nonempty (S i) :=
  (nonempty_of_isProbabilityMeasure Q).map fun x => x i

/-- The conditional law of the value at `i` given the values at `z` and the nearby blocks. -/
noncomputable def condLaw {n : ℕ} (z : Fin n → I) (i : I) :
    Kernel (Input (S := S) near B z i) (S i) :=
  have := nonempty_value Q i
  condDistrib (fun x => x i)
    (fun x => inputOf near B z i (fun k => x (z k)) (blockData B x)) Q

instance isMarkov_condLaw {n : ℕ} (z : Fin n → I) (i : I) :
    IsMarkovKernel (condLaw near B Q z i) := by
  have := nonempty_value Q i
  exact inferInstanceAs (IsMarkovKernel (condDistrib _ _ _))

omit [Countable I] [Countable J] in
theorem exists_draw {n : ℕ} (z : Fin n → I) (i : I) :
    ∃ f : Input (S := S) near B z i → unitInterval → S i, Measurable (Function.uncurry f) ∧
      ∀ a, volume.map (f a) = condLaw near B Q z i a :=
  have := nonempty_value Q i
  Kernel.exists_measurable_map_eq_unitInterval _

/-- The value at `i` as a function of the input and of a uniform variable. -/
noncomputable def draw {n : ℕ} (z : Fin n → I) (i : I) :
    Input (S := S) near B z i → unitInterval → S i :=
  (exists_draw near B Q z i).choose

omit [Countable I] [Countable J] in
theorem measurable_draw {n : ℕ} (z : Fin n → I) (i : I) :
    Measurable (Function.uncurry (draw near B Q z i)) :=
  (exists_draw near B Q z i).choose_spec.1

omit [Countable I] [Countable J] in
theorem map_draw {n : ℕ} (z : Fin n → I) (i : I) (a : Input (S := S) near B z i) :
    volume.map (draw near B Q z i a) = condLaw near B Q z i a :=
  (exists_draw near B Q z i).choose_spec.2 a

/-- The values drawn at the indices `z`, from the uniform variables and the blocks. -/
noncomputable def simVal : (n : ℕ) → (z : Fin n → I) →
    (ℕ → unitInterval) × (∀ j, ∀ a : B j, S a) → ∀ k, S (z k)
  | 0, _, _ => fun k => k.elim0
  | n + 1, z, ω => Fin.snoc (α := fun k => S (z k)) (simVal n (Fin.init z) ω)
      (draw near B Q (Fin.init z) (z (Fin.last n))
        (inputOf near B _ _ (simVal n (Fin.init z) ω) ω.2) (ω.1 n))

omit [Countable I] [Countable J] in
theorem simVal_castSucc {n : ℕ} (z : Fin (n + 1) → I)
    (ω : (ℕ → unitInterval) × (∀ j, ∀ a : B j, S a)) :
    (fun k : Fin n => simVal near B Q (n + 1) z ω k.castSucc) =
      simVal near B Q n (Fin.init z) ω :=
  funext fun k => by
    rw [simVal]
    exact Fin.snoc_castSucc (α := fun k => S (z k)) _ _ k

omit [Countable I] [Countable J] in
theorem measurable_simVal : ∀ (n : ℕ) (z : Fin n → I), Measurable (simVal near B Q n z)
  | 0, _ => Measurable.of_eval fun k => k.elim0
  | n + 1, z => by
    have ih := measurable_simVal n (Fin.init z)
    have hlast : Measurable fun ω : (ℕ → unitInterval) × (∀ j, ∀ a : B j, S a) =>
        draw near B Q (Fin.init z) (z (Fin.last n))
          (inputOf near B _ _ (simVal near B Q n (Fin.init z) ω) ω.2) (ω.1 n) :=
      (measurable_draw near B Q _ _).comp
        ((measurable_inputOf near B _ _ ih measurable_snd).prodMk
          ((measurable_pi_apply n).comp measurable_fst))
    refine Measurable.of_eval fun k => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · have e : (fun ω => simVal near B Q (n + 1) z ω (Fin.last n)) =
          fun ω => draw near B Q (Fin.init z) (z (Fin.last n))
            (inputOf near B _ _ (simVal near B Q n (Fin.init z) ω) ω.2) (ω.1 n) :=
        funext fun ω => by
          rw [simVal]
          exact Fin.snoc_last (α := fun k => S (z k)) _ _
      rw [e]
      exact hlast
    · have e : (fun ω => simVal near B Q (n + 1) z ω k.castSucc) =
          fun ω => simVal near B Q n (Fin.init z) ω k := funext fun ω =>
        congrFun (simVal_castSucc near B Q z ω) k
      rw [e]
      exact (measurable_pi_apply (X := fun k => S (Fin.init z k)) k).comp ih

omit [Countable I] [Countable J] in
/-- The values depend only on the first `n` uniform variables and on the blocks near `z`. -/
theorem simVal_congr : ∀ (n : ℕ) (z : Fin n → I)
    (ω ω' : (ℕ → unitInterval) × (∀ j, ∀ a : B j, S a)), (∀ m < n, ω.1 m = ω'.1 m) →
    (∀ j ∈ nearBlocks near B (Set.range z), ω.2 j = ω'.2 j) →
    simVal near B Q n z ω = simVal near B Q n z ω'
  | 0, _, _, _, _, _ => rfl
  | n + 1, z, ω, ω', h1, h2 => by
    have hsub : insert (z (Fin.last n)) (Set.range (Fin.init z)) ⊆ Set.range z := by
      refine Set.insert_subset ⟨_, rfl⟩ ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨k.castSucc, rfl⟩
    have ih := simVal_congr n (Fin.init z) ω ω' (fun m hm => h1 m (by omega))
      fun j hj => h2 j (nearBlocks_mono near B ((Set.subset_insert _ _).trans hsub) hj)
    have hin : inputOf near B (Fin.init z) (z (Fin.last n))
        (simVal near B Q n (Fin.init z) ω') ω.2 = inputOf near B (Fin.init z) (z (Fin.last n))
          (simVal near B Q n (Fin.init z) ω') ω'.2 :=
      congrArg (Prod.mk _) (funext fun j => h2 j (nearBlocks_mono near B hsub j.2))
    simp only [simVal, ih, hin, h1 n (Nat.lt_succ_self n)]

/-! ## The law of the values -/

omit [Countable I] [Countable J] in
/-- The conditional law of `x i` given the values at `z` and the nearby blocks is also the
conditional law given the values at `z` and all blocks. -/
theorem lintegral_markov (hsymm : Std.Symm near) (hQ : IsRangeDependent near Q)
    (hB : ∀ j j', j ≠ j' → ∀ i ∈ B j, ∀ i' ∈ B j', ¬near i i') {n : ℕ} (z : Fin n → I) (i : I)
    {G : (∀ k, S (z k)) × (∀ j, ∀ a : B j, S a) × S i → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x, G (fun k => x (z k), blockData B x, x i) ∂Q =
      ∫⁻ x, ∫⁻ a, G (fun k => x (z k), blockData B x, a)
        ∂condLaw near B Q z i (inputOf near B z i (fun k => x (z k)) (blockData B x)) ∂Q := by
  classical
  have := nonempty_value Q i
  set s : Set I := insert i (Set.range z) with hs
  set N : Set J := nearBlocks near B s with hN
  let U : (∀ i, S i) → Input (S := S) near B z i := fun x =>
    inputOf near B z i (fun k => x (z k)) (blockData B x)
  let W : (∀ i, S i) → ∀ j : (Nᶜ : Set J), ∀ a : B j, S a := fun x j => blockData B x j
  have hz : Measurable fun x : ∀ i, S i => fun k => x (z k) :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have hU : Measurable U := measurable_inputOf near B z i hz (measurable_blockData B)
  have hW : Measurable W := Measurable.of_eval fun j =>
    (measurable_pi_apply (j : J)).comp (measurable_blockData B)
  have hZ : Measurable fun x : ∀ i, S i => x i := measurable_pi_apply i
  -- independence of the far blocks
  have hind : IndepFun (fun x => (U x, x i)) W Q := by
    set A : Set I := s ∪ ⋃ j ∈ N, B j with hA
    set C : Set I := ⋃ j ∈ (Nᶜ : Set J), B j with hC
    have hAC : ∀ a ∈ A, ∀ c ∈ C, ¬near a c := by
      intro a ha c hc hac
      obtain ⟨j, hj, hcj⟩ := Set.mem_iUnion₂.1 hc
      rcases ha with ha | ha
      · exact hj ⟨a, ha, c, hcj, hsymm.symm _ _ hac⟩
      · obtain ⟨j', hj', haj⟩ := Set.mem_iUnion₂.1 ha
        exact hB j' j (fun h => hj (h ▸ hj')) a haj c hcj hac
    have hzs : ∀ k, z k ∈ A := fun k => Or.inl (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    have hiA : i ∈ A := Or.inl (Set.mem_insert _ _)
    have hNA : ∀ j : N, ∀ a ∈ B j, a ∈ A := fun j a ha =>
      Or.inr (Set.mem_iUnion₂.2 ⟨j, j.2, ha⟩)
    have hNC : ∀ j : (Nᶜ : Set J), ∀ a ∈ B j, a ∈ C := fun j a ha =>
      Set.mem_iUnion₂.2 ⟨j, j.2, ha⟩
    have hf : Measurable fun u : ∀ a : A, S a =>
        (((fun k => u ⟨z k, hzs k⟩), fun (j : N) (a : B j) => u ⟨a, hNA j a a.2⟩),
          u ⟨i, hiA⟩) :=
      ((Measurable.of_eval fun k => measurable_pi_apply _).prodMk
        (Measurable.of_eval fun j => Measurable.of_eval fun a => measurable_pi_apply _)).prodMk
        (measurable_pi_apply _)
    have hg : Measurable fun c : ∀ a : C, S a =>
        fun (j : (Nᶜ : Set J)) (a : B j) => c ⟨a, hNC j a a.2⟩ :=
      Measurable.of_eval fun j => Measurable.of_eval fun a => measurable_pi_apply _
    exact (hQ A C hAC).comp hf hg
  -- put the far blocks back
  let rc : (∀ j : N, ∀ a : B j, S a) × (∀ j : (Nᶜ : Set J), ∀ a : B j, S a) →
      ∀ j, ∀ a : B j, S a := fun p j => if h : j ∈ N then p.1 ⟨j, h⟩ else p.2 ⟨j, h⟩
  have hrc : Measurable rc := by
    refine Measurable.of_eval fun j => ?_
    by_cases h : j ∈ N
    · simp only [rc, h, dite_true]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [rc, h, dite_false]
      exact (measurable_pi_apply _).comp measurable_snd
  have hrcUW : ∀ x : ∀ i, S i, rc ((U x).2, W x) = blockData B x := fun x => by
    funext j
    by_cases h : j ∈ N
    · exact dite_eq_left h
    · exact dite_eq_right h
  let F : (Input (S := S) near B z i × S i) × (∀ j : (Nᶜ : Set J), ∀ a : B j, S a) → ℝ≥0∞ :=
    fun q => G (q.1.1.1, rc (q.1.1.2, q.2), q.1.2)
  have hF : Measurable F := hG.comp
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((hrc.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        measurable_snd)).prodMk (measurable_snd.comp measurable_fst)))
  let H : Input (S := S) near B z i × (∀ j : (Nᶜ : Set J), ∀ a : B j, S a) → ℝ≥0∞ :=
    fun q => ∫⁻ a, F ((q.1, a), q.2) ∂condLaw near B Q z i q.1
  have hH : Measurable H := by
    have h1 : Measurable fun q : (Input (S := S) near B z i ×
        (∀ j : (Nᶜ : Set J), ∀ a : B j, S a)) × S i => F ((q.1.1, q.2), q.1.2) :=
      hF.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
    exact Measurable.lintegral_kernel_prod_right'
      (κ := (condLaw near B Q z i).comap Prod.fst measurable_fst) h1
  have hcond : (Q.map U) ⊗ₘ condLaw near B Q z i = Q.map fun x => (U x, x i) :=
    compProd_map_condDistrib hU.aemeasurable hZ.aemeasurable
  have h1 : ∫⁻ x, F ((U x, x i), W x) ∂Q = ∫⁻ x, H (U x, W x) ∂Q := by
    have hUZ := hU.prodMk hZ
    have hindU : IndepFun U W Q := hind.comp measurable_fst measurable_id
    rw [← lintegral_map (f := F) hF (hUZ.prodMk hW),
      (indepFun_iff_map_prod_eq_prod_map_map hUZ.aemeasurable hW.aemeasurable).1 hind,
      ← lintegral_map (f := H) hH (hU.prodMk hW),
      (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable).1 hindU,
      lintegral_prod_symm _ hF.aemeasurable, lintegral_prod_symm _ hH.aemeasurable]
    refine lintegral_congr fun w => ?_
    rw [← hcond, Measure.lintegral_compProd
      (f := fun p => F (p, w)) (hF.comp measurable_prodMk_right)]
  calc ∫⁻ x, G (fun k => x (z k), blockData B x, x i) ∂Q
      = ∫⁻ x, F ((U x, x i), W x) ∂Q := lintegral_congr fun x => by
        change _ = G (_, rc ((U x).2, W x), _)
        rw [hrcUW]
        rfl
    _ = ∫⁻ x, H (U x, W x) ∂Q := h1
    _ = _ := lintegral_congr fun x => by
        refine lintegral_congr fun a => ?_
        change G (_, rc ((U x).2, W x), a) = _
        rw [hrcUW]
        rfl

/-- The law of the independent uniform variables. -/
noncomputable abbrev uniforms : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ => volume

/-- The `n`-th uniform variable is independent of a function of the earlier ones. -/
theorem lintegral_uniforms {α : Type*} [MeasurableSpace α] (n : ℕ)
    {f : (ℕ → unitInterval) → α} (hf : Measurable f)
    (hdep : ∀ l l' : ℕ → unitInterval, (∀ m < n, l m = l' m) → f l = f l')
    {G : α × unitInterval → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ l, G (f l, l n) ∂uniforms = ∫⁻ l, (∫⁻ t, G (f l, t)) ∂uniforms := by
  classical
  have hind : IndepFun f (fun l => l n) uniforms := by
    have h0 : iIndepFun (fun (m : ℕ) (l : ℕ → unitInterval) => l m) uniforms :=
      iIndepFun_infinitePi (X := fun _ t => t) fun _ => measurable_id
    have h1 := h0.indepFun_finset (Finset.range n) {n}
      (Finset.disjoint_singleton_right.2 Finset.notMem_range_self) fun m => measurable_pi_apply m
    let ext : (Finset.range n → unitInterval) → ℕ → unitInterval := fun u m =>
      if h : m ∈ Finset.range n then u ⟨m, h⟩ else 0
    have hext : Measurable ext := by
      refine Measurable.of_eval fun m => ?_
      by_cases h : m ∈ Finset.range n
      · simp only [ext, h, dite_true]
        exact measurable_pi_apply _
      · simp only [ext, h, dite_false]
        exact measurable_const
    have h2 := h1.comp (φ := f ∘ ext) (ψ := fun u => u ⟨n, Finset.mem_singleton_self n⟩)
      (hf.comp hext)
      (measurable_pi_apply (X := fun _ : ({n} : Finset ℕ) => unitInterval) _)
    have hfe : (f ∘ ext) ∘ (fun (l : ℕ → unitInterval) (m : Finset.range n) => l m) = f :=
      funext fun l => hdep _ _ fun m hm => by
        simp only [ext]
        exact dite_eq_left (Finset.mem_range.2 hm)
    rw [hfe] at h2
    exact h2
  have hn : Measurable fun l : ℕ → unitInterval => l n := measurable_pi_apply n
  have hmap : uniforms.map (fun l => l n) = volume :=
    Measure.infinitePi_map_eval (fun _ => volume) n
  rw [← lintegral_map (f := G) hG (hf.prodMk hn),
    (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hn.aemeasurable).1 hind, hmap,
    lintegral_prod _ hG.aemeasurable, lintegral_map hG.lintegral_prod_right' hf]

omit [Countable I] [Countable J] in
/-- For a fixed sequence of indices the drawn values, together with all blocks, have the law of
the values of the array together with its blocks. -/
theorem map_simVal (hsymm : Std.Symm near) (hQ : IsRangeDependent near Q)
    (hB : ∀ j j', j ≠ j' → ∀ i ∈ B j, ∀ i' ∈ B j', ¬near i i') :
    ∀ (n : ℕ) (z : Fin n → I),
      ((uniforms.prod (Q.map (blockData B))).map fun ω => (ω.2, simVal near B Q n z ω)) =
        Q.map fun x => (blockData B x, fun k => x (z k)) := by
  intro n
  have hY := measurable_blockData (S := S) B
  induction n with
  | zero =>
    intro z
    have h0 : ∀ v w : ∀ k : Fin 0, S (z k), v = w := fun v w => funext fun k => k.elim0
    have h1 : (fun ω : (ℕ → unitInterval) × (∀ j, ∀ a : B j, S a) =>
          (ω.2, simVal near B Q 0 z ω)) =
        (fun y => (y, fun k : Fin 0 => k.elim0)) ∘ Prod.snd :=
      funext fun ω => congrArg (Prod.mk _) (h0 _ _)
    have h2 : (fun x => (blockData B x, fun k => x (z k))) =
        (fun y => (y, fun k : Fin 0 => k.elim0)) ∘ blockData (S := S) B :=
      funext fun x => congrArg (Prod.mk _) (h0 _ _)
    have hm : Measurable fun y : ∀ j, ∀ a : B j, S a =>
        (y, (fun k => k.elim0 : ∀ k : Fin 0, S (z k))) := measurable_id.prodMk measurable_const
    rw [h1, h2, ← Measure.map_map hm measurable_snd, ← Measure.map_map hm hY,
      Measure.map_snd_prod, measure_univ, one_smul]
  | succ n ih =>
    intro z
    have hz : Measurable fun x : ∀ i, S i => fun k => x (z k) :=
      Measurable.of_eval fun k => measurable_pi_apply _
    have hsim := measurable_simVal near B Q (n + 1) z
    have hsim' := measurable_simVal near B Q n (Fin.init z)
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [lintegral_map hF (measurable_snd.prodMk hsim), lintegral_map hF (hY.prodMk hz)]
    set i : I := z (Fin.last n) with hi
    -- the law of the last value
    let G : (∀ k, S (Fin.init z k)) × (∀ j, ∀ a : B j, S a) × S i → ℝ≥0∞ := fun q =>
      F (q.2.1, Fin.snoc (α := fun k => S (z k)) q.1 q.2.2)
    have hsnoc : Measurable fun q : (∀ k, S (Fin.init z k)) × S i =>
        Fin.snoc (α := fun k => S (z k)) q.1 q.2 := by
      refine Measurable.of_eval fun k => ?_
      refine Fin.lastCases ?_ (fun k => ?_) k
      · have e : (fun q : (∀ k, S (Fin.init z k)) × S i =>
            Fin.snoc (α := fun k => S (z k)) q.1 q.2 (Fin.last n)) = fun q => q.2 :=
          funext fun q => Fin.snoc_last (α := fun k => S (z k)) _ _
        rw [e]
        exact measurable_snd
      · have e : (fun q : (∀ k, S (Fin.init z k)) × S i =>
            Fin.snoc (α := fun k => S (z k)) q.1 q.2 k.castSucc) = fun q => q.1 k :=
          funext fun q => Fin.snoc_castSucc (α := fun k => S (z k)) _ _ k
        rw [e]
        exact (measurable_pi_apply (X := fun k => S (Fin.init z k)) k).comp measurable_fst
    have hG : Measurable G := hF.comp ((measurable_fst.comp measurable_snd).prodMk
      (hsnoc.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    let Φ : (∀ j, ∀ a : B j, S a) × (∀ k, S (Fin.init z k)) → ℝ≥0∞ := fun q =>
      ∫⁻ a, G (q.2, q.1, a) ∂condLaw near B Q (Fin.init z) i
        (inputOf near B _ _ q.2 q.1)
    have hΦ : Measurable Φ := by
      have h1 : Measurable fun q : ((∀ j, ∀ a : B j, S a) × (∀ k, S (Fin.init z k))) × S i =>
          G (q.1.2, q.1.1, q.2) :=
        hG.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact Measurable.lintegral_kernel_prod_right'
        (κ := (condLaw near B Q (Fin.init z) i).comap
          (fun q : (∀ j, ∀ a : B j, S a) × (∀ k, S (Fin.init z k)) =>
            inputOf near B _ _ q.2 q.1)
          (measurable_inputOf near B _ _ measurable_snd measurable_fst)) h1
    have hstep : ∫⁻ ω, F (ω.2, simVal near B Q (n + 1) z ω)
          ∂uniforms.prod (Q.map (blockData B)) =
        ∫⁻ ω, Φ (ω.2, simVal near B Q n (Fin.init z) ω)
          ∂uniforms.prod (Q.map (blockData B)) := by
      have hL : Measurable fun ω : (ℕ → unitInterval) × (∀ j, ∀ a : B j, S a) =>
          F (ω.2, simVal near B Q (n + 1) z ω) := hF.comp (measurable_snd.prodMk hsim)
      have hR : Measurable fun ω : (ℕ → unitInterval) × (∀ j, ∀ a : B j, S a) =>
          Φ (ω.2, simVal near B Q n (Fin.init z) ω) := hΦ.comp (measurable_snd.prodMk hsim')
      rw [lintegral_prod_symm _ hL.aemeasurable, lintegral_prod_symm _ hR.aemeasurable]
      refine lintegral_congr fun y => ?_
      let f : (ℕ → unitInterval) → ∀ k, S (Fin.init z k) := fun l =>
        simVal near B Q n (Fin.init z) (l, y)
      have hf : Measurable f := hsim'.comp measurable_prodMk_right
      let G' : (∀ k, S (Fin.init z k)) × unitInterval → ℝ≥0∞ := fun q =>
        G (q.1, y, draw near B Q (Fin.init z) i (inputOf near B _ _ q.1 y) q.2)
      have hG' : Measurable G' := hG.comp (measurable_fst.prodMk (measurable_const.prodMk
        ((measurable_draw near B Q _ _).comp
          ((measurable_inputOf near B _ _ measurable_fst measurable_const).prodMk
            measurable_snd))))
      have h := lintegral_uniforms n hf
        (fun l l' h => simVal_congr near B Q n _ (l, y) (l', y) h fun _ _ => rfl) hG'
      refine (lintegral_congr fun l => ?_).trans (h.trans (lintegral_congr fun l => ?_))
      · change F (y, simVal near B Q (n + 1) z (l, y)) = F (y, Fin.snoc (α := fun k => S (z k)) _ _)
        rw [simVal]
      · change _ = ∫⁻ a, G (f l, y, a) ∂condLaw near B Q (Fin.init z) i
          (inputOf near B _ _ (f l) y)
        rw [← map_draw, lintegral_map]
        · exact hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        · exact (measurable_draw near B Q _ _).comp measurable_prodMk_left
    have hz' : Measurable fun x : ∀ i, S i => fun k => x (Fin.init z k) :=
      Measurable.of_eval fun k => measurable_pi_apply _
    have hih : ∫⁻ ω, Φ (ω.2, simVal near B Q n (Fin.init z) ω)
          ∂uniforms.prod (Q.map (blockData B)) =
        ∫⁻ x, Φ (blockData B x, fun k => x (Fin.init z k)) ∂Q := by
      rw [← lintegral_map (f := Φ) hΦ (measurable_snd.prodMk hsim'), ih (Fin.init z),
        lintegral_map hΦ (hY.prodMk hz')]
    rw [hstep, hih]
    refine (lintegral_markov near B Q hsymm hQ hB (Fin.init z) i hG).symm.trans
      (lintegral_congr fun x => ?_)
    exact congrArg (fun v => F (blockData B x, v))
      (Fin.snoc_init_self (α := fun k => S (z k)) fun k => x (z k))

end HDHC.SimW1
