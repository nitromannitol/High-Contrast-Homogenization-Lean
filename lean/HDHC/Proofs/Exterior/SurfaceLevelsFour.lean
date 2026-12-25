module

public import HDHC.Proofs.CellFour.NodeScalesExist
public import HDHC.Proofs.CellFour.CellTranslation
public import HDHC.Proofs.Exterior.SurfaceLevelsFour.GoodSet
public import HDHC.Statements.CellFour.CellNetworks
public import HDHC.Statements.CellFour.InnerMeanMeasurable
public import HDHC.Statements.Exterior.SurfaceLevelsFour

/-!
# The levels of a law for d = 4

Target `SurfaceLevelsFour.Stmt`, the case `d = 4`. Inputs taken as hypotheses: `CellNetworks` and
`InnerMeanMeasurable`.

The data of a cell are the weight `H_C`, the maps and the networks with nodes of `CellNetworks`
for the list `2 ^ i < V`, and the matrices of the means of the forward extension for the field and
its transpose. The claims of `CellNetworks` hold for almost every field. They are properties of the
data in a measurable set, so they pass to the law of the array.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.X10

/-- The transposed field depends on the field in the same set. -/
theorem measurable_transposeCoeff_on {d : ℕ} (U : Set (Vec d)) :
    Measurable[coeffSigma d U, coeffSigma d U] (transposeCoeff (d := d)) := by
  refine @measurable_generateFrom _ _ (coeffSigma d U) _ _ ?_
  rintro s ⟨e, e', φ, hφ, t, ht, rfl⟩
  have h : ∀ a : CoeffSpace d,
      coeffPairing e e' φ (transposeCoeff a) = coeffPairing e' e φ a := fun a => by
    refine integral_congr_ae ((transposeCoeff_field a).mono fun x hx => ?_)
    have : vecDot e' (matVecMul (a.field x).transpose e) =
        vecDot e (matVecMul (a.field x) e') := by
      rw [vecDot_eq_dotProduct, vecDot_eq_dotProduct, matVecMul_eq_mulVec, matVecMul_eq_mulVec,
        mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    simp only [hx, this]
  refine MeasurableSpace.measurableSet_generateFrom ⟨e', e, φ, hφ, t, ht, ?_⟩
  ext a
  simp only [Set.mem_preimage, h]

end HDHC.X10

namespace HDHC

open X10

attribute [local instance] X10.borelSpace_matrix X10.secondCountable_matrix

/-- `SurfaceLevelsFour.Stmt` from `CellNetworks` and `InnerMeanMeasurable`. -/
theorem SurfaceLevelsFour.proof_of (hcells : CellNetworks.Stmt)
    (hmeans : InnerMeanMeasurable.Stmt) : SurfaceLevelsFour.Stmt := by
  intro γ hγ hγ1
  obtain ⟨a₀, b, hab⟩ := NodeScalesExist.proof.1 4 γ hγ hγ1
  obtain ⟨κ, c, hκ, hc, hnet⟩ := hcells 4 (by norm_num) γ hγ hγ1 a₀ b hab
  obtain ⟨mom, henv⟩ := CoefficientEnvironment.proof 4 γ (by norm_num) hγ hγ1
  -- the class constant of the levels and of the networks with nodes
  have hc2 : 1 ≤ 2 * c := by linarith
  refine ⟨⟨mom, max κ 2000⟩, a₀, b, 2 * c, 2 * c, le_max_right _ _, hab, hc2, hc2, ?_⟩
  intro K P E₀ Ψ Sc hK hP H₀ hH₀ ht V hV hVR
  obtain ⟨H, hHm, hH1, hae, hcell⟩ := henv K P E₀ Ψ Sc hK hP H₀ hH₀ ht
  set R := 4 * referenceContrast E₀ with hRdef
  have hR : 1 ≤ R := hV.trans hVR
  refine ⟨b * nodeDepth (√R), fun n hn hn1 => ?_⟩
  set Q := normalizedLaw P E₀ H₀ hH₀ ht with hQ
  -- the list of the levels `2 ^ i < V`
  let ι := {i : Fin ⌈V⌉₊ // (2 : ℝ) ^ (i : ℕ) < V}
  let U : ι → ℝ := fun i => 2 ^ (i.1 : ℕ)
  have hU : ∀ i, 1 ≤ U i ∧ U i < V := fun i => ⟨one_le_pow₀ one_le_two, i.2⟩
  obtain ⟨top, net, T, -, hnetm, hTm, htopR, ⟨r, hr⟩, hmain⟩ :=
    hnet n R V hn hV hVR ι U hU H hHm hH1
  obtain ⟨mean, hmm, hmean⟩ := hmeans 4 n 1 n
  -- the data of a cell
  let data := fun a : CoeffSpace 4 =>
    (H a, fun ν => net ν a, fun ν => T ν a, mean a, mean (transposeCoeff a))
  have hdm : Measurable[coeffSigma 4 (unitCell (0 : Fin 4 → ℤ)).toSet] data :=
    hHm.prodMk ((@Measurable.of_eval _ _ _ (_) _ _ hnetm).prodMk
      ((@Measurable.of_eval _ _ _ (_) _ _ hTm).prodMk
        (hmm.prodMk (hmm.comp (measurable_transposeCoeff_on _)))))
  have hsbM : ∀ (X Y : Type) [Finite X] [Finite Y], StandardBorelSpace (Matrix X Y ℝ) :=
    fun X Y _ _ => inferInstanceAs (StandardBorelSpace (X → Y → ℝ))
  have hsb1 : StandardBorelSpace (CellMap 4 n) := hsbM _ _
  have hsb2 : ∀ ν : Option ι,
      StandardBorelSpace (RefinedMap 4 n b (refinedDepth R V (ν.elim V U))) := fun ν => hsbM _ _
  have hsb3 : StandardBorelSpace (Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ) := hsbM _ _
  set W : CellEnv 4 _ := ⟨Q.map fun a z => data (translateCoeff z a), Prod.fst⟩ with hWdef
  have hW : IsCellEnv ⟨mom, max κ 2000⟩ K W :=
    hcell _ data Prod.fst hdm measurable_fst (fun _ => rfl) _
  have hXm : Measurable fun a (z : Fin 4 → ℤ) => data (translateCoeff z a) :=
    Measurable.of_eval fun z => (hdm.comp (C3.measurable_translateCoeff_cell z)).mono
      (coeffSigma_mono (Set.subset_univ _)) le_rfl
  -- the properties of the data of one cell, with the constant `2 ^ j`
  let j : ℝ → ℕ := classExponent c
  have hj : ∀ h : ℝ, 1 ≤ h → c * h ^ c ≤ 2 ^ j h ∧ (2 : ℝ) ^ j h ≤ 2 * c * h ^ (2 * c) := by
    intro h hh
    have h2 := classExponent_bounds hc hh
    refine ⟨h2.1, h2.2.trans ?_⟩
    have h3 : h ^ c ≤ h ^ (2 * c) := Real.rpow_le_rpow_of_exponent_le hh (by linarith)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by linarith)) (by norm_num)
  let good := fun J : ℕ => {s | 1 ≤ W.weight s ∧ (∀ ν x, s.2.1 ν x x ≤ r) ∧
    InClass (√V) (2 ^ J) (s.2.1 none) ∧ (∀ i, InClass (√(U i)) (2 ^ J) (s.2.1 (some i))) ∧
    (V < R → IsNodeNetwork (√V) (2 ^ J) (s.2.2.1 none) (s.2.1 none)) ∧
    (∀ i, IsNodeNetwork (√(U i)) (2 ^ J) (s.2.2.1 (some i)) (s.2.1 (some i))) ∧
    ∀ i, ComparedForm κ √(V / U i) (s.2.1 (some i)) (s.2.1 none)}
  let G := {s | s ∈ good (j (W.weight s))}
  have hnm : ∀ ν : Option ι, Measurable fun s : ℝ × (Option ι → CellMap 4 n) ×
      (∀ ν : Option ι, RefinedMap 4 n b (refinedDepth R V (ν.elim V U))) ×
      Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ × Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ =>
      s.2.1 ν := fun ν => (measurable_pi_apply ν).comp measurable_snd.fst
  have hTm' : ∀ ν : Option ι, Measurable fun s : ℝ × (Option ι → CellMap 4 n) ×
      (∀ ν : Option ι, RefinedMap 4 n b (refinedDepth R V (ν.elim V U))) ×
      Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ × Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ =>
      s.2.2.1 ν := fun ν => (measurable_pi_apply ν).comp measurable_snd.snd.fst
  have hgood : ∀ J, MeasurableSet (good J) := by
    intro J
    simp only [good, Set.ofPred_and, Set.ofPred_forall]
    refine MeasurableSet.inter (measurableSet_le measurable_const hW.measurable_weight) ?_
    refine MeasurableSet.inter (MeasurableSet.iInter fun ν => MeasurableSet.iInter fun x =>
      measurableSet_le ?_ measurable_const) ?_
    · exact (measurable_pi_apply x).comp ((measurable_pi_apply x).comp (hnm ν))
    refine MeasurableSet.inter ((hnm none) (measurableSet_inClass _ _)) ?_
    refine MeasurableSet.inter
      (MeasurableSet.iInter fun i => (hnm (some i)) (measurableSet_inClass _ _)) ?_
    refine MeasurableSet.inter (MeasurableSet.iInter fun _ =>
      ((hTm' none).prodMk (hnm none)) (measurableSet_isNodeNetwork _ _)) ?_
    refine MeasurableSet.inter (MeasurableSet.iInter fun i =>
      ((hTm' (some i)).prodMk (hnm (some i))) (measurableSet_isNodeNetwork _ _)) ?_
    exact MeasurableSet.iInter fun i =>
      ((hnm (some i)).prodMk (hnm none)) (measurableSet_comparedForm _ _)
  have hG : MeasurableSet G := by
    have : G = ⋃ J : ℕ, (fun s => j (W.weight s)) ⁻¹' {J} ∩ good J := by
      ext s
      simp only [G, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨J, hJ, h⟩ => hJ ▸ h⟩
    rw [this]
    exact MeasurableSet.iUnion fun J =>
      (((measurable_classExponent c).comp hW.measurable_weight)
        (MeasurableSet.singleton J)).inter (hgood J)
  -- almost every field has good data in every cell
  have hsq : ∀ {u : ℝ}, 1 ≤ u → 0 < √u := fun hu => Real.sqrt_pos.2 (by linarith)
  have hRsq : ∀ᵐ a ∂Q, ∀ z, data (translateCoeff z a) ∈ G := by
    filter_upwards [hae] with a ha z
    set a' := translateCoeff z a with ha'
    have h1 := hH1 a'
    have hj1 := (hj _ h1).1
    have hpos : 0 < c * H a' ^ c :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
    have h2 := ((hmain z a).2 (ha z))
    obtain ⟨hR0, hVr, hUr⟩ := h2
    have hVin : InClass (√V) (c * H a' ^ c) (net none a') := by
      rcases hVR.lt_or_eq with hlt | heq
      · exact (hVr hlt).inClass
      · rw [htopR heq, heq]
        exact hR0
    refine ⟨h1, fun ν x => hr z a (ha z) ν x, IsTestRegular.mono (hsq hV) hpos hj1 hVin,
      fun i => IsTestRegular.mono (hsq (hU i).1) hpos hj1 (hUr i).inClass, fun hlt => ?_,
      fun i => ?_, fun i => ?_⟩
    · have h := (hVr hlt).nodes
      exact ⟨h.depth_le, h.isNetwork, h.isElimination,
        HasNodeBound.mono hj1 h.isNetwork h.bound⟩
    · have h := (hUr i).nodes
      exact ⟨h.depth_le, h.isNetwork, h.isElimination,
        HasNodeBound.mono hj1 h.isNetwork h.bound⟩
    · have hA := (hUr i).inClass
      exact (comparedForm_iff (InClass.isNetwork (hsq (hU i).1) hA) hA.isIrreducible
        (InClass.isNetwork (hsq hV) hVin) hVin.isIrreducible).2 (hUr i).compared
  have hGae : ∀ᵐ x ∂W.law, ∀ z, x z ∈ G := by
    have hm : MeasurableSet {x : Sample 4 _ | ∀ z, x z ∈ G} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun z => hG.preimage (measurable_pi_apply z)
    exact (ae_map_iff hXm.aemeasurable hm).2 hRsq
  -- the levels
  have hnetm' : ∀ ν : Option ι, ∀ x y, Measurable fun s : ℝ × (Option ι → CellMap 4 n) ×
      (∀ ν : Option ι, RefinedMap 4 n b (refinedDepth R V (ν.elim V U))) ×
      Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ × Matrix (InnerNode 4 1 n) (Terminal 4 n) ℝ =>
      s.2.1 ν x y := fun ν x y =>
    (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (hnm ν))
  have hclass : ∀ (u : ℝ), 1 ≤ u → ∀ (h : ℝ), 1 ≤ h → ∀ Λ : CellMap 4 n,
      InClass (√u) (2 ^ j h) Λ → InClass (√u) (2 * c * h ^ (2 * c)) Λ := fun u hu h hh Λ hΛ =>
    IsTestRegular.mono (hsq hu) (by positivity) (hj h hh).2 hΛ
  have hlevel : ∀ (u : ℝ), 1 ≤ u → ∀ ν : Option ι,
      (∀ s ∈ G, InClass (√u) (2 ^ j (W.weight s)) (s.2.1 ν)) →
      ∃ TT Km : Mat 4, IsLevel W (2 * c) ⟨u, fun s => s.2.1 ν, TT, Km⟩ := by
    intro u hu ν h
    exact exists_isLevel LevelEnvironment.proof StartSolutions.proof MeanPrice.proof (V := W)
      (by norm_num) hc2 hn1 hK hW ⟨u, fun s => s.2.1 ν, 0, 0⟩ hu (hnetm' ν)
      (hGae.mono fun x hx z => hclass u hu _ (hx z).1 _ (h _ (hx z)))
      ⟨r, hGae.mono fun x hx z a => (hx z).2.1 ν a⟩
  obtain ⟨TV, KV, hF⟩ := hlevel V hV none fun s hs => hs.2.2.1
  have hmono : ∀ {x y z : ℝ}, x ≤ y → 0 ≤ z → x * z ≤ y * z := mul_le_mul_of_nonneg_right
  refine ⟨_, inferInstance, inferInstance, data, W, ⟨V, fun s => s.2.1 none, TV, KV⟩,
    { measurable_data := hdm
      law_eq := rfl
      cellEnv := hW
      level := hF
      level_eq := rfl
      top := fun hVeq => ?_
      price_le := ?_ }, ?_, fun i hi => ?_⟩
  · -- at `V = R` the network is the Robin map
    refine Filter.Eventually.of_forall fun a z => ?_
    change IsCellRobinMap a.field z (net none (translateCoeff z a))
    rw [htopR hVeq]
    exact (hmain z a).1
  · filter_upwards [hae] with a ha z Λ hΛ f h hh
    have hv := (CellContacts.proof 4 (unitCell z) one_pos n _ (inv_pos.2 (mesh_pos n))).1
    have hO : (unitCell z).toBox.IsNondegenerate := fun i => by
      simp only [Cube.toBox, unitCell]; linarith
    have huniq := (RobinNetwork.proof 4 _ hO a.field (isEllipticOn_unitCell z a) _ _ hv).1
    have hΛ' : Λ = top (translateCoeff z a) := huniq.unique hΛ (hmain z a).1
    obtain ⟨hR0, hVr, -⟩ := (hmain z a).2 (ha z)
    have hR0n := InClass.isNetwork (hsq hR) hR0
    have hp := PriceN2.price_nonneg hR0n hR0.isIrreducible f hh
    change price Λ f h ≤ max κ 2000 * √(R / V) * price (net none (translateCoeff z a)) f h
    rw [hΛ']
    rcases hVR.lt_or_eq with hlt | heq
    · have hVin := (hVr hlt).inClass
      have hpV := PriceN2.price_nonneg (InClass.isNetwork (hsq hV) hVin) hVin.isIrreducible f hh
      exact ((hVr hlt).compared.price_le f h hh).2.trans
        (hmono (hmono (le_max_left _ _) (Real.sqrt_nonneg _)) hpV)
    · rw [htopR heq]
      have h1 : (1 : ℝ) ≤ max κ 2000 * √(R / V) := by
        rw [heq, div_self (by linarith), Real.sqrt_one, mul_one]
        exact le_trans (by norm_num) (le_max_right _ _)
      exact le_mul_of_one_le_left hp h1
  · -- the class of the level `V`
    rcases hVR.lt_or_eq with hlt | heq
    · have hdepth : refinedDepth R V V = nodeDepth (√V) := ite_eq_left hlt
      refine Or.inl ⟨refinedDepth R V V, fun s => s.2.2.1 none, ?_, fun x y => ?_, ?_⟩
      · rw [hdepth]
        exact (Nat.mul_le_mul le_rfl (nodeDepth_mono (hsq hV)
          (Real.sqrt_le_sqrt hVR))).trans hn
      · exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (hTm' none))
      · refine hGae.mono fun x hx z => ?_
        have h := (hx z).2.2.2.2.1 hlt
        exact ⟨h.depth_le, h.isNetwork, h.isElimination,
          HasNodeBound.mono (hj _ (hx z).1).2 h.isNetwork h.bound⟩
    · refine Or.inr ⟨Q, data, fun s => s.2.2.2.1, fun s => s.2.2.2.2, hXm, rfl, fun x y => ?_,
        fun x y => ?_, ?_⟩
      · exact (measurable_pi_apply y).comp
          ((measurable_pi_apply x).comp measurable_snd.snd.snd.fst)
      · exact (measurable_pi_apply y).comp
          ((measurable_pi_apply x).comp measurable_snd.snd.snd.snd)
      · filter_upwards [hae] with a ha z
        refine ⟨?_, ?_, hmean _, hmean _⟩
        · change HasDescendantBound γ (√V) (H (translateCoeff z a)) (unitCell 0)
            (translateCoeff z a)
          rw [heq]
          exact (CellTranslation.proof 4 z).1 _ _ _ _ (ha z)
        · change IsCellRobinMap (translateCoeff z a).field 0 (net none (translateCoeff z a))
          rw [htopR heq]
          have h := (hmain 0 (translateCoeff z a)).1
          rwa [translateCoeff_zero] at h
  · -- the children at the powers of two
    have hiV : i < ⌈V⌉₊ := by
      have h1 : (i : ℝ) < 2 ^ i := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (i : ℝ) < (⌈V⌉₊ : ℝ) := (h1.trans hi).trans_le (Nat.le_ceil V)
      exact_mod_cast h2
    let k : ι := ⟨⟨i, hiV⟩, hi⟩
    have hk1 : (1 : ℝ) ≤ 2 ^ i := (hU k).1
    have hkV : (2 : ℝ) ^ i ≤ V := (hU k).2.le
    obtain ⟨TU, KU, hGk⟩ := hlevel _ hk1 (some k) fun s hs => hs.2.2.2.1 k
    have hcmp : ∀ s ∈ G, IsCompared κ (2 ^ i) V (s.2.1 (some k)) (s.2.1 none) := by
      intro s hs
      have hA := hs.2.2.2.1 k
      have hB := hs.2.2.1
      exact (comparedForm_iff (InClass.isNetwork (hsq hk1) hA) hA.isIrreducible
        (InClass.isNetwork (hsq hV) hB) hB.isIrreducible).1 (hs.2.2.2.2.2.2 k)
    have hκ' : κ ≤ max κ 2000 := le_max_left _ _
    refine ⟨⟨2 ^ i, fun s => s.2.1 (some k), TU, KU⟩, rfl, hGk,
      { le := hkV
        energy_le := hGae.mono fun x hx z f => ?_
        pairing_le := hGae.mono fun x hx z v f => ?_
        price_le := hGae.mono fun x hx z f h hh => ?_ }, Or.inl ?_⟩
    · have h := (hcmp _ (hx z)).energy_le f
      have hA := InClass.isNetwork (hsq hk1) ((hx z).2.2.2.1 k)
      have hB := InClass.isNetwork (hsq hV) (hx z).2.2.1
      exact ⟨h.1.trans (hmono (hmono hκ' (Real.sqrt_nonneg _)) (hB.energy_nonneg f)),
        h.2.trans (hmono (hmono hκ' (Real.sqrt_nonneg _)) (hA.energy_nonneg f))⟩
    · exact ((hcmp _ (hx z)).pairing_le v f).trans
        (hmono (hmono hκ' (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    · have h1 := (hcmp _ (hx z)).price_le f h hh
      have hA := (hx z).2.2.2.1 k
      have hB := (hx z).2.2.1
      have hpA := PriceN2.price_nonneg (InClass.isNetwork (hsq hk1) hA) hA.isIrreducible f hh
      have hpB := PriceN2.price_nonneg (InClass.isNetwork (hsq hV) hB) hB.isIrreducible f hh
      exact ⟨h1.1.trans (hmono (hmono hκ' (Real.sqrt_nonneg _)) hpB),
        h1.2.trans (hmono (hmono hκ' (Real.sqrt_nonneg _)) hpA)⟩
    · have hdepth : b * refinedDepth R V (2 ^ i) ≤ n := by
        refine (Nat.mul_le_mul le_rfl ?_).trans hn
        unfold refinedDepth
        split
        · exact nodeDepth_mono (hsq hV) (Real.sqrt_le_sqrt hVR)
        · exact nodeDepth_mono (hsq hk1) (Real.sqrt_le_sqrt (hkV.trans hVR))
      refine ⟨refinedDepth R V (2 ^ i), fun s => s.2.2.1 (some k), hdepth, fun x y => ?_, ?_⟩
      · exact (measurable_pi_apply y).comp ((measurable_pi_apply x).comp (hTm' (some k)))
      · refine hGae.mono fun x hx z => ?_
        have h := (hx z).2.2.2.2.2.1 k
        exact ⟨h.depth_le, h.isNetwork, h.isElimination,
          HasNodeBound.mono (hj _ (hx z).1).2 h.isNetwork h.bound⟩

end HDHC
