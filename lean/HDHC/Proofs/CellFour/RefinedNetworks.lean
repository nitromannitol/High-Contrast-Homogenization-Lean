module

public import HDHC.Defs.Network.Facts
public import HDHC.Statements.CellFour.ComparisonPrices
public import HDHC.Statements.CellFour.Elimination
public import HDHC.Statements.CellFour.InnerMeanMeasurable
public import HDHC.Statements.CellFour.NodeSystemClosed
public import HDHC.Statements.CellFour.NodeSystemExists
public import HDHC.Statements.CellFour.RefinedNetworks
public import HDHC.Statements.CellFour.SystemClass
public import HDHC.Statements.CellFour.SystemComparison
public import HDHC.Statements.CellFour.SystemProducts
public import HDHC.Statements.Cell.RobinClass
public import HDHC.Statements.Cell.RobinMeasurable
public import HDHC.Statements.Network.MeasurableSelection

/-!
# Assembly of Proposition 4.1(i)-(ii)
-/

@[expose] public section

open MeasureTheory

namespace HDHC

theorem translateCoeff_zero {d : ℕ} (a : CoeffSpace d) : translateCoeff 0 a = a := by
  refine Subtype.ext (AEEqFun.ext ?_)
  filter_upwards [translateField_ae 0 a.1] with x hx
  refine hx.trans (congrArg (fun y => a.1 y) ?_)
  ext i
  simp [intVec]

theorem measurable_smul_cellMap {α : Type*} {_ : MeasurableSpace α} {d n : ℕ} (r : ℝ)
    {f : α → CellMap d n} (hf : Measurable f) : Measurable fun a => r • f a :=
  measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun y =>
    (measurable_pi_iff.1 (measurable_pi_iff.1 hf x) y).const_mul r

theorem nodeDepth_mono {l l' : ℝ} (hl : 0 < l) (h : l ≤ l') : nodeDepth l ≤ nodeDepth l' :=
  max_le_max le_rfl (Nat.ceil_mono (Real.logb_le_logb_of_le one_lt_two hl h))

/-- One Borel map that solves (4.5a), (4.5b), as a function of `P` and the matrix of the means. -/
theorem exists_system_rule (hsel : MeasurableSelection.Stmt) (hclosed : NodeSystemClosed.Stmt)
    (d n b N : ℕ) (ι : Type) [Fintype ι] (C₀ B ρ l : ℝ) (li : ι → ℝ) :
    ∃ (s : CellMap d n × Matrix (InnerNode d b N) (Terminal d n) ℝ → RefinedMap d n b N)
      (si : ι → CellMap d n × Matrix (InnerNode d b N) (Terminal d n) ℝ → RefinedMap d n b N),
      Measurable s ∧ (∀ i, Measurable (si i)) ∧ ∀ y,
        (∃ T Tc, IsNetwork T ∧ (∀ i, IsNetwork (Tc i)) ∧
          IsNodeSystem C₀ B ρ l li y.1 y.2 T Tc) →
        IsNetwork (s y) ∧ (∀ i, IsNetwork (si i y)) ∧
          IsNodeSystem C₀ B ρ l li y.1 y.2 (s y) fun i => si i y := by
  let V := RefinedVertex d n b N
  let J := (V × V) ⊕ (ι × V × V)
  let mat : (J → ℝ) → RefinedMap d n b N × (ι → RefinedMap d n b N) := fun w =>
    (fun x y => w (Sum.inl (x, y)), fun i x y => w (Sum.inr (i, x, y)))
  have hmat : Continuous mat :=
    (continuous_pi fun x => continuous_pi fun y => continuous_apply _).prodMk
      (continuous_pi fun i => continuous_pi fun x => continuous_pi fun y => continuous_apply _)
  have : SecondCountableTopology (CellMap d n) :=
    inferInstanceAs (SecondCountableTopology (Terminal d n → Terminal d n → ℝ))
  have : SecondCountableTopology (Matrix (InnerNode d b N) (Terminal d n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (InnerNode d b N → Terminal d n → ℝ))
  obtain ⟨-, s, hs, h⟩ := hsel (CellMap d n × Matrix (InnerNode d b N) (Terminal d n) ℝ) J _
    ((hclosed d n b N ι C₀ B ρ l li).preimage
      (continuous_fst.prodMk (hmat.comp continuous_snd)))
  refine ⟨fun y => (mat (s y)).1, fun i y => (mat (s y)).2 i, ?_, fun i => ?_, fun y hy => ?_⟩
  · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun x' =>
      (measurable_pi_apply (Sum.inl (x, x'))).comp hs
  · exact measurable_pi_iff.2 fun x => measurable_pi_iff.2 fun x' =>
      (measurable_pi_apply (Sum.inr (i, x, x'))).comp hs
  · obtain ⟨T, Tc, hT⟩ := hy
    exact h y ⟨Sum.elim (fun q => T q.1 q.2) fun q => Tc q.1 q.2.1 q.2.2, hT⟩

/-- The claims for one level, from the class, the comparison and (4.4) for `Elim(T)`. -/
theorem isRefinedLevel_of (hprice : ComparisonPrices.Stmt) {d n b N : ℕ} {C₀ B M U W : ℝ}
    (hC₀ : 32 ≤ C₀) (hU : 1 ≤ U) (hUW : U < W) {T : RefinedMap d n b N} {E ΛW : CellMap d n}
    (hN : nodeDepth (√U) ≤ N) (hT : IsNetwork T) (hE : IsElimination T E)
    (hclass : InClass (√U) B ((√U)⁻¹ • E)) (hbd : HasNodeBound (nodeDepth (√U)) M T)
    (hW : IsNetwork ΛW) (hW' : IsIrreducible ΛW)
    (hcmp : ∀ z f : Terminal d n → ℝ, 0 ≤ C₀ * energy (√W • ΛW) z + energy E f +
      pairing E z f + √U / √W * pairing (√W • ΛW) f z) :
    IsRefinedLevel (64 * C₀) B M U W T ((√U)⁻¹ • E) ΛW := by
  have hu : 0 < √U := Real.sqrt_pos.2 (by linarith)
  have h1 : √U • (√U)⁻¹ • E = E := smul_inv_smul₀ hu.ne' E
  refine ⟨hclass, ⟨hN, hT, by rwa [h1], hbd⟩, ?_⟩
  refine hprice _ C₀ U W hC₀ hU hUW _ _ (hclass.isNetwork hu) hclass.isIrreducible hW hW' ?_
  rwa [h1]

theorem RefinedNetworks_of (hex : NodeSystemExists.Stmt) (hclosed : NodeSystemClosed.Stmt)
    (hsel : MeasurableSelection.Stmt) (hclass : SystemClass.Stmt)
    (hcmp : SystemComparison.Stmt) (hprod : SystemProducts.Stmt) (hprice : ComparisonPrices.Stmt)
    (helim : Elimination.Stmt) (hrobin : RobinClass.Stmt) (hrule : RobinMeasurable.Stmt)
    (hmean : InnerMeanMeasurable.Stmt) : RefinedNetworks.Stmt := by
  intro d hd γ hγ hγ1 a₀ b hab
  obtain ⟨C₀, c₁, hC₀, hc₁, hex⟩ := hex d hd γ hγ hγ1 a₀ b hab
  obtain ⟨c₂, hc₂, hrobin⟩ := hrobin d hd γ hγ hγ1
  have : NeZero d := ⟨by omega⟩
  set c := max 4 (max c₁ c₂) with hc
  have hc4 : 4 ≤ c := le_max_left _ _
  have hcc₁ : c₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcc₂ : c₂ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hpow : ∀ {c' H : ℝ}, 1 ≤ c' → c' ≤ c → 1 ≤ H → c' * H ^ c' ≤ c * H ^ c :=
    fun h1 h2 h3 => mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le h3 h2)
      (Real.rpow_nonneg (by linarith) _) (by linarith)
  refine ⟨64 * C₀, c, by linarith, by linarith, fun n R V hn hV hVR ι _ U hU => ?_⟩
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · have h1 := hab.separated
      have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h3 : (1 : ℝ) ≤ 3 ^ a₀ := one_le_pow₀ (by norm_num)
      simp only [pow_zero] at h1
      nlinarith
    · exact h
  have hn1 : 1 ≤ n := by
    have h1 : 1 ≤ nodeDepth (√R) := le_max_left _ _
    exact (Nat.mul_le_mul hb h1).trans hn
  obtain ⟨top, htop, hR⟩ := hrule d n
  have htopR : ∀ a : CoeffSpace d, IsCellRobinMap a.field 0 (top a) := fun a => by
    have := (hR 0).1 a
    rwa [translateCoeff_zero] at this
  have hR1 : 1 ≤ R := hV.trans hVR
  -- a family of networks with the conditions (4.5) for a given parent level
  have key : ∀ (l : ℝ), 1 ≤ l → l < √R → ∀ (κ : Type) [Fintype κ] (li : κ → ℝ),
      (∀ i, 1 ≤ li i ∧ li i < l) →
      ∃ (T : ℕ → CoeffSpace d → RefinedMap d n b (nodeDepth l))
        (Tc : κ → ℕ → CoeffSpace d → RefinedMap d n b (nodeDepth l)),
        (∀ e, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (T e)) ∧
        (∀ i e, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (Tc i e)) ∧
        ∀ (H : ℝ) (e : ℕ) (a : CoeffSpace d), 1 ≤ H → c * H ^ c ≤ 2 ^ e →
          HasDescendantBound γ (√R) H (unitCell 0) a → ∃ Mm,
            IsNetwork (T e a) ∧ (∀ i, IsNetwork (Tc i e a)) ∧
            IsNodeSystem C₀ (2 ^ e) (√R) l li (√R • top a) Mm (T e a) fun i => Tc i e a := by
    intro l hl hlR κ _ li hli
    obtain ⟨mean, hmeanm, hmean⟩ := hmean d n b (nodeDepth l)
    choose s si hs hsi h using fun e : ℕ =>
      exists_system_rule hsel hclosed d n b (nodeDepth l) κ C₀ (2 ^ e) (√R) l li
    have hdata : Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet]
        fun a => (√R • top a, mean a) :=
      (measurable_smul_cellMap (√R) htop).prodMk hmeanm
    refine ⟨fun e a => s e (√R • top a, mean a), fun i e a => si e i (√R • top a, mean a),
      fun e => (hs e).comp hdata, fun i e => (hsi e i).comp hdata, ?_⟩
    intro H e a hH he ha
    refine ⟨mean a, h e (√R • top a, mean a) ?_⟩
    refine hex (√R) H l (2 ^ e) hH hl hlR ((hpow hc₁ hcc₁ hH).trans he) a ha n
      ((Nat.mul_le_mul le_rfl (nodeDepth_mono (by linarith) hlR.le)).trans hn) (top a) (htopR a)
      (mean a) (hmean a) κ li hli
  obtain ⟨-, elim, helimm, helim'⟩ := helim (Terminal d n) (InnerNode d b (nodeDepth (√V)))
  have hB4 : ∀ {H : ℝ} {e : ℕ}, 1 ≤ H → c * H ^ c ≤ 2 ^ e → (4 : ℝ) ≤ 2 ^ e := fun hH he =>
    le_trans (by nlinarith [Real.one_le_rpow hH (by linarith : 0 ≤ c)]) he
  have hrob : ∀ {H : ℝ} {e : ℕ} {a : CoeffSpace d}, 1 ≤ H → c * H ^ c ≤ 2 ^ e →
      HasDescendantBound γ (√R) H (unitCell 0) a → InClass (√R) (2 ^ e) (top a) :=
    fun hH he ha => hrobin (√R) _ (Real.one_le_sqrt.2 hR1) hH 0 _ ha n hn1 _ (htopR _) _
      ((hpow hc₂ hcc₂ hH).trans he)
  have hR0 : 0 < √R := Real.sqrt_pos.2 (by linarith)
  have main : ∀ D : Option ι → ℕ, (D = fun ν => refinedDepth R V (ν.elim V U)) →
      ∃ (net : Option ι → ℕ → CoeffSpace d → CellMap d n)
        (T : ∀ ν : Option ι, ℕ → CoeffSpace d → RefinedMap d n b (D ν)),
        (∀ ν e, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (net ν e)) ∧
        (∀ ν e, Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] (T ν e)) ∧
        (V = R → ∀ e, net none e = top) ∧
        ∀ (H : ℝ) (e : ℕ) (a : CoeffSpace d), 1 ≤ H → c * H ^ c ≤ 2 ^ e →
          HasDescendantBound γ (√R) H (unitCell 0) a →
            (V < R → IsRefinedLevel (64 * C₀) (2 ^ e) (8 * 2 ^ e) V R (T none e a)
              (net none e a) (top a)) ∧
            ∀ i, IsRefinedLevel (64 * C₀) (2 ^ e) (8 * 2 ^ e) (U i) V (T (some i) e a)
              (net (some i) e a) (net none e a) := by
    rcases hVR.lt_or_eq with hlt | rfl
    · -- the parent `V` and its children together
      intro D hD
      obtain rfl : D = fun _ => nodeDepth (√V) := by
        rw [hD]; funext ν; simp [refinedDepth, hlt]
      have hV1 : 1 ≤ √V := Real.one_le_sqrt.2 hV
      have hVR' : √V < √R := Real.sqrt_lt_sqrt (by linarith) hlt
      have hli : ∀ i, 1 ≤ √(U i) ∧ √(U i) < √V := fun i =>
        ⟨Real.one_le_sqrt.2 (hU i).1, Real.sqrt_lt_sqrt (by linarith [(hU i).1]) (hU i).2⟩
      obtain ⟨T, Tc, hT, hTc, h⟩ := key (√V) hV1 hVR' ι (fun i => √(U i)) hli
      refine ⟨fun ν e a => ν.elim ((√V)⁻¹ • elim (T e a)) fun i => (√(U i))⁻¹ • elim (Tc i e a),
        fun ν => match ν with | none => T | some i => Tc i, ?_, ?_, ?_, ?_⟩
      · rintro (_ | i) e
        exacts [measurable_smul_cellMap _ (helimm.comp (hT e)),
          measurable_smul_cellMap _ (helimm.comp (hTc i e))]
      · rintro (_ | i) e
        exacts [hT e, hTc i e]
      · exact fun h => absurd h hlt.ne
      · intro H e a hH he ha
        obtain ⟨Mm, nT, nTc, hsys⟩ := h H e a hH he ha
        have hP := hrob hH he ha
        have nP : IsNetwork (√R • top a) := (hP.isNetwork hR0).smul hR0.le
        have hB := hB4 hH he
        have h1 := hclass d n b _ (by omega) ι C₀ (2 ^ e) (√R) (√V) _ hC₀ hB hV1 hVR' hli _ Mm _ _
          nP nT nTc hsys
        have h2 := hcmp d n b _ (by omega) ι C₀ (2 ^ e) (√R) (√V) _ hC₀ hB hV1 hVR' hli _ Mm _ _
          nP nT nTc hsys (elim (T e a)) (helim' _ nT)
        have h3 := hprod d n b _ (by omega) ι C₀ (2 ^ e) (√R) (√V) _ hC₀ hB hV1 hVR' hli _ Mm _ _
          nP nT nTc hsys
        have hcV := h1.1 ((√V)⁻¹ • elim (T e a)) (by
          rw [smul_inv_smul₀ (by linarith : √V ≠ 0)]; exact helim' _ nT)
        refine ⟨fun _ => isRefinedLevel_of hprice hC₀ hV hlt le_rfl nT (helim' _ nT) hcV h3.1
          (hP.isNetwork hR0) hP.isIrreducible h2.1, fun i => ?_⟩
        have hi := hli i
        refine isRefinedLevel_of hprice hC₀ (hU i).1 (hU i).2
          (nodeDepth_mono (by linarith) hi.2.le) (nTc i) (helim' _ (nTc i)) ?_ (h3.2 i)
          (hcV.isNetwork (by linarith)) hcV.isIrreducible ?_
        · refine h1.2 i _ ?_
          rw [smul_inv_smul₀ (by linarith : √(U i) ≠ 0)]
          exact helim' _ (nTc i)
        · have := h2.2 i _ (helim' _ (nTc i))
          simpa [smul_inv_smul₀ (by linarith : √V ≠ 0)] using this
    · -- every level is a parent without children
      intro D hD
      obtain rfl : D = fun ν => nodeDepth (√(ν.elim V U)) := by
        rw [hD]; funext ν; simp [refinedDepth]
      have hl1 : ∀ i, 1 ≤ √(U i) := fun i => Real.one_le_sqrt.2 (hU i).1
      have hlR : ∀ i, √(U i) < √V := fun i =>
        Real.sqrt_lt_sqrt (by linarith [(hU i).1]) (hU i).2
      choose T Tc hT hTc h using fun i =>
        key (√(U i)) (hl1 i) (hlR i) Empty (fun j => j.elim) fun j => j.elim
      choose el helm hel using fun i => (helim (Terminal d n)
        (InnerNode d b (nodeDepth (√(U i))))).2
      refine ⟨fun ν => match ν with
          | none => fun _ => top
          | some i => fun e a => (√(U i))⁻¹ • el i (T i e a),
        fun ν => match ν with | none => fun _ _ => 0 | some i => T i, ?_, ?_, ?_, ?_⟩
      · rintro (_ | i) e
        exacts [htop, measurable_smul_cellMap _ ((helm i).comp (hT i e))]
      · rintro (_ | i) e
        exacts [measurable_const, hT i e]
      · exact fun _ _ => rfl
      · intro H e a hH he ha
        refine ⟨fun h => absurd h (lt_irrefl _), fun i => ?_⟩
        obtain ⟨Mm, nT, nTc, hsys⟩ := h i H e a hH he ha
        have hP := hrob hH he ha
        have nP : IsNetwork (√V • top a) := (hP.isNetwork hR0).smul hR0.le
        have hB := hB4 hH he
        have h1 := hclass d n b _ (by omega) Empty C₀ (2 ^ e) (√V) (√(U i)) _ hC₀ hB (hl1 i)
          (hlR i) (fun j => j.elim) _ Mm _ _ nP nT nTc hsys
        have h2 := hcmp d n b _ (by omega) Empty C₀ (2 ^ e) (√V) (√(U i)) _ hC₀ hB (hl1 i)
          (hlR i) (fun j => j.elim) _ Mm _ _ nP nT nTc hsys _ (hel i _ nT)
        have h3 := hprod d n b _ (by omega) Empty C₀ (2 ^ e) (√V) (√(U i)) _ hC₀ hB (hl1 i)
          (hlR i) (fun j => j.elim) _ Mm _ _ nP nT nTc hsys
        have hu : √(U i) ≠ 0 := by linarith [hl1 i]
        refine isRefinedLevel_of hprice hC₀ (hU i).1 (hU i).2 le_rfl nT (hel i _ nT) ?_ h3.1
          (hP.isNetwork hR0) hP.isIrreducible h2.1
        refine h1.1 _ ?_
        rw [smul_inv_smul₀ hu]
        exact hel i _ nT
  obtain ⟨net, T, h1, h2, h3, h4⟩ := main _ rfl
  exact ⟨top, net, T, htop, h1, h2, fun z => (hR z).1, h3, fun H e a hH he ha =>
    ⟨hrob hH he ha, h4 H e a hH he ha⟩⟩

end HDHC
