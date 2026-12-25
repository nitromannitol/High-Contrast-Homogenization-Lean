module

public import HDHC.Statements.Exterior.SurfaceLevels
public import HDHC.Proofs.Cell.Closing
public import HDHC.Proofs.CellFour.CellNetworks
public import HDHC.Proofs.Closing.Walk
public import HDHC.Proofs.Compact.Closing
public import HDHC.Proofs.Exterior.CoefficientEnvironment
public import HDHC.Proofs.Exterior.LevelMeans
public import HDHC.Proofs.Network.Closing
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.ReductionClosed
public import HDHC.Proofs.Walk.Closing

/-!
# The levels of a law of coefficient fields

Target `SurfaceLevels.Stmt`.

The data of a cell are the Robin map and the weight `H_C`. The network of the level `V < R` is
the map of `LevelNetworks` at the path `[V]`, with the constant `2 ^ i` of the class at the top
level, where `i` is the least exponent with `2 ^ i ≥ c H_C ^ c`. At `V = R` it is the Robin map.
The properties of the network are properties of the data in a closed set, so they pass to the law
of the array.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.X10

/-- The least `i` with `c H ^ c ≤ 2 ^ i`. -/
noncomputable def classExponent (c H : ℝ) : ℕ := ⌈Real.logb 2 (c * H ^ c)⌉₊

theorem classExponent_bounds {c H : ℝ} (hc : 1 ≤ c) (hH : 1 ≤ H) :
    c * H ^ c ≤ 2 ^ classExponent c H ∧ (2 : ℝ) ^ classExponent c H ≤ 2 * (c * H ^ c) := by
  have hpos : 1 ≤ c * H ^ c :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hH (by linarith))
  unfold classExponent
  constructor
  · have h := Nat.le_ceil (Real.logb 2 (c * H ^ c))
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith), Real.rpow_natCast] at h
    exact h
  · have h := (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hpos)).le
    have h' := Real.rpow_le_rpow_of_exponent_le one_le_two h
    rw [Real.rpow_natCast, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_logb two_pos (by norm_num) (by linarith)] at h'
    linarith

theorem measurable_classExponent (c : ℝ) : Measurable (classExponent c) :=
  Nat.measurable_ceil.comp
    ((Real.measurable_log.comp ((measurable_id.pow_const c).const_mul c)).div_const (Real.log 2))

/-- The maps of the class `𝓡(l, B)` form a measurable set. -/
theorem measurableSet_inClass {d n : ℕ} (l B : ℝ) :
    MeasurableSet {Λ : CellMap d n | InClass l B Λ} := by
  have h : IsClosed {Λ : CellMap d n | InClass l B Λ} :=
    (ReductionClosed.proof d n l B 0).1.preimage (f := fun Λ : CellMap d n => l • Λ)
      (continuous_const_smul l)
  exact h.measurableSet

/-- The properties of the data `(Λ, H)` of one cell that the construction uses: the weight is at
least one, the map is in the class of the top level with the constant `2 ^ i`, and its diagonal is
at most `r`. -/
def goodData (d n : ℕ) (ρ cR r : ℝ) : Set (CellMap d n × ℝ) :=
  {s | 1 ≤ s.2 ∧ InClass ρ (2 ^ classExponent cR s.2) s.1 ∧ ∀ a, s.1 a a ≤ r}

theorem measurableSet_goodData (d n : ℕ) (ρ cR r : ℝ) : MeasurableSet (goodData d n ρ cR r) := by
  refine (measurableSet_le measurable_const measurable_snd).inter (MeasurableSet.inter ?_ ?_)
  · have h : MeasurableSet {q : ℕ × CellMap d n | InClass ρ (2 ^ q.1) q.2} := by
      have : {q : ℕ × CellMap d n | InClass ρ (2 ^ q.1) q.2} =
          ⋃ i : ℕ, ({i} : Set ℕ) ×ˢ {Λ : CellMap d n | InClass ρ (2 ^ i) Λ} := by
        ext q
        simp
      rw [this]
      exact MeasurableSet.iUnion fun i =>
        (MeasurableSet.singleton i).prod (measurableSet_inClass _ _)
    exact h.preimage (((measurable_classExponent cR).comp measurable_snd).prodMk measurable_fst)
  · have h : IsClosed {Λ : CellMap d n | ∀ a, Λ a a ≤ r} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_le (by fun_prop) continuous_const
    exact h.measurableSet.preimage measurable_fst

/-- The network at the level `V ≤ R` of a cell with the data `(Λ, H)`: the map of `LevelNetworks`
at the path `[V]` if `V < R`, and the Robin map if `V = R`. -/
noncomputable def surfaceNet {d n : ℕ} (net : List ℝ → ℕ → CellMap d n → CellMap d n)
    (cR R V : ℝ) (s : CellMap d n × ℝ) : CellMap d n :=
  if V < R then net [V] (classExponent cR s.2) s.1 else s.1

theorem measurable_surfaceNet {d n : ℕ} {net : List ℝ → ℕ → CellMap d n → CellMap d n}
    (hnet : ∀ p i, Measurable (net p i)) (cR R V : ℝ) :
    Measurable (surfaceNet net cR R V) := by
  unfold surfaceNet
  split
  · exact measurable_apply_index (f := fun i (s : CellMap d n × ℝ) => net [V] i s.1)
      (fun i => (hnet [V] i).comp measurable_fst)
      ((measurable_classExponent cR).comp measurable_snd)
  · exact measurable_fst

/-- What the network of one cell satisfies: the class with the constant `c H ^ c`, irreducibility,
a bound for the diagonal that does not depend on the data, and (4.3) for the price. -/
theorem surfaceNet_facts {d n : ℕ} {net : List ℝ → ℕ → CellMap d n → CellMap d n}
    {cN : ℕ → ℝ} (hcN : ∀ k, 1 ≤ cN k) {cR c r R V : ℝ} (hcR : 1 ≤ cR) (hV : 1 ≤ V)
    (hVR : V ≤ R) (h2c : 2 * cR ≤ c) (hce : cR * cN 1 ≤ c)
    (hcc : cN 1 * (2 * cR) ^ cN 1 ≤ c) (hr : 0 ≤ r)
    (hnil : ∀ i Λ, net [] i Λ = Λ)
    (hnet : ∀ (i : ℕ) (Λ : CellMap d n), InClass (√R) (2 ^ i) Λ →
      ∀ p : List ℝ, IsLevelPath R p →
        InClass (√(pathLevel R p)) (cN p.length * ((2 : ℝ) ^ i) ^ cN p.length) (net p i Λ) ∧
        IsIrreducible (net p i Λ) ∧
        ∀ U : ℝ, 1 ≤ U → U < pathLevel R p →
          (∀ f : Terminal d n → ℝ,
            energy (net (U :: p) i Λ) f ≤
              128 * √(pathLevel R p / U) * energy (net p i Λ) f ∧
            energy (net p i Λ) f ≤
              128 * √(pathLevel R p / U) * energy (net (U :: p) i Λ) f) ∧
          (∀ z f : Terminal d n → ℝ,
            |pairing (net (U :: p) i Λ) z f + pairing (net p i Λ) f z| ≤
              12 * √(√(pathLevel R p / U)) *
                √(energy (net p i Λ) z * energy (net (U :: p) i Λ) f)) ∧
          ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
            price (net (U :: p) i Λ) f h ≤
              2000 * √(pathLevel R p / U) * price (net p i Λ) f h ∧
            price (net p i Λ) f h ≤
              2000 * √(pathLevel R p / U) * price (net (U :: p) i Λ) f h)
    {s : CellMap d n × ℝ} (hs : s ∈ goodData d n (√R) cR r) :
    InClass (√V) (c * s.2 ^ c) (surfaceNet net cR R V s) ∧
      IsIrreducible (surfaceNet net cR R V s) ∧
      (∀ a, surfaceNet net cR R V s a a ≤ 128 * √(R / V) * r + r) ∧
      ∀ f h : Terminal d n → ℝ, IsZeroTotal h →
        price s.1 f h ≤ 2000 * √(R / V) * price (surfaceNet net cR R V s) f h := by
  classical
  obtain ⟨hH, hin, hdiag⟩ := hs
  set H := s.2 with hHdef
  set i := classExponent cR H with hi
  have hR : 1 ≤ R := hV.trans hVR
  have hib := (classExponent_bounds hcR hH).2
  rw [← hi] at hib
  have h0 := hnet i s.1 hin [] trivial
  simp only [hnil, pathLevel] at h0
  have hc0 : 0 ≤ c := by linarith
  have hHc : 1 ≤ H ^ c := Real.one_le_rpow hH hc0
  have hbound0 : 0 ≤ 128 * √(R / V) * r := by positivity
  rcases hVR.lt_or_eq with hlt | heq
  · have hnet_eq : surfaceNet net cR R V s = net [V] i s.1 := by
      rw [surfaceNet, ite_eq_left hlt]
    rw [hnet_eq]
    have hpath : IsLevelPath R [V] := ⟨hV, hlt, trivial⟩
    have h1 := hnet i s.1 hin [V] hpath
    have hcmp := (hnet i s.1 hin [] trivial).2.2 V hV hlt
    simp only [hnil, pathLevel] at hcmp
    refine ⟨?_, h1.2.1, fun a => ?_, fun f h hh => (hcmp.2.2 f h hh).2⟩
    · have hk : 1 ≤ cN 1 := hcN 1
      have hle : cN 1 * ((2 : ℝ) ^ i) ^ cN 1 ≤ c * H ^ c := by
        have h2 : ((2 : ℝ) ^ i) ^ cN 1 ≤ (2 * (cR * H ^ cR)) ^ cN 1 :=
          Real.rpow_le_rpow (by positivity) hib (by linarith)
        have h3 : (2 * (cR * H ^ cR)) ^ cN 1 = (2 * cR) ^ cN 1 * H ^ (cR * cN 1) := by
          rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by linarith)]
        have h4 : H ^ (cR * cN 1) ≤ H ^ c := Real.rpow_le_rpow_of_exponent_le hH hce
        calc cN 1 * ((2 : ℝ) ^ i) ^ cN 1 ≤ cN 1 * ((2 * cR) ^ cN 1 * H ^ (cR * cN 1)) :=
              mul_le_mul_of_nonneg_left (h3 ▸ h2) (by linarith)
          _ = cN 1 * (2 * cR) ^ cN 1 * H ^ (cR * cN 1) := by ring
          _ ≤ c * H ^ c := mul_le_mul hcc h4 (by positivity) hc0
      exact IsTestRegular.mono (Real.sqrt_pos.2 (by linarith)) (mul_pos (by linarith)
        (Real.rpow_pos_of_pos (by positivity) _)) hle h1.1
    · have h2 := ((hcmp.1 (Pi.single a 1)).1)
      rw [energy_single, energy_single] at h2
      have h3 := mul_le_mul_of_nonneg_left (hdiag a)
        (by positivity : 0 ≤ 128 * √(R / V))
      linarith
  · have hnet_eq : surfaceNet net cR R V s = s.1 := by
      rw [surfaceNet, ite_eq_right (by linarith)]
    rw [hnet_eq]
    refine ⟨?_, h0.2.1, fun a => (hdiag a).trans (by linarith), fun f h hh => ?_⟩
    · have hle : (2 : ℝ) ^ i ≤ c * H ^ c := by
        refine hib.trans ?_
        have h4 : H ^ cR ≤ H ^ c := Real.rpow_le_rpow_of_exponent_le hH (by linarith)
        calc 2 * (cR * H ^ cR) = 2 * cR * H ^ cR := by ring
          _ ≤ c * H ^ c := mul_le_mul h2c h4 (by positivity) hc0
      rw [heq]
      exact IsTestRegular.mono (Real.sqrt_pos.2 (by linarith)) (by positivity) hle hin
    · have hsq : √(R / V) = 1 := by rw [heq, div_self (by linarith), Real.sqrt_one]
      have hp := PriceN2.price_nonneg (InClass.isNetwork (Real.sqrt_pos.2 (by linarith)) hin)
        h0.2.1 f hh
      rw [hsq]
      linarith

end HDHC.X10

namespace HDHC

open X10

/-- Proof of `SurfaceLevels.Stmt`. -/
theorem SurfaceLevels.proof : SurfaceLevels.Stmt := by
  intro d γ hd hγ hγ1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨mom, henv⟩ := CoefficientEnvironment.proof d γ (by omega) hγ hγ1
  obtain ⟨cR, hcR, hclass⟩ := RobinClass.proof d (by omega) γ hγ hγ1
  obtain ⟨cN, hcN, hnet⟩ := LevelNetworks.proof d (by omega)
  set c := max (max (2 * cR) (cR * cN 1)) (cN 1 * (2 * cR) ^ cN 1) with hc
  have h2c : 2 * cR ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hce : cR * cN 1 ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hcc : cN 1 * (2 * cR) ^ cN 1 ≤ c := le_max_right _ _
  have hc1 : 1 ≤ c := le_trans (by linarith) h2c
  refine ⟨⟨mom, 2000⟩, c, le_rfl, hc1, ?_⟩
  intro K P E₀ Ψ Sc hK hP H₀ hH₀ ht V hV hVR n hn
  obtain ⟨H, hHm, hH1, hae, hcell⟩ := henv K P E₀ Ψ Sc hK hP H₀ hH₀ ht
  set R := 4 * referenceContrast E₀ with hRdef
  have hR : 1 ≤ R := hV.trans hVR
  have hsR : 1 ≤ √R := Real.one_le_sqrt.2 hR
  set Q := normalizedLaw P E₀ H₀ hH₀ ht with hQ
  obtain ⟨rule, hrm, hrule⟩ := RobinMeasurable.proof d n
  obtain ⟨net, hnm, hnil, hnetP⟩ := hnet n R hR
  set data : CoeffSpace d → CellMap d n × ℝ := fun a => (rule a, H a) with hdata
  have hdm : Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] data := hrm.prodMk hHm
  set W : CellEnv d (CellMap d n × ℝ) :=
    ⟨Q.map fun a z => data (translateCoeff z a), Prod.snd⟩ with hWdef
  have hW : IsCellEnv ⟨mom, 2000⟩ K W :=
    hcell _ data Prod.snd hdm measurable_snd (fun _ => rfl) 2000
  have hXm : Measurable fun a (z : Fin d → ℤ) => data (translateCoeff z a) :=
    Measurable.of_eval fun z => (hdm.comp (C3.measurable_translateCoeff_cell z)).mono
      (coeffSigma_mono (Set.subset_univ _)) le_rfl
  set r := (mesh n)⁻¹ * contactArea d n with hr
  have hr0 : 0 ≤ r := mul_nonneg (inv_nonneg.2 (mesh_pos n).le) (contactArea_pos d n).le
  -- the data of almost every field are good in every cell
  have hgoodQ : ∀ᵐ a ∂Q, ∀ z, data (translateCoeff z a) ∈ goodData d n (√R) cR r := by
    filter_upwards [hae] with a ha z
    have hrob := (hrule z).1 a
    refine ⟨hH1 _, ?_, fun x => ?_⟩
    · exact hclass (√R) _ hsR (hH1 _) z a (ha z) n hn _ hrob _
        (classExponent_bounds hcR (hH1 _)).1
    · exact robinMap_diag_le CellContacts.proof RobinEnergy.proof n z a _ hrob x
  have hgood : ∀ᵐ x ∂W.law, ∀ z, x z ∈ goodData d n (√R) cR r := by
    have hm : MeasurableSet
        {x : Sample d (CellMap d n × ℝ) | ∀ z, x z ∈ goodData d n (√R) cR r} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun z =>
        (measurableSet_goodData d n _ _ _).preimage (measurable_pi_apply z)
    exact (ae_map_iff hXm.aemeasurable hm).2 hgoodQ
  have hfacts := fun s (hs : s ∈ goodData d n (√R) cR r) =>
    surfaceNet_facts (net := net) hcN hcR hV hVR h2c hce hcc hr0 hnil (hnetP) hs
  -- the level
  have hsb : StandardBorelSpace (CellMap d n) :=
    inferInstanceAs (StandardBorelSpace (Terminal d n → Terminal d n → ℝ))
  let F₀ : Level d n (CellMap d n × ℝ) := ⟨V, surfaceNet net cR R V, 0, 0⟩
  have hFm : ∀ a b, Measurable fun s => F₀.net s a b := fun a b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp
      (measurable_surfaceNet hnm cR R V))
  obtain ⟨T, Km, hlev⟩ := exists_isLevel LevelEnvironment.proof StartSolutions.proof
    MeanPrice.proof (V := W) hd hc1 hn hK hW F₀ hV hFm
    (hgood.mono fun x hx z => (hfacts _ (hx z)).1)
    ⟨_, hgood.mono fun x hx z a => (hfacts _ (hx z)).2.2.1 a⟩
  refine ⟨CellMap d n × ℝ, inferInstance, inferInstance, data, W, { F₀ with T := T, Km := Km },
    { measurable_data := hdm
      law_eq := rfl
      cellEnv := hW
      level := hlev
      level_eq := rfl
      top := ?_
      price_le := ?_ }⟩
  · intro hVeq
    refine Filter.Eventually.of_forall fun a z => ?_
    have : surfaceNet net cR R V (data (translateCoeff z a)) = rule (translateCoeff z a) := by
      rw [surfaceNet, ite_eq_right (by linarith)]
    change IsCellRobinMap a.field z (surfaceNet net cR R V (data (translateCoeff z a)))
    rw [this]
    exact (hrule z).1 a
  · filter_upwards [hgoodQ] with a ha z Λ hΛ f h hh
    have hO : (unitCell z).toBox.IsNondegenerate := fun i => by
      simp only [Cube.toBox, unitCell]; linarith
    have hv := (CellContacts.proof d (unitCell z) one_pos n _ (inv_pos.2 (mesh_pos n))).1
    have huniq := (RobinNetwork.proof d _ hO a.field (isEllipticOn_unitCell z a) _ _ hv).1
    have hΛ' : Λ = rule (translateCoeff z a) := huniq.unique hΛ ((hrule z).1 a)
    rw [hΛ']
    exact (hfacts _ (ha z)).2.2.2 f h hh

end HDHC
