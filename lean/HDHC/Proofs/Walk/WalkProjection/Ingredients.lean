module

public import HDHC.Proofs.Walk.WalkProjection.Loss
public import HDHC.Proofs.Walk.WalkProjection.Sum
public import HDHC.Proofs.Walk.WalkTrips
public import HDHC.Statements.Walk.ChangeEstimate
public import HDHC.Statements.Walk.RecordLocality
public import HDHC.Defs.SanityLinear

/-!
# Ingredients of the projection on a walk record

The finiteness of the changed set, the Cauchy-Schwarz form of the change estimate, the weight sums
against the maxima of (6.16), and the law of a function of the recorded path. -/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.W8

variable {d n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

/-! ## Weight sums -/

theorem latticeBox_subset_latticeBox {k k' m : ℕ} {z z' : Fin d → ℤ} (h : z' ∈ latticeBox m z)
    (hk : k + m ≤ k') : latticeBox k z' ⊆ latticeBox k' z := fun w hw => by
  rw [mem_latticeBox] at h hw ⊢
  intro i
  have h1 := h i
  have h2 := hw i
  have h3 := abs_sub_le (w i) (z' i) (z i)
  have h4 : (k : ℤ) + m ≤ k' := by exact_mod_cast hk
  omega

theorem wsum_le_wsum {x : Sample d S} (hx : ∀ z, 1 ≤ E.weights x z) {k k' m : ℕ}
    {z z' : Fin d → ℤ} (h : z' ∈ latticeBox m z) (hk : k + m ≤ k') :
    wsum E k x z' ≤ wsum E k' x z :=
  Finset.sum_le_sum_of_subset_of_nonneg (latticeBox_subset_latticeBox h hk)
    fun i _ _ => zero_le_one.trans (hx i)

theorem latticeBox_eq_map (k : ℕ) (z : Fin d → ℤ) :
    latticeBox k z = (latticeBox k 0).map (addRightEmbedding z) := by
  ext w
  simp only [Finset.mem_map, addRightEmbedding_apply, mem_latticeBox, Pi.zero_apply, sub_zero]
  constructor
  · exact fun h => ⟨w - z, h, sub_add_cancel w z⟩
  · rintro ⟨v, hv, rfl⟩ i
    simpa using hv i

theorem wsum_shift (k : ℕ) (x : Sample d S) (z : Fin d → ℤ) :
    wsum E k (shiftSample z x) 0 = wsum E k x z := by
  rw [wsum, wsum, latticeBox_eq_map k z, Finset.sum_map]
  rfl

/-- A power of a weight sum is at most the maximum of the power over a larger set. -/
theorem wsum_rpow_le {x : Sample d S} (hx : ∀ z, 1 ≤ E.weights x z) (k : ℕ) (z : Fin d → ℤ)
    {a : ℝ} (ha : 0 ≤ a) {A : Finset (Fin d → ℤ)} (hA : latticeBox k z ⊆ A) :
    ENNReal.ofReal (wsum E k x z) ^ a ≤ ((latticeBox k z).card : ℝ≥0∞) ^ a *
      A.sup fun w => ENNReal.ofReal (E.weights x w) ^ a := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (latticeBox k z) (E.weights x)
    ⟨z, self_mem_latticeBox k z⟩
  have h1 : ENNReal.ofReal (wsum E k x z) ≤
      ((latticeBox k z).card : ℝ≥0∞) * ENNReal.ofReal (E.weights x m) := by
    rw [wsum, ENNReal.ofReal_sum_of_nonneg fun i _ => zero_le_one.trans (hx i), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i hi => ENNReal.ofReal_le_ofReal (hmax i hi)
  refine (ENNReal.rpow_le_rpow h1 ha).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha]
  exact mul_le_mul_right
    (Finset.le_sup (f := fun w => ENNReal.ofReal (E.weights x w) ^ a) (hA hm)) _

/-- The local weight of a cell, raised to the power `a`, times a local sum of numbers. -/
noncomputable def weighted (E : WalkEnv d n S) (k : ℕ) (a : ℝ) (f : (Fin d → ℤ) → ℝ)
    (x : Sample d S) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (wsum E k x z) ^ a * ENNReal.ofReal (∑ z' ∈ latticeBox k z, f z')

/-- The sum over a set of the local sums counts each term a bounded number of times. -/
theorem sum_sum_latticeBox_le (k : ℕ) (A : Finset (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ≥0∞) :
    ∑ z ∈ A, ∑ z' ∈ latticeBox k z, f z' ≤ ((latticeBox k (0 : Fin d → ℤ)).card : ℝ≥0∞) *
      ∑' w, f w := by
  have h : ∀ z, ∑ z' ∈ latticeBox k z, f z' = ∑ w ∈ latticeBox k (0 : Fin d → ℤ), f (w + z) :=
    fun z => by
      rw [latticeBox_eq_map k z, Finset.sum_map]
      rfl
  simp only [h]
  rw [Finset.sum_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun w _ => ?_
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (A.map (addLeftEmbedding w)))
  rw [Finset.sum_map]
  rfl

/-! ## The change estimate as a product -/

/-- A sum of products of square roots, squared. -/
theorem sq_sum_sqrt_le {ι : Type*} (A : Finset ι) (u v a b : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i ∈ A, ENNReal.ofReal (u i * v i * √(a i * b i))) ^ 2 ≤
      (∑ i ∈ A, ENNReal.ofReal (u i ^ 2 * a i)) *
        ∑ i ∈ A, ENNReal.ofReal (v i ^ 2 * b i) := by
  have h : ∀ i, 0 ≤ u i * √(a i) := fun i => mul_nonneg (hu i) (Real.sqrt_nonneg _)
  have h' : ∀ i, 0 ≤ v i * √(b i) := fun i => mul_nonneg (hv i) (Real.sqrt_nonneg _)
  have h1 : ∀ i, u i * v i * √(a i * b i) = (u i * √(a i)) * (v i * √(b i)) := fun i => by
    rw [Real.sqrt_mul (ha i)]
    ring
  have h2 : ∀ i, u i ^ 2 * a i = (u i * √(a i)) ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (ha i)]
  have h3 : ∀ i, v i ^ 2 * b i = (v i * √(b i)) ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hb i)]
  simp only [h1, h2, h3]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (h i) (h' i),
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _,
    ← ENNReal.ofReal_pow (Finset.sum_nonneg fun i _ => mul_nonneg (h i) (h' i)),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem cost_nonneg {c κ₀ t : ℝ} (ht : 0 ≤ t) (hU : 0 ≤ U) {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hA : IsNetworkField U c κ₀ A H)
    (hm : ∀ y, 0 ≤ m y) (o : Observation d) (z : Fin d → ℤ) : 0 ≤ o.cost κ₀ U t A m z := by
  have ht' : 0 ≤ t⁻¹ := inv_nonneg.2 ht
  refine add_nonneg (add_nonneg ((hA.regular z).isNetwork.energy_nonneg _)
    (mul_nonneg ht' (Finset.sum_nonneg fun f _ => mul_nonneg (hm _) (sq_nonneg _)))) ?_
  cases o with
  | mass r => exact mul_nonneg ht (sq_nonneg _)
  | flux a c =>
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun e _ => ?_
    have h : ∀ v : Vec d, 0 ≤ vecNormSq v := vecNormSq_nonneg
    exact add_nonneg (h _) (mul_nonneg (inv_nonneg.2 hU) (h _))

theorem localEnergy_nonneg {c κ₀ t : ℝ} (ht : 0 ≤ t) {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (hA : IsNetworkField U c κ₀ A H)
    (hm : ∀ y, 0 ≤ m y) (p : Vec d) (z : Fin d → ℤ) : 0 ≤ localEnergy κ₀ t A m p z :=
  add_nonneg ((hA.regular z).isNetwork.energy_nonneg _)
    (mul_nonneg (inv_nonneg.2 ht) (Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (sq_nonneg _)))

/-- The cells that change when the array changes near the query set. -/
theorem containsChanges_of_agree (hE : E.IsEnvironment s K U) (x x' : Sample d S)
    (Q : Set (Fin d → ℤ)) (h : ∀ i, (∀ j ∈ Q, ¬ latticeNear d 2 i j) → x' i = x i) :
    ContainsChanges (latticeNbhd (s.k + 1) Q) (E.field x) (E.field x') (E.mass x)
      (E.mass x') := by
  intro z hz
  have h1 : ∀ z' ∈ latticeBox s.k z, x' z' = x z' := fun z' hz' => by
    refine h z' fun j hj hnear => hz ⟨j, hj, fun i => ?_⟩
    have h2 := (mem_latticeBox.1 hz') i
    have h3 := hnear i
    have h4 := abs_sub_le (z i) (z' i) (j i)
    rw [abs_sub_comm (z i) (z' i)] at h4
    push_cast
    omega
  refine ⟨?_, fun f => ?_⟩
  · simp only [WalkEnv.field]
    rw [h1 z (self_mem_latticeBox _ _)]
  · exact (hE.mass_local x' x (z, f) h1).symm

/-- The change estimate (6.7) as a product of a sum over the first and a sum over the second
array. -/
theorem sq_sub_observe_le {cE c1 : ℝ} {kE : ℕ} (hcE : 1 ≤ cE) (hd : 1 ≤ d)
    (hCE : ∀ (n : ℕ) (U κ₀ : ℝ) (A₁ A₂ : (Fin d → ℤ) → CellMap d n) (H₁ H₂ : (Fin d → ℤ) → ℝ)
      (m₁ m₂ : Contact d n → ℝ), IsNetworkField U c1 κ₀ A₁ H₁ → IsNetworkField U c1 κ₀ A₂ H₂ →
      IsSpeedMass c1 s.k A₁ H₁ m₁ → IsSpeedMass c1 s.k A₂ H₂ m₂ →
      ∀ O : Set (Fin d → ℤ), ContainsChanges O A₁ A₂ m₁ m₂ →
      (O.Finite ∨ ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m₂ ≤ b * (1 + (latticeSize z : ℝ)) ^ q) →
      ∀ (t : ℝ) (p : Vec d) (B : Set (Fin d → ℤ)) (o : Observation d), 1 ≤ t → B.Finite →
        o.SupportedIn B → ∀ h₁ h₂ : (Fin d → ℤ) → ℝ,
        (∀ z, WeightBound H₁ kE z (h₁ z) ∧ WeightBound H₂ kE z (h₂ z)) →
        ENNReal.ofReal |o.value U A₂ m₂ (affineVolt κ₀ t A₂ m₂ p) (affineCorr κ₀ t A₂ m₂ p) -
            o.value U A₁ m₁ (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p)| ≤
          ENNReal.ofReal (cE * √U) * ∑' z : latticeNbhd kE O,
            ENNReal.ofReal (h₁ z ^ cE * h₂ z ^ cE *
              √((∑ z' ∈ latticeBox kE z, o.cost κ₀ U t A₁ m₁ z') *
                ∑ z' ∈ latticeBox kE z, localEnergy κ₀ t A₂ m₂ p z')))
    (hE : E.IsEnvironment s K U) (hU : 0 ≤ U) (p : Vec d) {t : ℝ} (ht : 1 ≤ t)
    {o : Observation d} {B : Set (Fin d → ℤ)} (hB : B.Finite) (ho : o.SupportedIn B)
    (x x' : Sample d S)
    (hx : IsNetworkField U c1 E.rateBound (E.field x) (E.weights x) ∧
      IsSpeedMass c1 s.k (E.field x) (E.weights x) (E.mass x))
    (hx' : IsNetworkField U c1 E.rateBound (E.field x') (E.weights x') ∧
      IsSpeedMass c1 s.k (E.field x') (E.weights x') (E.mass x'))
    {Q : Set (Fin d → ℤ)} (hQ : Q.Finite)
    (hagree : ∀ i, (∀ j ∈ Q, ¬ latticeNear d 2 i j) → x' i = x i)
    (D : Finset (Fin d → ℤ)) (hD : latticeNbhd kE (latticeNbhd (s.k + 1) Q) ⊆ ↑D) :
    ENNReal.ofReal ((E.observe U p t o x - E.observe U p t o x') ^ 2) ≤
      ENNReal.ofReal (cE ^ 2 * U) *
        (∑ z ∈ D, weighted E kE (2 * cE)
          (o.cost E.rateBound U t (E.field x) (E.mass x)) x z) *
        ∑ z ∈ D, weighted E kE (2 * cE)
          (localEnergy E.rateBound t (E.field x') (E.mass x') p) x' z := by
  have _ := hd
  set O := latticeNbhd (s.k + 1) Q with hO
  have hOfin : O.Finite := by
    refine Set.Finite.subset (hQ.biUnion fun j _ => (latticeBox (s.k + 1) j).finite_toSet) ?_
    rintro z ⟨j, hj, h⟩
    exact Set.mem_biUnion hj (mem_latticeBox.2 h)
  have hH : ∀ z, 1 ≤ E.weights x z := hx.1.one_le_H
  have hH' : ∀ z, 1 ≤ E.weights x' z := hx'.1.one_le_H
  have hm : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos d n).le.trans (hx.2.area_le y)
  have hm' : ∀ y, 0 ≤ E.mass x' y := fun y => (contactArea_pos d n).le.trans (hx'.2.area_le y)
  have h := hCE n U E.rateBound (E.field x) (E.field x') (E.weights x) (E.weights x') (E.mass x)
    (E.mass x') hx.1 hx'.1 hx.2 hx'.2 O (containsChanges_of_agree hE x x' Q hagree)
    (Or.inl hOfin) t p B o ht hB ho (fun z => wsum E kE x z) (fun z => wsum E kE x' z)
    fun z => ⟨weightBound_wsum hH kE z, weightBound_wsum hH' kE z⟩
  set a : (Fin d → ℤ) → ℝ :=
    fun z => ∑ z' ∈ latticeBox kE z, o.cost E.rateBound U t (E.field x) (E.mass x) z' with ha
  set b : (Fin d → ℤ) → ℝ :=
    fun z => ∑ z' ∈ latticeBox kE z, localEnergy E.rateBound t (E.field x') (E.mass x') p z'
    with hb
  have ha0 : ∀ z, 0 ≤ a z := fun z =>
    Finset.sum_nonneg fun z' _ => cost_nonneg (by linarith) hU hx.1 hm o z'
  have hb0 : ∀ z, 0 ≤ b z := fun z =>
    Finset.sum_nonneg fun z' _ => localEnergy_nonneg (by linarith) hx'.1 hm' p z'
  set f : (Fin d → ℤ) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (wsum E kE x z ^ cE * wsum E kE x' z ^ cE * √(a z * b z)) with hf
  have h1 : ∑' z : latticeNbhd kE O, f z ≤ ∑ z ∈ D, f z := by
    rw [tsum_subtype (latticeNbhd kE O) f]
    refine (ENNReal.tsum_le_tsum (g := fun z => (↑D : Set (Fin d → ℤ)).indicator f z)
      fun z => Set.indicator_le_indicator_of_subset hD (fun _ => zero_le) z).trans (le_of_eq ?_)
    rw [← tsum_subtype (↑D : Set (Fin d → ℤ)) f]
    exact Finset.tsum_subtype' D f
  have hw : ∀ z, 0 ≤ wsum E kE x z := fun z => zero_le_one.trans (one_le_wsum hH _ _)
  have hw' : ∀ z, 0 ≤ wsum E kE x' z := fun z => zero_le_one.trans (one_le_wsum hH' _ _)
  have h2 := sq_sum_sqrt_le D (fun z => wsum E kE x z ^ cE) (fun z => wsum E kE x' z ^ cE) a b
    (fun z => Real.rpow_nonneg (hw z) _) (fun z => Real.rpow_nonneg (hw' z) _) ha0 hb0
  have hpow : ∀ (v : ℝ), 0 ≤ v → ∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal ((v ^ cE) ^ 2 * r) = ENNReal.ofReal v ^ (2 * cE) * ENNReal.ofReal r := by
    intro v hv r _
    rw [ENNReal.ofReal_mul (sq_nonneg _), ← Real.rpow_mul_natCast hv,
      ENNReal.ofReal_rpow_of_nonneg hv (by linarith)]
    congr 3
    push_cast
    ring
  have h3 : ∀ z, ENNReal.ofReal ((wsum E kE x z ^ cE) ^ 2 * a z) = weighted E kE (2 * cE)
      (o.cost E.rateBound U t (E.field x) (E.mass x)) x z := fun z => hpow _ (hw z) _ (ha0 z)
  have h4 : ∀ z, ENNReal.ofReal ((wsum E kE x' z ^ cE) ^ 2 * b z) = weighted E kE (2 * cE)
      (localEnergy E.rateBound t (E.field x') (E.mass x') p) x' z := fun z =>
    hpow _ (hw' z) _ (hb0 z)
  simp only [h3, h4] at h2
  have h5 : ENNReal.ofReal |E.observe U p t o x' - E.observe U p t o x| ≤
      ENNReal.ofReal (cE * √U) * ∑ z ∈ D, f z := h.trans (mul_le_mul_right h1 _)
  have h6 : ENNReal.ofReal ((E.observe U p t o x - E.observe U p t o x') ^ 2) =
      ENNReal.ofReal |E.observe U p t o x' - E.observe U p t o x| ^ 2 := by
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    congr 1
    ring
  have h7 : ENNReal.ofReal (cE * √U) ^ 2 = ENNReal.ofReal (cE ^ 2 * U) := by
    rw [← ENNReal.ofReal_pow (mul_nonneg (by linarith) (Real.sqrt_nonneg _)), mul_pow,
      Real.sq_sqrt hU]
  rw [h6, mul_assoc]
  refine (pow_le_pow_left' h5 2).trans ?_
  rw [mul_pow, h7]
  exact mul_le_mul_right h2 _

/-! ## Functions of the recorded path -/

/-- The expectation over the seed of a function of the recorded path, for one lifetime count `q`,
is the expectation over `q` successive lifetimes of the walk. -/
theorem lintegral_path_record {Ξ I : Type*} [MeasurableSpace Ξ] {T : I → Type*}
    [∀ i, MeasurableSpace (T i)] {ι V : Type*} [Countable ι] [Countable V] {ν : Measure Ξ}
    {W : (∀ i, T i) → KilledWalk ι V} {nbhd : V → Finset I} {q : ℕ} {y : V}
    {P : Procedure Ξ T} {path : Record Ξ T → List (List (WalkStep ι V))}
    (h : RecordsWalk ν W nbhd (Pi.single q 1) y P path) (X : ∀ i, T i) (hX : (W X).IsAdmissible)
    (hm : ∀ L, MeasurableSet {ξ | path (P.record ξ X) = L})
    (Φ : List (WalkStep ι V) → ℝ≥0∞) :
    ∫⁻ ξ, Φ (path (P.record ξ X)).flatten ∂ν = (W X).lexpectLifetimes q y Φ := by
  classical
  have h1 : (fun ξ => Φ (path (P.record ξ X)).flatten) = fun ξ =>
      ∑' L, {ξ | path (P.record ξ X) = L}.indicator (fun _ => Φ L.flatten) ξ := by
    funext ξ
    have h2 : ∀ L, L ≠ path (P.record ξ X) →
        {ξ | path (P.record ξ X) = L}.indicator (fun _ => Φ L.flatten) ξ = 0 := fun L hL =>
      Set.indicator_of_notMem (s := {ξ' | path (P.record ξ' X) = L}) (a := ξ)
        (fun e => hL (Eq.symm e)) _
    rw [tsum_eq_single _ h2]
    exact (Set.indicator_of_mem (s := {ξ' | path (P.record ξ' X) = path (P.record ξ X)}) (a := ξ)
      rfl fun _ => Φ (path (P.record ξ X)).flatten).symm
  rw [h1, lintegral_tsum fun L => (measurable_const.indicator (hm L)).aemeasurable]
  refine tsum_congr fun L => ?_
  rw [lintegral_indicator_const (hm L), h.law X hX L, mul_comm]
  by_cases hL : L.length = q
  · rw [hL, Pi.single_eq_same, one_mul]
  · rw [Pi.single_eq_of_ne hL, zero_mul, zero_mul,
      WalkW2.lifetimesWeight_eq_zero (W X) q y L hL, zero_mul]

end HDHC.W8
