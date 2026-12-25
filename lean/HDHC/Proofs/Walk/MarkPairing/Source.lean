module

public import HDHC.Proofs.Walk.MarkPairing.Path
public import HDHC.Proofs.Walk.WalkProjection.Moments
public import HDHC.Proofs.Walk.ObservationDifference.Summation
public import HDHC.Proofs.Walk.WalkInvariance

/-!
# The source of the adjoint equation and of the mark

Helpers for node (6.6)-pair. For the reversed walk the source `markSource` of the mark is the source
of the adjoint equation, it has total zero, and so the adjoint solution has mean zero for the
invariant mass. -/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.W8

variable {d n : ℕ}

theorem markSource_eq_source {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z))
    (W : KilledWalk (Fin d → ℤ) (Contact d n)) (hW : W.net = globalNet fun z => (A z)ᵀ)
    (hreg : W.net.IsRegular) {B : Finset (Fin d → ℤ)} {a c : (Fin d → ℤ) → Vec d}
    (ha : ∀ z ∉ B, a z = 0) (hc : ∀ z ∉ B, c z = 0) (U : ℝ) (m : Contact d n → ℝ)
    (x : Contact d n) :
    W.markSource (slopeData a) (currentData U c) x =
      (Observation.flux a c).source U A m x := by
  classical
  set f : (Fin d → ℤ) × Contact d n → ℝ := fun e =>
    (W.net.rate e.1 x e.2 : ℝ) * (slopeData a e.1 x - slopeData a e.1 e.2) with hf
  have hfs : Summable f := by
    refine summable_of_ne_finset_zero (s := (hreg.finite_out x).toFinset) fun e he => ?_
    have h0 : W.net.rate e.1 x e.2 = 0 := by simpa using he
    simp [hf, h0]
  have hcell : ∀ z, ∑' y, f (z, y) =
      ∑ i, if glue z i = x then ((A z)ᵀ *ᵥ cellFlatVolt (a z)) i else 0 := by
    intro z
    have hM : IsNetwork (A z)ᵀ := (hA z).transpose
    set M : CellMap d n := (A z)ᵀ with hMdef
    set ℓ : Terminal d n → ℝ := cellFlatVolt (a z) with hℓ
    have h1 : ∀ y, f (z, y) = ∑ i, ∑ j,
        (if glue z i = x ∧ glue z j = y ∧ i ≠ j then -M i j else 0) *
          (slopeData a z x - slopeData a z y) := fun y => by
      have h2 : (W.net.rate z x y : ℝ) =
          ∑ i, ∑ j, if glue z i = x ∧ glue z j = y ∧ i ≠ j then -M i j else 0 := by
        rw [hW]
        change ((∑ i, ∑ j, if glue z i = x ∧ glue z j = y ∧ i ≠ j then (-M i j).toNNReal
          else 0 : ℝ≥0) : ℝ) = _
        rw [NNReal.coe_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [NNReal.coe_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : glue z i = x ∧ glue z j = y ∧ i ≠ j
        · rw [ite_eq_left h, ite_eq_left h,
            Real.coe_toNNReal _ (neg_nonneg.2 (hM.offDiag_nonpos i j h.2.2))]
        · rw [ite_eq_right h, ite_eq_right h, NNReal.coe_zero]
      change (W.net.rate z x y : ℝ) * (slopeData a z x - slopeData a z y) = _
      rw [h2, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    have h3 : ∀ i j, Summable fun y =>
        (if glue z i = x ∧ glue z j = y ∧ i ≠ j then -M i j else 0) *
          (slopeData a z x - slopeData a z y) := fun i j => by
      refine summable_of_ne_finset_zero (s := {glue z j}) fun y hy => ?_
      rw [ite_eq_right fun h => hy (Finset.mem_singleton.2 h.2.1.symm), zero_mul]
    have h4 : ∀ i j, ∑' y, (if glue z i = x ∧ glue z j = y ∧ i ≠ j then -M i j else 0) *
          (slopeData a z x - slopeData a z y) =
        if glue z i = x then -M i j * (ℓ i - ℓ j) else 0 := fun i j => by
      rw [tsum_eq_single (glue z j) fun y hy => by
        rw [ite_eq_right fun h => hy h.2.1.symm, zero_mul]]
      by_cases hi : glue z i = x
      · rw [ite_eq_left hi, ← hi, slopeData_glue, slopeData_glue]
        by_cases hij : i = j
        · subst hij
          simp [hℓ]
        · rw [ite_eq_left ⟨rfl, rfl, hij⟩]
      · rw [ite_eq_right hi, ite_eq_right fun h => hi h.1, zero_mul]
    rw [tsum_congr h1, Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => h3 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => h3 i j, Finset.sum_congr rfl fun j _ => h4 i j]
    by_cases hi : glue z i = x
    · simp only [ite_eq_left hi]
      change ∑ j, -M i j * (ℓ i - ℓ j) = ∑ j, M i j * ℓ j
      have h5 : ∑ j, -M i j * (ℓ i - ℓ j) = ∑ j, M i j * ℓ j - (∑ j, M i j) * ℓ i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h5, hM.row_sum, zero_mul, sub_zero]
    · simp [ite_eq_right hi]
  have h1 : ∑' e, f e = glueSum (fun z => (A z)ᵀ *ᵥ cellFlatVolt (a z)) x := by
    rw [hfs.tsum_prod' fun z => hfs.prod_factor z]
    exact tsum_congr hcell
  have h2 : ∀ z ∉ B, (A z)ᵀ *ᵥ cellFlatVolt (n := n) (a z) = 0 := fun z hz => by
    have h3 : cellFlatVolt (n := n) (a z) = 0 := by
      funext i
      simp [cellFlatVolt, ha z hz, vecDot]
    rw [h3, mulVec_zero]
  have h3 : ∀ z ∉ B, (√U)⁻¹ • flatCurrent (n := n) (c z) = 0 := fun z hz => by
    funext i
    simp [hc z hz, flatCurrent, vecDot]
  have h4 : ∀ z ∉ B, (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (n := n) (c z) = 0 :=
    fun z hz => by rw [h2 z hz, h3 z hz, add_zero]
  change ∑' e, f e + currentData U c x = glueSum (fun z => (A z)ᵀ *ᵥ cellFlatVolt (a z) +
    (√U)⁻¹ • flatCurrent (c z)) x
  rw [h1, currentData, glueSum_eq_finset h2, glueSum_eq_finset h3, glueSum_eq_finset h4,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rfl
  · exact add_zero _

/-- The source of a flux observation has finite support and total zero. -/
theorem flux_source_facts {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z))
    {B : Finset (Fin d → ℤ)} {a c : (Fin d → ℤ) → Vec d} (ha : ∀ z ∉ B, a z = 0)
    (hc : ∀ z ∉ B, c z = 0) (U : ℝ) (m : Contact d n → ℝ) :
    (Function.support ((Observation.flux a c).source U A m)).Finite ∧
      ∑' x, (Observation.flux a c).source U A m x = 0 := by
  classical
  set f : (Fin d → ℤ) → Terminal d n → ℝ := fun z =>
    (A z)ᵀ *ᵥ cellFlatVolt (a z) + (√U)⁻¹ • flatCurrent (c z) with hf
  have hf0 : ∀ z ∉ B, f z = 0 := fun z hz => by
    have h1 : cellFlatVolt (n := n) (a z) = 0 := by
      funext i
      simp [cellFlatVolt, ha z hz, vecDot]
    have h2 : flatCurrent (n := n) (c z) = 0 := by
      funext i
      simp [hc z hz, flatCurrent, vecDot]
    simp only [hf, h1, h2, mulVec_zero, smul_zero, add_zero]
  change (Function.support (glueSum f)).Finite ∧ ∑' x, glueSum f x = 0
  constructor
  · refine Set.Finite.subset (s := (fun p : (Fin d → ℤ) × Terminal d n => glue p.1 p.2) ''
      (↑B ×ˢ Set.univ)) ((B.finite_toSet.prod Set.finite_univ).image _) fun x hx => ?_
    obtain ⟨z, hz, i, hi⟩ := exists_of_glueSum_ne_zero hf0 hx
    exact ⟨(z, i), ⟨hz, Set.mem_univ _⟩, hi⟩
  · have hs : Summable fun z => ∑ i, |f z i * (fun _ : Contact d n => (1 : ℝ)) (glue z i)| :=
      summable_of_ne_finset_zero (s := B) fun z hz => by simp [hf0 z hz]
    obtain ⟨-, -, h⟩ := HDHC.Change.tsum_mul_glueSum f (fun _ => 1) hs
    simp only [one_mul] at h
    rw [h]
    refine (tsum_congr fun z => ?_).trans tsum_zero
    have h1 : f z ⬝ᵥ cellVolt (fun _ : Contact d n => (1 : ℝ)) z = ∑ i, f z i := by
      simp [dotProduct, cellVolt]
    have h2 : ∑ i, ((A z)ᵀ *ᵥ cellFlatVolt (a z)) i = 0 := by
      simp only [mulVec, dotProduct, transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, (hA z).row_sum, zero_mul]
    have h3 : ∑ i : Terminal d n, flatCurrent (c z) i = 0 := isZeroTotal_flatCurrent (c z)
    rw [h1]
    simp only [hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, h2, ← Finset.mul_sum, h3, mul_zero, add_zero]

/-- The resolvent of `g / m` has mean zero for the mass if `g` has total zero. -/
theorem tsum_mass_mul_resolvent {ι V : Type} [Countable ι] [Countable V] (W : KilledWalk ι V)
    (hW : W.IsAdmissible) {g : V → ℝ} (hg : (Function.support g).Finite) (h0 : ∑' x, g x = 0) :
    Summable (fun x => W.mass x * W.resolvent (fun y => g y / W.mass y) x) ∧
      ∑' x, W.mass x * W.resolvent (fun y => g y / W.mass y) x = 0 := by
  classical
  have hm := hW.mass_pos
  set h : V → ℝ := fun y => g y / W.mass y with hh
  have hgs : Summable g := summable_of_ne_finset_zero (s := hg.toFinset) fun x hx => by
    simpa using hx
  -- the two parts
  have key : ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → (Function.support f).Finite →
      Summable (fun x => W.mass x * ∑' l, (W.pathWeight x l).toReal *
        (f (WalkPath.endpoint x l) / W.mass (WalkPath.endpoint x l))) ∧
      ∑' x, W.mass x * ∑' l, (W.pathWeight x l).toReal *
        (f (WalkPath.endpoint x l) / W.mass (WalkPath.endpoint x l)) = ∑' x, f x := by
    intro f hf0 hfs
    set q : V → ℝ := fun y => f y / W.mass y with hq
    have hq0 : ∀ y, 0 ≤ q y := fun y => div_nonneg (hf0 y) (hm y).le
    set M : ℝ := ∑ y ∈ hfs.toFinset, q y with hM
    have hqM : ∀ y, q y ≤ M := fun y => by
      by_cases hy : y ∈ hfs.toFinset
      · exact Finset.single_le_sum (fun z _ => hq0 z) hy
      · have : f y = 0 := by simpa using hy
        rw [hq]
        simp only [this, zero_div]
        exact Finset.sum_nonneg fun z _ => hq0 z
    have hfin : ∀ x, W.lresolvent (fun y => ENNReal.ofReal (q y)) x ≠ ∞ := fun x => by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) ?_
      refine (ENNReal.tsum_le_tsum fun l => mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (hqM _)) _).trans (le_of_eq ?_)
      rw [ENNReal.tsum_mul_right, KilledWalk.tsum_pathWeight hW, one_mul]
    have htr : ∀ x, ∑' l, (W.pathWeight x l).toReal * q (WalkPath.endpoint x l) =
        (W.lresolvent (fun y => ENNReal.ofReal (q y)) x).toReal := fun x => by
      have h1 : ∀ l, W.pathWeight x l * ENNReal.ofReal (q (WalkPath.endpoint x l)) ≠ ∞ :=
        fun l => ne_top_of_le_ne_top (hfin x) (ENNReal.le_tsum
          (f := fun l => W.pathWeight x l * ENNReal.ofReal (q (WalkPath.endpoint x l))) l)
      change _ = (∑' l, W.pathWeight x l * ENNReal.ofReal (q (WalkPath.endpoint x l))).toReal
      rw [ENNReal.tsum_toReal_eq h1]
      exact tsum_congr fun l => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hq0 _)]
    have hinv := (WalkInvariance.proof ι V W hW).1 fun y => ENNReal.ofReal (q y)
    have hrhs : ∑' x, ENNReal.ofReal (W.mass x) * ENNReal.ofReal (q x) =
        ENNReal.ofReal (∑' x, f x) := by
      have hfsum : Summable f := summable_of_ne_finset_zero (s := hfs.toFinset) fun x hx => by
        simpa using hx
      rw [ENNReal.ofReal_tsum_of_nonneg hf0 hfsum]
      refine tsum_congr fun x => ?_
      rw [← ENNReal.ofReal_mul (hm x).le, hq]
      congr 1
      exact mul_div_cancel₀ _ (hm x).ne'
    rw [hrhs] at hinv
    have h2 : ∀ x, W.mass x * ∑' l, (W.pathWeight x l).toReal * q (WalkPath.endpoint x l) =
        (ENNReal.ofReal (W.mass x) *
          W.lresolvent (fun y => ENNReal.ofReal (q y)) x).toReal := fun x => by
      rw [htr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm x).le]
    have hne : ∑' x, ENNReal.ofReal (W.mass x) *
        W.lresolvent (fun y => ENNReal.ofReal (q y)) x ≠ ∞ := by
      rw [hinv]
      exact ENNReal.ofReal_ne_top
    change Summable (fun x => W.mass x * ∑' l, (W.pathWeight x l).toReal *
        q (WalkPath.endpoint x l)) ∧
      ∑' x, W.mass x * ∑' l, (W.pathWeight x l).toReal * q (WalkPath.endpoint x l) = ∑' x, f x
    rw [funext h2]
    refine ⟨ENNReal.summable_toReal hne, ?_⟩
    rw [← ENNReal.tsum_toReal_eq fun x => ne_top_of_le_ne_top hne (ENNReal.le_tsum
      (f := fun x => ENNReal.ofReal (W.mass x) *
        W.lresolvent (fun y => ENNReal.ofReal (q y)) x) x), hinv,
      ENNReal.toReal_ofReal (tsum_nonneg hf0)]
  obtain ⟨s1, e1⟩ := key (fun y => max (g y) 0) (fun y => le_max_right _ _)
    (hg.subset fun y hy => by
      intro h1
      exact hy (by simp [h1]))
  obtain ⟨s2, e2⟩ := key (fun y => max (-g y) 0) (fun y => le_max_right _ _)
    (hg.subset fun y hy => by
      intro h1
      exact hy (by simp [h1]))
  have hsplit : ∀ x, W.mass x * W.resolvent h x =
      W.mass x * (∑' l, (W.pathWeight x l).toReal *
        (max (g (WalkPath.endpoint x l)) 0 / W.mass (WalkPath.endpoint x l))) -
      W.mass x * (∑' l, (W.pathWeight x l).toReal *
        (max (-g (WalkPath.endpoint x l)) 0 / W.mass (WalkPath.endpoint x l))) := fun x => by
    have hpw : Summable fun l => (W.pathWeight x l).toReal :=
      ENNReal.summable_toReal (by rw [KilledWalk.tsum_pathWeight hW]; exact ENNReal.one_ne_top)
    have hs : ∀ f : V → ℝ, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ |g y|) →
        Summable fun l => (W.pathWeight x l).toReal *
          (f (WalkPath.endpoint x l) / W.mass (WalkPath.endpoint x l)) := fun f hf0 hfg => by
      refine Summable.of_nonneg_of_le
        (fun l => mul_nonneg ENNReal.toReal_nonneg (div_nonneg (hf0 _) (hm _).le))
        (fun l => mul_le_mul_of_nonneg_left (?_ : _ ≤ ∑ y ∈ hg.toFinset, |g y| / W.mass y)
          ENNReal.toReal_nonneg) (hpw.mul_right _)
      set v := WalkPath.endpoint x l
      refine (div_le_div_of_nonneg_right (hfg v) (hm v).le).trans ?_
      by_cases hv : v ∈ hg.toFinset
      · exact Finset.single_le_sum (f := fun y => |g y| / W.mass y)
          (fun y _ => div_nonneg (abs_nonneg _) (hm y).le) hv
      · have : g v = 0 := by simpa using hv
        rw [this, abs_zero, zero_div]
        exact Finset.sum_nonneg fun y _ => div_nonneg (abs_nonneg _) (hm y).le
    have h1 := hs (fun y => max (g y) 0) (fun y => le_max_right _ _)
      (fun y => max_le (le_abs_self _) (abs_nonneg _))
    have h2 := hs (fun y => max (-g y) 0) (fun y => le_max_right _ _)
      (fun y => max_le (neg_le_abs _) (abs_nonneg _))
    rw [← mul_sub, ← h1.tsum_sub h2]
    refine congrArg _ (tsum_congr fun l => ?_)
    rw [← mul_sub, ← sub_div, max_zero_sub_max_neg_zero_eq_self]
  rw [funext hsplit]
  refine ⟨s1.sub s2, ?_⟩
  rw [s1.tsum_sub s2, e1, e2]
  have h3 : Summable fun x => max (g x) 0 :=
    summable_of_ne_finset_zero (s := hg.toFinset) fun x hx => by
      have : g x = 0 := by simpa using hx
      simp [this]
  have h4 : Summable fun x => max (-g x) 0 :=
    summable_of_ne_finset_zero (s := hg.toFinset) fun x hx => by
      have : g x = 0 := by simpa using hx
      simp [this]
  rw [← h3.tsum_sub h4]
  exact (tsum_congr fun x => max_zero_sub_max_neg_zero_eq_self _).trans h0

end HDHC.W8
