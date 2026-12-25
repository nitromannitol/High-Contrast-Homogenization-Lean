module

public import HDHC.Defs.Cube.Basic
public import HDHC.Defs.Walk.Record
public import Homogenization.Probability.IndependentSums.Rosenthal.Corollaries
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Moments of averages over separated tiles

Helpers of `GoodCubes.Stmt`. For a `2`-dependent array the variables of the tiles `D_w` of side `m`,
`w ∈ {0, …, m-1}³`, are independent within each of the `8` parity classes. So the sum of centred
variables with `‖Y_w‖_q ≤ K` has `‖Σ Y_w‖_q ≤ C_q m^{3/2} K`, by Rosenthal's inequality
(`Homogenization.IndependentSums`).
-/

public section

open MeasureTheory ProbabilityTheory
open Homogenization.IndependentSums

namespace HDHC.ThreeT2

/-- Blocks of a range dependent array at mutual distance are independent, as a family. -/
theorem iIndepFun_restrictTo {ι I : Type*} {S : I → Type*} [∀ i, MeasurableSpace (S i)]
    {near : I → I → Prop} {Q : Measure (∀ i, S i)} [IsProbabilityMeasure Q]
    (h : IsRangeDependent near Q) (A : ι → Set I)
    (hA : ∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, ¬ near a b) :
    iIndepFun (fun i => restrictTo (S := S) (A i)) Q := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    intro t ht
    have hts : ∀ i ∈ s, MeasurableSet (t i) := fun i hi => ht i (Finset.mem_cons_of_mem hi)
    set B : Set I := ⋃ i ∈ s, A i with hB
    have hsub : ∀ i ∈ s, A i ⊆ B := fun i hi => Set.subset_biUnion_of_mem (u := A) hi
    set T : Set (∀ b : B, S b) :=
      ⋂ i ∈ s, ⋂ hi : i ∈ s, (fun y (c : A i) => y ⟨c.1, hsub i hi c.2⟩) ⁻¹' t i with hT
    have hTm : MeasurableSet T := by
      refine MeasurableSet.biInter s.countable_toSet fun i hi => MeasurableSet.iInter fun hi' => ?_
      exact (Measurable.of_eval fun c => measurable_pi_apply _) (hts i hi)
    have hTpre : (restrictTo (S := S) B) ⁻¹' T = ⋂ i ∈ s, (restrictTo (S := S) (A i)) ⁻¹' t i := by
      ext x
      simp only [hT, Set.preimage_iInter, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun hx i hi => hx i hi hi, fun hx i hi _ => hx i hi⟩
    have hind := h (A a) B fun x hx y hy => by
      rw [hB] at hy
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 hy
      exact hA a i (fun e => ha (e ▸ hi)) x hx y hyi
    have h1 := hind.measure_inter_preimage_eq_mul (t a) T (ht a (Finset.mem_cons_self a s)) hTm
    rw [hTpre, ih hts] at h1
    rw [Finset.prod_cons, ← h1, Finset.cons_eq_insert, Finset.set_biInter_insert]

/-- The constant of Rosenthal's inequality for `q` summands in `L^q`. -/
noncomputable def rosenthalConst (q : ℕ) : ℝ :=
  2 * q + 4 * rosenthalBennettIntegralConst * √q

theorem rosenthalConst_nonneg (q : ℕ) : 0 ≤ rosenthalConst q := by
  unfold rosenthalConst rosenthalBennettIntegralConst
  positivity

/-- Rosenthal for independent centred variables with `‖X_i‖_q ≤ K`: `E |Σ X_i|^q ≤
(C_q √N K)^q` if the number of variables is at most `N`. -/
private theorem integral_abs_sum_pow_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℕ} (hq : 2 ≤ q) {X : ι → Ω → ℝ} {K N : ℝ}
    (hK : 0 ≤ K) (hN : (Fintype.card ι : ℝ) ≤ N) (hind : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (fun ω => |X i ω| ^ q) μ)
    (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i, ∫ ω, |X i ω| ^ q ∂μ ≤ K ^ q) :
    ∫ ω, |∑ i, X i ω| ^ q ∂μ ≤ (rosenthalConst q * √N * K) ^ q := by
  have hq0 : q ≠ 0 := by omega
  have hC := rosenthalConst_nonneg q
  rcases isEmpty_or_nonempty ι with he | he
  · have : ∫ ω, |∑ i, X i ω| ^ q ∂μ = 0 := by
      simp [Finset.univ_eq_empty, zero_pow hq0]
    rw [this]
    positivity
  have hroot : ∀ i, (∫ ω, |X i ω| ^ q ∂μ) ^ (1 / (q : ℝ)) ≤ K := fun i => by
    have := Real.rpow_le_rpow (integral_nonneg fun ω => pow_nonneg (abs_nonneg _) _) (hb i)
      (show 0 ≤ 1 / (q : ℝ) by positivity)
    rwa [one_div, Real.pow_rpow_inv_natCast hK hq0, ← one_div] at this
  have h :=
integral_abs_finsetSum_pow_rpow_inv_le_rosenthal_uniform_polynomial_of_iIndepFun_of_integral_eq_zero
      (μ := μ) (X := X) (s := Finset.univ) Finset.univ_nonempty hq hK hind hm
      (fun i _ => hint i) (fun i _ => h0 i) (fun i _ => hroot i)
  rw [Finset.card_univ] at h
  have hcard1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hroot2 : (Fintype.card ι : ℝ) ^ (1 / (q : ℝ)) ≤ √(Fintype.card ι) := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le hcard1 ?_
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hq)
  have h2 : (∫ ω, |∑ i, X i ω| ^ q ∂μ) ^ (1 / (q : ℝ)) ≤ rosenthalConst q * √N * K := by
    refine h.trans ?_
    have hs : √(Fintype.card ι) ≤ √N := Real.sqrt_le_sqrt hN
    have hRB : 0 ≤ rosenthalBennettIntegralConst := by
      unfold rosenthalBennettIntegralConst
      positivity
    have e1 : 2 * (q : ℝ) * ((Fintype.card ι : ℝ) ^ (1 / (q : ℝ)) * K) ≤
        2 * q * (√N * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hroot2.trans hs) hK)
        (by positivity)
    have e2 : 4 * rosenthalBennettIntegralConst * (√q * (√(Fintype.card ι) * K)) ≤
        4 * rosenthalBennettIntegralConst * (√q * (√N * K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hK)
        (Real.sqrt_nonneg _)) (by positivity)
    unfold rosenthalConst
    linear_combination e1 + e2
  have hI : 0 ≤ ∫ ω, |∑ i, X i ω| ^ q ∂μ := integral_nonneg fun ω => pow_nonneg (abs_nonneg _) _
  have := pow_le_pow_left₀ (Real.rpow_nonneg hI _) h2 q
  rwa [one_div, Real.rpow_inv_natCast_pow hI hq0] at this

/-- The cube of side `m` with index `w` in the tiling of the cube at `z₀`. -/
@[expose] def tile (z₀ : Fin 3 → ℤ) (m : ℕ) (w : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  cubeCells (z₀ + (m : ℤ) • w) m

theorem mem_tile {z₀ w z : Fin 3 → ℤ} {m : ℕ} :
    z ∈ tile z₀ m w ↔ ∀ i, z₀ i + m * w i ≤ z i ∧ z i < z₀ i + m * w i + m := by
  simp [tile, cubeCells, Fintype.mem_piFinset]

/-- The tiles of one parity class have mutual distance at least `2`. -/
private theorem not_near_tile {z₀ w w' : Fin 3 → ℤ} {m : ℕ} (hm : 1 ≤ m) (hne : w ≠ w')
    (hpar : ∀ i, w i % 2 = w' i % 2) {z z' : Fin 3 → ℤ} (hz : z ∈ tile z₀ m w)
    (hz' : z' ∈ tile z₀ m w') : ¬ latticeNear 3 2 z z' := by
  intro hn
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have h1 := mem_tile.1 hz i
  have h2 := mem_tile.1 hz' i
  have h3 := abs_lt.1 (hn i)
  have h4 := hpar i
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  push_cast at h3
  rcases lt_or_gt_of_ne hi with h | h
  · have h5 : w i + 2 ≤ w' i := by omega
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℤ) ≤ m by omega)
    rw [mul_add] at h6
    omega
  · have h5 : w' i + 2 ≤ w i := by omega
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℤ) ≤ m by omega)
    rw [mul_add] at h6
    omega

/-- The parity class of an index. -/
private def parity (w : Fin 3 → ℤ) : Fin 3 → Fin 2 := fun i =>
  ⟨(w i % 2).toNat, by omega⟩

private theorem parity_eq_iff {w w' : Fin 3 → ℤ} :
    parity w = parity w' ↔ ∀ i, w i % 2 = w' i % 2 := by
  simp only [parity, funext_iff, Fin.mk.injEq]
  exact forall_congr' fun i => by omega

/-- **Moments of a sum over the tiles.** Centred variables of the tiles with `E |Y_w|^q ≤ K^q` have
`E |Σ_w Y_w|^q ≤ (8 C_q m^{3/2} K)^q`. -/
theorem integral_abs_sum_tiles_le {S : Type*} [MeasurableSpace S]
    {Q : Measure ((Fin 3 → ℤ) → S)} [IsProbabilityMeasure Q]
    (hQ : IsRangeDependent (latticeNear 3 2) Q) (z₀ : Fin 3 → ℤ) {m : ℕ} (hm : 1 ≤ m)
    {q : ℕ} (hq : 2 ≤ q) {K : ℝ} (hK : 0 ≤ K)
    (g : (w : Fin 3 → ℤ) → (((tile z₀ m w : Set (Fin 3 → ℤ))) → S) → ℝ)
    (hg : ∀ w, Measurable (g w))
    (Y : (Fin 3 → ℤ) → ((Fin 3 → ℤ) → S) → ℝ) (hY : ∀ w x, Y w x = g w (restrictTo _ x))
    (hint : ∀ w ∈ cubeCells 0 m, Integrable (fun x => |Y w x| ^ q) Q)
    (h0 : ∀ w ∈ cubeCells 0 m, ∫ x, Y w x ∂Q = 0)
    (hb : ∀ w ∈ cubeCells 0 m, ∫ x, |Y w x| ^ q ∂Q ≤ K ^ q) :
    Integrable (fun x => |∑ w ∈ cubeCells 0 m, Y w x| ^ q) Q ∧
      ∫ x, |∑ w ∈ cubeCells 0 m, Y w x| ^ q ∂Q ≤
        (8 * rosenthalConst q * √((m : ℝ) ^ 3) * K) ^ q := by
  set I := cubeCells (d := 3) 0 m with hI
  have hC := rosenthalConst_nonneg q
  have hYm : ∀ w, Measurable (Y w) := fun w => by
    rw [show Y w = fun x => g w (restrictTo _ x) from funext (hY w)]
    exact (hg w).comp (Measurable.of_eval fun c => measurable_pi_apply _)
  set F : (Fin 3 → Fin 2) → ((Fin 3 → ℤ) → S) → ℝ := fun κ x =>
    ∑ w ∈ I with parity w = κ, Y w x with hF
  have hsum : ∀ x, ∑ w ∈ I, Y w x = ∑ κ, F κ x := fun x =>
    (Finset.sum_fiberwise I parity fun w => Y w x).symm
  -- one class
  have hclass : ∀ κ, ∫ x, |F κ x| ^ q ∂Q ≤
      (rosenthalConst q * √((m : ℝ) ^ 3) * K) ^ q := by
    intro κ
    set J := I.filter fun w => parity w = κ with hJ
    have hmem : ∀ w : J, w.1 ∈ I ∧ parity w.1 = κ := fun w => Finset.mem_filter.1 w.2
    have hind : iIndepFun (fun w : J => Y w.1) Q := by
      have h1 : iIndepFun (fun w : J =>
          restrictTo (S := fun _ => S) (tile z₀ m w.1 : Set (Fin 3 → ℤ))) Q := by
        refine iIndepFun_restrictTo hQ _ fun w w' hne z hz z' hz' => ?_
        refine not_near_tile hm (fun e => hne (Subtype.ext e)) (parity_eq_iff.1 ?_) hz hz'
        rw [(hmem w).2, (hmem w').2]
      have h2 := h1.comp (fun w : J => g w.1) fun w => hg w.1
      have e : (fun w : J => Y w.1) = fun w : J =>
          g w.1 ∘ restrictTo (S := fun _ => S) (tile z₀ m w.1 : Set (Fin 3 → ℤ)) := by
        funext w x
        exact hY w.1 x
      rw [e]
      exact h2
    have hcard : (Fintype.card J : ℝ) ≤ (m : ℝ) ^ 3 := by
      have h1 : J.card ≤ I.card := Finset.card_filter_le _ _
      have h2 : I.card = m ^ 3 := by
        simp [hI, cubeCells, Fintype.card_piFinset]
      rw [Fintype.card_coe]
      exact_mod_cast h2 ▸ h1
    have h := integral_abs_sum_pow_le hq (X := fun w : J => Y w.1) hK hcard hind
      (fun w => hYm w.1) (fun w => hint w.1 (hmem w).1) (fun w => h0 w.1 (hmem w).1)
      (fun w => hb w.1 (hmem w).1)
    have e : ∀ x, F κ x = ∑ w : J, Y w.1 x := fun x =>
      (Finset.sum_coe_sort J fun w => Y w x).symm
    simp only [e]
    exact h
  -- the eight classes
  have hFint : ∀ κ, Integrable (fun x => |F κ x| ^ q) Q := fun κ => by
    have h1 : MemLp (F κ) q Q := by
      refine memLp_finsetSum _ fun w hw => ?_
      have hw' := hint w (Finset.mem_filter.1 hw).1
      refine (integrable_norm_rpow_iff (hYm w).aestronglyMeasurable
        (by exact_mod_cast (show q ≠ 0 by omega)) (ENNReal.natCast_ne_top q)).1 ?_
      simpa [Real.norm_eq_abs] using hw'
    simpa [Real.norm_eq_abs] using h1.integrable_norm_pow (show q ≠ 0 by omega)
  have hmean : ∀ x, |∑ w ∈ I, Y w x| ^ q ≤ 8 ^ q * ((∑ κ, |F κ x| ^ q) / 8) := fun x => by
    rw [hsum]
    have h1 : |∑ κ, F κ x| ≤ ∑ κ, |F κ x| := Finset.abs_sum_le_sum_abs _ _
    have h2 := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Fin 3 → Fin 2))
      (fun _ => (1 / 8 : ℝ)) (fun κ => |F κ x|) (fun _ _ => by norm_num)
      (by simp) (fun _ _ => abs_nonneg _) q
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 q).trans ?_
    have h3 : ∑ κ, |F κ x| = 8 * ((1 / 8 : ℝ) * ∑ κ, |F κ x|) := by ring
    rw [h3, mul_pow]
    refine mul_le_mul_of_nonneg_left (h2.trans_eq (by ring)) (by positivity)
  have hmaj : Integrable (fun x => 8 ^ q * ((∑ κ, |F κ x| ^ q) / 8)) Q :=
    ((integrable_finsetSum _ fun κ _ => hFint κ).div_const 8).const_mul _
  have hleft : Integrable (fun x => |∑ w ∈ I, Y w x| ^ q) Q := by
    refine hmaj.mono' ?_ (ae_of_all _ fun x => ?_)
    · have h1 : Measurable fun x => ∑ w ∈ I, Y w x := Finset.measurable_fun_sum I fun w _ => hYm w
      exact ((continuous_abs.measurable.comp h1).pow_const q).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact hmean x
  refine ⟨hleft, (integral_mono hleft hmaj hmean).trans ?_⟩
  rw [integral_const_mul, integral_div, integral_finsetSum _ fun κ _ => hFint κ]
  have h1 : (∑ κ, ∫ x, |F κ x| ^ q ∂Q) ≤
      8 * (rosenthalConst q * √((m : ℝ) ^ 3) * K) ^ q := by
    refine (Finset.sum_le_sum fun κ _ => hclass κ).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by norm_num))
    (by positivity)).trans_eq ?_
  rw [mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0), ← mul_pow]
  ring

end HDHC.ThreeT2
