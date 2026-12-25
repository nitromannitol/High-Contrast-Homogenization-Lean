module

public import HDHC.Defs.Compact.Cutoff
public import HDHC.Proofs.Walk.StationaryCancellation.Flat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The divergence theorem on a cell, with the face integrals of C10

The squares of side `ε` tile the faces of a unit cell, so the sum of `faceFlux` over the terminals
of a cell is the integral of the divergence over the cell.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC

namespace CutCorrection

variable {d n : ℕ}

theorem closedCell_eq_Icc (d : ℕ) :
    closedCell d = Set.Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => 1 / 2) := by
  ext x
  simp only [closedCell, Set.mem_ofPred_eq, abs_le, Set.mem_Icc, Pi.le_def, forall_and]

theorem isCompact_closedCell (d : ℕ) : IsCompact (closedCell d) := by
  rw [closedCell_eq_Icc]
  exact isCompact_Icc

theorem measurableSet_closedCell (d : ℕ) : MeasurableSet (closedCell d) :=
  (isCompact_closedCell d).isClosed.measurableSet

/-- The half open unit cell. -/
@[expose] def halfCell (d : ℕ) : Set (Vec d) := Set.univ.pi fun _ => Set.Ico (-(1 / 2 : ℝ)) (1 / 2)

theorem halfCell_ae_eq (d : ℕ) : halfCell d =ᵐ[volume] closedCell d := by
  rw [closedCell_eq_Icc]
  exact Measure.univ_pi_Ico_ae_eq_Icc

/-! ## The tiling of a cell by the cells of side `1 / N` -/

private theorem sum_integral_tiles (N : ℕ) (hN : 0 < N) {g : Vec d → ℝ} (hg : Continuous g) :
    ∑ k : Fin d → Fin N, ((N : ℝ) ^ d)⁻¹ *
        ∫ t in closedCell d, g ((fun j => -(1 / 2) + ((k j : ℝ) + 1 / 2) / N) + (N : ℝ)⁻¹ • t) =
      ∫ t in closedCell d, g t := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set box : (Fin d → Fin N) → Set (Vec d) := fun k => Set.univ.pi fun j =>
    Set.Ico (-(1 / 2) + (k j : ℝ) / N) (-(1 / 2) + ((k j : ℝ) + 1) / N) with hbox
  have hm : ∀ k, MeasurableSet (box k) := fun k =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hmem : ∀ (k : Fin d → Fin N) (t : Vec d),
      (fun j => -(1 / 2) + ((k j : ℝ) + 1 / 2) / N) + (N : ℝ)⁻¹ • t ∈ box k ↔ t ∈ halfCell d := by
    intro k t
    simp only [hbox, halfCell, Set.mem_univ_pi, Set.mem_Ico, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine forall_congr' fun j => ?_
    have e : -(1 / 2) + ((k j : ℝ) + 1 / 2) / N + (N : ℝ)⁻¹ * t j =
        -(1 / 2) + ((k j : ℝ) + 1 / 2 + t j) / N := by ring
    rw [e]
    simp only [add_le_add_iff_left, add_lt_add_iff_left, div_le_div_iff_of_pos_right hN',
      div_lt_div_iff_of_pos_right hN']
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have htile : ∀ k, ((N : ℝ) ^ d)⁻¹ *
      ∫ t in closedCell d, g ((fun j => -(1 / 2) + ((k j : ℝ) + 1 / 2) / N) + (N : ℝ)⁻¹ • t) =
        ∫ u in box k, g u := by
    intro k
    set c : Vec d := fun j => -(1 / 2) + ((k j : ℝ) + 1 / 2) / N with hc
    have h1 : ∫ t in closedCell d, g (c + (N : ℝ)⁻¹ • t) =
        ∫ t, (box k).indicator g (c + (N : ℝ)⁻¹ • t) := by
      rw [← setIntegral_congr_set (halfCell_ae_eq d), ← integral_indicator
        (show MeasurableSet (halfCell d) from
          MeasurableSet.univ_pi fun _ => measurableSet_Ico)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      classical
      simp only [Set.indicator_apply, hc, hmem]
    have h2 := Measure.integral_comp_smul (volume : Measure (Vec d))
      (fun u => (box k).indicator g (c + u)) (N : ℝ)⁻¹
    rw [integral_add_left_eq_self, integral_indicator (hm k), Module.finrank_fin_fun, inv_pow,
      inv_inv, abs_of_pos (pow_pos hN' d), smul_eq_mul] at h2
    rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ (pow_pos hN' d).ne', one_mul]
  simp only [htile]
  have hdisj : Pairwise (Function.onFun Disjoint box) := by
    intro k l hkl
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hkl
    refine Set.disjoint_left.2 fun t ht ht' => hj ?_
    have h1 := ht j (Set.mem_univ _)
    have h2 := ht' j (Set.mem_univ _)
    have h3 : ((k j : ℕ) : ℝ) / N < ((l j : ℕ) + 1 : ℝ) / N := by linarith [h1.1, h2.2]
    have h4 : ((l j : ℕ) : ℝ) / N < ((k j : ℕ) + 1 : ℝ) / N := by linarith [h2.1, h1.2]
    rw [div_lt_div_iff_of_pos_right hN'] at h3 h4
    have h5 : (k j : ℕ) < (l j : ℕ) + 1 := by exact_mod_cast h3
    have h6 : (l j : ℕ) < (k j : ℕ) + 1 := by exact_mod_cast h4
    exact Fin.ext (by omega)
  have hunion : ⋃ k, box k = halfCell d := by
    have h1 : ⋃ a : Fin N, Set.Ico (-(1 / 2) + (a : ℝ) / N) (-(1 / 2) + ((a : ℝ) + 1) / N) =
        Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_Ico]
      constructor
      · rintro ⟨a, h1, h2⟩
        have h3 : (0 : ℝ) ≤ (a : ℝ) / N := by positivity
        have h4 : ((a : ℝ) + 1) / N ≤ 1 := by
          rw [div_le_one hN']
          exact_mod_cast a.isLt
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have h0 : 0 ≤ (y + 1 / 2) * N := mul_nonneg (by linarith) hN'.le
        have h3 : ⌊(y + 1 / 2) * N⌋₊ < N := by
          rw [Nat.floor_lt h0]
          nlinarith
        refine ⟨⟨_, h3⟩, ?_, ?_⟩
        · have h4 := Nat.floor_le h0
          rw [← div_le_iff₀ hN'] at h4
          linarith
        · have h4 := Nat.lt_floor_add_one ((y + 1 / 2) * N)
          rw [← lt_div_iff₀ hN'] at h4
          dsimp only
          linarith
    simp only [hbox, halfCell, ← h1]
    exact Set.iUnion_univ_pi fun (_ : Fin d) (a : Fin N) =>
      Set.Ico (-(1 / 2) + (a : ℝ) / N) (-(1 / 2) + ((a : ℝ) + 1) / N)
  rw [← setIntegral_congr_set (halfCell_ae_eq d), ← hunion, integral_iUnion_fintype hm hdisj]
  intro k
  refine (hg.integrableOn_Icc (a := fun j => -(1 / 2) + (k j : ℝ) / N)
    (b := fun j => -(1 / 2) + ((k j : ℝ) + 1) / N)).mono_set fun t ht => ?_
  exact ⟨fun j => (ht j (Set.mem_univ _)).1, fun j => (ht j (Set.mem_univ _)).2.le⟩

/-! ## The squares of one face -/

private theorem sum_integral_squares {g : Vec d → ℝ} (hg : Continuous g) (i : Fin d) (p : Bool) :
    ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n *
        ∫ t in closedCell d, g (squarePoint (⟨i, p, s⟩ : Terminal d n) t) =
      ∫ t in closedCell d,
        g (Function.update t i ((⟨i, p, fun _ => 0⟩ : Terminal d n).sign / 2)) := by
  set c : ℝ := (⟨i, p, fun _ => 0⟩ : Terminal d n).sign / 2 with hc
  have hN : 0 < 3 ^ n := by positivity
  have hup : Continuous fun y : Vec d => g (Function.update y i c) :=
    hg.comp (continuous_id.update i continuous_const)
  rw [← sum_integral_tiles (3 ^ n) hN hup,
    ← (Equiv.funSplitAt i (Fin (3 ^ n))).symm.sum_comp, Fintype.sum_prod_type]
  have e : ∀ (a : Fin (3 ^ n)) (s : {j : Fin d // j ≠ i} → Fin (3 ^ n)) (t : Vec d),
      Function.update ((fun j => -(1 / 2) +
          ((((Equiv.funSplitAt i (Fin (3 ^ n))).symm (a, s) j : ℕ) : ℝ) + 1 / 2) / (3 ^ n : ℕ)) +
          ((3 ^ n : ℕ) : ℝ)⁻¹ • t) i c = squarePoint (⟨i, p, s⟩ : Terminal d n) t := by
    intro a s t
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, squarePoint, Terminal.point, Pi.add_apply, Pi.smul_apply,
        dite_true, hc, smul_eq_mul, mul_zero, add_zero]
      rfl
    · simp only [ne_eq, hj, not_false_eq_true, Function.update_of_ne, squarePoint, Terminal.point,
        Pi.add_apply, Pi.smul_apply, dite_false, smul_eq_mul, Equiv.funSplitAt_symm_apply, mesh]
      push_cast
      ring
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcoef : contactArea d n = ((3 ^ n : ℕ) : ℝ) * (((3 ^ n : ℕ) : ℝ) ^ d)⁻¹ := by
    have hd : d - 1 + 1 = d := by have := i.pos; omega
    have h3 : ((3 : ℝ) ^ n) ≠ 0 := by positivity
    have h4 : ((3 : ℝ) ^ n) ^ d = ((3 : ℝ) ^ n) ^ (d - 1) * 3 ^ n := by
      rw [← pow_succ, hd]
    rw [contactArea, mesh, inv_pow]
    push_cast
    rw [h4, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h3, one_mul]
  rw [hcoef, mul_assoc]

/-! ## Slicing a cell in one direction -/

private theorem integral_closedCell_slice {m : ℕ} (i : Fin (m + 1)) {f : Vec (m + 1) → ℝ}
    (hf : Continuous f) :
    ∫ t in closedCell (m + 1), f t =
      ∫ x in closedCell m, ∫ s in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), f (i.insertNth s x) := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm with he
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm _
  have hpre : e ⁻¹' closedCell (m + 1) = Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ closedCell m := by
    ext ⟨s, x⟩
    simp only [Set.mem_preimage, closedCell, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc,
      ← abs_le, Fin.forall_iff_succAbove i, he, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hins : Continuous fun q : ℝ × Vec m => f (i.insertNth q.1 q.2) :=
    hf.comp (continuous_fst.finInsertNth (A := fun _ => ℝ) i continuous_snd)
  have hint : IntegrableOn (fun q : ℝ × Vec m => f (i.insertNth q.1 q.2))
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ closedCell m) (volume.prod volume) :=
    hins.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedCell m))
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding f, hpre]
  change ∫ q in _, f (i.insertNth q.1 q.2) ∂(volume.prod volume) = _
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [← Measure.prod_restrict, integral_prod_symm _ hint]

private theorem integral_closedCell_fderiv {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    ∫ t in closedCell d, fderiv ℝ φ t (Pi.single i 1) =
      (∫ t in closedCell d, φ (Function.update t i (1 / 2))) -
        ∫ t in closedCell d, φ (Function.update t i (-(1 / 2))) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by have := i.pos; omega⟩
  have hd : Continuous fun t => fderiv ℝ φ t (Pi.single i 1) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hup : ∀ c : ℝ, Continuous fun t : Vec (m + 1) => φ (Function.update t i c) := fun c =>
    hφ.continuous.comp (continuous_id.update i continuous_const)
  have hslice : ∀ c : ℝ, ∫ t in closedCell (m + 1), φ (Function.update t i c) =
      ∫ x in closedCell m, φ (i.insertNth c x) := by
    intro c
    rw [integral_closedCell_slice i (hup c)]
    refine setIntegral_congr_fun (measurableSet_closedCell m) fun x _ => ?_
    simp only [Fin.update_insertNth]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  have hcont : ∀ c : ℝ, Continuous fun x : Vec m => φ (i.insertNth c x) := fun c =>
    hφ.continuous.comp ((continuous_const (y := c)).finInsertNth (A := fun _ => ℝ) i continuous_id)
  rw [hslice, hslice, integral_closedCell_slice i hd,
    ← integral_sub ((hcont _).continuousOn.integrableOn_compact (isCompact_closedCell m))
      ((hcont _).continuousOn.integrableOn_compact (isCompact_closedCell m))]
  refine setIntegral_congr_fun (measurableSet_closedCell m) fun x _ => ?_
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (i.insertNth s x : Vec (m + 1)))
      (Pi.single i 1) s := by
    intro s
    refine hasDerivAt_pi.2 fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp only [Fin.insertNth_apply_same, Pi.single_eq_same]
      exact hasDerivAt_id s
    · simp only [Fin.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne i k)]
      exact hasDerivAt_const s (x k)
  change ∫ s in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      fderiv ℝ φ (i.insertNth s x) (Pi.single i 1) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => φ (i.insertNth s x))
    (fun s _ => (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s (hline s)) ?_
  have hcs := continuous_id.finInsertNth (A := fun _ => ℝ) i (continuous_const (y := x))
  exact (hd.comp hcs).intervalIntegrable _ _

/-! ## The face integrals -/

/-- The sum of the face integrals over the boundary of a cell is the integral of the divergence. -/
theorem sum_faceFlux {V : Vec d → Vec d} (hV : ContDiff ℝ 1 V) (z : Fin d → ℤ) :
    ∑ a : Terminal d n, faceFlux V z a = ∫ y in closedCell d, divergence V (intVec z + y) := by
  have hVi : ∀ i, ContDiff ℝ 1 fun y => V y i := fun i => contDiff_pi.1 hV i
  have hsh : ∀ i, ContDiff ℝ 1 fun y => V (intVec z + y) i := fun i =>
    (hVi i).comp (contDiff_const.add contDiff_id)
  have hface : ∀ (i : Fin d) (p : Bool),
      ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), faceFlux V z (⟨i, p, s⟩ : Terminal d n) =
        (⟨i, p, fun _ => 0⟩ : Terminal d n).sign * ∫ t in closedCell d,
          V (intVec z + Function.update t i
            ((⟨i, p, fun _ => 0⟩ : Terminal d n).sign / 2)) i := by
    intro i p
    rw [← sum_integral_squares (n := n) (g := fun y => V (intVec z + y) i)
      (hsh i).continuous i p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e : ∀ t : Vec d,
        vecDot (V (intVec z + squarePoint (⟨i, p, s⟩ : Terminal d n) t))
            (⟨i, p, s⟩ : Terminal d n).normal =
          (⟨i, p, fun _ => 0⟩ : Terminal d n).sign *
            V (intVec z + squarePoint (⟨i, p, s⟩ : Terminal d n) t) i := by
      intro t
      have h1 : (⟨i, p, s⟩ : Terminal d n).sign = (⟨i, p, fun _ => 0⟩ : Terminal d n).sign := rfl
      simp only [vecDot, Terminal.normal, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, h1]
      ring
    simp only [faceFlux, e, integral_const_mul]
    ring
  have hrow : ∀ i : Fin d,
      ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
          (faceFlux V z (⟨i, true, s⟩ : Terminal d n) +
            faceFlux V z (⟨i, false, s⟩ : Terminal d n)) =
        ∫ y in closedCell d, fderiv ℝ (fun w => V w i) (intVec z + y) (Pi.single i 1) := by
    intro i
    rw [Finset.sum_add_distrib, hface i true, hface i false]
    have h1 : ∀ y : Vec d, fderiv ℝ (fun w => V w i) (intVec z + y) (Pi.single i 1) =
        fderiv ℝ (fun y => V (intVec z + y) i) y (Pi.single i 1) := by
      intro y
      exact DFunLike.congr_fun
        (fderiv_comp_add_left (𝕜 := ℝ) (f := fun w => V w i) (x := y) (intVec z)).symm _
    simp only [h1]
    rw [integral_closedCell_fderiv (hsh i) i]
    simp only [Terminal.sign, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul,
      neg_div, sub_eq_add_neg]
  rw [WalkW10.sum_terminal_faces, Finset.sum_congr rfl fun i _ => hrow i,
    ← integral_finsetSum _ fun i _ => ?_]
  · refine setIntegral_congr_fun (measurableSet_closedCell d) fun y _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_apply (hV.differentiable one_ne_zero _)]
    rfl
  · exact ((((hVi i).continuous_fderiv one_ne_zero).comp
      (continuous_const.add continuous_id)).clm_apply
        continuous_const).continuousOn.integrableOn_compact (isCompact_closedCell d)

/-- The face integrals are opposite on the two sides of a face. -/
theorem faceFlux_step (V : Vec d → Vec d) (u : Fin d → ℤ) (a : Terminal d n) :
    faceFlux V (u + a.step) a.opposite = -faceFlux V u a := by
  have hdir : a.opposite.dir = a.dir := rfl
  have hn : a.opposite.normal = -a.normal := by
    obtain ⟨i, p, s⟩ := a
    cases p <;> simp [Terminal.normal, Terminal.sign, Terminal.opposite, Pi.single_neg]
  have hpt : intVec (u + a.step) + a.opposite.point = intVec u + a.point := by
    rw [← glue_point, ← glue_point, WalkW10.glue_step]
  have hsq : ∀ t : Vec d,
      intVec (u + a.step) + squarePoint a.opposite t = intVec u + squarePoint a t := by
    intro t
    simp only [squarePoint, hdir, ← add_assoc, hpt]
  have hneg : ∀ t : Vec d, vecDot (V (intVec u + squarePoint a t)) (-a.normal) =
      -vecDot (V (intVec u + squarePoint a t)) a.normal := by
    intro t
    exact dotProduct_neg _ _
  simp only [faceFlux, hsq, hn, hneg, integral_neg, mul_neg]

/-- A face integral that does not vanish sees a point of the support near the cell. -/
theorem exists_of_faceFlux_ne_zero {V : Vec d → Vec d} {u : Fin d → ℤ} {a : Terminal d n}
    (h : faceFlux V u a ≠ 0) : ∃ x, V x ≠ 0 ∧ ∀ i, |x i - u i| ≤ 1 := by
  obtain ⟨t, ht, hV⟩ : ∃ t ∈ closedCell d, V (intVec u + squarePoint a t) ≠ 0 := by
    by_contra hc
    refine h ?_
    rw [faceFlux, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    intro t ht
    have : V (intVec u + squarePoint a t) = 0 := by
      by_contra h0
      exact hc ⟨t, ht, h0⟩
    simp [this, vecDot]
  refine ⟨_, hV, fun i => ?_⟩
  have h1 : (intVec u + squarePoint a t) i - (u i : ℝ) = a.point i +
      mesh n * Function.update t a.dir 0 i := by
    simp only [squarePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intVec]
    ring
  have h2 : |a.point i| ≤ 1 / 2 := Terminal.point_mem a i
  have h3 : |Function.update t a.dir 0 i| ≤ 1 / 2 := by
    by_cases hi : i = a.dir
    · rw [hi, Function.update_self, abs_zero]
      norm_num
    · rw [Function.update_of_ne hi]
      exact ht i
  have h4 : 0 ≤ mesh n := by unfold mesh; positivity
  have h5 : mesh n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h4]
  nlinarith [abs_nonneg (Function.update t a.dir 0 i)]

end CutCorrection

end HDHC
