module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integration by parts against the cell step function

Helpers for `SmoothedGradient.Stmt`: the cells cut `ℝ^d`, the squares of the faces cut a face, the
divergence theorem on one cell, and the representation of `∫ b ∂_w Ψ` by the terminal values of `v`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

variable {d n : ℕ}

/-! ## The cells -/

/-- The half-open unit cell. -/
def halfCell (d : ℕ) : Set (Vec d) := Set.univ.pi fun _ => Set.Ico (-(1 / 2)) (1 / 2)

theorem measurableSet_halfCell : MeasurableSet (halfCell d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem halfCell_ae_eq_closedCell : (halfCell d) =ᵐ[volume] closedCell d := by
  have h : closedCell d = Set.Icc (fun _ : Fin d => -(1 / 2) : Vec d) fun _ => 1 / 2 := by
    ext x
    simp only [closedCell, abs_le, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, forall_and]
  rw [h, halfCell, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc

theorem halfCell_subset_closedCell : halfCell d ⊆ closedCell d := fun x hx i => by
  have h := hx i (Set.mem_univ i)
  exact abs_le.2 ⟨h.1, h.2.le⟩

theorem setIntegral_halfCell (g : Vec d → ℝ) :
    ∫ t in halfCell d, g t = ∫ t in closedCell d, g t :=
  setIntegral_congr_set halfCell_ae_eq_closedCell

theorem isCompact_closedCell : IsCompact (closedCell d) := by
  have h : closedCell d = Set.univ.pi fun _ : Fin d => Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    ext x
    simp only [closedCell, abs_le, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem integrableOn_halfCell {g : Vec d → ℝ} (hg : Continuous g) :
    IntegrableOn g (halfCell d) :=
  (hg.continuousOn.integrableOn_compact isCompact_closedCell).mono_set halfCell_subset_closedCell

theorem cellIndex_eq_iff (y : Vec d) (z : Fin d → ℤ) :
    cellIndex y = z ↔ y - intVec z ∈ halfCell d := by
  simp only [cellIndex, funext_iff, halfCell, Set.mem_univ_pi, Set.mem_Ico, Int.floor_eq_iff,
    Pi.sub_apply, intVec]
  refine forall_congr' fun i => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]

theorem cellIndex_add {t : Vec d} (ht : t ∈ halfCell d) (z : Fin d → ℤ) :
    cellIndex (intVec z + t) = z := by
  rw [cellIndex_eq_iff, add_sub_cancel_left]
  exact ht

theorem measurableSet_cellIndex (z : Fin d → ℤ) : MeasurableSet {y : Vec d | cellIndex y = z} := by
  simp only [cellIndex_eq_iff]
  exact measurableSet_halfCell.preimage (measurable_id.sub_const _)

theorem pairwise_disjoint_cells :
    Pairwise (Function.onFun Disjoint fun z : Fin d → ℤ => {y : Vec d | cellIndex y = z}) :=
  fun _ _ h => Set.disjoint_left.2 fun _ h1 h2 => h (h1.symm.trans h2)

theorem iUnion_cells : (⋃ z : Fin d → ℤ, {y : Vec d | cellIndex y = z}) = Set.univ :=
  Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨cellIndex y, rfl⟩

theorem cells_eq_preimage (z : Fin d → ℤ) :
    {y : Vec d | cellIndex y = z} = (fun y => -intVec z + y) ⁻¹' halfCell d := by
  ext y
  rw [Set.mem_ofPred_eq, cellIndex_eq_iff, Set.mem_preimage, neg_add_eq_sub]

theorem lintegral_eq_tsum_cells (f : Vec d → ℝ≥0∞) :
    ∫⁻ y, f y = ∑' z : Fin d → ℤ, ∫⁻ t in halfCell d, f (intVec z + t) := by
  rw [← setLIntegral_univ, ← iUnion_cells,
    lintegral_iUnion measurableSet_cellIndex pairwise_disjoint_cells]
  refine tsum_congr fun z => ?_
  rw [cells_eq_preimage, ← (measurePreserving_add_left volume
    (-intVec z)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft _) (fun t => f (intVec z + t)) (halfCell d)]
  refine lintegral_congr fun y => ?_
  rw [add_neg_cancel_left]

theorem setIntegral_cell (f : Vec d → ℝ) (z : Fin d → ℤ) :
    ∫ y in {y : Vec d | cellIndex y = z}, f y = ∫ t in halfCell d, f (intVec z + t) := by
  rw [cells_eq_preimage, ← (measurePreserving_add_left volume (-intVec z)).setIntegral_preimage_emb
    (measurableEmbedding_addLeft _) (fun t => f (intVec z + t)) (halfCell d)]
  refine setIntegral_congr_fun
    (measurableSet_halfCell.preimage (measurable_const_add _)) fun y _ => ?_
  rw [add_neg_cancel_left]

theorem integral_eq_sum_cells {f : Vec d → ℝ} (hf : Integrable f) (N : Finset (Fin d → ℤ))
    (hN : ∀ y, f y ≠ 0 → cellIndex y ∈ N) :
    ∫ y, f y = ∑ z ∈ N, ∫ t in halfCell d, f (intVec z + t) := by
  rw [← setIntegral_univ, ← iUnion_cells, integral_iUnion measurableSet_cellIndex
    pairwise_disjoint_cells (by rw [iUnion_cells]; exact hf.integrableOn)]
  simp only [setIntegral_cell]
  refine tsum_eq_sum fun z hz => ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  by_contra h
  exact hz (cellIndex_add ht z ▸ hN _ h)

/-! ## The squares of a face -/

/-- A cell is cut into `N^d` cells of side `N⁻¹`. -/
theorem setIntegral_halfCell_eq_sum {N : ℕ} (hN : 0 < N) {g : Vec d → ℝ}
    (hg : IntegrableOn g (halfCell d)) :
    ∫ t in halfCell d, g t = ∑ q : Fin d → Fin N, ((N : ℝ)⁻¹) ^ d *
      ∫ t in halfCell d,
        g (fun i => -(1 / 2) + (((q i : ℕ) : ℝ) + 1 / 2) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * t i) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set c : Vec d := fun _ => -(1 / 2) + 1 / 2 * (N : ℝ)⁻¹ with hc
  set G : Vec d → ℝ := (halfCell d).indicator g with hG
  have hGi : Integrable G := hg.integrable_indicator measurableSet_halfCell
  have h1 : ∫ x, G (c + (N : ℝ)⁻¹ • x) = (N : ℝ) ^ d * ∫ y, G y := by
    rw [Measure.integral_comp_smul volume (fun y => G (c + y)) (N : ℝ)⁻¹,
      integral_add_left_eq_self G c, Module.finrank_fin_fun, inv_pow, inv_inv,
      abs_of_nonneg (by positivity), smul_eq_mul]
  have h2 : Integrable fun x => G (c + (N : ℝ)⁻¹ • x) :=
    (hGi.comp_add_left c).comp_smul (inv_ne_zero hN'.ne')
  have hpt : ∀ (x : Vec d), c + (N : ℝ)⁻¹ • x ∈ halfCell d ↔
      ∀ i, -(1 / 2) ≤ x i ∧ x i < N - 1 / 2 := by
    intro x
    simp only [halfCell, Set.mem_univ_pi, Set.mem_Ico, hc, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine forall_congr' fun i => ?_
    have h3 : -(1 / 2) + 1 / 2 * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * x i =
        -(1 / 2) + (x i + 1 / 2) / N := by ring
    rw [h3]
    have h4 : (x i + 1 / 2) / (N : ℝ) < 1 ↔ x i + 1 / 2 < N := div_lt_one hN'
    have h5 : 0 ≤ (x i + 1 / 2) / (N : ℝ) ↔ 0 ≤ x i + 1 / 2 := by
      rw [le_div_iff₀ hN', zero_mul]
    constructor
    · rintro ⟨ha, hb⟩
      have := h5.1 (by linarith)
      have := h4.1 (by linarith)
      constructor <;> linarith
    · rintro ⟨ha, hb⟩
      have := h5.2 (by linarith)
      have := h4.2 (by linarith)
      constructor <;> linarith
  set e : (Fin d → Fin N) → (Fin d → ℤ) := fun q i => ((q i : ℕ) : ℤ) with he
  have hinj : Function.Injective e := fun q q' h => by
    funext i
    have := congrFun h i
    exact Fin.ext (by simpa [he] using this)
  set I : Finset (Fin d → ℤ) := Finset.univ.image e with hI
  have h3 : ∀ y, (fun x => G (c + (N : ℝ)⁻¹ • x)) y ≠ 0 → cellIndex y ∈ I := by
    intro y hy
    have h4 := (hpt y).1 (Set.mem_of_indicator_ne_zero hy)
    have h5 : ∀ i, 0 ≤ cellIndex y i ∧ cellIndex y i < N := by
      intro i
      have h6 := (cellIndex_eq_iff y (cellIndex y)).1 rfl i (Set.mem_univ i)
      simp only [Pi.sub_apply, intVec, Set.mem_Ico] at h6
      have h7 := h4 i
      have h8 : (-1 : ℝ) < (cellIndex y i : ℝ) := by linarith [h6.2]
      have h9 : (cellIndex y i : ℝ) < (N : ℝ) := by linarith [h6.1]
      have h8' : (-1 : ℤ) < cellIndex y i := by exact_mod_cast h8
      have h9' : cellIndex y i < (N : ℤ) := by exact_mod_cast h9
      omega
    refine Finset.mem_image.2 ⟨fun i => ⟨(cellIndex y i).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · have := h5 i
      omega
    · funext i
      exact Int.toNat_of_nonneg (h5 i).1
  rw [integral_eq_sum_cells h2 I h3, Finset.sum_image hinj.injOn] at h1
  have h4 : ∫ y, G y = ∫ t in halfCell d, g t := integral_indicator measurableSet_halfCell
  rw [h4] at h1
  have h5 : ∀ q : Fin d → Fin N, ∫ t in halfCell d, G (c + (N : ℝ)⁻¹ • (intVec (e q) + t)) =
      ∫ t in halfCell d,
        g (fun i => -(1 / 2) + (((q i : ℕ) : ℝ) + 1 / 2) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * t i) := by
    intro q
    refine setIntegral_congr_fun measurableSet_halfCell fun t ht => ?_
    have h6 : c + (N : ℝ)⁻¹ • (intVec (e q) + t) =
        fun i => -(1 / 2) + (((q i : ℕ) : ℝ) + 1 / 2) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ * t i := by
      funext i
      simp only [hc, he, intVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
      ring
    have h7 : c + (N : ℝ)⁻¹ • (intVec (e q) + t) ∈ halfCell d := by
      rw [hpt]
      intro i
      have h8 := ht i (Set.mem_univ i)
      have h9 : (((q i : ℕ) : ℝ)) + 1 ≤ N := by exact_mod_cast (q i).2
      have h10 : (0 : ℝ) ≤ ((q i : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [he, intVec, Pi.add_apply, Int.cast_natCast]
      constructor <;> linarith [h8.1, h8.2]
    change (halfCell d).indicator g _ = _
    rw [Set.indicator_of_mem h7, h6]
  simp only [h5] at h1
  rw [← Finset.mul_sum, h1, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hN'.ne')]

/-- Fubini on the closed cell, with the coordinate `i` inside. -/
theorem setIntegral_closedCell_insert {k : ℕ} (i : Fin (k + 1)) {g : Vec (k + 1) → ℝ}
    (hg : Continuous g) :
    ∫ t in closedCell (k + 1), g t =
      ∫ s in closedCell k, ∫ u in Set.Icc (-(1 / 2) : ℝ) (1 / 2), g (i.insertNth u s) := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp' := hmp.symm _
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i with he
  have hsymm : ∀ p : ℝ × Vec k, e.symm p = i.insertNth p.1 p.2 := fun p => rfl
  have hpre : e.symm ⁻¹' closedCell (k + 1) =
      Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ closedCell k := by
    ext p
    simp only [Set.mem_preimage, hsymm, closedCell, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc,
      ← abs_le]
    rw [Fin.forall_iff_succAbove i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [← hmp'.setIntegral_preimage_emb e.symm.measurableEmbedding g, hpre, Measure.volume_eq_prod]
  have hcont : Continuous fun p : ℝ × Vec k => g (e.symm p) := by
    refine hg.comp ?_
    exact Continuous.finInsertNth i (A := fun _ => ℝ) continuous_fst continuous_snd
  have hint : IntegrableOn (fun p : ℝ × Vec k => g (e.symm p))
      (Set.Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ closedCell k) (volume.prod volume) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_closedCell)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  rw [← Measure.prod_restrict, integral_prod_symm _ hint]
  rfl

/-- The divergence theorem on one cell, for one direction. -/
theorem setIntegral_closedCell_fderiv {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (z : Vec d)
    (i : Fin d) :
    ∫ t in closedCell d, fderiv ℝ Ψ (z + t) (Pi.single i 1) =
      (∫ t in closedCell d, Ψ (z + Function.update t i (1 / 2))) -
        ∫ t in closedCell d, Ψ (z + Function.update t i (-(1 / 2))) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := i.pos; omega⟩
  have hc : Continuous fun t : Vec (k + 1) => fderiv ℝ Ψ (z + t) (Pi.single i 1) :=
    ((hΨ.continuous_fderiv one_ne_zero).comp (continuous_const.add continuous_id)).clm_apply
      continuous_const
  have hu : ∀ σ : ℝ, Continuous fun t : Vec (k + 1) => Ψ (z + Function.update t i σ) :=
    fun σ => hΨ.continuous.comp
      (continuous_const.add (continuous_id.update i continuous_const))
  have hupd : ∀ (u σ : ℝ) (s : Vec k),
      Function.update (i.insertNth (α := fun _ => ℝ) u s) i σ = i.insertNth σ s := by
    intro u σ s
    rw [Fin.update_insertNth]
  rw [setIntegral_closedCell_insert i hc, setIntegral_closedCell_insert i (hu _),
    setIntegral_closedCell_insert i (hu _), ← integral_sub]
  · refine setIntegral_congr_fun isCompact_closedCell.measurableSet fun s _ => ?_
    simp only [hupd]
    have hv : volume.real (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) = 1 := by
      norm_num [Measure.real]
    rw [setIntegral_const, setIntegral_const, hv, one_smul, one_smul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hins : ∀ u : ℝ, i.insertNth (α := fun _ => ℝ) u s =
        Function.update (i.insertNth (α := fun _ => ℝ) 0 s) i u := fun u => (hupd 0 u s).symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => Ψ (z + i.insertNth (α := fun _ => ℝ) u s)) (fun u _ => ?_) ?_
    · have h1 : HasDerivAt (fun u => z + i.insertNth (α := fun _ => ℝ) u s) (Pi.single i 1) u := by
        have h2 : (fun u => z + i.insertNth (α := fun _ => ℝ) u s) =
            fun u => z + Function.update (i.insertNth (α := fun _ => ℝ) 0 s) i u :=
          funext fun u => by rw [← hins]
        rw [h2]
        exact (hasDerivAt_update (i.insertNth (α := fun _ => ℝ) 0 s) i u).const_add z
      exact (hΨ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u h1
    · refine Continuous.intervalIntegrable (hc.comp ?_) _ _
      exact Continuous.finInsertNth i (A := fun _ => ℝ) continuous_id continuous_const
  all_goals
    refine ContinuousOn.integrableOn_compact isCompact_closedCell (Continuous.continuousOn ?_)
    have h : ∀ σ : ℝ, Continuous fun s : Vec k =>
        ∫ u in Set.Icc (-(1 / 2) : ℝ) (1 / 2),
          Ψ (z + Function.update (i.insertNth (α := fun _ => ℝ) u s) i σ) := by
      intro σ
      simp only [hupd, setIntegral_const]
      have h1 : Continuous fun s : Vec k => Ψ (z + i.insertNth (α := fun _ => ℝ) σ s) := by
        refine hΨ.continuous.comp (continuous_const.add ?_)
        exact Continuous.finInsertNth i (A := fun _ => ℝ) continuous_const continuous_id
      exact h1.const_smul (volume.real (Set.Icc (-(1 / 2) : ℝ) (1 / 2)))
    exact h _

/-! ## The terminals -/

/-- A terminal is a direction, a sign and a square. -/
def terminalEquiv (d n : ℕ) :
    Terminal d n ≃ Σ i : Fin d, Bool × ({j : Fin d // j ≠ i} → Fin (3 ^ n)) where
  toFun a := ⟨a.dir, a.positive, a.idx⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_terminal {M : Type*} [AddCommMonoid M] (F : Terminal d n → M) :
    ∑ a, F a = ∑ i : Fin d, ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n),
      (F ⟨i, true, s⟩ + F ⟨i, false, s⟩) := by
  rw [← (terminalEquiv d n).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

theorem sum_flatCurrent (w : Vec d) : ∑ a : Terminal d n, flatCurrent w a = 0 := by
  rw [sum_terminal]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun s _ => ?_
  simp [flatCurrent, Terminal.normal, Terminal.sign, vecDot, Pi.single_apply]

theorem flatCurrent_eq (w : Vec d) (a : Terminal d n) :
    flatCurrent w a = contactArea d n * (w a.dir * a.sign) := by
  simp [flatCurrent, Terminal.normal, vecDot, Pi.single_apply]

/-- The squares of the faces of one sign and one direction tile the face. -/
theorem sum_squares {Ψ : Vec d → ℝ} (hΨ : Continuous Ψ) (z : Vec d) (i : Fin d) (p : Bool) :
    ∑ s : {j : Fin d // j ≠ i} → Fin (3 ^ n), contactArea d n *
        ∫ t in closedCell d, Ψ (z + squarePoint ⟨i, p, s⟩ t) =
      ∫ t in closedCell d,
        Ψ (z + Function.update t i ((⟨i, p, fun _ => 0⟩ : Terminal d n).sign / 2)) := by
  set σ : ℝ := (⟨i, p, fun _ => 0⟩ : Terminal d n).sign / 2 with hσ
  set g : Vec d → ℝ := fun t => Ψ (z + Function.update t i σ) with hg
  have hgc : Continuous g :=
    hΨ.comp (continuous_const.add (continuous_id.update i continuous_const))
  have h := setIntegral_halfCell_eq_sum (N := 3 ^ n) (by positivity) (g := g)
    (integrableOn_halfCell hgc)
  have hmesh : (((3 ^ n : ℕ)) : ℝ)⁻¹ = mesh n := by simp [mesh]
  simp only [setIntegral_halfCell, hmesh] at h
  rw [h]
  have hpt : ∀ (q : Fin d → Fin (3 ^ n)) (t : Vec d),
      g (fun j => -(1 / 2) + (((q j : ℕ) : ℝ) + 1 / 2) * mesh n + mesh n * t j) =
        Ψ (z + squarePoint ⟨i, p, fun j => q j⟩ t) := by
    intro q t
    refine congrArg Ψ (congrArg (z + ·) (funext fun j => ?_))
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, squarePoint, Terminal.point, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, dite_true, mul_zero, add_zero, hσ, Terminal.sign]
    · simp only [Function.update_of_ne hj, squarePoint, Terminal.point, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, dite_eq_right hj]
  simp only [hpt]
  rw [← (Equiv.funSplitAt i (Fin (3 ^ n))).symm.sum_comp, Fintype.sum_prod_type]
  have hsplit : ∀ (a : Fin (3 ^ n)) (s : {j : Fin d // j ≠ i} → Fin (3 ^ n)),
      (fun j : {j : Fin d // j ≠ i} => (Equiv.funSplitAt i (Fin (3 ^ n))).symm (a, s) j) = s := by
    intro a s
    funext j
    simp [Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  simp only [hsplit]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ((3 ^ n : ℕ) : ℝ) * mesh n ^ d = contactArea d n := by
    have h2 : mesh n ^ d = mesh n * mesh n ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel i.pos]
    have h3 : ((3 ^ n : ℕ) : ℝ) * mesh n = 1 := by
      rw [← hmesh, mul_inv_cancel₀ (by positivity)]
    rw [h2, ← mul_assoc, h3, one_mul, contactArea]
  rw [← mul_assoc, h1]

theorem squarePoint_mem (a : Terminal d n) {t : Vec d} (ht : t ∈ closedCell d) :
    squarePoint a t ∈ closedCell d := by
  intro j
  have h2 : mesh n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h3 := mesh_pos n
  by_cases hj : j = a.dir
  · subst hj
    have h4 : squarePoint a t a.dir = a.point a.dir := by simp [squarePoint]
    rw [h4]
    exact a.point_mem _
  · have h4 : squarePoint a t j =
        -(1 / 2) + (((a.idx ⟨j, hj⟩ : ℕ) : ℝ) + 1 / 2 + t j) * mesh n := by
      simp only [squarePoint, Terminal.point, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Function.update_of_ne hj, dite_eq_right hj]
      ring
    have h5 : (((a.idx ⟨j, hj⟩ : ℕ) : ℝ)) + 1 ≤ ((3 : ℝ) ^ n) := by
      exact_mod_cast (a.idx ⟨j, hj⟩).2
    have h6 : (3 : ℝ) ^ n * mesh n = 1 := mul_inv_cancel₀ (by positivity)
    have h7 := abs_le.1 (ht j)
    have h8 : (0 : ℝ) ≤ ((a.idx ⟨j, hj⟩ : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [h4, abs_le]
    constructor
    · nlinarith [h7.1]
    · nlinarith [h7.2]

theorem faceFlux_smul (Ψ : Vec d → ℝ) (w : Vec d) (z : Fin d → ℤ) (a : Terminal d n) :
    faceFlux (fun y => Ψ y • w) z a =
      (w a.dir * a.sign) *
        (contactArea d n * ∫ t in closedCell d, Ψ (intVec z + squarePoint a t)) := by
  have h : ∀ t, vecDot (Ψ (intVec z + squarePoint a t) • w) a.normal =
      (w a.dir * a.sign) * Ψ (intVec z + squarePoint a t) := by
    intro t
    have h1 : vecDot (Ψ (intVec z + squarePoint a t) • w) a.normal =
        Ψ (intVec z + squarePoint a t) * w a.dir * a.sign := by
      simp [vecDot, Terminal.normal, Pi.single_apply]
    rw [h1]
    ring
  rw [faceFlux, integral_congr_ae (Filter.Eventually.of_forall h), integral_const_mul]
  ring

/-- The divergence theorem on one cell. -/
theorem sum_faceFlux {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ 1 Ψ) (w : Vec d) (z : Fin d → ℤ) :
    ∑ a : Terminal d n, faceFlux (fun y => Ψ y • w) z a =
      ∫ t in halfCell d, fderiv ℝ Ψ (intVec z + t) w := by
  have hw : w = ∑ i, w i • (Pi.single i 1 : Vec d) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h1 : ∫ t in halfCell d, fderiv ℝ Ψ (intVec z + t) w =
      ∑ i, w i * ∫ t in closedCell d, fderiv ℝ Ψ (intVec z + t) (Pi.single i 1) := by
    rw [setIntegral_halfCell]
    have h2 : ∀ t, fderiv ℝ Ψ (intVec z + t) w =
        ∑ i, w i * fderiv ℝ Ψ (intVec z + t) (Pi.single i 1) := by
      intro t
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall h2), integral_finsetSum]
    · simp only [integral_const_mul]
    · intro i _
      refine ContinuousOn.integrableOn_compact isCompact_closedCell (Continuous.continuousOn ?_)
      exact ((hΨ.continuous_fderiv one_ne_zero).comp
        (continuous_const.add continuous_id)).clm_apply continuous_const |>.const_mul _
  rw [h1, sum_terminal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [setIntegral_closedCell_fderiv hΨ]
  have ht := sum_squares (n := n) hΨ.continuous (intVec z) i true
  have hf := sum_squares (n := n) hΨ.continuous (intVec z) i false
  have hs1 : (⟨i, true, fun _ => 0⟩ : Terminal d n).sign / 2 = 1 / 2 := by
    simp [Terminal.sign]
  have hs2 : (⟨i, false, fun _ => 0⟩ : Terminal d n).sign / 2 = -(1 / 2) := by
    simp [Terminal.sign, neg_div]
  rw [hs1] at ht
  rw [hs2] at hf
  rw [← ht, ← hf, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h3 : ∀ p, (⟨i, p, s⟩ : Terminal d n).sign = if p then 1 else -1 := fun p => rfl
  simp only [faceFlux_smul, h3, ite_true, ite_false, Bool.false_eq_true]
  ring

/-- The fluxes of a function cancel on the common face of two cells. -/
theorem glueSum_faceFlux (Ψ : Vec d → ℝ) (w : Vec d) (x : Contact d n) :
    glueSum (fun z a => faceFlux (fun y => Ψ y • w) z a) x = 0 := by
  rw [W3.glueSum_eq]
  have hpt : ∀ t : Vec d, intVec (W3.nextCell x) + squarePoint (W3.negTerm x) t =
      intVec x.1 + squarePoint (W3.posTerm x) t := by
    intro t
    have h1 : intVec (W3.nextCell x) + (W3.negTerm x).point
        = intVec x.1 + (W3.posTerm x).point := by
      rw [← glue_point, ← glue_point, W3.glue_negTerm, W3.glue_posTerm]
    have h2 : squarePoint (W3.negTerm x) t =
        (W3.negTerm x).point + mesh n • Function.update t x.2.1 0 := rfl
    have h3 : squarePoint (W3.posTerm x) t =
        (W3.posTerm x).point + mesh n • Function.update t x.2.1 0 := rfl
    rw [h2, h3, ← add_assoc, h1, add_assoc]
  have h4 : (W3.negTerm x).sign = -1 := rfl
  have h5 : (W3.posTerm x).sign = 1 := rfl
  have h6 : (W3.negTerm x).dir = (W3.posTerm x).dir := rfl
  simp only [faceFlux_smul, hpt, h4, h5, h6]
  ring

/-! ## Sums over cells and over terminals -/

/-- A sum over the cells of `N` and their terminals is a sum over the terminals, if `w` vanishes at
every terminal where a cell outside `N` contributes. -/
theorem sum_glue_exchange (N : Finset (Fin d → ℤ)) (w : Contact d n → ℝ)
    (g : (Fin d → ℤ) → Terminal d n → ℝ)
    (h : ∀ z a, w (glue z a) ≠ 0 → g z a ≠ 0 → z ∈ N) :
    ∑ z ∈ N, ∑ a, w (glue z a) * g z a =
      ∑ x ∈ (N ×ˢ Finset.univ).image (fun p : (Fin d → ℤ) × Terminal d n => glue p.1 p.2),
        w x * glueSum g x := by
  classical
  rw [← Finset.sum_product' N Finset.univ fun z a => w (glue z a) * g z a,
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin d → ℤ) × Terminal d n => glue p.1 p.2)
      (t := (N ×ˢ Finset.univ).image fun p => glue p.1 p.2)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hw : w x = 0
  · rw [hw, zero_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2, hw, zero_mul]
  have h1 : glueSum g x = ∑ z ∈ N, ∑ a, if glue z a = x then g z a else 0 := by
    refine tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => ?_
    split_ifs with ha
    · by_contra hg
      exact hz (h z a (ha ▸ hw) hg)
    · rfl
  rw [h1, Finset.sum_filter,
    Finset.sum_product' N Finset.univ fun z a =>
      if glue z a = x then w (glue z a) * g z a else 0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [ha]
  · rw [mul_zero]

/-! ## The representation -/

/-- `∫ b ∂_w Ψ`, `b` the cell step function of `v`: the main term, the pairing of `v` with the flat
current of `Ψ(z_C) w`, and the error of replacing `Ψ` by its value at the center of the cell. -/
theorem integral_cellStep_mul_fderiv {Ψ : Vec d → ℝ} (hΨ : ContDiff ℝ 1 Ψ)
    (hs : HasCompactSupport Ψ) (v : Contact d n → ℝ) (w : Vec d) (N : Finset (Fin d → ℤ))
    (hN : cellsMeeting (tsupport Ψ) ⊆ N) :
    ∫ y, cellStep v y * fderiv ℝ Ψ y w =
      -((∑ z ∈ N, ∑ a, v (glue z a) * flatCurrent (Ψ (intVec z) • w) a) +
        ∑ z ∈ N, ∑ a, (v (glue z a) - areaMean (cellVolt v z)) *
          (faceFlux (fun y => Ψ y • w) z a - flatCurrent (Ψ (intVec z) • w) a)) := by
  set J : (Fin d → ℤ) → Terminal d n → ℝ := fun z a => faceFlux (fun y => Ψ y • w) z a with hJ
  have hzero : ∀ z ∉ (N : Set (Fin d → ℤ)), ∀ t ∈ closedCell d, intVec z + t ∉ tsupport Ψ :=
    fun z hz t ht h => hz (hN ⟨t, ht, h⟩)
  have hJ0 : ∀ z ∉ N, ∀ a, J z a = 0 := by
    intro z hz a
    simp only [hJ, faceFlux_smul]
    rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero, mul_zero]
    intro t ht
    exact image_eq_zero_of_notMem_tsupport (hzero z (by simpa using hz) _ (squarePoint_mem a ht))
  have hcell : ∀ z, ∫ t in halfCell d,
        cellStep v (intVec z + t) * fderiv ℝ Ψ (intVec z + t) w =
      areaMean (cellVolt v z) * ∑ a, J z a := by
    intro z
    simp only [hJ]
    rw [sum_faceFlux hΨ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_halfCell fun t ht => ?_
    simp only [cellStep, cellIndex_add ht]
  have hmeas : Measurable (cellStep (d := d) (n := n) v) := by
    have h1 : Measurable (cellIndex (d := d)) :=
      Measurable.of_eval fun i =>
        (show Measurable fun y : Vec d => y i + 1 / 2 from
          (measurable_pi_apply i).add_const _).floor
    exact (measurable_of_countable fun z => areaMean (cellVolt v z)).comp h1
  have hint : Integrable fun y => cellStep v y * fderiv ℝ Ψ y w := by
    have hc : Continuous fun y => fderiv ℝ Ψ y w :=
      (hΨ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport fun y => fderiv ℝ Ψ y w :=
      hs.fderiv_apply ℝ w
    obtain ⟨M, hM⟩ : ∃ M, ∀ y, fderiv ℝ Ψ y w ≠ 0 → |cellStep v y| ≤ M := by
      obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
      have hfin : (cellIndex '' tsupport Ψ).Finite := by
        have h1 : cellIndex '' tsupport Ψ ⊆ Set.pi Set.univ fun _ : Fin d =>
            Set.Icc ⌊-R + 1 / 2⌋ ⌊R + 1 / 2⌋ := by
          rintro z ⟨y, hy, rfl⟩ i _
          have h2 : |y i| ≤ R := by
            have h3 := mem_closedBall_zero_iff.1 (hR hy)
            exact (norm_le_pi_norm y i).trans h3
          have h4 := abs_le.1 h2
          exact ⟨Int.floor_mono (by linarith [h4.1]), Int.floor_mono (by linarith [h4.2])⟩
        exact (Set.Finite.pi fun _ => Set.finite_Icc _ _).subset h1
      obtain ⟨M, hM⟩ := (hfin.image fun z => |areaMean (cellVolt v z)|).bddAbove
      refine ⟨M, fun y hy => hM ⟨cellIndex y, ⟨y, ?_, rfl⟩, rfl⟩⟩
      refine tsupport_fderiv_apply_subset ℝ w (subset_tsupport _ ?_)
      exact hy
    have h1 : Integrable fun y => M * |fderiv ℝ Ψ y w| :=
      ((hc.integrable_of_hasCompactSupport hcs).abs).const_mul M
    refine h1.mono' (hmeas.mul hc.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h : fderiv ℝ Ψ y w = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hM y h) (abs_nonneg _)
  have hcells : ∀ y, cellStep v y * fderiv ℝ Ψ y w ≠ 0 → cellIndex y ∈ N := by
    intro y hy
    refine hN ⟨y - intVec (cellIndex y), ?_, ?_⟩
    · exact halfCell_subset_closedCell ((cellIndex_eq_iff y _).1 rfl)
    · rw [add_sub_cancel]
      refine tsupport_fderiv_apply_subset ℝ w (subset_tsupport _ ?_)
      exact right_ne_zero_of_mul hy
  have hcont : ∑ z ∈ N, ∑ a, v (glue z a) * J z a = 0 := by
    rw [sum_glue_exchange N v J]
    · exact Finset.sum_eq_zero fun x _ => by rw [hJ, glueSum_faceFlux, mul_zero]
    · intro z a _ h
      by_contra hz
      exact h (hJ0 z hz a)
  rw [integral_eq_sum_cells hint N hcells, Finset.sum_congr rfl fun z _ => hcell z]
  have h1 : ∀ z, areaMean (cellVolt v z) * ∑ a, J z a =
      (∑ a, v (glue z a) * J z a) -
        ((∑ a, v (glue z a) * flatCurrent (Ψ (intVec z) • w) a) +
          ∑ a, (v (glue z a) - areaMean (cellVolt v z)) *
            (J z a - flatCurrent (Ψ (intVec z) • w) a)) := by
    intro z
    have h2 : ∑ a : Terminal d n, areaMean (cellVolt v z) *
        flatCurrent (Ψ (intVec z) • w) a = 0 := by
      rw [← Finset.mul_sum, sum_flatCurrent, mul_zero]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← sub_zero
      (∑ a, areaMean (cellVolt v z) * J z a), ← h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_sub_distrib, hcont, zero_sub,
    Finset.sum_add_distrib]

end HDHC.CompactK10
