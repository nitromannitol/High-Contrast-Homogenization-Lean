module

public import HDHC.Proofs.CellFour.LayerVolume.Cutoff
public import HDHC.Proofs.Cell.BoxPoincare.Grid

/-!
# Averaging the layer weight over small cubes

`∫ θ_j f` is the sum of the pairing with the piecewise means of `θ_j` over the descendants of side
`r_{j+1} / 3` and of the pairings with the differences of the means over two consecutive sides.
Only the cubes inside `O_j` contribute.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
open HDHC.C6 (mesh_pos mesh_le_mesh mesh_succ mesh_eq_pow)

namespace HDHC.CellC.LayerVolume

noncomputable section

open Classical

variable {d : ℕ}

/-! ## The descendants of one side -/

/-- The descendants of side `3^{-k}` of the unit cell. -/
def cubes (d : ℕ) : ℕ → Finset (Cube d)
  | 0 => {unitCell 0}
  | k + 1 => (cubes d k ×ˢ (Finset.univ : Finset (Fin d → Fin 3))).image fun p => p.1.third p.2

theorem isDesc_of_mem_cubes : ∀ {k : ℕ} {D : Cube d}, D ∈ cubes d k →
    IsTriadicDescendant (unitCell 0) D
  | 0, D, h => by
    rw [Finset.mem_singleton.1 h]
    exact .refl
  | k + 1, D, h => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    exact (isDesc_of_mem_cubes (Finset.mem_product.1 hp).1).third _

theorem cubes_form : ∀ {k : ℕ} {D : Cube d}, D ∈ cubes d k → D.side = mesh k ∧
    ∃ n : Fin d → ℕ, ∀ i, n i < 3 ^ k ∧ D.center i = -(1 / 2) + ((n i : ℝ) + 1 / 2) * mesh k
  | 0, D, h => by
    rw [Finset.mem_singleton.1 h]
    refine ⟨by simp [unitCell, mesh], 0, fun i => ⟨by simp, ?_⟩⟩
    simp [unitCell, intVec, mesh]
  | k + 1, D, h => by
    obtain ⟨⟨Q, e⟩, hp, rfl⟩ := Finset.mem_image.1 h
    have hQ : Q ∈ cubes d k := (Finset.mem_product.1 hp).1
    obtain ⟨hs, n, hn⟩ := cubes_form hQ
    refine ⟨by rw [mesh_succ, ← hs]; rfl, fun i => 3 * n i + (e i : ℕ), fun i => ⟨?_, ?_⟩⟩
    · have h1 := (hn i).1
      have h2 := (e i).2
      show 3 * n i + (e i : ℕ) < 3 ^ (k + 1)
      rw [pow_succ]
      omega
    · simp only [Cube.third, hs, (hn i).2, mesh_succ]
      push_cast
      ring

theorem cube_side_pos {k : ℕ} {D : Cube d} (h : D ∈ cubes d k) : 0 < D.side := by
  rw [(cubes_form h).1]; exact mesh_pos k

theorem cube_subset_cell : ∀ {k : ℕ} {D : Cube d}, D ∈ cubes d k →
    D.toSet ⊆ (unitCell (0 : Fin d → ℤ)).toSet
  | 0, D, h => by rw [Finset.mem_singleton.1 h]
  | k + 1, D, h => by
    obtain ⟨⟨Q, e⟩, hp, rfl⟩ := Finset.mem_image.1 h
    have hQ : Q ∈ cubes d k := (Finset.mem_product.1 hp).1
    exact (BoxPoincare.third_subset (cube_side_pos hQ) e).trans (cube_subset_cell hQ)

theorem third_injective {k : ℕ} {Q Q' : Cube d} (hQ : Q ∈ cubes d k) (hQ' : Q' ∈ cubes d k)
    {e e' : Fin d → Fin 3} (h : Q.third e = Q'.third e') : Q = Q' ∧ e = e' := by
  obtain ⟨hs, n, hn⟩ := cubes_form hQ
  obtain ⟨hs', n', hn'⟩ := cubes_form hQ'
  have key : ∀ i, n i = n' i ∧ e i = e' i := by
    intro i
    have hc := congrArg (fun R : Cube d => R.center i) h
    simp only [Cube.third, hs, hs', (hn i).2, (hn' i).2] at hc
    have hm := mesh_pos k
    have h3 : ((3 * n i + (e i : ℕ) : ℕ) : ℝ) = ((3 * n' i + (e' i : ℕ) : ℕ) : ℝ) := by
      push_cast
      refine mul_right_cancel₀ hm.ne' ?_
      linear_combination 3 * hc
    have h4 : 3 * n i + (e i : ℕ) = 3 * n' i + (e' i : ℕ) := by exact_mod_cast h3
    have h5 := (e i).2
    have h6 := (e' i).2
    exact ⟨by omega, Fin.ext (by omega)⟩
  refine ⟨Cube.ext (funext fun i => ?_) (hs.trans hs'.symm), funext fun i => (key i).2⟩
  rw [(hn i).2, (hn' i).2, (key i).1]

theorem sum_cubes_succ (k : ℕ) (g : Cube d → ℝ) :
    ∑ D ∈ cubes d (k + 1), g D = ∑ Q ∈ cubes d k, ∑ e : Fin d → Fin 3, g (Q.third e) := by
  rw [cubes, Finset.sum_image, Finset.sum_product]
  rintro ⟨Q, e⟩ hp ⟨Q', e'⟩ hp' h
  have h' := third_injective (Finset.mem_product.1 hp).1 (Finset.mem_product.1 hp').1 h
  exact Prod.ext h'.1 h'.2

theorem integral_cubes {f : Vec d → ℝ}
    (hf : IntegrableOn f (unitCell (0 : Fin d → ℤ)).toSet) (k : ℕ) :
    ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, f x = ∑ D ∈ cubes d k, ∫ x in D.toSet, f x := by
  induction k with
  | zero => rw [cubes, Finset.sum_singleton]
  | succ k ih =>
    rw [ih, sum_cubes_succ]
    exact Finset.sum_congr rfl fun Q hQ =>
      BoxPoincare.setIntegral_thirds (cube_side_pos hQ) (hf.mono_set (cube_subset_cell hQ))

/-! ## The descendants inside `O_j` -/

/-- The descendants of side `3^{-k}` inside `O_j`. -/
def layerCubes (d a N j k : ℕ) : Finset (Cube d) :=
  (cubes d k).filter fun D => D.toSet ⊆ region d a N j

theorem mem_layerCubes {d a N j k : ℕ} {D : Cube d} (h : D ∈ layerCubes d a N j k) :
    IsTriadicDescendant (unitCell 0) D ∧ D.side = mesh k ∧
      D.toSet ⊆ boundaryLayer d (mesh (a * j - 1)) ∧ D.toSet ⊆ region d a N j :=
  have h' := Finset.mem_filter.1 h
  ⟨isDesc_of_mem_cubes h'.1, (cubes_form h'.1).1, h'.2.trans inter_subset_left, h'.2⟩

theorem sum_layerCubes_le (d a N j k : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (unitCell (0 : Fin d → ℤ)).toSet) (h0 : ∀ x, 0 ≤ f x) :
    ∑ D ∈ layerCubes d a N j k, ∫ x in D.toSet, f x ≤ ∫ x in region d a N j, f x := by
  have hR := measurableSet_region d a N j
  have hfR : IntegrableOn ((region d a N j).indicator f) (unitCell (0 : Fin d → ℤ)).toSet :=
    hf.indicator hR
  have e : ∫ x in region d a N j, f x =
      ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, (region d a N j).indicator f x := by
    rw [setIntegral_indicator hR, inter_eq_self_of_subset_right (region_subset d a N j)]
  rw [e, integral_cubes hfR k, layerCubes, Finset.sum_filter]
  refine Finset.sum_le_sum fun D _ => ?_
  split_ifs with h
  · rw [setIntegral_indicator hR, inter_eq_self_of_subset_left h]
  · exact integral_nonneg fun x => indicator_nonneg (fun y _ => h0 y) x

/-! ## Means over cubes -/

theorem abs_volumeAverage_sub_le {D : Cube d} (hD : 0 < D.side) {g : Vec d → ℝ}
    (hg : IntegrableOn g D.toSet) {c M : ℝ} (h : ∀ x ∈ D.toSet, |g x - c| ≤ M) :
    |volumeAverage D.toSet g - c| ≤ M := by
  have hV := D.volume_toReal_pos hD
  have hfin : volume D.toSet < ⊤ := D.volume_ne_top.lt_top
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => g x - c) hfin
    fun x hx => (Real.norm_eq_abs _).trans_le (h x hx)
  rw [integral_sub hg (integrableOn_const hfin.ne), setIntegral_const, smul_eq_mul,
    Real.norm_eq_abs, measureReal_def] at h1
  have e : volumeAverage D.toSet g - c = (volume D.toSet).toReal⁻¹ *
      ((∫ x in D.toSet, g x) - (volume D.toSet).toReal * c) := by
    rw [volumeAverage, mul_sub, inv_mul_cancel_left₀ hV.ne']
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hV), inv_mul_le_iff₀ hV, mul_comm _ M]
  exact h1

theorem norm_sub_le_side {D : Cube d} (hD : 0 < D.side) {x y : Vec d} (hx : x ∈ D.toSet)
    (hy : y ∈ D.toSet) : ‖x - y‖ ≤ D.side := by
  refine (pi_norm_le_iff_of_nonneg hD.le).2 fun i => ?_
  have h1 := hx i
  have h2 := hy i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A cube of side at most `r_{j+1} / 3` that meets the support of `θ_j` is inside `O_j`. -/
theorem cube_subset_region {a N j k : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (hk : a * (j + 1) + 1 ≤ k)
    {D : Cube d} (hD : D ∈ cubes d k) {x : Vec d} (hx : x ∈ D.toSet)
    (hθ : layerWeight a N j x ≠ 0) : D.toSet ⊆ region d a N j := by
  intro y hy
  have hcell := cube_subset_cell hD hy
  have hside : D.side ≤ mesh (a * (j + 1)) / 3 := by
    rw [(cubes_form hD).1, ← mesh_succ]
    exact mesh_le_mesh hk
  have hxy : ∀ i, |(|x i| - |y i|)| ≤ mesh (a * (j + 1)) / 3 := fun i => by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have h1 := norm_le_pi_norm (x - y) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans ((norm_sub_le_side (cube_side_pos hD) hx hy).trans hside)
  refine ⟨⟨hcell, ?_⟩, fun hj i => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨⟨0, hd⟩, ?_⟩
      have e : mesh (a * 0 - 1) = 1 := by simp [mesh]
      rw [e]
      linarith [abs_nonneg (y ⟨0, hd⟩)]
    · obtain ⟨i, hi⟩ := weight_support_outer ha hθ hj
      refine ⟨i, ?_⟩
      have haj : 1 ≤ a * j := Nat.mul_le_mul ha hj
      have e : mesh (a * j - 1) = 3 * mesh (a * j) := by
        have h := mesh_succ (a * j - 1)
        rw [Nat.sub_add_cancel haj] at h
        linarith
      have h1 : mesh (a * (j + 1)) ≤ mesh (a * j) :=
        mesh_le_mesh (Nat.mul_le_mul_left a (by omega))
      have h2 := (abs_le.1 (hxy i)).2
      have h3 := mesh_pos (a * j)
      rw [e]
      linarith
  · have h1 := weight_support_inner hθ hj i
    have h2 := (abs_le.1 (hxy i)).1
    linarith

/-! ## The telescoping sum -/

theorem abs_integral_weight_le (d a : ℕ) (hd : 1 ≤ d) (ha : 1 ≤ a) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (N j : ℕ) (f : Vec d → ℝ), IntegrableOn f (unitCell (0 : Fin d → ℤ)).toSet → ∀ T : ℝ,
      (∀ K : ℕ, (∑ D ∈ layerCubes d a N j (a * (j + 1) + 1), |∫ x in D.toSet, f x|) +
        ∑ n ∈ Finset.range K, c * mesh (a * (j + 1) + 1 + n) / mesh (a * j) *
          ∑ D ∈ layerCubes d a N j (a * (j + 1) + 1 + n + 1), |∫ x in D.toSet, f x| ≤ T) →
      |∫ x in (unitCell (0 : Fin d → ℤ)).toSet, layerWeight a N j x * f x| ≤ T := by
  obtain ⟨c, hc, hlip⟩ := weight_lipschitz d
  have hma := mesh_pos a
  refine ⟨c / mesh a, ?_, fun N j f hf T hT => ?_⟩
  · rw [le_div_iff₀ hma, one_mul]
    exact (HDHC.C6.mesh_le_one a).trans hc
  set θ : Vec d → ℝ := layerWeight a N j with hθ
  set L : ℝ := c / mesh (a * (j + 1)) with hL
  have hL0 : 0 ≤ L := div_nonneg (by linarith) (mesh_pos _).le
  have hθc : Continuous θ := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL0]
    exact hlip a N j x y
  have hθ1 : ∀ x, ‖θ x‖ ≤ 1 := fun x => abs_weight_le a N j x
  have hθD : ∀ D : Cube d, IntegrableOn θ D.toSet := fun D =>
    Measure.integrableOn_of_bounded D.volume_ne_top hθc.aestronglyMeasurable
      (ae_of_all _ hθ1)
  have hθf : IntegrableOn (fun x => θ x * f x) (unitCell (0 : Fin d → ℤ)).toSet :=
    hf.bdd_mul hθc.aestronglyMeasurable (ae_of_all _ hθ1)
  set m : Cube d → ℝ := fun D => volumeAverage D.toSet θ with hm
  have hosc : ∀ D : Cube d, 0 < D.side → ∀ x ∈ D.toSet, ∀ y ∈ D.toSet,
      |θ x - θ y| ≤ L * D.side := fun D hD x hx y hy =>
    (hlip a N j x y).trans (mul_le_mul_of_nonneg_left (norm_sub_le_side hD hx hy) hL0)
  have hmx : ∀ D : Cube d, 0 < D.side → ∀ x ∈ D.toSet, |θ x - m D| ≤ L * D.side :=
    fun D hD x hx => by
      rw [abs_sub_comm]
      exact abs_volumeAverage_sub_le hD (hθD D) fun y hy => hosc D hD y hy x hx
  have hm1 : ∀ D : Cube d, 0 < D.side → |m D| ≤ 1 := fun D hD => by
    have h := abs_volumeAverage_sub_le hD (hθD D) (c := 0) (M := 1) fun x _ => by
      rw [sub_zero]; exact hθ1 x
    rwa [sub_zero] at h
  have hm0 : ∀ D : Cube d, (∀ x ∈ D.toSet, θ x = 0) → m D = 0 := fun D h => by
    simp only [hm, volumeAverage]
    rw [setIntegral_eq_zero_of_forall_eq_zero h, mul_zero]
  set k₀ := a * (j + 1) + 1 with hk₀
  set S : ℕ → ℝ := fun k => ∑ D ∈ cubes d k, m D * ∫ x in D.toSet, f x with hS
  -- the remainder
  have hrem : ∀ k, |(∫ x in (unitCell (0 : Fin d → ℤ)).toSet, θ x * f x) - S k| ≤
      L * mesh k * ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, |f x| := by
    intro k
    have hfa : IntegrableOn (fun x => |f x|) (unitCell (0 : Fin d → ℤ)).toSet := hf.abs
    rw [integral_cubes hθf k, integral_cubes hfa k, Finset.mul_sum]
    simp only [hS]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD => ?_)
    have hfD : IntegrableOn f D.toSet := hf.mono_set (cube_subset_cell hD)
    have hθfD : IntegrableOn (fun x => θ x * f x) D.toSet := hθf.mono_set (cube_subset_cell hD)
    rw [← integral_const_mul, ← integral_sub hθfD (hfD.const_mul _), ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hfD.abs.const_mul _) ?_
    refine ae_restrict_of_forall_mem (Cube.measurableSet D) fun x hx => ?_
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← (cubes_form hD).1]
    exact hmx D (cube_side_pos hD) x hx
  -- the first term
  have hfirst : |S k₀| ≤ ∑ D ∈ layerCubes d a N j k₀, |∫ x in D.toSet, f x| := by
    rw [layerCubes, Finset.sum_filter]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD => ?_)
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hm1 D (cube_side_pos hD))
    · have h0 : m D = 0 := hm0 D fun x hx => by
        by_contra hne
        exact h (cube_subset_region hd ha le_rfl hD hx hne)
      rw [h0, zero_mul, abs_zero]
  -- one step
  have hstep : ∀ k, k₀ ≤ k → |S (k + 1) - S k| ≤
      L * mesh k * ∑ D ∈ layerCubes d a N j (k + 1), |∫ x in D.toSet, f x| := by
    intro k hk
    have e : S k = ∑ Q ∈ cubes d k, ∑ e : Fin d → Fin 3,
        m Q * ∫ x in (Q.third e).toSet, f x := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [← Finset.mul_sum, ← BoxPoincare.setIntegral_thirds (cube_side_pos hQ)
        (hf.mono_set (cube_subset_cell hQ))]
    rw [e]
    simp only [hS]
    rw [sum_cubes_succ, layerCubes, Finset.sum_filter, sum_cubes_succ, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Q hQ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    have hQs := cube_side_pos hQ
    have hsub := BoxPoincare.third_subset hQs e
    have h3 : 0 < (Q.third e).side := div_pos hQs (by norm_num)
    rw [← sub_mul, abs_mul]
    split_ifs with h
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [← (cubes_form hQ).1]
      exact abs_volumeAverage_sub_le h3 (hθD _) fun x hx => hmx Q hQs x (hsub hx)
    · have h0 : ∀ x ∈ Q.toSet, θ x = 0 := fun x hx => by
        by_contra hne
        exact h (hsub.trans (cube_subset_region hd ha hk hQ hx hne))
      rw [hm0 Q h0, hm0 _ fun x hx => h0 x (hsub hx)]
      simp
  -- the sum of the steps and the limit
  have hbound : ∀ K, |∫ x in (unitCell (0 : Fin d → ℤ)).toSet, θ x * f x| ≤
      T + L * mesh (k₀ + K) * ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, |f x| := by
    intro K
    have htel : S (k₀ + K) = S k₀ + ∑ n ∈ Finset.range K, (S (k₀ + n + 1) - S (k₀ + n)) := by
      have h := Finset.sum_range_sub (fun n => S (k₀ + n)) K
      simp only [← add_assoc, add_zero] at h
      rw [h]; ring
    have h1 : |S (k₀ + K)| ≤ T := by
      rw [htel]
      refine (abs_add_le _ _).trans ((add_le_add hfirst
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_))).trans (hT K))
      refine (hstep (k₀ + n) (Nat.le_add_right _ _)).trans (le_of_eq ?_)
      have e : mesh (a * (j + 1)) = mesh (a * j) * mesh a := by
        rw [Nat.mul_add_one, mesh, mesh, mesh, pow_add, mul_inv]
      have haj := (mesh_pos (a * j)).ne'
      rw [hL, e]
      field_simp
    have h2 := hrem (k₀ + K)
    have h3 := abs_sub_abs_le_abs_sub
      (∫ x in (unitCell (0 : Fin d → ℤ)).toSet, θ x * f x) (S (k₀ + K))
    linarith
  have hlim : Tendsto (fun K => T + L * mesh (k₀ + K) *
      ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, |f x|) atTop (𝓝 T) := by
    have h : Tendsto (fun K => mesh (k₀ + K)) atTop (𝓝 0) := by
      have h' := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
      refine (h'.comp (tendsto_add_atTop_nat k₀)).congr fun K => ?_
      rw [Function.comp_apply, mesh_eq_pow, add_comm]
    simpa using tendsto_const_nhds.add ((h.const_mul L).mul_const
      (∫ x in (unitCell (0 : Fin d → ℤ)).toSet, |f x|))
  exact ge_of_tendsto' hlim hbound

end

end HDHC.CellC.LayerVolume
