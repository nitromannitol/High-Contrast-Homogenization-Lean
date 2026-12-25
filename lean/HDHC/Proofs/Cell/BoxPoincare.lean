module

public import HDHC.Statements.Cell.BoxPoincare
public import HDHC.Statements.Cell.TraceExists
import HDHC.Proofs.Cell.BoxPoincare.Means
import HDHC.Proofs.Cell.BoxPoincare.Union

/-!
# (3.2): the Poincaré inequality with the coarse constant

Target: `HDHC.BoxPoincare.Stmt`, proved as `HDHC.BoxPoincare.proof_of` with the hypothesis
`TraceExists.Stmt` (packet C1). The box is a grid of at most `N` descendants of side `r`
(`BoxPoincare/Union.lean`). On each of them `BoxPoincare/Means.lean` compares `u` and its trace with
the mean of `u`; the means of neighbors differ by at most (3.1) allows. The neighbor identity is
obtained for smooth approximations of `u` and passed to the limit (`BoxPoincare/Cube.lean`), so no
traces on interior faces enter. The volume estimate uses the orthogonality of the means on the
thirds, the face estimate a convexity inequality with geometric weights.
-/

public section

open MeasureTheory

namespace HDHC

namespace BoxPoincare

variable {d : ℕ}

private theorem surface_integral_grid {c : Vec d} {r : ℝ} (hr : 0 < r) {n : Fin d → ℕ}
    (hn : ∀ i, 1 ≤ n i) {f : Vec d → ℝ} (hf : Integrable f (gridBox c r n).surface) :
    ∫ x, f x ∂(gridBox c r n).surface =
      ∑ i, ∑ s : Bool, ∑ j ∈ slabIdx n i s, ∫ x, f x ∂boxFace (gridCube c r j).toBox i s := by
  have h1 : ∀ i s, Integrable f (boxFace (gridBox c r n) i s) := fun i s =>
    hf.mono_measure (boxFace_le_surface _ i s)
  rw [surface_eq_sum_boxFace, integral_finsetSum_measure
    fun i _ => integrable_finsetSum_measure.2 fun s _ => h1 i s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure fun s _ => h1 i s]
  exact Finset.sum_congr rfl fun s _ => integral_boxFace_gridBox hr hn i s (h1 i s)

/-- The constant of (3.2). -/
private noncomputable def boxConst (d N : ℕ) (γ : ℝ) : ℝ :=
  let K : ℝ := ((1 - ratio γ) ^ 2)⁻¹
  let T : ℝ := 2 * d * (2 * K + N ^ 3)
  6 * N ^ 3 + (2 * N + 4 * d * N) * (3 * N ^ 3 + N * T) + 2 * T

/-- The estimate for the mean of one cube of the grid. -/
private theorem estimate (hT : TraceExists.Stmt) [NeZero d] (hd : 2 ≤ d) (D : Data d)
    (hγ0 : 0 ≤ D.γ) (hγ1 : D.γ < 1) (hρ : 0 ≤ D.ρ) (hH : 0 ≤ D.H) {k N : ℕ} (hN : 1 ≤ N)
    (hU : IsCellUnion (unitCell D.z) (mesh k) N D.O) {g : Vec d → ℝ} (hg : IsTrace D.O D.u g)
    {m : ℝ} (hm : m = volumeAverage D.O.toSet D.u.toFun ∨
      ∃ T ⊆ D.O.boundary, MeasurableSet T ∧ mesh k ^ (d - 1) / N ≤ D.O.surface.real T ∧
        m = (D.O.surface.real T)⁻¹ * ∫ y in T, g y ∂D.O.surface) :
    (∫ x in D.O.toSet, (D.u.toFun x - m) ^ 2) + mesh k * ∫ y, (g y - m) ^ 2 ∂D.O.surface ≤
      boxConst d N D.γ * (48 * d ^ 2 * 3 ^ d * (D.ρ * D.H * mesh k ^ (2 - D.γ))) *
        ∫ x in D.O.toSet, pairEnergy (D.a.field x) (D.u.grad x, D.j x) := by
  obtain ⟨n, hn, hO, hdesc, hcard⟩ := exists_grid_of_isCellUnion D.nondeg hU
  set r := mesh k with hr'
  have hr : 0 < r := mesh_pos k
  set c := D.O.lo with hc
  have hset : D.O.toSet = (gridBox c r n).toSet := congrArg Box.toSet hO
  have hsurf : D.O.surface = (gridBox c r n).surface := congrArg Box.surface hO
  have hp : ∀ j ∈ gridIdx n, D.IsPiece (gridCube c r j) := fun j hj =>
    ⟨hdesc j hj, hset ▸ gridCube_subset hr hj⟩
  have hsum : ∀ f : Vec d → ℝ, (∀ j ∈ gridIdx n, IntegrableOn f (gridCube c r j).toSet) →
      ∫ x in D.O.toSet, f x = ∑ j ∈ gridIdx n, ∫ x in (gridCube c r j).toSet, f x := by
    intro f hf
    rw [hset, restrict_gridBox hr n, integral_finsetSum_measure hf]
  have hE : (∫ x in D.O.toSet, pairEnergy (D.a.field x) (D.u.grad x, D.j x)) =
      ∑ j ∈ gridIdx n, D.energy (gridCube c r j) :=
    hsum _ fun j hj => (hp j hj).integrableOn_energy
  rw [hE]
  set E := ∑ j ∈ gridIdx n, D.energy (gridCube c r j) with hEdef
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun j hj => (hp j hj).energy_nonneg
  -- the grid
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcardR : ((gridIdx n).card : ℝ) ≤ N := by exact_mod_cast hcard
  have hnN : ∀ i, n i ≤ N := fun i => by
    refine le_trans ?_ hcard
    have h1 : (gridIdx n).card = ∏ i, n i := by
      simp [gridIdx, Fintype.card_piFinset]
    rw [h1]
    exact Finset.single_le_prod (fun j _ => hn j) (Finset.mem_univ i)
  set j0 : Fin d → ℕ := fun _ => 0 with hj0
  have hj0m : j0 ∈ gridIdx n := mem_gridIdx.2 fun i => hn i
  set mr := D.mean (gridCube c r j0) with hmr
  -- chain
  set δ := delta d D.γ D.ρ D.H r with hδ
  have hδ0 : 0 ≤ δ := delta_nonneg hr.le
  set Δ := 2 * d * N * δ * √E with hΔ
  have hjump : ∀ j ∈ gridIdx n, (D.mean (gridCube c r j) - mr) ^ 2 ≤ Δ ^ 2 := by
    intro j hj
    have h1 := abs_mean_grid_sub_le (D := D) hγ1.le hr (Real.sqrt_nonneg E) hp
      (fun j hj => Real.sqrt_le_sqrt (Finset.single_le_sum
        (f := fun j => D.energy (gridCube c r j)) (fun j hj => (hp j hj).energy_nonneg) hj))
      hj0m hj
    have h2 : ∑ i, ((n i : ℝ) - 1) ≤ d * N := by
      refine (Finset.sum_le_sum (g := fun _ => (N : ℝ)) fun i _ => ?_).trans (le_of_eq (by simp))
      have : (n i : ℝ) ≤ N := by exact_mod_cast hnN i
      linarith
    have h3 : |D.mean (gridCube c r j) - mr| ≤ Δ := by
      refine h1.trans ((mul_le_mul_of_nonneg_right h2
        (mul_nonneg hδ0 (by positivity))).trans (le_of_eq ?_))
      rw [hΔ]; ring
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rwa [sq_abs] at h4
  set Gv := gainVol d D.γ D.ρ D.H r with hGv
  have hGv0 : 0 ≤ Gv := gainVol_nonneg hr.le
  set X := Gv * E with hX
  have hX0 : 0 ≤ X := mul_nonneg hGv0 hE0
  have hΔX : r ^ d * Δ ^ 2 ≤ N ^ 2 / 4 * X := by
    have h1 : δ ≤ delta d D.γ D.ρ D.H (r / 3) := by
      rw [delta_third hr, ← hδ]
      refine le_mul_of_one_le_right hδ0 ((one_le_div (by norm_num)).2 ?_)
      have h2 : (1 : ℝ) ≤ √((3 : ℝ) ^ D.γ) :=
        Real.one_le_sqrt.2 (Real.one_le_rpow (by norm_num) hγ0)
      have h3 : (3 : ℝ) ≤ √((3 : ℝ) ^ d) := by
        refine Real.le_sqrt_of_sq_le ?_
        exact pow_le_pow_right₀ (by norm_num) hd
      calc (3 : ℝ) = 1 * 3 := (one_mul _).symm
        _ ≤ _ := mul_le_mul h2 h3 (by norm_num) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ0 h1 2)
      (show 0 ≤ 4 * (d : ℝ) ^ 2 * N ^ 2 * r ^ d * E by positivity)
    have h3 : r ^ d * Δ ^ 2 = 4 * (d : ℝ) ^ 2 * N ^ 2 * r ^ d * E * δ ^ 2 := by
      rw [hΔ, mul_pow _ (√E), Real.sq_sqrt hE0]; ring
    rw [h3]
    refine h2.trans (le_of_eq ?_)
    rw [hX, hGv]; unfold gainVol; ring
  have hN3 : (N : ℝ) ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN31 : (1 : ℝ) ≤ N ^ 3 := one_le_pow₀ hN1
  -- the volume
  set V := ∫ x in D.O.toSet, (D.u.toFun x - mr) ^ 2 with hV
  have huO : MemLp D.u.toFun 2 (volume.restrict D.O.toSet) := D.u.memL2
  have : IsFiniteMeasure (volume.restrict D.O.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact D.O.volume_ne_top.lt_top⟩
  have hVX : V ≤ 3 * N ^ 3 * X := by
    have h1 : V = ∑ j ∈ gridIdx n, ∫ x in (gridCube c r j).toSet, (D.u.toFun x - mr) ^ 2 :=
      hsum _ fun j hj => ((hp j hj).memLp_u.sub (memLp_const _)).integrable_sq
    have h2 : ∀ j ∈ gridIdx n, ∫ x in (gridCube c r j).toSet, (D.u.toFun x - mr) ^ 2 ≤
        2 * Gv * D.energy (gridCube c r j) + r ^ d * Δ ^ 2 := fun j hj => by
      rw [(hp j hj).variance mr]
      exact add_le_add ((hp j hj).integral_sq_sub_mean_le hγ1.le)
        (mul_le_mul_of_nonneg_left (hjump j hj) (pow_nonneg hr.le _))
    have h3 := h1.trans_le (Finset.sum_le_sum h2)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hEdef, Finset.sum_const, nsmul_eq_mul] at h3
    have h4 := mul_le_mul hcardR hΔX (by positivity) (Nat.cast_nonneg N)
    have h5 := mul_le_mul_of_nonneg_right hN31 hX0
    have h6 := mul_nonneg (show (0 : ℝ) ≤ N ^ 3 by positivity) hX0
    refine h3.trans ?_
    rw [mul_assoc 2, ← hX]
    linear_combination h4 + 2 * h5 + 3 / 4 * h6
  -- the boundary
  set K := ((1 - ratio D.γ) ^ 2)⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  set S := ∫ y, (g y - mr) ^ 2 ∂D.O.surface with hS
  have hgm : MemLp (fun y => g y - mr) 2 D.O.surface := hg.memL2.sub (memLp_const _)
  have hfaces : ∀ f : Vec d → ℝ, Integrable f D.O.surface → ∫ x, f x ∂D.O.surface =
      ∑ i, ∑ s : Bool, ∑ j ∈ slabIdx n i s, ∫ x, f x ∂boxFace (gridCube c r j).toBox i s := by
    intro f hf
    rw [hsurf] at hf ⊢
    exact surface_integral_grid hr hn hf
  have hslab : ∀ i s, ((slabIdx n i s).card : ℝ) ≤ N := fun i s =>
    le_trans (by exact_mod_cast Finset.card_le_card (slabIdx_subset hn i s)) hcardR
  have harea : ∀ i s (j : Fin d → ℕ),
      (boxFace (gridCube c r j).toBox i s).real Set.univ = r ^ (d - 1) := fun i s j =>
    boxFace_real_univ _ hr.le i s
  have hrpow : r ^ (d - 1) * r = r ^ d := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  set T : ℝ := 2 * d * (2 * K + N ^ 3) with hTdef
  have hT0 : 0 ≤ T := by positivity
  have hsumT : ∀ A : ℝ, ∑ _i : Fin d, ∑ _s : Bool, A = 2 * d * A := fun A => by
    simp [mul_comm, mul_left_comm]
  have hSX : r * S ≤ T * X := by
    have h1 : ∀ i s, ∀ j ∈ slabIdx n i s,
        ∫ y, (g y - mr) ^ 2 ∂boxFace (gridCube c r j).toBox i s ≤
          2 * K * (Gv / r) * D.energy (gridCube c r j) + 2 * (r ^ (d - 1) * Δ ^ 2) := by
      intro i s j hj
      have hjm := slabIdx_subset hn i s hj
      have hface : boxFace (gridCube c r j).toBox i s ≤ D.O.surface := by
        rw [hsurf]
        exact (boxFace_gridCube_le hr hn hj).trans (boxFace_le_surface _ i s)
      have h2 := (hp j hjm).integral_face_sq_sub_mean_le hT hγ0 hγ1 hg hface
      set mj := D.mean (gridCube c r j) with hmj
      have hint : Integrable (fun y => (g y - mj) ^ 2) (boxFace (gridCube c r j).toBox i s) :=
        ((hg.memL2.mono_measure hface).sub (memLp_const _)).integrable_sq
      have h3 : ∫ y, (g y - mr) ^ 2 ∂boxFace (gridCube c r j).toBox i s ≤
          ∫ y, (2 * (g y - mj) ^ 2 + 2 * (mj - mr) ^ 2)
            ∂boxFace (gridCube c r j).toBox i s := by
        refine integral_mono (hgm.mono_measure hface).integrable_sq
          ((hint.const_mul 2).add (integrable_const _)) fun y => ?_
        have := add_sq_le (a := g y - mj) (b := mj - mr)
        rw [sub_add_sub_cancel] at this
        linear_combination this
      rw [integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, harea] at h3
      have h4 := mul_le_mul_of_nonneg_left (hjump j hjm)
        (show 0 ≤ 2 * r ^ (d - 1) by have := pow_nonneg hr.le (d - 1); positivity)
      rw [← hmj] at h4
      rw [gridCube_side, ← hK, ← hGv] at h2
      linear_combination h3 + 2 * h2 + h4
    have h2 : ∀ i s, ∑ j ∈ slabIdx n i s,
        ∫ y, (g y - mr) ^ 2 ∂boxFace (gridCube c r j).toBox i s ≤ (2 * K + N ^ 3) * (X / r) := by
      intro i s
      refine (Finset.sum_le_sum (h1 i s)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have h3 : ∑ j ∈ slabIdx n i s, D.energy (gridCube c r j) ≤ E :=
        Finset.sum_le_sum_of_subset_of_nonneg (slabIdx_subset hn i s)
          fun j hj _ => (hp j hj).energy_nonneg
      have h4 := mul_le_mul_of_nonneg_left h3
        (show 0 ≤ 2 * K * (Gv / r) by have := div_nonneg hGv0 hr.le; positivity)
      have h5 : r ^ (d - 1) * Δ ^ 2 ≤ N ^ 2 / 4 * (X / r) := by
        rw [mul_div_assoc', le_div_iff₀ hr, mul_right_comm, hrpow]
        exact hΔX
      have h6 := mul_le_mul (hslab i s) (mul_le_mul_of_nonneg_left h5 zero_le_two)
        (by have := pow_nonneg hr.le (d - 1); positivity) (Nat.cast_nonneg N)
      have h7 := mul_nonneg (show (0 : ℝ) ≤ N ^ 3 by positivity) (div_nonneg hX0 hr.le)
      have h8 : 2 * K * (Gv / r) * E = 2 * K * (X / r) := by rw [hX]; ring
      linear_combination h4 + h6 + 1 / 2 * h7 + h8
    have h3 : S ≤ T * (X / r) := by
      rw [hS, hfaces _ hgm.integrable_sq]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => h2 i s).trans
        (le_of_eq ?_)
      rw [hsumT, hTdef]; ring
    have h4 := mul_le_mul_of_nonneg_left h3 hr.le
    have h5 : r * (T * (X / r)) = T * X := by field_simp
    rwa [h5] at h4
  have hS0 : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hV0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  -- the reference mean
  have hvol : (volume.restrict D.O.toSet).real Set.univ = (gridIdx n).card * r ^ d := by
    have h1 := hsum (fun _ => 1) fun j _ => integrableOn_const
      (by rw [← Cube.toBox_toSet]; exact (gridCube c r j).toBox.volume_ne_top)
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    rw [h1, Finset.sum_congr rfl fun j hj => (?_ :
      (volume.restrict (gridCube c r j).toSet).real Set.univ = r ^ d), Finset.sum_const,
      nsmul_eq_mul]
    rw [measureReal_restrict_apply_univ, volume_real_cube (by exact hr), gridCube_side]
  have hvol1 : r ^ d ≤ (volume.restrict D.O.toSet).real Set.univ := by
    rw [hvol]
    refine le_mul_of_one_le_left (pow_nonneg hr.le _) ?_
    exact_mod_cast Finset.card_pos.2 ⟨j0, hj0m⟩
  have hvol2 : (volume.restrict D.O.toSet).real Set.univ ≤ N * r ^ d := by
    rw [hvol]; exact mul_le_mul_of_nonneg_right hcardR (pow_nonneg hr.le _)
  set W := V + N * (r * S) with hW
  have hW0 : 0 ≤ W := by have := mul_nonneg hr.le hS0; positivity
  have hmW : r ^ d * (m - mr) ^ 2 ≤ W := by
    rcases hm with hm | ⟨Γ, -, -, harea', hm⟩
    · have hmean : (volume.restrict D.O.toSet).real Set.univ * m =
          ∫ x in D.O.toSet, D.u.toFun x := by
        have h1 : 0 < (volume.restrict D.O.toSet).real Set.univ :=
          (pow_pos hr d).trans_le hvol1
        have h2 : (volume D.O.toSet).toReal = (volume.restrict D.O.toSet).real Set.univ := by
          rw [measureReal_restrict_apply_univ, measureReal_def]
        rw [hm, volumeAverage, h2, ← mul_assoc, mul_inv_cancel₀ h1.ne', one_mul]
      have h1 := integral_sub_const_sq huO hmean mr
      rw [← hV] at h1
      have h2 := mul_le_mul_of_nonneg_right hvol1 (sq_nonneg (m - mr))
      have h3 : 0 ≤ ∫ x in D.O.toSet, (D.u.toFun x - m) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (mul_nonneg hr.le hS0)
      linarith
    · have hpos : 0 < D.O.surface.real Γ :=
        lt_of_lt_of_le (div_pos (pow_pos hr _) (by positivity)) harea'
      have h0 : (D.O.surface.restrict Γ).real Set.univ = D.O.surface.real Γ :=
        measureReal_restrict_apply_univ Γ
      have hmean : (D.O.surface.restrict Γ).real Set.univ * m =
          ∫ y in Γ, g y ∂D.O.surface := by
        rw [h0, hm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      have h1 := integral_sub_const_sq (hg.memL2.mono_measure Measure.restrict_le_self) hmean mr
      rw [h0] at h1
      have h2 : ∫ y in Γ, (g y - mr) ^ 2 ∂D.O.surface ≤ S :=
        setIntegral_le_integral hgm.integrable_sq (Filter.Eventually.of_forall fun _ =>
          sq_nonneg _)
      have h3 : 0 ≤ ∫ y in Γ, (g y - m) ^ 2 ∂D.O.surface := integral_nonneg fun _ => sq_nonneg _
      have h4 : r ^ (d - 1) * (m - mr) ^ 2 ≤ N * S := by
        have h5 : r ^ (d - 1) ≤ N * D.O.surface.real Γ := by
          rw [div_le_iff₀ (by positivity)] at harea'
          rwa [mul_comm]
        have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (m - mr))
        have h7 := mul_le_mul_of_nonneg_left (show D.O.surface.real Γ * (m - mr) ^ 2 ≤ S by
          linarith) (Nat.cast_nonneg (α := ℝ) N)
        linear_combination h6 + h7
      have h5 := mul_le_mul_of_nonneg_left h4 hr.le
      rw [← hrpow]
      linear_combination h5 + hV0
  -- conclusion
  have hA : ∫ x in D.O.toSet, (D.u.toFun x - m) ^ 2 ≤ 2 * V + 2 * (N * W) := by
    have hint : Integrable (fun x => (D.u.toFun x - mr) ^ 2) (volume.restrict D.O.toSet) :=
      (huO.sub (memLp_const _)).integrable_sq
    have h1 : ∫ x in D.O.toSet, (D.u.toFun x - m) ^ 2 ≤
        ∫ x in D.O.toSet, (2 * (D.u.toFun x - mr) ^ 2 + 2 * (mr - m) ^ 2) := by
      refine integral_mono (huO.sub (memLp_const _)).integrable_sq
        ((hint.const_mul 2).add (integrable_const _)) fun x => ?_
      have := add_sq_le (a := D.u.toFun x - mr) (b := mr - m)
      rw [sub_add_sub_cancel] at this
      linear_combination this
    rw [integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, ← hV] at h1
    have h2 := mul_le_mul_of_nonneg_right hvol2 (sq_nonneg (m - mr))
    have h3 := mul_le_mul_of_nonneg_left hmW (Nat.cast_nonneg (α := ℝ) N)
    have h4 : (mr - m) ^ 2 = (m - mr) ^ 2 := by ring
    rw [h4] at h1
    linear_combination h1 + 2 * h2 + 2 * h3
  have hB : r * ∫ y, (g y - m) ^ 2 ∂D.O.surface ≤ 2 * (r * S) + 4 * d * N * W := by
    have hint : Integrable (fun y => (g y - mr) ^ 2) D.O.surface := hgm.integrable_sq
    have h1 : ∫ y, (g y - m) ^ 2 ∂D.O.surface ≤
        ∫ y, (2 * (g y - mr) ^ 2 + 2 * (mr - m) ^ 2) ∂D.O.surface := by
      refine integral_mono (hg.memL2.sub (memLp_const _)).integrable_sq
        ((hint.const_mul 2).add (integrable_const _)) fun y => ?_
      have := add_sq_le (a := g y - mr) (b := mr - m)
      rw [sub_add_sub_cancel] at this
      linear_combination this
    rw [integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, smul_eq_mul, ← hS] at h1
    have hσ : D.O.surface.real Set.univ ≤ 2 * d * (N * r ^ (d - 1)) := by
      have h2 := hfaces (fun _ => 1) (integrable_const _)
      simp only [integral_const, smul_eq_mul, mul_one] at h2
      rw [h2]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (g := fun _ => N * r ^ (d - 1))
        fun s _ => ?_).trans (le_of_eq (hsumT _))
      rw [Finset.sum_congr rfl fun j _ => harea i s j, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hslab i s) (pow_nonneg hr.le _)
    have h2 := mul_le_mul_of_nonneg_right hσ (sq_nonneg (m - mr))
    have h3 := mul_le_mul_of_nonneg_left h1 hr.le
    have h4 : (mr - m) ^ 2 = (m - mr) ^ 2 := by ring
    rw [h4] at h3
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * r by linarith)
    have h6 := mul_le_mul_of_nonneg_left hmW (show (0 : ℝ) ≤ 4 * d * N by positivity)
    have h7 : 2 * r * (2 * d * (N * r ^ (d - 1)) * (m - mr) ^ 2) =
        4 * d * N * (r ^ d * (m - mr) ^ 2) := by rw [← hrpow]; ring
    linear_combination h3 + h5 + h6 + h7
  have hWX : W ≤ (3 * N ^ 3 + N * T) * X := by
    have h1 := mul_le_mul_of_nonneg_left hSX (Nat.cast_nonneg (α := ℝ) N)
    linear_combination hVX + h1
  have htot : (∫ x in D.O.toSet, (D.u.toFun x - m) ^ 2) +
      r * ∫ y, (g y - m) ^ 2 ∂D.O.surface ≤ boxConst d N D.γ * X := by
    have h1 := mul_le_mul_of_nonneg_left hWX (show (0 : ℝ) ≤ 2 * N + 4 * d * N by positivity)
    have h2 : boxConst d N D.γ =
        6 * N ^ 3 + (2 * N + 4 * d * N) * (3 * N ^ 3 + N * T) + 2 * T := rfl
    rw [h2]
    linear_combination hA + hB + 2 * hVX + 2 * hSX + h1
  refine htot.trans ?_
  have hC0 : 0 ≤ boxConst d N D.γ := by
    unfold boxConst; positivity
  have h1 := gainVol_le (d := d) hρ hH hγ1.le hr
  rw [← hGv] at h1
  rw [hX, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hE0) hC0

end BoxPoincare

open BoxPoincare in
/-- (3.2), from the existence of traces. -/
theorem BoxPoincare.proof_of (hT : TraceExists.Stmt) : BoxPoincare.Stmt := by
  intro d hd γ hγ0 hγ1 N hN
  have : NeZero d := ⟨by omega⟩
  refine ⟨max 1 (boxConst d N γ * (48 * d ^ 2 * 3 ^ d)), le_max_left _ _, ?_⟩
  intro ρ H hρ hH z a hB k O hO hU u g j hg hpair m hm
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have h := estimate hT hd ⟨γ, ρ, H, z, a, hB, O, hO, u, j, hpair⟩ hγ0 hγ1 hρ0 hH0 hN hU hg hm
  refine h.trans ?_
  have hE : 0 ≤ ∫ x in O.toSet, pairEnergy (a.field x) (u.grad x, j x) := by
    obtain ⟨n, -, hOg, -, -⟩ := exists_grid_of_isCellUnion hO hU
    have h1 : volume.restrict O.toSet =
        ∑ i ∈ gridIdx n, volume.restrict (gridCube O.lo (mesh k) i).toSet := by
      rw [← restrict_gridBox (mesh_pos k) n, ← hOg]
    rw [h1]
    refine integral_nonneg_of_ae ((ae_finsetSum_measure_iff.2 fun i _ => ?_))
    obtain ⟨lam, Lam, hell⟩ := a.exists_elliptic (gridCube O.lo (mesh k) i)
    exact hell.2.2.mono fun x hx => pairEnergy_nonneg hx _
  refine mul_le_mul_of_nonneg_right ?_ hE
  have h1 : 0 ≤ ρ * H * mesh k ^ (2 - γ) := by
    have := mesh_pos k
    positivity
  have h2 := mul_le_mul_of_nonneg_right
    (le_max_right 1 (boxConst d N γ * (48 * d ^ 2 * 3 ^ d))) h1
  linear_combination h2

end HDHC
