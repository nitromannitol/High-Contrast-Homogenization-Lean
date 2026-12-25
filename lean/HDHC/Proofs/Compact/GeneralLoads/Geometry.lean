module

public import HDHC.Proofs.Compact.GeneralLoads.Partition
public import HDHC.Proofs.Compact.GeneralLoads.Decay
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Cells and patches

Helper of `GeneralLoads.Stmt`: the points of a patch, the finiteness of the set of cells of a patch,
and the bound `C Γ^d` for the number of patches whose region contains a given cell.
-/

@[expose] public section

open Matrix MeasureTheory

namespace HDHC.LoadK6

variable {d : ℕ}

/-- `L⁻¹ (y - x_k)`, the coordinates of the patch `k`. -/
noncomputable def patchCoord (L : Mat d) (k : Fin d → ℤ) (y : Vec d) : Vec d :=
  L⁻¹ *ᵥ (y - patchCenter L k)

theorem add_mulVec_patchCoord {L : Mat d} (hL : L.PosDef) (k : Fin d → ℤ) (y : Vec d) :
    patchCenter L k + L *ᵥ patchCoord L k y = y := by
  rw [patchCoord, mulVec_mulVec, mul_nonsing_inv _ hL.det_pos.ne'.isUnit, one_mulVec,
    add_sub_cancel]

theorem patchCoord_add_mulVec {L : Mat d} (hL : L.PosDef) (k : Fin d → ℤ) (ξ : Vec d) :
    patchCoord L k (patchCenter L k + L *ᵥ ξ) = ξ := by
  rw [patchCoord, add_sub_cancel_left, mulVec_mulVec, nonsing_inv_mul _ hL.det_pos.ne'.isUnit,
    one_mulVec]

theorem patchCoord_eq_sub {L : Mat d} (hL : L.PosDef) (k : Fin d → ℤ) (y : Vec d) :
    patchCoord L k y = L⁻¹ *ᵥ y - patchMesh d • intVec k := by
  rw [patchCoord, mulVec_sub, patchCenter, mulVec_smul, mulVec_mulVec,
    nonsing_inv_mul _ hL.det_pos.ne'.isUnit, one_mulVec]

theorem continuous_patchCoord (L : Mat d) (k : Fin d → ℤ) : Continuous (patchCoord L k) :=
  (continuous_const.matrix_mulVec (continuous_id.sub continuous_const))

theorem mem_ellipsoid_iff {L : Mat d} (hL : L.PosDef) (k : Fin d → ℤ) (y : Vec d) :
    y ∈ ellipsoid (patchCenter L k) L ↔ vecNormSq (patchCoord L k y) < 1 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [patchCoord_add_mulVec hL]
  · exact fun h => ⟨_, h, (add_mulVec_patchCoord hL k y).symm⟩

theorem zero_mem_closedCell (d : ℕ) : (0 : Vec d) ∈ closedCell d := fun i => by
  rw [Pi.zero_apply, abs_zero]
  norm_num

/-- A cell whose center is in the ellipsoid of the patch belongs to the region of the patch. -/
theorem mem_patchCells_of_coord {L : Mat d} (hL : L.PosDef) {Γ : ℝ} (hΓ : 1 ≤ Γ)
    {k z : Fin d → ℤ} (h : vecNormSq (patchCoord L k (intVec z)) < 1) : z ∈ patchCells L Γ k := by
  have hΓ0 : (0 : ℝ) < Γ := lt_of_lt_of_le one_pos hΓ
  refine ⟨0, zero_mem_closedCell d, Γ⁻¹ • patchCoord L k (intVec z), ?_, ?_⟩
  · have e : vecNormSq (Γ⁻¹ • patchCoord L k (intVec z)) =
        (Γ⁻¹) ^ 2 * vecNormSq (patchCoord L k (intVec z)) := by
      rw [← norm_toLp_sq, ← norm_toLp_sq, WithLp.toLp_smul, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    rw [e]
    have h1 : (Γ⁻¹) ^ 2 ≤ 1 :=
      pow_le_one₀ (inv_nonneg.2 hΓ0.le) (inv_le_one_of_one_le₀ hΓ)
    exact (mul_le_of_le_one_left (vecNormSq_nonneg _) h1).trans_lt h
  · rw [add_zero, smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hΓ0.ne', one_smul,
      add_mulVec_patchCoord hL]

/-- A cell that meets the region of a patch is close to the center in the coordinates `L⁻¹`. -/
private theorem norm_sub_le_of_mem_patchCells {L : Mat d} (hL : L.PosDef)
    (h1 : HasRadiusGE L 1) {Γ : ℝ} (hΓ : 1 ≤ Γ) {k z : Fin d → ℤ} (h : z ∈ patchCells L Γ k) :
    ‖patchMesh d • intVec k - L⁻¹ *ᵥ intVec z‖ ≤ (1 + d) * Γ := by
  obtain ⟨y, hy, w, hw, he⟩ := h
  have hΓ0 : (0 : ℝ) ≤ Γ := zero_le_one.trans hΓ
  have e : patchMesh d • intVec k - L⁻¹ *ᵥ intVec z = L⁻¹ *ᵥ y - Γ • w := by
    have h2 := congrArg (fun v => patchCoord L k v) he
    have e1 : patchCoord L k (patchCenter L k + (Γ • L) *ᵥ w) = Γ • w := by
      rw [smul_mulVec, ← mulVec_smul, patchCoord_add_mulVec hL]
    rw [e1, patchCoord_eq_sub hL, mulVec_add] at h2
    rw [← h2]
    abel
  have hn : ∀ v : Vec d, ‖WithLp.toLp 2 (L⁻¹ *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
    intro v
    have h3 := h1 (L⁻¹ *ᵥ v)
    rw [one_pow, one_mul, mulVec_mulVec, mul_nonsing_inv _ hL.det_pos.ne'.isUnit,
      one_mulVec, ← norm_toLp_sq, ← norm_toLp_sq] at h3
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3
  have hyn : ‖WithLp.toLp 2 y‖ ≤ d := by
    have h4 : vecNormSq y ≤ (d : ℝ) ^ 2 := by
      have h5 : ∀ i, y i * y i ≤ 1 := by
        intro i
        have := hy i
        rw [abs_le] at this
        nlinarith
      have h6 : vecNormSq y ≤ d := by
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h5 i
        simpa [vecNormSq, vecDot] using this
      have h7 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow two_ne_zero d
      linarith
    rw [← norm_toLp_sq] at h4
    exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg _) h4
  have hwn : ‖WithLp.toLp 2 w‖ ≤ 1 := by
    rw [← norm_toLp_sq] at hw
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rw [one_pow]; exact hw.le)
  have h8 : ‖WithLp.toLp 2 (L⁻¹ *ᵥ y - Γ • w)‖ ≤ d + Γ := by
    rw [WithLp.toLp_sub, WithLp.toLp_smul]
    refine (norm_sub_le _ _).trans (add_le_add ((hn y).trans hyn) ?_)
    rw [norm_smul, Real.norm_of_nonneg hΓ0]
    exact mul_le_of_le_one_right hΓ0 hwn
  rw [e]
  have h9 : ‖L⁻¹ *ᵥ y - Γ • w‖ ≤ ‖WithLp.toLp 2 (L⁻¹ *ᵥ y - Γ • w)‖ := by
    have := sq_norm_le_vecNormSq (L⁻¹ *ᵥ y - Γ • w)
    rw [← norm_toLp_sq] at this
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) this
  refine (h9.trans h8).trans ?_
  have h10 : (d : ℝ) ≤ d * Γ := le_mul_of_one_le_right (Nat.cast_nonneg _) hΓ
  nlinarith

/-- The number of patches that reach one cell is at most `(K Γ)^d`. -/
theorem exists_patches_bound (hd : 1 ≤ d) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ (L : Mat d), L.PosDef → HasRadiusGE L 1 → ∀ Γ : ℝ, 1 ≤ Γ → ∀ z : Fin d → ℤ,
      ∃ F : Finset (Fin d → ℤ), (F.card : ℝ) ≤ (K * Γ) ^ d ∧ ∀ k, z ∈ patchCells L Γ k → k ∈ F := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hϱ : 0 < patchMesh d := by
    unfold patchMesh
    positivity
  set A : ℝ := (1 + d) / patchMesh d with hA
  have hA0 : 0 ≤ A := div_nonneg (by positivity) hϱ.le
  refine ⟨2 * A + 1, by linarith, fun L hL h1 Γ hΓ z => ?_⟩
  set a : Vec d := (patchMesh d)⁻¹ • (L⁻¹ *ᵥ intVec z) with ha
  refine ⟨Fintype.piFinset fun i => Finset.Icc ⌈a i - A * Γ⌉ ⌊a i + A * Γ⌋, ?_, fun k hk => ?_⟩
  · have hcard : ∀ i, ((Finset.Icc ⌈a i - A * Γ⌉ ⌊a i + A * Γ⌋).card : ℝ) ≤ (2 * A + 1) * Γ := by
      intro i
      have h2 : (0 : ℝ) ≤ A * Γ := mul_nonneg hA0 (zero_le_one.trans hΓ)
      rw [Int.card_Icc]
      have h3 : ((⌊a i + A * Γ⌋ + 1 - ⌈a i - A * Γ⌉ : ℤ) : ℝ) ≤ 2 * (A * Γ) + 1 := by
        push_cast
        have h4 := Int.floor_le (a i + A * Γ)
        have h5 := Int.le_ceil (a i - A * Γ)
        linarith
      have h6 : (((⌊a i + A * Γ⌋ + 1 - ⌈a i - A * Γ⌉).toNat : ℕ) : ℝ) ≤ 2 * (A * Γ) + 1 := by
        have h7 : (((⌊a i + A * Γ⌋ + 1 - ⌈a i - A * Γ⌉).toNat : ℕ) : ℤ) =
            max (⌊a i + A * Γ⌋ + 1 - ⌈a i - A * Γ⌉) 0 := Int.toNat_eq_max _
        have h8 : (((⌊a i + A * Γ⌋ + 1 - ⌈a i - A * Γ⌉).toNat : ℕ) : ℝ) =
            max ((⌊a i + A * Γ⌋ + 1 - ⌈a i - A * Γ⌉ : ℤ) : ℝ) 0 := by
          exact_mod_cast h7
        rw [h8]
        exact max_le h3 (by linarith)
      nlinarith
    rw [Fintype.card_piFinset, Nat.cast_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hcard i).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have h2 := norm_sub_le_of_mem_patchCells hL h1 hΓ hk
    refine Fintype.mem_piFinset.2 fun i => ?_
    have h3 := (norm_le_pi_norm _ i).trans h2
    rw [Real.norm_eq_abs] at h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intVec] at h3
    have h4 : |(k i : ℝ) - a i| ≤ A * Γ := by
      have e : (k i : ℝ) - a i =
          (patchMesh d * k i - (L⁻¹ *ᵥ intVec z) i) / patchMesh d := by
        rw [ha, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e, abs_div, abs_of_pos hϱ, div_le_iff₀ hϱ, hA]
      refine h3.trans (le_of_eq ?_)
      field_simp
    rw [abs_le] at h4
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩

/-- The region of a patch is finite. -/
theorem finite_patchCells (L : Mat d) (Γ : ℝ) (k : Fin d → ℤ) : (patchCells L Γ k).Finite := by
  have hb : ∃ R : ℝ, ∀ w : Vec d, vecNormSq w < 1 → ‖patchCenter L k + (Γ • L) *ᵥ w‖ ≤ R := by
    have hc : Continuous fun w : Vec d => patchCenter L k + (Γ • L) *ᵥ w :=
      continuous_const.add (continuous_const.matrix_mulVec continuous_id)
    obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨R, fun w hw => hR w (mem_closedBall_zero_iff.2 ?_)⟩
    have h1 := (sq_norm_le_vecNormSq w).trans hw.le
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1
  obtain ⟨R, hR⟩ := hb
  refine Set.Finite.subset (s := Set.pi Set.univ fun _ : Fin d => Set.Icc (-⌈R + 1⌉) ⌈R + 1⌉)
    (Set.Finite.pi fun _ => Set.finite_Icc _ _) fun z hz i _ => ?_
  obtain ⟨y, hy, w, hw, he⟩ := hz
  have h1 := (norm_le_pi_norm (intVec z + y) i).trans (he ▸ hR w hw)
  have h2 := hy i
  rw [Real.norm_eq_abs, Pi.add_apply] at h1
  have h3 : |(z i : ℝ)| ≤ R + 1 := by
    have h4 := abs_sub (intVec z i + y i) (y i)
    rw [add_sub_cancel_right] at h4
    change |intVec z i| ≤ R + 1
    linarith
  have h5 : |z i| ≤ ⌈R + 1⌉ := by
    exact_mod_cast h3.trans (Int.le_ceil _)
  exact abs_le.1 h5

end HDHC.LoadK6
