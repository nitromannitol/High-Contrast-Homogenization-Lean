module

public import HDHC.Proofs.Cell.NonlinearTest.Hats
public import HDHC.Proofs.Cell.PatchTests.Grid
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Helpers for `NonlinearTest`: the two patch families

Proof of `(3.10)_0`, *The families*: the hat functions of the boundary vertices of the grid of side
`3^{-k}` with their vertices, and at the side `ε` the bumps at the terminals, are `(κ, N)`-families
of node D3.1 with `κ, N` depending on `d` only.
-/

public section

open scoped ContDiff

namespace HDHC.NonlinearTestAux

open HDHC.PatchTestsAux

variable {d k n : ℕ}

/-! ## Rescaled smooth functions -/

theorem norm_iteratedFDeriv_rescale_le {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g) {r : ℝ}
    (hr : 0 < r) (c y : Vec d) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun x => g (r⁻¹ • (x - c))) y‖ ≤
      ‖iteratedFDeriv ℝ m g (r⁻¹ • (y - c))‖ / r ^ m := by
  set L : Vec d →L[ℝ] Vec d := r⁻¹ • ContinuousLinearMap.id ℝ (Vec d) with hL
  have e : (fun x => g (r⁻¹ • (x - c))) = fun x => (g ∘ L) (x - c) := by
    funext x; simp [hL]
  have h1 : iteratedFDeriv ℝ m (g ∘ L) (y - c) =
      (iteratedFDeriv ℝ m g (L (y - c))).compContinuousLinearMap fun _ => L :=
    L.iteratedFDeriv_comp_right hg _ (mod_cast le_top)
  have h2 : ‖L‖ ≤ r⁻¹ := by
    rw [hL, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hr.le) ContinuousLinearMap.norm_id_le
  rw [e, iteratedFDeriv_comp_sub, h1]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have e2 : L (y - c) = r⁻¹ • (y - c) := by simp [hL]
  rw [e2, div_eq_mul_inv, ← inv_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 m) (norm_nonneg _)

/-- The three polynomials of a hat function on a grid interval. -/
private def piece (τ : Fin 3) (s : ℝ) : ℝ := if τ = 1 then 1 - s else if τ = 2 then s else 0

private theorem contDiff_piece (τ : Fin 3) : ContDiff ℝ ∞ (piece τ) := by
  unfold piece
  split_ifs
  exacts [contDiff_const.sub contDiff_id, contDiff_id, contDiff_const]

private def poly (τ : Fin d → Fin 3) (s : Vec d) : ℝ := ∏ i, piece (τ i) (s i)

private theorem contDiff_poly (τ : Fin d → Fin 3) : ContDiff ℝ ∞ (poly τ) :=
  contDiff_prod fun i _ => (contDiff_piece (τ i)).comp (contDiff_apply ℝ ℝ i)

private theorem exists_poly_bound (d : ℕ) : ∃ C : ℝ, ∀ (τ : Fin d → Fin 3) (m : ℕ), m ≤ 2 →
    ∀ s : Vec d, (∀ i, 0 ≤ s i ∧ s i ≤ 1) → ‖iteratedFDeriv ℝ m (poly τ) s‖ ≤ C := by
  have hK : IsCompact (Set.Icc (0 : Vec d) 1) := isCompact_Icc
  have h : ∀ p : (Fin d → Fin 3) × Fin 3, ∃ C : ℝ, ∀ s ∈ Set.Icc (0 : Vec d) 1,
      ‖iteratedFDeriv ℝ (p.2 : ℕ) (poly p.1) s‖ ≤ C := fun p =>
    hK.exists_bound_of_continuousOn
      ((contDiff_poly p.1).continuous_iteratedFDeriv (mod_cast le_top)).continuousOn
  choose C hC using h
  refine ⟨∑ p, |C p|, fun τ m hm s hs => ?_⟩
  refine ((hC (τ, ⟨m, by omega⟩) s ⟨fun i => (hs i).1, fun i => (hs i).2⟩).trans
    (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun p => |C p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-! ## The bump -/

/-- A smooth bump of radius `1/4` in the maximum norm, one at the origin. -/
@[expose] noncomputable def bump (d : ℕ) : ContDiffBump (0 : Vec d) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private theorem exists_bump_bound (d : ℕ) : ∃ C : ℝ, ∀ (m : ℕ), m ≤ 2 → ∀ s : Vec d,
    ‖iteratedFDeriv ℝ m (bump d) s‖ ≤ C := by
  have h : ∀ m : Fin 3, ∃ C : ℝ, ∀ s : Vec d, ‖iteratedFDeriv ℝ (m : ℕ) (bump d) s‖ ≤ C := fun m =>
    ((bump d).hasCompactSupport.iteratedFDeriv _).exists_bound_of_continuous
      ((bump d).contDiff.continuous_iteratedFDeriv (mod_cast le_top (a := ((m : ℕ) : ℕ∞))))
  choose C hC using h
  refine ⟨∑ m, |C m|, fun m hm s => ?_⟩
  refine ((hC ⟨m, by omega⟩ s).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-! ## Distances and counting -/

theorem eucDist_lt [NeZero d] {x y : Vec d} {r : ℝ} (h : ∀ i, |x i - y i| < r) :
    eucDist x y < d * r := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hr : 0 < r := (abs_nonneg _).trans_lt (h 0)
  have h1 : vecNormSq (x - y) < d * r ^ 2 := by
    have e : (d : ℝ) * r ^ 2 = ∑ _i : Fin d, r ^ 2 := by simp
    rw [e]
    unfold vecNormSq vecDot
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
    have := pow_lt_pow_left₀ (h i) (abs_nonneg _) two_ne_zero
    rwa [sq_abs, sq] at this
  unfold eucDist
  rw [Real.sqrt_lt' (by positivity)]
  have h2 : (d : ℝ) * r ^ 2 ≤ (d * r) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hd two_ne_zero) (sq_nonneg _)
  exact h1.trans_le h2

theorem abs_sub_le_eucDist (x y : Vec d) (i : Fin d) : |x i - y i| ≤ eucDist x y := by
  unfold eucDist
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs, sq]
  exact Finset.single_le_sum (f := fun j => (x - y) j * (x - y) j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

private theorem card_near_le {N : ℕ} {u R : ℝ} (S : Finset (Fin N))
    (h : ∀ l ∈ S, |u - (l : ℕ)| < R) : S.card ≤ ⌊2 * R⌋₊ + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  set m := S.min' hS with hm
  have key : S.map Fin.valEmbedding ⊆ Finset.Icc (m : ℕ) ((m : ℕ) + ⌊2 * R⌋₊) := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 ha
    have hml : (m : ℕ) ≤ l := S.min'_le l hl
    have h1 := abs_lt.1 (h l hl)
    have h2 := abs_lt.1 (h m (S.min'_mem hS))
    have h3 : (((l : ℕ) - (m : ℕ) : ℕ) : ℝ) ≤ 2 * R := by
      rw [Nat.cast_sub hml]; linarith [h1.1, h2.2]
    have h4 := Nat.le_floor h3
    simp only [Fin.valEmbedding_apply, Finset.mem_Icc]
    omega
  have h5 := Finset.card_le_card key
  rw [Finset.card_map, Nat.card_Icc] at h5
  omega

/-! ## The families -/

variable (z : Fin d → ℤ)

/-- The hat functions of the boundary vertices, on the cell `C_z`. -/
@[expose] noncomputable def hatPsi (k : ℕ) (η : BVertex d k) (y : Vec d) : ℝ :=
  lam η.1 (y - intVec z)

/-- Their centers. -/
@[expose] noncomputable def hatCenter (k : ℕ) (η : BVertex d k) : Vec d := intVec z + vpos η.1

/-- The bumps of the terminals, on the cell `C_z`. -/
@[expose] noncomputable def bumpPsi (n : ℕ) (x : Terminal d n) (y : Vec d) : ℝ :=
  bump d ((mesh n)⁻¹ • (y - (unitCell z).position x))

theorem mem_boundary_of_onBoundary {x : Vec d} (hx : OnBoundary x) :
    intVec z + x ∈ (unitCell z).toBox.boundary := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · have h1 := abs_le.1 (hx.1 i)
    simp only [Cube.toBox, unitCell, intVec, Pi.add_apply]
    constructor <;> linarith [h1.1, h1.2]
  · obtain ⟨i, hi⟩ := hx.2
    have h1 := h i
    simp only [Cube.toBox, unitCell, intVec, Pi.add_apply] at h1
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 hi with e | e <;> rw [e] at h1 <;>
      linarith [h1.1, h1.2]

theorem position_eq (x : Terminal d n) : (unitCell z).position x = intVec z + x.point := by
  funext i
  rw [position_apply]; rfl

private theorem hat_patchFunction (k : ℕ) (η : BVertex d k) {C κ : ℝ}
    (hC : ∀ (τ : Fin d → Fin 3) (m : ℕ), m ≤ 2 → ∀ s : Vec d, (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
      ‖iteratedFDeriv ℝ m (poly τ) s‖ ≤ C) (hκ : C ≤ κ) :
    IsPatchFunction (unitCell z) κ (mesh k) (hatPsi z k η) := by
  refine ⟨?_, fun R hR hs => ?_⟩
  · refine Continuous.continuousOn ?_
    unfold hatPsi lam
    exact continuous_finsetProd _ fun i _ => (continuous_hat _ _).comp
      ((continuous_apply i).comp (continuous_id.sub continuous_const))
  obtain ⟨j, hj, hl⟩ := descendant_grid z hR
  obtain rfl : j = k := mesh_injective (hj.symm.trans hs)
  choose p hp he using hl
  set c : Vec d := fun i => R.center i - R.side / 2 with hc
  set τ : Fin d → Fin 3 := fun i =>
    if (η.1 i : ℕ) = p i then 1 else if (η.1 i : ℕ) = p i + 1 then 2 else 0 with hτ
  have hm := mesh_pos j
  refine ⟨fun y => poly τ ((mesh j)⁻¹ • (y - c)), ?_, fun x hx => ?_⟩
  · exact ((contDiff_poly τ).comp
      ((contDiff_id.sub contDiff_const).const_smul (mesh j)⁻¹)).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hco : ∀ i, node j (p i) ≤ x i - z i ∧ x i - z i ≤ node j (p i + 1) := fun i => by
    have h := hx i
    simp only [Cube.toBox] at h
    have h1 := he i
    rw [node_succ]
    unfold node
    constructor <;> linarith [h.1, h.2]
  have hs01 : ∀ i, ((mesh j)⁻¹ • (x - c)) i = (x i - z i - node j (p i)) / mesh j := fun i => by
    simp only [hc, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [he i]; unfold node; ring
  refine ⟨?_, fun m hm2 => ?_⟩
  · unfold hatPsi lam poly
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hs01, Pi.sub_apply]
    change hat j (η.1 i) (x i - z i) = _
    rw [hat_of_mem _ (hco i).1 (hco i).2]
    simp only [hτ, piece]
    split_ifs <;> simp_all
  · refine (norm_iteratedFDeriv_rescale_le (contDiff_poly τ) hm c x m).trans
      (div_le_div_of_nonneg_right ((hC τ m hm2 _ fun i => ?_).trans hκ) (pow_nonneg hm.le _))
    rw [hs01]
    have h := (hco i).2
    rw [node_succ] at h
    exact ⟨div_nonneg (sub_nonneg.2 (hco i).1) hm.le, (div_le_one hm).2 (by linarith)⟩

/-- The two families of `(3.10)_0`, with constants that depend on `d` only. -/
theorem exists_families (d : ℕ) [NeZero d] : ∃ (κ : ℝ) (N : ℕ), 1 ≤ κ ∧ ∀ z : Fin d → ℤ,
    (∀ k, IsPatchFamily (unitCell z) κ N (mesh k) (hatPsi z k) (hatCenter z k)) ∧
      ∀ n, IsPatchFamily (unitCell z) κ N (mesh n) (bumpPsi z n)
        fun x => (unitCell z).position x := by
  obtain ⟨C, hC⟩ := exists_poly_bound d
  obtain ⟨C', hC'⟩ := exists_bump_bound d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  set κ : ℝ := max (max C C') d with hκ
  have hdκ : (d : ℝ) ≤ κ := le_max_right _ _
  have hκ1 : 1 ≤ κ := hd.trans hdκ
  set M : ℕ := ⌊2 * (10 * d * κ)⌋₊ + 1 with hM
  have hM1 : 1 ≤ M := Nat.le_add_left _ _
  refine ⟨κ, 2 * d * M ^ d, hκ1, fun z => ⟨fun k => ?_, fun n => ?_⟩⟩
  · have hm := mesh_pos k
    refine ⟨fun η => hat_patchFunction z k η hC ((le_max_left _ _).trans (le_max_left _ _)),
      fun η => mem_boundary_of_onBoundary z (onBoundary_vpos η), fun η x _ hfar => ?_,
      fun x => ?_⟩
    · by_contra h
      have h1 : eucDist x (hatCenter z k η) < d * mesh k := by
        refine eucDist_lt fun i => ?_
        have h2 := abs_lt_of_lam_ne_zero h i
        rwa [Pi.sub_apply, sub_sub] at h2
      exact absurd hfar (not_le.2 (h1.trans_le (mul_le_mul_of_nonneg_right hdκ hm.le)))
    · classical
      set S : Fin d → Finset (Fin (3 ^ k + 1)) := fun i =>
        Finset.univ.filter fun l => |(x i - z i + 1 / 2) / mesh k - (l : ℕ)| < 10 * d * κ
        with hS
      have hsub : Subtype.val '' {η : BVertex d k |
            eucDist x (hatCenter z k η) < 10 * d * κ * mesh k} ⊆ ↑(Fintype.piFinset S) := by
        rintro - ⟨η, hη, rfl⟩
        refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := (abs_sub_le_eucDist x (hatCenter z k η) i).trans_lt hη
        have e : (x i - z i + 1 / 2) / mesh k - ((η.1 i : ℕ) : ℝ) =
            (x i - hatCenter z k η i) / mesh k := by
          simp only [hatCenter, vpos, node, intVec, Pi.add_apply]
          field_simp
          ring
        rw [e, abs_div, abs_of_pos hm, div_lt_iff₀ hm]
        exact h1
      have h2 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
        Fintype.card_piFinset] at h2
      have h3 : ∏ i, (S i).card ≤ M ^ d := by
        refine (Finset.prod_le_prod fun i _ => card_near_le (S i)
          (u := (x i - z i + 1 / 2) / mesh k) (R := 10 * d * κ) fun l hl => ?_).trans_eq
            (by simp [hM])
        exact (Finset.mem_filter.1 hl).2
      refine h2.trans (h3.trans (Nat.le_mul_of_pos_left _ ?_))
      have := NeZero.pos d
      omega
  · have hm := mesh_pos n
    refine ⟨fun x0 => ⟨?_, fun R _ _ => ?_⟩, fun x0 => ?_, fun x0 x _ hfar => ?_, fun x => ?_⟩
    · exact ((bump d).continuous.comp ((continuous_id.sub continuous_const).const_smul
        (mesh n)⁻¹ : Continuous fun y : Vec d =>
          (mesh n)⁻¹ • (y - (unitCell z).position x0))).continuousOn
    · refine ⟨bumpPsi z n x0, ?_, fun x _ => ⟨rfl, fun m hm2 => ?_⟩⟩
      · exact (bump d).contDiff.comp
          ((contDiff_id.sub contDiff_const).const_smul (mesh n)⁻¹)
      · refine (norm_iteratedFDeriv_rescale_le (bump d).contDiff hm _ x m).trans
          (div_le_div_of_nonneg_right ((hC' m hm2 _).trans
            ((le_max_right _ _).trans (le_max_left _ _))) (pow_nonneg hm.le _))
    · rw [position_eq]
      exact mem_boundary_of_onBoundary z (onBoundary_point x0)
    · refine (bump d).zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm.le)]
      change 1 / 4 ≤ _
      rw [le_inv_mul_iff₀ hm]
      by_contra h
      have h1 : eucDist x ((unitCell z).position x0) < d * (mesh n * (1 / 4)) := by
        refine eucDist_lt fun i => ?_
        have h2 := norm_le_pi_norm (x - (unitCell z).position x0) i
        rw [Pi.sub_apply, Real.norm_eq_abs] at h2
        exact h2.trans_lt (not_le.1 h)
      have h3 : (d : ℝ) * (mesh n * (1 / 4)) ≤ κ * mesh n :=
        mul_le_mul hdκ (by linarith) (by positivity) (by linarith)
      exact absurd hfar (not_le.2 (h1.trans_le h3))
    · classical
      set S : Fin d → Finset (Fin (3 ^ n)) := fun j =>
        Finset.univ.filter fun l => |(x j - z j + 1 / 2) / mesh n - 1 / 2 - (l : ℕ)| < 10 * d * κ
        with hS
      have h3n : 0 < 3 ^ n := by positivity
      set T : Fin d → Finset (Fin d → Fin (3 ^ n)) := fun i =>
        Fintype.piFinset fun j => if j = i then {⟨0, h3n⟩} else S j with hT
      set enc : Terminal d n → Fin d × Bool × (Fin d → Fin (3 ^ n)) := fun x0 =>
        (x0.dir, x0.positive, fun j => if h : j = x0.dir then ⟨0, h3n⟩ else x0.idx ⟨j, h⟩)
        with henc
      have inj : Function.Injective enc := fun a b h => by
        obtain ⟨da, pa, ia⟩ := a
        obtain ⟨db, pb, ib⟩ := b
        simp only [henc, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, h⟩ := h
        congr
        funext ⟨j, hj⟩
        have := congrFun h j
        simpa [hj] using this
      set U := Finset.univ.biUnion fun i : Fin d =>
        (Finset.univ : Finset Bool).biUnion fun b => (T i).image fun f => (i, b, f) with hU
      have hsub : enc '' {x0 : Terminal d n |
          eucDist x ((unitCell z).position x0) < 10 * d * κ * mesh n} ⊆ ↑U := by
        rintro - ⟨x0, hx0, rfl⟩
        simp only [hU, henc, Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, Set.mem_image]
        refine ⟨x0.dir, Finset.mem_univ _, x0.positive, Finset.mem_univ _, _, ?_, rfl⟩
        refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => ?_)
        by_cases hj : j = x0.dir
        · simp [hj]
        simp only [hj, ite_false, dite_false, hS, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := (abs_sub_le_eucDist x ((unitCell z).position x0) j).trans_lt hx0
        have e : (x j - z j + 1 / 2) / mesh n - 1 / 2 - ((x0.idx ⟨j, hj⟩ : ℕ) : ℝ) =
            (x j - (unitCell z).position x0 j) / mesh n := by
          rw [position_apply]
          simp only [Terminal.point, hj, dite_false]
          field_simp
          ring
        rw [e, abs_div, abs_of_pos hm, div_lt_iff₀ hm]
        exact h1
      have h2 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset] at h2
      have hTc : ∀ i, (T i).card ≤ M ^ d := fun i => by
        rw [hT, Fintype.card_piFinset]
        refine (Finset.prod_le_prod fun j _ => ?_).trans_eq
          (show ∏ _j : Fin d, M = M ^ d by simp)
        split_ifs
        · simpa using hM1
        · exact card_near_le (S j) (u := (x j - z j + 1 / 2) / mesh n - 1 / 2)
            (R := 10 * d * κ) fun l hl => (Finset.mem_filter.1 hl).2
      refine h2.trans ?_
      refine (Finset.card_biUnion_le_card_mul _ _ (2 * M ^ d) fun i _ => ?_).trans_eq
        (by simp; ring)
      refine (Finset.card_biUnion_le_card_mul _ _ (M ^ d) fun b _ => ?_).trans_eq (by simp)
      exact Finset.card_image_le.trans (hTc i)

end HDHC.NonlinearTestAux
