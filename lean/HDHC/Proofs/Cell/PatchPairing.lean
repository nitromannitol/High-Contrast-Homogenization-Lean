module

public import HDHC.Proofs.Cell.PatchPairing.Boundary
public import HDHC.Proofs.Cell.PatchPairing.Restrict
public import HDHC.Proofs.Cell.PatchPairing.Volume
public import HDHC.Statements.Cell.BoxPoincare
public import HDHC.Statements.Cell.NormalTraceGreen
public import HDHC.Statements.Cell.PairMeanBound
public import HDHC.Statements.Cell.PatchPairing
public import HDHC.Statements.Cell.TraceExists
public import HDHC.Statements.Cell.TraceOperations

/-!
# (3.5): the pairing on one patch

Target `HDHC.PatchPairing.Stmt`. The proof is that of Proposition (3.5): integration by
parts, the size of `V` from (3.2) with the mean on `∂O ∩ ∂Q`, and triadic averages of `V ∇ψ`, on
which (3.1) is used.
-/

public section

open MeasureTheory Set

namespace HDHC

namespace C6

variable {d : ℕ}

/-- The Poincaré inequality (3.2) on a box made of cubes of side `3^{-l}` of the cell, for the
mean on the box or on a part of its boundary, in the form that is used. -/
theorem poincare_of (hBP : BoxPoincare.Stmt) (hTE : TraceExists.Stmt) (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (N : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
      ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
        HasDescendantBound γ ρ H (unitCell z) a →
          (∀ (l : ℕ) (m : Fin d → Fin (3 ^ l)) (u : H1Function (sub z l m).toSet)
              (j : Vec d → Vec d), IsCompatiblePair (sub z l m).toSet (fun x => (u.grad x, j x)) →
              ∫ x in (sub z l m).toSet, (u.toFun x - cubeAvg z l m u.toFun) ^ 2 ≤
                c * ρ * H * mesh l ^ (2 - γ) *
                  ∫ x in (sub z l m).toSet, pairEnergy (a.field x) (u.grad x, j x)) ∧
          ∀ (k : ℕ) (O : Box d), O.IsNondegenerate → IsCellUnion (unitCell z) (mesh k) N O →
            ∀ (u : H1Function O.toSet) (g : Vec d → ℝ) (j : Vec d → Vec d), IsTrace O u g →
              IsCompatiblePair O.toSet (fun x => (u.grad x, j x)) →
              ∀ T ⊆ O.boundary, MeasurableSet T → mesh k ^ (d - 1) ≤ O.surface.real T →
                ∫ x in O.toSet, (u.toFun x - (O.surface.real T)⁻¹ * ∫ y in T, g y ∂O.surface) ^ 2
                  ≤ c * ρ * H * mesh k ^ (2 - γ) *
                    ∫ x in O.toSet, pairEnergy (a.field x) (u.grad x, j x) := by
  obtain ⟨c, hc, hb⟩ := hBP d hd γ hγ0 hγ1 (max N 1) (le_max_right _ _)
  refine ⟨c, hc, fun ρ H hρ hH z a hdesc => ⟨fun l m u j hX => ?_,
    fun k O hO hcu u g j hg hX T hT hTm harea => ?_⟩⟩
  · set B := (sub z l m).toBox with hB
    have hBnd : B.IsNondegenerate := sub_nondeg z l m
    obtain ⟨g, hg⟩ := (hTE d B hBnd).1 u
    have hcu : IsCellUnion (unitCell z) (mesh l) (max N 1) B :=
      ⟨{sub z l m}, by simp, fun R hR => by
        rw [Finset.mem_singleton.1 hR]; exact ⟨descendant_sub z l m, rfl⟩, by simp [hB]⟩
    have h := hb ρ H hρ hH z a hdesc l B hBnd hcu u g j hg hX
      (volumeAverage B.toSet u.toFun) (Or.inl rfl)
    have e : volumeAverage B.toSet u.toFun = cubeAvg z l m u.toFun := by
      change (volume.real (sub z l m).toSet)⁻¹ * ∫ x in (sub z l m).toSet, u.toFun x = _
      rw [volume_real_sub, cubeAvg]
    rw [e] at h
    refine le_trans (le_add_of_nonneg_right ?_) h
    exact mul_nonneg (mesh_pos l).le (integral_nonneg fun _ => sq_nonneg _)
  · have hcu' : IsCellUnion (unitCell z) (mesh k) (max N 1) O := by
      obtain ⟨s, hs, h⟩ := hcu
      exact ⟨s, hs.trans (le_max_left _ _), h⟩
    have hcond : mesh k ^ (d - 1) / (max N 1 : ℕ) ≤ O.surface.real T :=
      (div_le_self (pow_nonneg (mesh_pos k).le _)
        (by exact_mod_cast le_max_right N 1)).trans harea
    have h := hb ρ H hρ hH z a hdesc k O hO hcu' u g j hg hX _
      (Or.inr ⟨T, hT, hTm, hcond, rfl⟩)
    refine le_trans (le_add_of_nonneg_right ?_) h
    exact mul_nonneg (mesh_pos k).le (integral_nonneg fun _ => sq_nonneg _)

/-- (3.1) on the cubes of a box, for the second component of a compatible pair. -/
theorem pairMean_of (hPM : PairMeanBound.Stmt) [NeZero d] {γ ρ H : ℝ} {z : Fin d → ℤ}
    {a : CoeffSpace d} (hdesc : HasDescendantBound γ ρ H (unitCell z) a) (l : ℕ)
    (m : Fin d → Fin (3 ^ l)) (g j : Vec d → Vec d)
    (hX : IsCompatiblePair (sub z l m).toSet fun x => (g x, j x)) :
    ∑ i, (∫ x in (sub z l m).toSet, j x i) ^ 2 ≤ ρ * H * mesh l ^ (-γ) * mesh l ^ d *
      ∫ x in (sub z l m).toSet, pairEnergy (a.field x) (g x, j x) := by
  obtain ⟨hint, _, h⟩ := hPM d γ ρ H (unitCell z) a one_pos hdesc (sub z l m)
    (descendant_sub z l m) _ hX
  have hsnd : Integrable j (volume.restrict (sub z l m).toSet) := hint.snd
  have e : ∀ i, ∫ x in (sub z l m).toSet, j x i =
      (∫ x in (sub z l m).toSet, ((g x, j x) : BlockVec d)).2 i := by
    intro i
    rw [snd_integral hint, eval_integral fun i => hsnd.eval i]
  rw [Finset.sum_congr rfl fun i _ => by rw [e i]]
  refine le_trans ?_ h
  have h0 : 0 ≤ vecNormSq (∫ x in (sub z l m).toSet, ((g x, j x) : BlockVec d)).1 :=
    vecNormSq_nonneg _
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left h0)
  exact Finset.sum_congr rfl fun i _ => sq _

/-- The energy (2.3) with the old contacts of a patch. -/
theorem contactEnergy_old (z : Fin d → ℤ) (n : ℕ) (O : Box d) (a : CoeffField d)
    (P : Vec d → BlockVec d) (f : cutTerminals (unitCell z) n O → ℝ) (g b : Vec d → ℝ) :
    contactEnergy O (oldContacts (unitCell z) n O) a P f g b =
      (∫ y in O.toSet, pairEnergy (a y) (P y)) +
        ∑ x : cutTerminals (unitCell z) n O,
          ((mesh n)⁻¹ * (∫ y in (unitCell z).square x.1, (f x - g y) ^ 2 ∂O.surface) +
            mesh n * ∫ y in (unitCell z).square x.1, b y ^ 2 ∂O.surface) := by
  unfold contactEnergy oldContacts
  simp only [inv_inv]

/-- The squares of a patch tile `∂O ∩ ∂Q`. -/
theorem square_tiling (hTS : TraceSubBox.Stmt) (hCC : CellContacts.Stmt) [NeZero d]
    {z : Fin d → ℤ} {k n N : ℕ} {O : Box d} (hcu : IsCellUnion (unitCell z) (mesh k) N O)
    (hO : O.IsNondegenerate) (hkn : k ≤ n) :
    IsTiling (O.surface.restrict (unitCell z).toBox.boundary)
      (fun x : cutTerminals (unitCell z) n O => O.surface.restrict ((unitCell z).square x.1))
      (contactArea d n) where
  area x := by
    rw [measureReal_restrict_apply_univ, surface_real_square hTS hCC hcu hO x]
  le x := square_le_cell z x.1 _
  sum _ hf := integral_cell_boundary hTS hCC hcu hO hkn hf

/-- Step 1: the integral over `∂O ∩ ∂Q` of `χ b g`, for the normal trace `b` of a current and the
trace `g` of a function. -/
theorem boundary_identity (hNTG : NormalTraceGreen.Stmt) (hTO : TraceOperations.Stmt)
    {z : Fin d → ℤ} {k : ℕ} {O : Box d} (hO : O.IsNondegenerate)
    (hsub : O.toSet ⊆ (unitCell z).toBox.toSet) {κ : ℝ} (hκ : 0 ≤ κ) {χ : Vec d → ℝ}
    (hχ : IsCutoff z κ k χ)
    (hχ0 : ∀ y ∈ O.boundary \ (unitCell z).toBox.boundary, χ y = 0)
    (U : H1Function O.toSet) (g : Vec d → ℝ) (j : Vec d → Vec d) (b : Vec d → ℝ)
    (hg : IsTrace O U g)
    (hj : IsNormalTraceOff O (O.boundary \ (unitCell z).toBox.boundary) j b)
    (hjm : ∀ i, MemLp (fun x => j x i) 2 (volume.restrict O.toSet)) :
    ∫ y, χ y * (b y * g y) ∂O.surface.restrict (unitCell z).toBox.boundary =
      (∑ i, ∫ x in O.toSet, vgrad U.toFun χ i x * j x i) +
        ∫ x in O.toSet, χ x * vecDot (j x) (U.grad x) := by
  obtain ⟨wU, _, hgrad, htr⟩ := (hTO d O hO U g hg).1 χ _ hχ.lip
  have h0 : (fun x => χ x * g x) =ᵐ[O.surface.restrict
      (O.boundary \ (unitCell z).toBox.boundary)] 0 := by
    refine ae_restrict_of_forall_mem
      ((measurableSet_boundary O).diff (measurableSet_boundary _)) fun y hy => ?_
    change χ y * g y = 0
    rw [hχ0 y hy, zero_mul]
  have h := (hNTG d O hO).2 (unitCell z).toBox hsub j b hj wU _ htr h0
  rw [surface_restrict_compl_cut hO] at h
  have e1 : ∫ y, χ y * (b y * g y) ∂O.surface.restrict (unitCell z).toBox.boundary =
      ∫ x, b x * (χ x * g x) ∂O.surface.restrict (unitCell z).toBox.boundary :=
    integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [e1, ← h]
  have hi1 : ∀ i ∈ Finset.univ, Integrable (fun x => vgrad U.toFun χ i x * j x i)
      (volume.restrict O.toSet) := fun i _ =>
    (memLp_vgrad hκ hχ U.memL2 i).integrable_mul (hjm i)
  have hi2 : Integrable (fun x => χ x * vecDot (j x) (U.grad x)) (volume.restrict O.toSet) :=
    (integrable_vecDot hjm U.gradMemL2).bdd_mul hχ.lip.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hχ.bound x))
  have hi3 : Integrable (fun x => ∑ i, vgrad U.toFun χ i x * j x i) (volume.restrict O.toSet) :=
    integrable_finsetSum _ hi1
  rw [← integral_finsetSum _ hi1, ← integral_add hi3 hi2]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [vecDot, hgrad, vgrad, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The term `∫ χ X · 𝕁 Y`. -/
theorem abs_swap_term_le (a : CoeffSpace d) {O : Box d} {χ : Vec d → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hχc : Continuous χ) (hχ : ∀ x, |χ x| ≤ κ)
    (hell : ∀ᵐ x ∂volume.restrict O.toSet,
      ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a.field x) ξ))
    {gV gW j m : Vec d → Vec d}
    (hgV : ∀ i, MemLp (fun x => gV x i) 2 (volume.restrict O.toSet))
    (hgW : ∀ i, MemLp (fun x => gW x i) 2 (volume.restrict O.toSet))
    (hj : ∀ i, MemLp (fun x => j x i) 2 (volume.restrict O.toSet))
    (hm : ∀ i, MemLp (fun x => m x i) 2 (volume.restrict O.toSet))
    (heX : IntegrableOn (fun x => pairEnergy (a.field x) (gV x, j x)) O.toSet)
    (heY : IntegrableOn (fun x => pairEnergy (a.field x) (gW x, m x)) O.toSet) :
    |(∫ x in O.toSet, χ x * vecDot (m x) (gV x)) + ∫ x in O.toSet, χ x * vecDot (j x) (gW x)| ≤
      κ * (√(∫ x in O.toSet, pairEnergy (a.field x) (gV x, j x)) *
        √(∫ x in O.toSet, pairEnergy (a.field x) (gW x, m x))) := by
  have key : ∀ e : Vec d → ℝ, IntegrableOn e O.toSet → (∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ e x) →
      MemLp (fun x => √(e x)) 2 (volume.restrict O.toSet) ∧
      ∫ x in O.toSet, √(e x) ^ 2 = ∫ x in O.toSet, e x := by
    intro e he he0
    have hmeas : AEStronglyMeasurable (fun x => √(e x)) (volume.restrict O.toSet) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable he.aestronglyMeasurable
    have hsq : (fun x => √(e x) ^ 2) =ᵐ[volume.restrict O.toSet] e :=
      he0.mono fun x hx => Real.sq_sqrt hx
    exact ⟨(memLp_two_iff_integrable_sq hmeas).2 (he.congr hsq.symm), integral_congr_ae hsq⟩
  have hX := key _ heX (hell.mono fun x hx => pairEnergy_nonneg hx _)
  have hY := key _ heY (hell.mono fun x hx => pairEnergy_nonneg hx _)
  have hi : ∀ f g : Vec d → Vec d, (∀ i, MemLp (fun x => f x i) 2 (volume.restrict O.toSet)) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict O.toSet)) →
      Integrable (fun x => χ x * vecDot (f x) (g x)) (volume.restrict O.toSet) :=
    fun f g hf hg => (integrable_vecDot hf hg).bdd_mul hχc.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hχ x))
  have hi3 := ((hX.1.integrable_mul hY.1).abs).const_mul κ
  rw [← integral_add (hi m gV hm hgV) (hi j gW hj hgW), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi3 ?_).trans ?_
  · filter_upwards [hell] with x hx
    have h1 := abs_swap_le hx (gV x, j x) (gW x, m x)
    have e1 : χ x * vecDot (m x) (gV x) + χ x * vecDot (j x) (gW x) =
        χ x * blockVecDot (gV x, j x) (swapPair (gW x, m x)) := by
      have e2 : vecDot (m x) (gV x) = vecDot (gV x) (m x) := dotProduct_comm _ _
      rw [← mul_add, e2]
      rfl
    rw [e1, Real.norm_eq_abs, abs_mul, Pi.mul_apply, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (hχ x) h1 (abs_nonneg _) hκ
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    refine (abs_integral_mul_le hX.1 hY.1).trans_eq ?_
    rw [hX.2, hY.2]

/-- The terms of (3.5), added. -/
theorem final_algebra {V0 V1 V2 B3 B4 κ K H Hc rz ρ X Y Nv Nw : ℝ} (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    (hρ : 1 ≤ ρ) (hH : 1 ≤ H) (hrz : 1 ≤ rz) (hHc : H ≤ Hc)
    (h0 : |V0| ≤ κ * (√X * √Y))
    (h1 : |V1| ≤ K * H * rz * (√ρ * (√Nv * √Y) + ρ * (√X * √Y)))
    (h2 : |V2| ≤ K * H * rz * (√ρ * (√Nw * √X) + ρ * (√Y * √X)))
    (h3 : |B3| ≤ 2 * κ * (√X * √Y)) (h4 : |B4| ≤ κ * rz * (√Nv * √Y + √Nw * √X)) :
    |V1 + V2 + V0 + B3 + B4| ≤ max 1 (3 * κ + 2 * K) * Hc * rz *
      (ρ * (√X * √Y) + √ρ * (√Nv * √Y + √Nw * √X)) := by
  set S1 := ρ * (√X * √Y) with hS1
  set S2 := √ρ * (√Nv * √Y + √Nw * √X) with hS2
  set R := H * rz with hR
  have hρ0 : 0 ≤ ρ := le_trans zero_le_one hρ
  have hS10 : 0 ≤ S1 := by positivity
  have hS20 : 0 ≤ S2 := by positivity
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hH hrz
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hXY : √X * √Y ≤ R * S1 := by
    have h5 : √X * √Y ≤ S1 := le_mul_of_one_le_left (by positivity) hρ
    exact h5.trans (le_mul_of_one_le_left hS10 hR1)
  have hVV : |V1| + |V2| ≤ K * (R * (S2 + 2 * S1)) := by
    refine (add_le_add h1 h2).trans_eq ?_
    rw [hR, hS1, hS2]; ring
  have hB4 : |B4| ≤ κ * (R * S2) := by
    have h5 : √Nv * √Y + √Nw * √X ≤ S2 :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.2 hρ)
    have h6 : rz ≤ R := le_mul_of_one_le_left (le_trans zero_le_one hrz) hH
    refine h4.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h6 h5 (by positivity) hR0) hκ
  have htri : ∀ s t u p s' : ℝ, |s + t + u + p + s'| ≤ |s| + |t| + |u| + |p| + |s'| := by
    intro s t u p s'
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_three _ _ _) le_rfl)) le_rfl)
  have hfinal : |V1 + V2 + V0 + B3 + B4| ≤ (3 * κ + 2 * K) * (R * (S1 + S2)) := by
    refine (htri _ _ _ _ _).trans ?_
    have g0 : |V0| ≤ κ * (R * S1) := h0.trans (mul_le_mul_of_nonneg_left hXY hκ)
    have g3 : |B3| ≤ 2 * κ * (R * S1) := h3.trans (mul_le_mul_of_nonneg_left hXY (by positivity))
    have n1 : 0 ≤ κ * (R * S2) := mul_nonneg hκ (mul_nonneg hR0 hS20)
    have n2 : 0 ≤ K * (R * S2) := mul_nonneg hK (mul_nonneg hR0 hS20)
    have n3 : 0 ≤ κ * (R * S1) := mul_nonneg hκ (mul_nonneg hR0 hS10)
    linarith only [g0, g3, hB4, hVV, n1, n2, n3]
  refine hfinal.trans ?_
  have hCK : 3 * κ + 2 * K ≤ max 1 (3 * κ + 2 * K) := le_max_right _ _
  have hC0 : (0 : ℝ) ≤ max 1 (3 * κ + 2 * K) := le_trans zero_le_one (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_right hCK (mul_nonneg hR0 (add_nonneg hS10 hS20))).trans ?_
  have h5 : R ≤ Hc * rz := mul_le_mul_of_nonneg_right hHc (le_trans zero_le_one hrz)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (add_nonneg hS10 hS20))
    hC0).trans_eq ?_
  ring

end C6

open C6 in
theorem PatchPairing.proof_of (hBP : BoxPoincare.Stmt) (hPM : PairMeanBound.Stmt)
    (hNTG : NormalTraceGreen.Stmt) (hTO : TraceOperations.Stmt) (hTE : TraceExists.Stmt)
    (hTS : TraceSubBox.Stmt) (hCC : CellContacts.Stmt) : PatchPairing.Stmt := by
  intro d hd γ hγ0 hγ1 κ hκ N
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c1, hc1, hpo⟩ := poincare_of hBP hTE hd hγ0 hγ1 N
  set N' : ℝ := ((max N 1 : ℕ) : ℝ) with hN'
  have hN'1 : 1 ≤ N' := by rw [hN']; exact_mod_cast le_max_right N 1
  set K : ℝ := volumeConst d γ * κ * √(5 * N' * c1) with hK
  have hκ0 : 0 ≤ κ := le_trans zero_le_one hκ
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (volumeConst_nonneg d hγ1) hκ0) (Real.sqrt_nonneg _)
  refine ⟨max 1 (3 * κ + 2 * K), le_max_left _ _, ?_⟩
  intro ρ H hρ hH z a hdesc n k _ hkn O hO hcu ψ hψ hψ0 V W g e j m b q v w hg he hb hq X Y
  have hρ0 : 0 ≤ ρ := le_trans zero_le_one hρ
  have hH0 : 0 ≤ H := le_trans zero_le_one hH
  have hr0 : 0 < mesh k := mesh_pos k
  have hr1 : mesh k ≤ 1 := mesh_le_one k
  have hε0 : 0 < mesh n := mesh_pos n
  have hεr : mesh n ≤ mesh k := mesh_le_mesh hkn
  have hHC : H ≤ H ^ max 1 (3 * κ + 2 * K) := by
    conv_lhs => rw [← Real.rpow_one H]
    exact Real.rpow_le_rpow_of_exponent_le hH (le_max_left _ _)
  have hrz : 1 ≤ mesh k ^ (-((1 + γ) / 2)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by linarith)
  rcases isEmpty_or_nonempty (cutTerminals (unitCell z) n O) with hempty | hne
  · rw [Fintype.sum_empty, abs_zero]
    have h1 := Real.rpow_nonneg hH0 (max 1 (3 * κ + 2 * K))
    have h2 := le_trans zero_le_one hrz
    have h3 : (0 : ℝ) ≤ max 1 (3 * κ + 2 * K) := le_trans zero_le_one (le_max_left _ _)
    positivity
  -- the cutoff
  obtain ⟨χ, hχψ, hχ⟩ := exists_cutoff hκ0 hψ
  have hsubQ : O.toSet ⊆ (unitCell z).toBox.toSet := toSet_subset_cell hcu
  have hclQ := closedSet_subset_cell hcu
  have hχ0 : ∀ y ∈ O.boundary \ (unitCell z).toBox.boundary, χ y = 0 := fun y hy => by
    rw [hχψ y (hclQ hy.1.1), hψ0 y hy]
  have hχc : Continuous χ := hχ.lip.continuous
  -- the functions in `L²`
  have hjm : ∀ i, MemLp (fun x => j x i) 2 (volume.restrict O.toSet) :=
    memLp_component hb.field_memL2
  have hmm : ∀ i, MemLp (fun x => m x i) 2 (volume.restrict O.toSet) :=
    memLp_component hq.field_memL2
  have hcX : ∀ U : Set (Vec d), U ⊆ O.toSet → IsCompatiblePair U fun x => (V.grad x, j x) :=
    fun U h => compatible_of_normalTraceOff hO sdiff_subset hb V h
  have hcY : ∀ U : Set (Vec d), U ⊆ O.toSet → IsCompatiblePair U fun x => (W.grad x, m x) :=
    fun U h => compatible_of_normalTraceOff hO sdiff_subset hq W h
  set μ := O.surface.restrict (unitCell z).toBox.boundary with hμ
  have hμΓ : O.surface.restrict (O.boundary \ (unitCell z).toBox.boundary)ᶜ = μ :=
    surface_restrict_compl_cut hO _
  have hgμ : MemLp g 2 μ := hg.memL2.mono_measure Measure.restrict_le_self
  have heμ : MemLp e 2 μ := he.memL2.mono_measure Measure.restrict_le_self
  have hbμ : MemLp b 2 μ := hμΓ ▸ hb.memL2
  have hqμ : MemLp q 2 μ := hμΓ ▸ hq.memL2
  have htil := square_tiling hTS hCC hcu hO hkn
  rw [← hμ] at htil
  -- the energies
  have hell : ∀ᵐ x ∂volume.restrict O.toSet,
      ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a.field x) ξ) := by
    obtain ⟨_, lam, Lam, h⟩ := isEllipticOn_coeff a O
    exact h.mono fun x hx ξ hξ => pos_of_elliptic hx hξ
  have heXi : IntegrableOn (fun x => pairEnergy (a.field x) (V.grad x, j x)) O.toSet :=
    integrableOn_pairEnergy a (unitCell z) one_pos O.measurableSet_toSet hsubQ V.gradMemL2 hjm
  have heYi : IntegrableOn (fun x => pairEnergy (a.field x) (W.grad x, m x)) O.toSet :=
    integrableOn_pairEnergy a (unitCell z) one_pos O.measurableSet_toSet hsubQ W.gradMemL2 hmm
  set EX := ∫ x in O.toSet, pairEnergy (a.field x) (V.grad x, j x) with hEX
  set EY := ∫ x in O.toSet, pairEnergy (a.field x) (W.grad x, m x) with hEY
  have hEX0 : 0 ≤ EX := integral_nonneg_of_ae (hell.mono fun x hx => pairEnergy_nonneg hx _)
  have hEY0 : 0 ≤ EY := integral_nonneg_of_ae (hell.mono fun x hx => pairEnergy_nonneg hx _)
  have hεi : 0 ≤ (mesh n)⁻¹ := inv_nonneg.2 hε0.le
  have hsq : ∀ (x : cutTerminals (unitCell z) n O) (f : Vec d → ℝ),
      0 ≤ ∫ y in (unitCell z).square x.1, f y ^ 2 ∂O.surface := fun x f =>
    integral_nonneg fun _ => sq_nonneg _
  set CX := ∑ x : cutTerminals (unitCell z) n O,
    ((mesh n)⁻¹ * (∫ y in (unitCell z).square x.1, (v x - g y) ^ 2 ∂O.surface) +
      mesh n * ∫ y in (unitCell z).square x.1, b y ^ 2 ∂O.surface) with hCX
  set CY := ∑ x : cutTerminals (unitCell z) n O,
    ((mesh n)⁻¹ * (∫ y in (unitCell z).square x.1, (w x - e y) ^ 2 ∂O.surface) +
      mesh n * ∫ y in (unitCell z).square x.1, q y ^ 2 ∂O.surface) with hCY
  have hXeq : X = EX + CX := contactEnergy_old z n O a.field _ v g b
  have hYeq : Y = EY + CY := contactEnergy_old z n O a.field _ w e q
  have hCX0 : 0 ≤ CX := Finset.sum_nonneg fun x _ =>
    add_nonneg (mul_nonneg hεi (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg hε0.le (hsq x b))
  have hCY0 : 0 ≤ CY := Finset.sum_nonneg fun x _ =>
    add_nonneg (mul_nonneg hεi (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg hε0.le (hsq x q))
  have hXpos : 0 ≤ X := hXeq ▸ add_nonneg hEX0 hCX0
  have hYpos : 0 ≤ Y := hYeq ▸ add_nonneg hEY0 hCY0
  have hCXX : CX ≤ X := by rw [hXeq]; linarith
  have hCYY : CY ≤ Y := by rw [hYeq]; linarith
  have hEXX : EX ≤ X := by rw [hXeq]; linarith
  have hEYY : EY ≤ Y := by rw [hYeq]; linarith
  have sumP : ∑ x : cutTerminals (unitCell z) n O, (mesh n)⁻¹ *
      (∫ y in (unitCell z).square x.1, (v x - g y) ^ 2 ∂O.surface) ≤ CX :=
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (mul_nonneg hε0.le (hsq x b))
  have sumP' : ∑ x : cutTerminals (unitCell z) n O, (mesh n)⁻¹ *
      (∫ y in (unitCell z).square x.1, (w x - e y) ^ 2 ∂O.surface) ≤ CY :=
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (mul_nonneg hε0.le (hsq x q))
  have sumB : ∑ x : cutTerminals (unitCell z) n O, mesh n *
      (∫ y in (unitCell z).square x.1, b y ^ 2 ∂O.surface) ≤ CX :=
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_left
      (mul_nonneg hεi (integral_nonneg fun _ => sq_nonneg _))
  have sumQ : ∑ x : cutTerminals (unitCell z) n O, mesh n *
      (∫ y in (unitCell z).square x.1, q y ^ 2 ∂O.surface) ≤ CY :=
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_left
      (mul_nonneg hεi (integral_nonneg fun _ => sq_nonneg _))
  set Nv := ∑ x : cutTerminals (unitCell z) n O, contactArea d n * v x ^ 2 with hNv
  set Nw := ∑ x : cutTerminals (unitCell z) n O, contactArea d n * w x ^ 2 with hNw
  have harea0 : 0 ≤ contactArea d n := pow_nonneg hε0.le _
  have hNv0 : 0 ≤ Nv := Finset.sum_nonneg fun _ _ => mul_nonneg harea0 (sq_nonneg _)
  have hNw0 : 0 ≤ Nw := Finset.sum_nonneg fun _ _ => mul_nonneg harea0 (sq_nonneg _)
  -- integration by parts
  have I1 := boundary_identity hNTG hTO hO hsubQ hκ0 hχ hχ0 V g m q hg hq hmm
  have I2 := boundary_identity hNTG hTO hO hsubQ hκ0 hχ hχ0 W e j b he hb hjm
  rw [← hμ] at I1 I2
  -- the size of the functions
  obtain ⟨hpoB, hpoO⟩ := hpo ρ H hρ hH z a hdesc
  have hTbm : MeasurableSet (O.boundary ∩ (unitCell z).toBox.boundary) :=
    (measurableSet_boundary O).inter (measurableSet_boundary _)
  have hTbμ : O.surface.restrict (O.boundary ∩ (unitCell z).toBox.boundary) = μ := by
    refine Measure.restrict_congr_set (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [Box.ae_surface_mem_boundary hO] with y hy
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  have hTbA : μ.real univ = O.surface.real (O.boundary ∩ (unitCell z).toBox.boundary) := by
    rw [← hTbμ, measureReal_restrict_apply_univ]
  have harea : mesh k ^ (d - 1) ≤ O.surface.real (O.boundary ∩ (unitCell z).toBox.boundary) :=
    area_cut_ge hcu hO hne.some
  have hvol : volume.real O.toSet ≤ N' * mesh k ^ d := by
    refine (volume_toSet_le hcu).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le _))
    rw [hN']; exact_mod_cast le_max_left N 1
  have hc1ρH : 1 ≤ c1 * ρ * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 hρ) hH
  have hsize : ∀ (U : H1Function O.toSet) (gU : Vec d → ℝ) (jj : Vec d → Vec d)
      (vv : cutTerminals (unitCell z) n O → ℝ) (Nu CU : ℝ), IsTrace O U gU →
      IsCompatiblePair O.toSet (fun x => (U.grad x, jj x)) → MemLp gU 2 μ → 0 ≤ CU →
      ∑ x : cutTerminals (unitCell z) n O, (mesh n)⁻¹ *
        (∫ y in (unitCell z).square x.1, (vv x - gU y) ^ 2 ∂O.surface) ≤ CU →
      Nu = ∑ x : cutTerminals (unitCell z) n O, contactArea d n * vv x ^ 2 →
      0 ≤ ∫ x in O.toSet, pairEnergy (a.field x) (U.grad x, jj x) →
      c1 * ρ * H * mesh k ^ (2 - γ) *
          (∫ x in O.toSet, pairEnergy (a.field x) (U.grad x, jj x)) +
          ∫ x in O.toSet, U.toFun x ^ 2 ≤
        5 * N' * (mesh k * Nu + c1 * ρ * H * mesh k ^ (2 - γ) *
          ((∫ x in O.toSet, pairEnergy (a.field x) (U.grad x, jj x)) + CU)) := by
    intro U gU jj vv Nu CU hU hUc hgU hCU hsum hNu hEU
    have h1 := hpoO k O hO hcu U gU jj hU hUc _ inter_subset_left hTbm harea
    rw [hTbμ, ← hTbA] at h1
    rw [← hTbA] at harea
    exact size_bound htil harea0 U.memL2 hgU vv hγ0 (by omega) hN'1 hε0 hεr hr1 hc1ρH hEU hCU
      harea hvol h1 hsum hNu
  have hD1 := hsize V g j v Nv CX hg (hcX _ subset_rfl) hgμ hCX0 sumP hNv hEX0
  have hD2 := hsize W e m w Nw CY he (hcY _ subset_rfl) heμ hCY0 sumP' hNw hEY0
  rw [← hEX, ← hXeq] at hD1
  rw [← hEY, ← hYeq] at hD2
  -- the volume term
  have hpoin : ∀ (U : H1Function O.toSet) (jj : Vec d → Vec d),
      (∀ S : Set (Vec d), S ⊆ O.toSet → IsCompatiblePair S fun x => (U.grad x, jj x)) →
      ∀ l, k ≤ l → ∀ s ∈ inside z O l,
        ∫ x in (sub z l s).toSet, (U.toFun x - cubeAvg z l s U.toFun) ^ 2 ≤
          c1 * ρ * H * mesh l ^ (2 - γ) *
            ∫ x in (sub z l s).toSet, pairEnergy (a.field x) (U.grad x, jj x) := by
    intro U jj hc l _ s hs
    have hsO := mem_inside.1 hs
    exact hpoB l s (restrictH1 hsO U) jj (hc _ hsO)
  have hpair : ∀ (U : H1Function O.toSet) (jj : Vec d → Vec d),
      (∀ S : Set (Vec d), S ⊆ O.toSet → IsCompatiblePair S fun x => (U.grad x, jj x)) →
      ∀ l, k ≤ l → ∀ s ∈ inside z O l,
        ∑ i, (∫ x in (sub z l s).toSet, jj x i) ^ 2 ≤
          ρ * H * mesh l ^ (-γ) * mesh l ^ d *
            ∫ x in (sub z l s).toSet, pairEnergy (a.field x) (U.grad x, jj x) := by
    intro U jj hc l _ s hs
    exact pairMean_of hPM hdesc l s _ _ (hc _ (mem_inside.1 hs))
  have hV1 := abs_volume_term_le (M := fun i x => m x i) hcu hγ0 hγ1 hκ0 hχ V.memL2 hmm heXi
    (hell.mono fun x hx => pairEnergy_nonneg hx _) heYi
    (hell.mono fun x hx => pairEnergy_nonneg hx _) hρ hH hc1 hN'1 hNv0 hXpos
    (hpoin V j hcX) (hpair W m hcY) hEYY hD1
  have hV2 := abs_volume_term_le (M := fun i x => j x i) hcu hγ0 hγ1 hκ0 hχ W.memL2 hjm heYi
    (hell.mono fun x hx => pairEnergy_nonneg hx _) heXi
    (hell.mono fun x hx => pairEnergy_nonneg hx _) hρ hH hc1 hN'1 hNw0 hYpos
    (hpoin W m hcY) (hpair V j hcX) hEXX hD2
  rw [← hK] at hV1 hV2
  -- the term with `X · 𝕁 Y`
  have hV0 := abs_swap_term_le a hκ0 hχc hχ.bound hell V.gradMemL2 W.gradMemL2 hjm hmm heXi heYi
  have hV0' := hV0.trans (mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hEXX)
    (Real.sqrt_le_sqrt hEYY) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hκ0)
  -- the contacts
  have hB3 := abs_sum_contact_le htil hκ0 hε0 hχ.bound hgμ heμ hqμ hbμ v w sumP sumB sumP' sumQ
    hCXX hCYY
  have hposQ : ∀ x : cutTerminals (unitCell z) n O,
      (unitCell z).position x.1 ∈ (unitCell z).toBox.closedSet := fun x =>
    (square_subset_cell_boundary z x.1 (position_mem_square z x.1)).1
  have hclose : ∀ x : cutTerminals (unitCell z) n O,
      ∀ᵐ y ∂O.surface.restrict ((unitCell z).square x.1),
      |ψ ((unitCell z).position x.1) - χ y| ≤ κ / mesh k * (mesh n / 2) := by
    intro x
    refine ae_restrict_of_forall_mem (square_measurableSet hCC z x.1) fun y hy => ?_
    rw [← hχψ _ (hposQ x), ← Real.dist_eq]
    refine (hχ.lip.dist_le_mul _ _).trans ?_
    rw [Real.coe_toNNReal _ (div_nonneg hκ0 hr0.le), dist_eq_norm, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (abs_sub_position_le hy) (div_nonneg hκ0 hr0.le)
  have sumB' := sumB.trans hCXX
  have sumQ' := sumQ.trans hCYY
  have hB4 := abs_sum_jump_le htil harea0 (ζ := (1 + γ) / 2) hκ0 hε0 hεr hr1 (by linarith) hqμ hbμ
    (fun x => ψ ((unitCell z).position x.1)) v w hclose sumB' sumQ' hNv hNw
  -- the splitting
  set F1 : Vec d → ℝ := fun y => χ y * (q y * g y) + χ y * (b y * e y) with hF1
  have hbdd : ∀ f : Vec d → ℝ, Integrable f μ → Integrable (fun y => χ y * f y) μ := fun f hf =>
    hf.bdd_mul hχc.aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hχ.bound x))
  have i1 : Integrable (fun y => χ y * (q y * g y)) μ := hbdd _ (hqμ.integrable_mul hgμ)
  have i2 : Integrable (fun y => χ y * (b y * e y)) μ := hbdd _ (hbμ.integrable_mul heμ)
  have hF1μ : Integrable F1 μ := i1.add i2
  have hsplit : ∀ x : cutTerminals (unitCell z) n O, ψ ((unitCell z).position x.1) *
      (v x * (∫ y in (unitCell z).square x.1, q y ∂O.surface) +
        (∫ y in (unitCell z).square x.1, b y ∂O.surface) * w x) =
      (∫ y in (unitCell z).square x.1, F1 y ∂O.surface) +
        (∫ y in (unitCell z).square x.1,
          χ y * ((v x - g y) * q y + (w x - e y) * b y) ∂O.surface) +
        ∫ y in (unitCell z).square x.1,
          (ψ ((unitCell z).position x.1) - χ y) * (v x * q y + w x * b y) ∂O.surface := by
    intro x
    have : IsFiniteMeasure (O.surface.restrict ((unitCell z).square x.1)) := inferInstance
    have hL2 : ∀ f : Vec d → ℝ, MemLp f 2 μ →
        MemLp f 2 (O.surface.restrict ((unitCell z).square x.1)) := fun f hf =>
      hf.mono_measure (htil.le x)
    have hq1 := (hL2 q hqμ).integrable one_le_two
    have hb1 := (hL2 b hbμ).integrable one_le_two
    have hF1x : Integrable F1 (O.surface.restrict ((unitCell z).square x.1)) :=
      hF1μ.mono_measure (htil.le x)
    have h3 : Integrable (fun y => χ y * ((v x - g y) * q y + (w x - e y) * b y))
        (O.surface.restrict ((unitCell z).square x.1)) :=
      ((((memLp_const (v x)).sub (hL2 g hgμ)).integrable_mul (hL2 q hqμ)).add
        (((memLp_const (w x)).sub (hL2 e heμ)).integrable_mul (hL2 b hbμ))).bdd_mul
          hχc.aestronglyMeasurable
          (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hχ.bound y))
    have j1 : Integrable (fun y => v x * q y)
        (O.surface.restrict ((unitCell z).square x.1)) := hq1.const_mul _
    have j2 : Integrable (fun y => b y * w x)
        (O.surface.restrict ((unitCell z).square x.1)) := hb1.mul_const _
    have j3 : Integrable (fun y => v x * q y + w x * b y)
        (O.surface.restrict ((unitCell z).square x.1)) := j1.add (hb1.const_mul _)
    have h4 : Integrable
        (fun y => (ψ ((unitCell z).position x.1) - χ y) * (v x * q y + w x * b y))
        (O.surface.restrict ((unitCell z).square x.1)) :=
      j3.bdd_mul (continuous_const.sub hχc).aestronglyMeasurable
        ((hclose x).mono fun y hy => (Real.norm_eq_abs _).trans_le hy)
    have h13 : Integrable (fun y => F1 y + χ y * ((v x - g y) * q y + (w x - e y) * b y))
        (O.surface.restrict ((unitCell z).square x.1)) := hF1x.add h3
    rw [← integral_add hF1x h3, ← integral_add h13 h4, ← integral_const_mul,
      ← integral_mul_const, ← integral_add j1 j2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hF1]
    ring
  have hsum1 : ∑ x : cutTerminals (unitCell z) n O,
      ∫ y in (unitCell z).square x.1, F1 y ∂O.surface =
      (∑ i, ∫ x in O.toSet, vgrad V.toFun χ i x * m x i) +
        (∑ i, ∫ x in O.toSet, vgrad W.toFun χ i x * j x i) +
        ((∫ x in O.toSet, χ x * vecDot (m x) (V.grad x)) +
          ∫ x in O.toSet, χ x * vecDot (j x) (W.grad x)) := by
    rw [← htil.sum F1 hF1μ, hF1, integral_add i1 i2, I1, I2]
    ring
  rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hsum1]
  exact final_algebra hκ0 hK0 hρ hH hrz hHC hV0' hV1 hV2 hB3 hB4

end HDHC
