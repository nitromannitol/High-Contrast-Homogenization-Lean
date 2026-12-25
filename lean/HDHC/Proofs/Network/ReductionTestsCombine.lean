module

public import HDHC.Statements.Network.ReductionTestsCombine
import HDHC.Proofs.Network.ReductionTestsSuffice.Constants
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Proof of `ReductionTestsCombine.Stmt`

Target: `ReductionTestsCombine.Stmt`. The components of the combined datum are the blocks of all
data, identified by an isometry `J` with `Volt k`.
-/

public section

open Matrix

namespace HDHC

private theorem load_eq {d n m : ℕ} (D : ReductionTest d n m) (T : CellMap d n) :
    D.load T = pairing T D.source D.f := rfl

/-- The voltages with blocks of sizes `m i` are the voltages with `k` components. -/
private theorem exists_blocks {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    ∃ k : ℕ, Nonempty (PiLp 2 (fun i => Volt (m i)) ≃ₗᵢ[ℝ] Volt k) :=
  ⟨Fintype.card (Σ i, Fin (m i)),
    ⟨(LinearIsometryEquiv.piLpCurry ℝ 2 fun (_ : ι) (_ : Fin _) => ℝ).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (Σ i, Fin (m i))))⟩⟩

section Blocks

variable {ι : Type*} [Fintype ι] {m : ι → ℕ} {k d n : ℕ}
  (J : PiLp 2 (fun i => Volt (m i)) ≃ₗᵢ[ℝ] Volt k)

/-- The voltage with the blocks `c i • f i`. -/
private noncomputable def blocks {α : Type*} (c : ι → ℝ) (f : ∀ i, α → Volt (m i)) (x : α) :
    Volt k :=
  J (WithLp.toLp 2 fun i => c i • f i x)

private theorem inner_blocks (u v : PiLp 2 (fun i => Volt (m i))) :
    inner ℝ (J u) (J v) = ∑ i, inner ℝ (u i) (v i) := by
  rw [J.inner_map_map, PiLp.inner_apply]

private theorem norm_sq_blocks (u : PiLp 2 (fun i => Volt (m i))) :
    ‖J u‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [J.norm_map, PiLp.norm_sq_eq_of_L2]

private theorem pairing_blocks {X : Type*} [Fintype X] (Λ : Matrix X X ℝ) (c : ι → ℝ)
    (g f : ∀ i, X → Volt (m i)) :
    pairing Λ (blocks J c g) (blocks J c f) = ∑ i, c i ^ 2 * pairing Λ (g i) (f i) := by
  have h : ∀ i, c i ^ 2 * pairing Λ (g i) (f i)
      = ∑ x, ∑ y, Λ x y * inner ℝ (c i • g i x) (c i • f i y) := by
    intro i
    rw [sq, mul_assoc, ← N1.pairing_smul_right, ← N1.pairing_smul_left]
    rfl
  simp only [h]
  simp only [pairing, blocks, inner_blocks, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_comm).trans rfl

private theorem areaNormSq_blocks (c : ι → ℝ) (f : ∀ i, Terminal d n → Volt (m i)) :
    areaNormSq (blocks J c f) = ∑ i, c i ^ 2 * areaNormSq (f i) := by
  simp only [areaNormSq, blocks, norm_sq_blocks, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

private theorem areaMean_blocks (c : ι → ℝ) (f : ∀ i, Terminal d n → Volt (m i))
    (hf : ∀ i, areaMean (f i) = 0) : areaMean (blocks J c f) = 0 := by
  have h : areaMean (blocks J c f)
      = J (∑ x, (2 * (d : ℝ))⁻¹ • contactArea d n • WithLp.toLp 2 fun i => c i • f i x) := by
    simp only [areaMean, blocks, map_sum, map_smul, Finset.smul_sum]
  have h0 : (∑ x, (2 * (d : ℝ))⁻¹ • contactArea d n • WithLp.toLp 2 fun i => c i • f i x)
      = 0 := by
    refine PiLp.ext fun i => ?_
    have h1 : (2 * (d : ℝ))⁻¹ • ∑ x, contactArea d n • f i x = 0 := hf i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.zero_apply]
    calc ∑ x, (2 * (d : ℝ))⁻¹ • contactArea d n • c i • f i x
        = c i • (2 * (d : ℝ))⁻¹ • ∑ x, contactArea d n • f i x := by
          rw [Finset.smul_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun x _ => by module
      _ = 0 := by rw [h1, smul_zero]
  rw [h, h0, map_zero]

end Blocks

theorem ReductionTestsCombine.proof : ReductionTestsCombine.Stmt := by
  intro d n κ hκ ι _ m D s hD hs
  obtain ⟨k, ⟨J⟩⟩ := exists_blocks m
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ i, c i = √(s i) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ i, 0 ≤ c i := fun i => hc i ▸ Real.sqrt_nonneg _
  have hc2 : ∀ i, c i ^ 2 = s i := fun i => by rw [hc, Real.sq_sqrt (hs i)]
  -- the blocks of a voltage, and the combined test function
  obtain ⟨π, hπ⟩ : ∃ π : ∀ i, Volt k →L[ℝ] Volt (m i), ∀ i a, π i a = J.symm a i :=
    ⟨fun i => (PiLp.proj 2 (fun i => Volt (m i)) i).comp
      (J.symm.toContinuousLinearEquiv : Volt k →L[ℝ] _), fun _ _ => rfl⟩
  have hsplit : ∀ a, J (WithLp.toLp 2 fun i => π i a) = a := by
    intro a
    have : (WithLp.toLp 2 fun i => π i a) = J.symm a := PiLp.ext fun i => hπ i a
    rw [this, J.apply_symm_apply]
  have hnorm : ∀ a, ‖a‖ ^ 2 = ∑ i, ‖π i a‖ ^ 2 := by
    intro a
    conv_lhs => rw [← hsplit a]
    rw [norm_sq_blocks]
  obtain ⟨G, hG⟩ : ∃ G : Vec d → Volt k → Volt k, ∀ x a,
      G x a = J (WithLp.toLp 2 fun i => c i • (D i).G x ((c i)⁻¹ • π i a)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = √(∑ i, s i * (D i).δ ^ 2) := ⟨_, rfl⟩
  have hδ2 : δ ^ 2 = ∑ i, s i * (D i).δ ^ 2 := by
    rw [hδ, Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hs i) (sq_nonneg _))]
  have hcancel : ∀ i (v : Volt (m i)), ‖c i • (c i)⁻¹ • v‖ ≤ ‖v‖ := by
    intro i v
    rw [smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (hc0 i) (inv_nonneg.2 (hc0 i)))]
    exact mul_le_of_le_one_left (norm_nonneg _) mul_inv_le_one
  have hadm : (⟨blocks J c fun i => (D i).z, blocks J c fun i => (D i).f, G, δ⟩ :
      ReductionTest d n k).IsAdmissible κ := by
    refine ⟨areaMean_blocks J c _ fun i => (hD i).mean_z,
      areaMean_blocks J c _ fun i => (hD i).mean_f, hδ ▸ Real.sqrt_nonneg _, ?_, ?_, ?_⟩
    · -- the potential
      choose Φ hΦ using fun i => (hD i).isTest.isGradient
      refine ⟨fun x a => ∑ i, s i * Φ i x ((c i)⁻¹ • π i a), fun x hx a => ?_⟩
      have h1 : ∀ i, HasFDerivAt (fun a => s i * Φ i x ((c i)⁻¹ • π i a))
          (s i • (InnerProductSpace.toDual ℝ (Volt (m i))
            ((D i).G x ((c i)⁻¹ • π i a))).comp ((c i)⁻¹ • π i)) a := fun i =>
        ((hΦ i x hx _).hasFDerivAt.comp a ((c i)⁻¹ • π i).hasFDerivAt).const_mul (s i)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun b => ?_
      simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      conv_rhs => rw [← hsplit b]
      rw [hG, inner_blocks]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : s i * (c i)⁻¹ = c i := by
        rw [← hc2, sq, mul_self_mul_inv]
      rw [real_inner_smul_right, real_inner_smul_left, ← mul_assoc, h2]
    · -- Lipschitz in the voltage
      intro x hx a b
      dsimp only
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hG, hG, ← map_sub, norm_sq_blocks, hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow, map_sub]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [PiLp.sub_apply]
      dsimp only
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hc0 i)]
      refine (mul_le_mul_of_nonneg_left ((hD i).isTest.lipschitz x hx _ _) (hc0 i)).trans ?_
      have h1 := hcancel i (π i a - π i b)
      rw [smul_smul, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (hc0 i) (inv_nonneg.2 (hc0 i)))] at h1
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hc0 i))]
      linear_combination 1 / 4 * h1
    · -- Lipschitz in the position
      intro x hx y hy a
      have hd := eucDist_nonneg x y
      obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ ι, p = WithLp.toLp 2 fun i => c i * (D i).δ :=
        ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ ι, q = WithLp.toLp 2 fun i => ‖π i a‖ := ⟨_, rfl⟩
      have hpn : ‖p‖ = δ := by
        rw [EuclideanSpace.norm_eq, hδ]
        simp only [hp, Real.norm_eq_abs, sq_abs, mul_pow, hc2]
      have hqn : ‖q‖ = ‖a‖ := by
        rw [EuclideanSpace.norm_eq]
        simp only [hq, norm_norm]
        rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
      have hblock : ∀ i, ‖c i • (D i).G x ((c i)⁻¹ • π i a) - c i • (D i).G y ((c i)⁻¹ • π i a)‖
          ≤ κ * eucDist x y * (p i + q i) := by
        intro i
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hc0 i)]
        refine (mul_le_mul_of_nonneg_left ((hD i).isTest.spatial x hx y hy _) (hc0 i)).trans ?_
        have h1 := hcancel i (π i a)
        rw [norm_smul, Real.norm_of_nonneg (hc0 i)] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ hd)
        simp only [hp, hq]
        linear_combination h2
      refine le_of_sq_le_sq ?_
        (mul_nonneg (mul_nonneg hκ hd) (add_nonneg (hδ ▸ Real.sqrt_nonneg _) (norm_nonneg _)))
      have h1 : ‖G x a - G y a‖ ^ 2 ≤ (κ * eucDist x y) ^ 2 * ‖p + q‖ ^ 2 := by
        rw [hG, hG, ← map_sub, norm_sq_blocks, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hblock i) 2
        rw [mul_pow] at h2
        rw [PiLp.add_apply, Real.norm_eq_abs, sq_abs]
        exact h2
      refine h1.trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg hκ hd) (norm_nonneg _)) ?_ 2
      rw [← hpn, ← hqn]
      exact mul_le_mul_of_nonneg_left (norm_add_le p q) (mul_nonneg hκ hd)
  refine ⟨k, _, hadm, fun P t b => ?_, fun T => ?_⟩
  · simp only [ReductionTest.bias, energy, pairing_blocks, areaNormSq_blocks, hc2, hδ2,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hsource : (⟨blocks J c fun i => (D i).z, blocks J c fun i => (D i).f, G, δ⟩ :
        ReductionTest d n k).source = blocks J c fun i => (D i).source := by
      funext x
      have h1 : ∀ i, π i (blocks J c (fun i => (D i).f) x) = c i • (D i).f x := by
        intro i
        rw [hπ, blocks, J.symm_apply_apply]
      have h2 : ∀ i, c i • (D i).G x.point ((c i)⁻¹ • c i • (D i).f x)
          = c i • (D i).G x.point ((D i).f x) := by
        intro i
        rcases eq_or_ne (c i) 0 with h | h
        · simp [h]
        · rw [inv_smul_smul₀ h]
      simp only [ReductionTest.source, hG]
      simp only [h1, h2]
      simp only [blocks, ← map_add]
      refine congrArg J (PiLp.ext fun i => ?_)
      simp only [PiLp.add_apply, ReductionTest.source, smul_add]
    simp only [load_eq, hsource, pairing_blocks, hc2]

end HDHC
