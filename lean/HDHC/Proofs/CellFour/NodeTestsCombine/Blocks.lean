module

public import HDHC.Defs.Cell.RefinedTests
public import HDHC.Defs.Network.Facts
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Blocks of voltages for `NodeTestsCombine`

The voltages with blocks of sizes `m i`, identified with the voltages with `k` components by an
isometry which keeps the coordinates; the pairings and norms of weighted blocks; and the test
function which acts block by block.
-/

@[expose] public section

open Matrix

namespace HDHC.CellA

/-- The voltages with blocks of sizes `m i` are the voltages with `k` components. -/
theorem NodeTestsCombine.exists_blocks {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    ∃ (k : ℕ) (e : Fin k ≃ Σ i, Fin (m i)) (J : PiLp 2 (fun i => Volt (m i)) ≃ₗᵢ[ℝ] Volt k),
      ∀ u α, J u α = u (e α).1 (e α).2 :=
  ⟨Fintype.card (Σ i, Fin (m i)), (Fintype.equivFin (Σ i, Fin (m i))).symm,
    (LinearIsometryEquiv.piLpCurry ℝ 2 fun (_ : ι) (_ : Fin _) => ℝ).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (Σ i, Fin (m i)))),
    fun _ _ => rfl⟩

variable {ι : Type*} [Fintype ι] {m : ι → ℕ} {k d n : ℕ}
  (J : PiLp 2 (fun i => Volt (m i)) ≃ₗᵢ[ℝ] Volt k)

/-- The voltage with the blocks `c i • f i`. -/
noncomputable def NodeTestsCombine.blocks {α : Type*} (c : ι → ℝ) (f : ∀ i, α → Volt (m i))
    (x : α) : Volt k :=
  J (WithLp.toLp 2 fun i => c i • f i x)

theorem NodeTestsCombine.inner_blocks (u v : PiLp 2 (fun i => Volt (m i))) :
    inner ℝ (J u) (J v) = ∑ i, inner ℝ (u i) (v i) := by
  rw [J.inner_map_map, PiLp.inner_apply]

theorem NodeTestsCombine.norm_sq_blocks (u : PiLp 2 (fun i => Volt (m i))) :
    ‖J u‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [J.norm_map, PiLp.norm_sq_eq_of_L2]

theorem NodeTestsCombine.pairing_blocks {X : Type*} [Fintype X] (Λ : Matrix X X ℝ) (c : ι → ℝ)
    (g f : ∀ i, X → Volt (m i)) :
    pairing Λ (NodeTestsCombine.blocks J c g) (NodeTestsCombine.blocks J c f)
      = ∑ i, c i ^ 2 * pairing Λ (g i) (f i) := by
  have h : ∀ i, c i ^ 2 * pairing Λ (g i) (f i)
      = ∑ x, ∑ y, Λ x y * inner ℝ (c i • g i x) (c i • f i y) := by
    intro i
    simp only [pairing, Finset.mul_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [h]
  simp only [pairing, NodeTestsCombine.blocks, NodeTestsCombine.inner_blocks, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_comm).trans rfl

theorem NodeTestsCombine.areaNormSq_blocks (c : ι → ℝ) (f : ∀ i, Terminal d n → Volt (m i)) :
    areaNormSq (NodeTestsCombine.blocks J c f) = ∑ i, c i ^ 2 * areaNormSq (f i) := by
  simp only [areaNormSq, NodeTestsCombine.blocks, NodeTestsCombine.norm_sq_blocks, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- A linear combination of blocks is the blocks of the linear combinations. -/
theorem NodeTestsCombine.sum_smul_blocks {α β : Type*} (s : Finset β) (a : β → ℝ) (y : β → α)
    (c : ι → ℝ) (f : ∀ i, α → Volt (m i)) :
    ∑ b ∈ s, a b • NodeTestsCombine.blocks J c f (y b)
      = NodeTestsCombine.blocks J c (fun i (_ : Unit) => ∑ b ∈ s, a b • f i (y b)) () := by
  simp only [NodeTestsCombine.blocks, ← map_smul, ← map_sum]
  refine congrArg J (PiLp.ext fun i => ?_)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_comm _ _ _

theorem NodeTestsCombine.areaMean_blocks (c : ι → ℝ) (f : ∀ i, Terminal d n → Volt (m i))
    (hf : ∀ i, areaMean (f i) = 0) : areaMean (NodeTestsCombine.blocks J c f) = 0 := by
  have h : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] (g : Terminal d n → W),
      (2 * (d : ℝ))⁻¹ • ∑ x, contactArea d n • g x
        = ∑ x, ((2 * (d : ℝ))⁻¹ * contactArea d n) • g (id x) := by
    intro W _ _ g
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
  have h0 : (fun i (_ : Unit) => ∑ x : Terminal d n,
      ((2 * (d : ℝ))⁻¹ * contactArea d n) • f i (id x)) = fun i (_ : Unit) => (0 : Volt (m i)) := by
    funext i _
    rw [← h]
    exact hf i
  have h1 : areaMean (NodeTestsCombine.blocks J c f)
      = ∑ x, ((2 * (d : ℝ))⁻¹ * contactArea d n) • NodeTestsCombine.blocks J c f (id x) := h _
  rw [h1, NodeTestsCombine.sum_smul_blocks, h0]
  simp only [NodeTestsCombine.blocks, smul_zero]
  exact J.map_zero

theorem NodeTestsCombine.nodeDeviation_blocks {b N : ℕ}
    (Mm : Matrix (InnerNode d b N) (Terminal d n) ℝ) (c : ι → ℝ)
    (f : ∀ i, RefinedVertex d n b N → Volt (m i)) :
    nodeDeviation Mm (NodeTestsCombine.blocks J c f)
      = ∑ i, c i ^ 2 * nodeDeviation Mm (f i) := by
  have h : ∀ p, ‖NodeTestsCombine.blocks J c f (Sum.inr p)
      - nodeMean Mm (onTerminals (NodeTestsCombine.blocks J c f)) p‖ ^ 2
      = ∑ i, c i ^ 2 * ‖f i (Sum.inr p) - nodeMean Mm (onTerminals (f i)) p‖ ^ 2 := by
    intro p
    have h1 : nodeMean Mm (onTerminals (NodeTestsCombine.blocks J c f)) p
        = NodeTestsCombine.blocks J c
          (fun i (_ : Unit) => nodeMean Mm (onTerminals (f i)) p) () :=
      NodeTestsCombine.sum_smul_blocks J Finset.univ (fun x => Mm p x) Sum.inl c f
    rw [h1]
    simp only [NodeTestsCombine.blocks, ← map_sub, NodeTestsCombine.norm_sq_blocks]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.sub_apply]
    dsimp only
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [nodeDeviation, h, Finset.mul_sum]
  exact Finset.sum_comm

/-- The test function which acts on every block by its own test function is a test function, with
the constant `δ² = ∑ (c i)² δ_i²`. -/
theorem NodeTestsCombine.isTestFunction {κ : ℝ} (hκ : 0 ≤ κ) (c δ : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    (G : ∀ i, Vec d → Volt (m i) → Volt (m i))
    (hG : ∀ i, IsTestFunction κ (1 / 4) (δ i) (G i)) :
    IsTestFunction κ (1 / 4) (√(∑ i, c i ^ 2 * δ i ^ 2))
      (fun x a => J (WithLp.toLp 2 fun i => c i • G i x ((c i)⁻¹ • J.symm a i))) := by
  obtain ⟨π, hπ⟩ : ∃ π : ∀ i, Volt k →L[ℝ] Volt (m i), ∀ i a, π i a = J.symm a i :=
    ⟨fun i => (PiLp.proj 2 (fun i => Volt (m i)) i).comp
      (J.symm.toContinuousLinearEquiv : Volt k →L[ℝ] _), fun _ _ => rfl⟩
  simp only [← hπ]
  have hsplit : ∀ a, J (WithLp.toLp 2 fun i => π i a) = a := by
    intro a
    have : (WithLp.toLp 2 fun i => π i a) = J.symm a := PiLp.ext fun i => hπ i a
    rw [this, J.apply_symm_apply]
  have hnorm : ∀ a, ‖a‖ ^ 2 = ∑ i, ‖π i a‖ ^ 2 := by
    intro a
    conv_lhs => rw [← hsplit a]
    rw [NodeTestsCombine.norm_sq_blocks]
  have hcancel : ∀ i (v : Volt (m i)), c i * ‖(c i)⁻¹ • v‖ ≤ ‖v‖ := by
    intro i v
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hc0 i)), ← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) mul_inv_le_one
  refine ⟨?_, ?_, ?_⟩
  · -- the potential
    choose Φ hΦ using fun i => (hG i).isGradient
    refine ⟨fun x a => ∑ i, c i ^ 2 * Φ i x ((c i)⁻¹ • π i a), fun x hx a => ?_⟩
    have h1 : ∀ i, HasFDerivAt (fun a => c i ^ 2 * Φ i x ((c i)⁻¹ • π i a))
        (c i ^ 2 • (InnerProductSpace.toDual ℝ (Volt (m i))
          (G i x ((c i)⁻¹ • π i a))).comp ((c i)⁻¹ • π i)) a := fun i =>
      ((hΦ i x hx _).hasFDerivAt.comp a ((c i)⁻¹ • π i).hasFDerivAt).const_mul (c i ^ 2)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun b => ?_
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    conv_rhs => rw [← hsplit b]
    rw [NodeTestsCombine.inner_blocks]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : c i ^ 2 * (c i)⁻¹ = c i := by rw [sq, mul_self_mul_inv]
    rw [real_inner_smul_right, real_inner_smul_left, ← mul_assoc, h2]
  · -- Lipschitz in the voltage
    intro x hx a b
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← map_sub, NodeTestsCombine.norm_sq_blocks, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow, map_sub]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [PiLp.sub_apply]
    dsimp only
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hc0 i)]
    refine (mul_le_mul_of_nonneg_left ((hG i).lipschitz x hx _ _) (hc0 i)).trans ?_
    have h1 := hcancel i (π i a - π i b)
    rw [← smul_sub]
    linear_combination 1 / 4 * h1
  · -- Lipschitz in the position
    intro x hx y hy a
    have hd := eucDist_nonneg x y
    obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ ι, p = WithLp.toLp 2 fun i => c i * δ i := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ ι, q = WithLp.toLp 2 fun i => ‖π i a‖ := ⟨_, rfl⟩
    have hpn : ‖p‖ = √(∑ i, c i ^ 2 * δ i ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp only [hp, Real.norm_eq_abs, sq_abs, mul_pow]
    have hqn : ‖q‖ = ‖a‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [hq, norm_norm]
      rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
    have hblock : ∀ i, ‖c i • G i x ((c i)⁻¹ • π i a) - c i • G i y ((c i)⁻¹ • π i a)‖
        ≤ κ * eucDist x y * (p i + q i) := by
      intro i
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hc0 i)]
      refine (mul_le_mul_of_nonneg_left ((hG i).spatial x hx y hy _) (hc0 i)).trans ?_
      have h2 := mul_le_mul_of_nonneg_left (hcancel i (π i a)) (mul_nonneg hκ hd)
      simp only [hp, hq]
      linear_combination h2
    refine le_of_sq_le_sq ?_
      (mul_nonneg (mul_nonneg hκ hd) (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    have h1 : ‖J (WithLp.toLp 2 fun i => c i • G i x ((c i)⁻¹ • π i a))
        - J (WithLp.toLp 2 fun i => c i • G i y ((c i)⁻¹ • π i a))‖ ^ 2
        ≤ (κ * eucDist x y) ^ 2 * ‖p + q‖ ^ 2 := by
      rw [← map_sub, NodeTestsCombine.norm_sq_blocks, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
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

end HDHC.CellA
