module

public import HDHC.Statements.CellFour.NodeTestsCombine
import HDHC.Proofs.CellFour.NodeTestsCombine.Blocks

/-!
# Proof of `NodeTestsCombine.Stmt`

The test `i` gets the weight `√(s i)`; the voltages are the blocks of the weighted voltages, the
multipliers are those of all tests, and the test function acts block by block.
-/

@[expose] public section

open Matrix

namespace HDHC

theorem NodeTestsCombine.proof : NodeTestsCombine.Stmt := by
  intro d n b N K κ B hκ ι _ mc mh D w s hD hw hs
  obtain ⟨k, _, J, -⟩ := CellA.NodeTestsCombine.exists_blocks mc
  obtain ⟨kh, eh, Jh, hJh⟩ := CellA.NodeTestsCombine.exists_blocks mh
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ i, c i = √(s i) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ i, 0 ≤ c i := fun i => hc i ▸ Real.sqrt_nonneg _
  have hc2 : ∀ i, c i ^ 2 = s i := fun i => by rw [hc, Real.sq_sqrt (hs i)]
  obtain ⟨G, hG⟩ : ∃ G : Vec d → Volt k → Volt k, G = fun x a =>
      J (WithLp.toLp 2 fun i => c i • (D i).G x ((c i)⁻¹ • J.symm a i)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : NodeTest d n b N k kh, E =
      ⟨CellA.NodeTestsCombine.blocks J c fun i => (D i).fc,
        CellA.NodeTestsCombine.blocks Jh c fun i => (D i).fh, G,
        fun α => (D (eh α).1).ℓ (eh α).2, √(∑ i, c i ^ 2 * (D i).δ ^ 2)⟩ := ⟨_, rfl⟩
  have hfc : E.fc = CellA.NodeTestsCombine.blocks J c fun i => (D i).fc := by rw [hE]
  have hfh : E.fh = CellA.NodeTestsCombine.blocks Jh c fun i => (D i).fh := by rw [hE]
  have hEG : E.G = G := by rw [hE]
  have hδ : E.δ = √(∑ i, c i ^ 2 * (D i).δ ^ 2) := by rw [hE]
  have hℓ : E.ℓ = fun α => (D (eh α).1).ℓ (eh α).2 := by rw [hE]
  have hproduct : E.product = CellA.NodeTestsCombine.blocks Jh c fun i => (D i).product := by
    funext q
    refine PiLp.ext fun α => ?_
    simp only [NodeTest.product, hℓ, hfh, CellA.NodeTestsCombine.blocks, hJh, PiLp.smul_apply,
      smul_eq_mul]
    ring
  refine ⟨k, kh, E, CellA.NodeTestsCombine.blocks J c w, ?_, ?_, ?_, fun T => ?_, fun t T => ?_,
    fun C₀ t P Mm => ?_⟩
  · refine ⟨?_, hδ ▸ Real.sqrt_nonneg _, ?_, fun p hp => ?_, fun α => ?_⟩
    · rw [hfc]
      exact CellA.NodeTestsCombine.areaMean_blocks J c (fun i => onTerminals (D i).fc)
        fun i => (hD i).mean
    · rw [hEG, hG, hδ]
      exact CellA.NodeTestsCombine.isTestFunction J hκ c _ hc0 _ fun i => (hD i).isTest
    · have h : ∀ i, c i • (D i).fh (Sum.inr p) = 0 := fun i => by
        rw [(hD i).eq_zero p hp, smul_zero]
      simp only [hfh, CellA.NodeTestsCombine.blocks, h]
      exact Jh.map_zero
    · rw [hℓ]
      exact (hD _).isMultiplier _
  · exact CellA.NodeTestsCombine.areaMean_blocks J c (fun i => onTerminals (w i)) hw
  · have h : areaNormSq (onTerminals E.fc) = ∑ i, c i ^ 2 * areaNormSq (onTerminals (D i).fc) := by
      rw [hfc]
      exact CellA.NodeTestsCombine.areaNormSq_blocks J c fun i => onTerminals (D i).fc
    rw [NodeTest.defect, h, hδ,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NodeTest.defect, hc2]
    ring
  · have h1 : (fun q => E.fc q + CellA.NodeTestsCombine.blocks J c w q + E.G q.point (E.fc q))
        = CellA.NodeTestsCombine.blocks J c
          fun i q => (D i).fc q + w i q + (D i).G q.point ((D i).fc q) := by
      funext q
      have h2 : ∀ i, c i • (D i).G q.point ((c i)⁻¹ • c i • (D i).fc q)
          = c i • (D i).G q.point ((D i).fc q) := by
        intro i
        rcases eq_or_ne (c i) 0 with h | h
        · simp [h]
        · rw [inv_smul_smul₀ h]
      simp only [hfc, hEG, hG, CellA.NodeTestsCombine.blocks, J.symm_apply_apply, h2, ← map_add]
      refine congrArg J (PiLp.ext fun i => ?_)
      simp only [PiLp.add_apply, smul_add]
    have h3 : (fun q => E.fh q + B⁻¹ • E.product q)
        = CellA.NodeTestsCombine.blocks Jh c fun i q => (D i).fh q + B⁻¹ • (D i).product q := by
      funext q
      simp only [hfh, hproduct, CellA.NodeTestsCombine.blocks, ← map_smul, ← map_add]
      refine congrArg Jh (PiLp.ext fun i => ?_)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_add, smul_comm (B⁻¹)]
    rw [NodeTest.load, h1, h3, hfc, hfh, CellA.NodeTestsCombine.pairing_blocks,
      CellA.NodeTestsCombine.pairing_blocks, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NodeTest.load, hc2, mul_add]
  · simp only [NodeTest.parentLoad, energy, hfc, CellA.NodeTestsCombine.pairing_blocks, hc2,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h1 : ∀ f : ∀ i, RefinedVertex d n b N → Volt (mc i),
        onTerminals (CellA.NodeTestsCombine.blocks J c f)
          = CellA.NodeTestsCombine.blocks J c fun i => onTerminals (f i) := fun _ => rfl
    simp only [parentBias, nodeEnergy, energy, hfc, CellA.NodeTestsCombine.nodeDeviation_blocks, h1,
      CellA.NodeTestsCombine.pairing_blocks, hc2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [mul_add]
      ring_nf

end HDHC
