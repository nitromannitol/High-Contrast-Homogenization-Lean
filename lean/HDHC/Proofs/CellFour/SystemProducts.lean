module

public import HDHC.Statements.CellFour.SystemProducts
import HDHC.Proofs.CellFour.NodeCubes.Points
import HDHC.Proofs.CellFour.SystemProducts.Algebra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of `SystemProducts.Stmt`

Target: `SystemProducts.Stmt` ((4.4); Proposition `c:p4.1i`, Step 1, *Products*). The conditions
(4.5a), (4.5b) are applied to the tests with `f_c = 0` and `f_h = f`.
-/

public section

open Matrix

namespace HDHC

namespace SystemProducts

private theorem isMultiplier_neg {d : ℕ} {m : Vec d → ℝ} (hm : IsMultiplier m) :
    IsMultiplier fun x => -m x := by
  refine ⟨fun x hx => by simpa using hm.abs_le x hx, fun x hx y hy => ?_⟩
  have := hm.lipschitz x hx y hy
  rwa [show -m x - -m y = -(m x - m y) by ring, abs_neg]

private theorem isMultiplier_sq {d : ℕ} {m : Vec d → ℝ} (hm : IsMultiplier m) :
    IsMultiplier fun x => 1 / 2 * (m x * m x) := by
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · have := abs_le.1 (hm.abs_le x hx)
    rw [abs_le]; constructor <;> nlinarith
  · have a := hm.lipschitz x hx y hy
    have b1 := abs_le.1 (hm.abs_le x hx)
    have b2 := abs_le.1 (hm.abs_le y hy)
    have : 1 / 2 * (m x * m x) - 1 / 2 * (m y * m y) = (m x + m y) / 2 * (m x - m y) := by ring
    rw [this, abs_mul]
    have c : |(m x + m y) / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1 * |m x - m y| := mul_le_mul_of_nonneg_right c (abs_nonneg _)
      _ ≤ _ := by linarith

/-- (4.4) from the conditions for the tests with `f_c = 0` and `δ = 0`. -/
private theorem hasNodeBound {d n b N k : ℕ} {T : RefinedMap d n b N} (hT : IsNetwork T) {B κ : ℝ}
    (hB : 4 ≤ B) (hκ : 0 ≤ κ)
    (h : ∀ (mh : ℕ) (D : NodeTest d n b N 0 mh), D.IsAdmissible κ k → D.δ = 0 →
      0 ≤ D.load B 0 T) :
    HasNodeBound k (8 * B) T := by
  have hB0 : 0 < B := by linarith
  let S : Submodule ℝ (RefinedVertex d n b N → ℝ) :=
    { carrier := {f | ∀ p : InnerNode d b N, p.depth ≤ k → f (Sum.inr p) = 0}
      add_mem' := fun hf hg p hp => by rw [Pi.add_apply, hf p hp, hg p hp, add_zero]
      zero_mem' := fun p _ => rfl
      smul_mem' := fun c f hf p hp => by rw [Pi.smul_apply, hf p hp, smul_zero] }
  let L : Set (RefinedVertex d n b N → ℝ) :=
    {l | ∃ m : Vec d → ℝ, IsMultiplier m ∧ l = fun q => m q.point}
  intro f hf m hm
  refine products hT hB S L ?_ ?_ ?_ f hf (fun q => m q.point) ⟨m, hm, rfl⟩
  · intro l _ f hf p hp
    rw [Pi.mul_apply, hf p hp, mul_zero]
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨⟨_, isMultiplier_neg hm, rfl⟩, ⟨_, isMultiplier_sq hm, rfl⟩⟩
  · rintro _ ⟨m, hm, rfl⟩ f hf
    let D : NodeTest d n b N 0 1 := ⟨0, fun q => WithLp.toLp 2 fun _ => f q, 0, fun _ => m, 0⟩
    have hD : D.IsAdmissible κ k := by
      refine ⟨Subsingleton.elim _ _, le_rfl,
        ⟨⟨fun _ _ => 0, fun _ _ a => hasGradientAt_const a (0 : ℝ)⟩,
          fun x _ a c => ?_, fun x _ y _ a => ?_⟩, fun p hp => ?_, fun _ => hm⟩
      · simp only [D, Pi.zero_apply, sub_self, norm_zero]; positivity
      · have := eucDist_nonneg x y
        simp only [D, Pi.zero_apply, sub_self, norm_zero]; positivity
      · ext i; simpa [D] using hf p hp
    have := h 1 D hD rfl
    have e : D.load B 0 T = energy T f + B⁻¹ * pairing T ((fun q => m q.point) * f) f := by
      have z : ∀ g f' : RefinedVertex d n b N → Volt 0, pairing T g f' = 0 := fun g f' => by
        simp [pairing, Subsingleton.elim _ (0 : Volt 0)]
      rw [NodeTest.load, z, zero_add]
      simp only [energy, pairing, D, NodeTest.product, PiLp.inner_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Finset.sum_singleton, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.mul_apply]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e] at this
    have h2 := mul_nonneg hB0.le this
    rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hB0.ne', one_mul] at h2

end SystemProducts

theorem SystemProducts.proof : SystemProducts.Stmt := by
  intro d n b N _ ι C₀ B ρ l li _ hB hl _ hli P Mm T Tc _ hT hTc hsys
  have hB0 : 0 < B := by linarith
  have a0 : ∀ (m : ℕ), areaMean (onTerminals (0 : RefinedVertex d n b N → Volt m)) = 0 := by
    intro m; simp [areaMean, onTerminals]
  refine ⟨?_, fun i => ?_⟩
  · refine SystemProducts.hasNodeBound (κ := (B * l)⁻¹) hT hB (inv_nonneg.2 (by positivity))
      fun mh D hD hδ => ?_
    have := hsys.parent 0 mh D 0 hD (a0 0)
    have e1 : parentBias C₀ (l / ρ) P Mm D 0 = 0 := by
      simp [parentBias, nodeEnergy, nodeDeviation, energy, pairing,
        Subsingleton.elim _ (0 : Volt 0)]
    have e2 : D.defect B = 0 := by
      simp [NodeTest.defect, hδ, areaNormSq, Subsingleton.elim _ (0 : Volt 0)]
    rwa [e1, e2, add_zero, add_zero] at this
  · have := (hli i).1
    refine SystemProducts.hasNodeBound (κ := (B * li i)⁻¹) (hTc i) hB
      (inv_nonneg.2 (by positivity)) fun mh D hD hδ => ?_
    have := hsys.child i 0 mh D 0 hD (a0 0)
    have e1 : D.parentLoad (li i / l) 0 T = 0 := by
      simp [NodeTest.parentLoad, energy, pairing, Subsingleton.elim _ (0 : Volt 0)]
    have e2 : D.defect B = 0 := by
      simp [NodeTest.defect, hδ, areaNormSq, Subsingleton.elim _ (0 : Volt 0)]
    rwa [e1, e2, add_zero, add_zero] at this

end HDHC
