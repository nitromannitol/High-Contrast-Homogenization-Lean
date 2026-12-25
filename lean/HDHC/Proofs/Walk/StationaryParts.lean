module

public import HDHC.Statements.Walk.StationaryParts
public import HDHC.Statements.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.StationaryParts.Faces
public import HDHC.Proofs.Walk.LossMoments.Weights
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Stationary integration by parts: proof

Target `HDHC.StationaryParts.Stmt`. The currents of the negative faces of `C_0` are moved to the
positive faces of the neighbors by the shift, which preserves the law. The statement of
`GlobalNetwork` gives the operator of the joined network as the sum of the cell maps.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace WalkW7

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {s : WalkConst} {K U : ℝ}

theorem integral_comp_shift (hE : E.IsEnvironment s K U) (a : Fin d → ℤ) {f : Sample d S → ℝ}
    (hf : AEStronglyMeasurable f E.law) : ∫ x, f (shiftSample a x) ∂E.law = ∫ x, f x ∂E.law := by
  have h := measurePreserving_shift hE a
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable (by rwa [h.map_eq])).symm

/-- The cell maps of all cells are networks. -/
theorem ae_isNetwork (hE : E.IsEnvironment s K U) :
    ∀ᵐ x ∂E.law, ∀ z, IsNetwork (E.map (x z)) :=
  hE.isNetworkField.mono fun _ hx z => (hx.regular z).isNetwork

/-- The entries of the cell maps are bounded by the rate bound. -/
theorem ae_abs_map_le (hE : E.IsEnvironment s K U) :
    ∀ᵐ x ∂E.law, ∀ z a b, |E.map (x z) a b| ≤ E.rateBound * contactArea d n :=
  hE.isNetworkField.mono fun _ hx z a b =>
    abs_entry_le_of_diag_le (hx.regular z).isNetwork (hx.rate_le z) a b

theorem measurable_map_entry (hE : E.IsEnvironment s K U) (z : Fin d → ℤ) (a b : Terminal d n) :
    Measurable fun x : Sample d S => E.map (x z) a b :=
  (hE.measurable_map a b).comp (measurable_pi_apply z)

/-- The part of (5.11)-ibp for arbitrary stationary currents. -/
theorem parts_of_current (hE : E.IsEnvironment s K U) {ψ : Sample d S → Contact d n → ℝ}
    (hψ : ∀ y, MemLp (fun x => ψ x y) 2 E.law) (hψs : IsStationaryFun E.law ψ)
    {h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ} (hh : IsStationaryCurrent E.law h)
    (hh2 : ∀ a, MemLp (fun x => h x 0 a) 2 E.law) :
    Integrable (fun x => faceSum 0 fun y => ψ x y * glueSum (h x) y) E.law ∧
      Integrable (fun x => h x 0 ⬝ᵥ cellVolt (ψ x) 0) E.law ∧
      ∫ x, faceSum 0 (fun y => ψ x y * glueSum (h x) y) ∂E.law =
        ∫ x, h x 0 ⬝ᵥ cellVolt (ψ x) 0 ∂E.law := by
  set t : FacePlace d n → Terminal d n := fun p => ⟨p.1, true, p.2⟩ with ht
  set f : FacePlace d n → Terminal d n := fun p => ⟨p.1, false, p.2⟩ with hf
  set e : FacePlace d n → Fin d → ℤ := fun p => Pi.single p.1 1 with he
  set f1 : FacePlace d n → Sample d S → ℝ := fun p x => h x 0 (t p) * ψ x (0, p) with hf1
  set f2 : FacePlace d n → Sample d S → ℝ :=
    fun p x => h x (e p) (f p) * ψ x (0, p) with hf2
  set g2 : FacePlace d n → Sample d S → ℝ :=
    fun p x => h x 0 (f p) * ψ x (-e p, p) with hg2
  have h1 : ∀ p, Integrable (f1 p) E.law := fun p => (hh2 (t p)).integrable_mul (hψ (0, p))
  have hg : ∀ p, Integrable (g2 p) E.law := fun p => (hh2 (f p)).integrable_mul (hψ (-e p, p))
  have hshift : ∀ p, f2 p =ᵐ[E.law] fun x => g2 p (shiftSample (e p) x) := by
    intro p
    filter_upwards [hh (e p), hψs (e p)] with x hx hx'
    have h3 : shiftContact (e p) (-e p, p) = ((0, p) : Contact d n) :=
      Prod.ext (neg_add_cancel _) rfl
    simp only [hf2, hg2, hx, hx', h3, zero_add]
  have h2 : ∀ p, Integrable (f2 p) E.law := fun p =>
    ((measurePreserving_shift hE (e p)).integrable_comp_of_integrable (hg p)).congr
      (hshift p).symm
  have h4 : ∀ p, ∫ x, f2 p x ∂E.law = ∫ x, g2 p x ∂E.law := fun p =>
    (integral_congr_ae (hshift p)).trans (integral_comp_shift hE (e p) (hg p).1)
  have hL : (fun x => faceSum 0 fun y => ψ x y * glueSum (h x) y) =
      fun x => ∑ p, (f1 p x + f2 p x) := by
    funext x
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [glueSum_eq_add, zero_add]
    simp only [hf1, hf2, ht, hf, he]
    ring
  have hR : (fun x => h x 0 ⬝ᵥ cellVolt (ψ x) 0) = fun x => ∑ p, (f1 p x + g2 p x) := by
    funext x
    rw [dotProduct, sum_terminal]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hf1, hg2, ht, hf, he, cellVolt, glue_positive, glue_negative, zero_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]; exact integrable_finsetSum _ fun p _ => (h1 p).add (h2 p)
  · rw [hR]; exact integrable_finsetSum _ fun p _ => (h1 p).add (hg p)
  · rw [hL, hR, integral_finsetSum _ fun p _ => (h1 p).fun_add (h2 p),
      integral_finsetSum _ fun p _ => (h1 p).fun_add (hg p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_add (h1 p) (h2 p), integral_add (h1 p) (hg p), h4 p]

end WalkW7

open WalkW7 in
theorem StationaryParts.proof_of (hgn : GlobalNetwork.Stmt) : StationaryParts.Stmt := by
  intro d s hd n S _ _ E K U _hK _hU hE ψ hψ hψs
  refine ⟨fun h hh hh2 => parts_of_current hE hψ hψs hh hh2, fun v hv hv2 => ?_⟩
  set h : Sample d S → (Fin d → ℤ) → Terminal d n → ℝ :=
    fun x z => E.map (x z) *ᵥ cellVolt (v x) z with hh
  -- a voltage may be replaced by one with the same differences
  have hconst : ∀ (A : CellMap d n), IsNetwork A → ∀ (w w' : Terminal d n → ℝ) (c : ℝ),
      (∀ a, w a = w' a + c) → A *ᵥ w = A *ᵥ w' := by
    intro A hA w w' c hw
    funext a
    simp only [mulVec, dotProduct, hw, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hA.row_sum, zero_mul, add_zero]
  have hcur : IsStationaryCurrent E.law h := by
    intro a
    filter_upwards [hv a, ae_isNetwork hE] with x hx hA z b
    have h1 : E.map (x (z + a)) *ᵥ cellVolt (v (shiftSample a x)) z =
        E.map (x (z + a)) *ᵥ cellVolt (v x) (z + a) := by
      refine hconst _ (hA _) _ _ (v (shiftSample a x) (glue z b) - v x (glue (z + a) b)) fun c => ?_
      have := hx (glue z c) (glue z b)
      rw [shiftContact_glue, shiftContact_glue] at this
      simp only [cellVolt]
      linarith
    exact congrFun h1 b
  have hmem : ∀ a, MemLp (fun x => h x 0 a) 2 E.law := by
    intro a
    have h1 : ∀ c, MemLp (fun x => E.map (x 0) a c * (cellVolt (v x) 0 c - cellVolt (v x) 0 a))
        2 E.law := by
      intro c
      refine (hv2 c a).of_le_mul (c := E.rateBound * contactArea d n)
        ((measurable_map_entry hE 0 a c).aestronglyMeasurable.mul
          (hv2 c a).aestronglyMeasurable) ?_
      filter_upwards [ae_abs_map_le hE] with x hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hx 0 a c) (norm_nonneg _)
    refine (memLp_finsetSum Finset.univ fun c _ => h1 c).ae_eq ?_
    filter_upwards [ae_isNetwork hE] with x hA
    refine (Finset.sum_congr rfl fun c _ => mul_sub _ _ _).trans ?_
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (hA 0).row_sum, zero_mul, sub_zero]
    rfl
  obtain ⟨h1, -, h3⟩ := parts_of_current hE hψ hψs hcur hmem
  have hop : (fun x => faceSum 0 fun y => ψ x y * glueSum (h x) y) =ᵐ[E.law]
      fun x => faceSum 0 fun y => ψ x y * (globalNet (E.field x)).op (v x) y := by
    filter_upwards [ae_isNetwork hE] with x hA
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [(hgn d n hd (E.field x) hA).2.2.1 (v x)]
    rfl
  exact ⟨h1.congr hop, (integral_congr_ae hop).symm.trans h3⟩

end HDHC
