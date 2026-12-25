module

public import HDHC.Statements.CellFour.ContactRefinement
public import HDHC.Proofs.CellFour.ContactRefinement.Pairing

/-!
# Refining the contacts for a fixed solution

Target: `HDHC.ContactRefinement.Stmt`, proved as `HDHC.ContactRefinement.proof`. The squares are
faces of small cubes, so the averages of the trace are close to it
(`ContactRefinement/Average.lean`). The weak equations give the convergence of the forward
extensions without compactness (`ContactRefinement/Limit.lean`), and then that of the pairings
(`ContactRefinement/Pairing.lean`).
-/

public section

open MeasureTheory Filter Matrix
open scoped Topology

namespace HDHC

open CellB.ContactRefinement

theorem ContactRefinement.proof : ContactRefinement.Stmt := by
  intro d _ a ha m u g hu hg Λ hΛ z hz ue ge hF
  have ha' : IsEllipticOn (cell d).toBox.toSet a := ha
  have hO : (cell d).toBox.IsNondegenerate := cell_nondegenerate
  have hext := fun i => extension_tendsto ha' (hu i) (hg i) (fun k x => z k x i)
    (fun k x => hz k x i) (fun k => ue k i) (fun k => ge k i) (fun k => hF k i)
  have hpair : ∀ (W : Vec d → Volt m → Volt m) (l₀ l₁ : ℝ), IsSmoothMap W →
      (∀ i, HasLinearGrowth (closedCell d) l₀ l₁ fun x b => W x b i) →
        Tendsto (fun k => pairing (Λ k) (fun x => W x.point (z k x)) (z k)) atTop
          (𝓝 (∫ x in (cell d).toBox.toSet, testDensity a W u x)) := by
    intro W l₀ l₁ hW hgr
    have hWi : ∀ i, IsSmoothMap fun x b => W x b i := fun i => (contDiff_piLp 2).1 hW i
    have hgr' : ∀ i, HasLinearGrowth (cell d).toBox.closedSet l₀ l₁ fun x b => W x b i := by
      rw [cell_closedSet]
      exact hgr
    have hcomp := fun i => Composition.proof d m (cell d).toBox hO (fun x b => W x b i) l₀ l₁
      (hWi i) (hgr' i)
    choose w hwf hwg hwt using fun k i => (hcomp i).1 (ue k) (ge k) fun j => (hF k j).trace
    choose w' hw'f hw'g _ using fun i => (hcomp i).1 u g hg
    have hconv : ∀ i, TendstoH1 (fun k => w k i) (w' i) := fun i =>
      ((hcomp i).2 ue u ge g (fun k j => (hF k j).trace) hg (fun j => (hext j).1)
        (fun k => w k i) (w' i) (fun k => hwf k i) (fun k => hwg k i) (hw'f i) (hw'g i)).1
    have hsplit : ∀ k, pairing (Λ k) (fun x => W x.point (z k x)) (z k) =
        (∑ i, ∫ x in (cell d).toBox.toSet,
          vecDot ((w k i).grad x) (matVecMul (a x) ((ue k i).grad x))) +
        ∑ i, ∑ x : Terminal d k, (mesh k)⁻¹ * ∫ y in (cell d).square x,
          (W x.point (z k x) i - W y (voltOf (ge k) y) i) * (z k x i - ge k i y)
            ∂(cell d).toBox.surface := by
      intro k
      rw [pairing_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hF k i).weak (w k i) _ (hwt k i), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [robin_apply ha' (hΛ k) (hF k i) x]
      change _ = (mesh k)⁻¹ * (∫ y in (cell d).square x,
        W y (voltOf (ge k) y) i * (z k x i - ge k i y) ∂(cell d).toBox.surface) + _
      rw [← mul_add, mul_left_comm, ← integral_const_mul]
      congr 1
      have i1 : MemLp (fun y => z k x i - ge k i y) 2 (cell d).toBox.surface :=
        (memLp_const _).sub (hF k i).trace.memL2
      have i2 : Integrable (fun y => W y (voltOf (ge k) y) i * (z k x i - ge k i y))
          (cell d).toBox.surface := (hwt k i).memL2.integrable_mul i1
      have i3 : Integrable (fun y => (W x.point (z k x) i - W y (voltOf (ge k) y) i) *
          (z k x i - ge k i y)) (cell d).toBox.surface :=
        ((memLp_const _).sub (hwt k i).memL2).integrable_mul i1
      rw [← integral_add i2.restrict i3.restrict]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      ring
    have h1 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      tendsto_flux ha' (hext i).1 (hconv i)
    have h2 := remainder_tendsto (l₀ := l₀) (l₁ := l₁) (g := g) (fun i => (hg i).memL2) z ge
      (fun k i => (hF k i).trace.memL2) (fun k x i => W x.point (z k x) i)
      (fun k i y => W y (voltOf (ge k) y) i) (fun k i => (hwt k i).memL2)
      (fun k x y hy i => by
        have hyc := (C6.square_subset_cell_boundary 0 x hy).1
        have hxc : x.point ∈ (cell d).toBox.closedSet := by
          rw [cell_closedSet]
          exact point_mem_closedCell x
        refine (abs_sub_le_of_growth (hWi i) (hgr' i) hxc hyc _ _).trans
          (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
        rw [norm_sub_rev, ← position_eq]
        exact C6.abs_sub_position_le hy)
      (fun i => average_tendsto (hg i) (fun k x => z k x i) fun k x => hz k x i)
      (fun i => (hext i).2)
    have h3 := h1.add h2
    rw [add_zero] at h3
    have e : ∫ x in (cell d).toBox.toSet, testDensity a W u x = ∑ i, ∫ x in (cell d).toBox.toSet,
        vecDot ((w' i).grad x) (matVecMul (a x) ((u i).grad x)) := by
      rw [← integral_finsetSum _ fun i _ =>
        C3.integrable_flux ha' (w' i).gradMemL2 (u i).gradMemL2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [testDensity, hw'g]
    rw [e]
    exact h3.congr fun k => (hsplit k).symm
  refine ⟨fun i => (hext i).1, fun i => (hext i).2, hpair, ?_⟩
  have hsm : IsSmoothMap fun (_ : Vec d) (b : Volt m) => b := contDiff_snd
  have hproj : ∀ (i : Fin m) (c : Volt m),
      HasFDerivAt (fun b : Volt m => b i) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i) c :=
    fun i c =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin m => ℝ) i).hasFDerivAt
  have h := hpair (fun _ b => b) 1 0 hsm fun i => by
    constructor
    · intro x _ c
      rw [(hproj i c).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]
      exact PiLp.norm_apply_le v i
    · intro x _ c
      simp
  have e : ∫ x in (cell d).toBox.toSet, testDensity a (fun _ b => b) u x =
      gradEnergy (cell d).toBox.toSet a u := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext j
    simp [compGrad, (hproj i _).fderiv, Finset.sum_ite_eq]
  rw [e] at h
  exact h

end HDHC
