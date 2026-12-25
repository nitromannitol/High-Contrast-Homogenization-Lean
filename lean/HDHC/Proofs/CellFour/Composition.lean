module

public import HDHC.Statements.CellFour.Composition
public import HDHC.Proofs.Cell.TraceExists.Convergence
public import HDHC.Proofs.CellFour.Composition.Gradient

/-!
# Compositions of a function in `H¹` with a smooth map

Target: `HDHC.Composition.Stmt`, proved as `HDHC.Composition.proof`. For smooth functions the claims
are the chain rule. The maps `u ↦ W(x, u)` and `u ↦ ∂_x W + ∂_a W ∇u` are continuous from `H¹` to
`L²`, so Green's identity of the trace passes to the limit of a smooth approximation.
-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff

namespace HDHC

open CellB.Composition

variable {d m : ℕ}

/-! ## The lemma -/

theorem Composition.proof : Composition.Stmt := by
  intro d m O hO W l₀ l₁ hW hg
  have := CellC2.isFiniteMeasure_restrict_box O
  have hμv : ∀ᵐ x ∂volume.restrict O.toSet, x ∈ O.closedSet :=
    (ae_restrict_mem O.measurableSet_toSet).mono fun x hx => O.toSet_subset_closedSet hx
  have hμs : ∀ᵐ x ∂O.surface, x ∈ O.closedSet :=
    (O.ae_surface_mem_boundary hO).mono fun x hx => hx.1
  constructor
  · intro u g hu
    choose φ hφ h0 h1 h2 using fun i => TraceBasic.exists_smooth_trace_approx hO (hu i)
    set fn : ℕ → Fin m → Vec d → ℝ := fun n i => φ i n with hfn
    set Dn : ℕ → Fin m → Vec d → Vec d := fun n i y j => fderiv ℝ (φ i n) y (Pi.single j 1)
      with hDn
    have hfv : ∀ n i, MemLp (fn n i) 2 (volume.restrict O.toSet) := fun n i =>
      CellC2.memLp_box_of_continuous O (hφ i n).continuous
    have hfs : ∀ n i, MemLp (fn n i) 2 O.surface := fun n i =>
      O.memLp_surface_of_continuousOn hO (hφ i n).continuous.continuousOn 2
    have hDv : ∀ n i k, MemLp (fun x => Dn n i x k) 2 (volume.restrict O.toSet) := fun n i k =>
      CellC2.memLp_box_of_continuous O
        (((hφ i n).continuous_fderiv (by simp)).clm_apply continuous_const)
    have hu2 := fun i => (u i).memL2
    have huD := fun i k => (u i).gradMemL2 k
    have hg2 := fun i => (hu i).memL2
    have hw := memLp hW hg hO hμv hu2
    have hDw := grad_memLp hW hg hO hμv hu2 huD
    have hgW := memLp hW hg hO hμs hg2
    have hid : ∀ Φ : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) Φ →
        ∫ x in O.toSet, (W x (valueOf u x) * divergence Φ x + vecDot (compGrad W u x) (Φ x)) =
          ∫ x, W x (voltOf g x) * vecDot (Φ x) (O.outerNormal x) ∂O.surface := by
      intro Φ hΦ
      refine CellC2.green_of_tendsto hO (wn := fun n x => W x (voltOf (fn n) x))
        (Dwn := fun n => gradComp W (fn n) (Dn n))
        (gn := fun n x => W x (voltOf (fn n) x))
        (fun n => memLp hW hg hO hμv (hfv n)) hw
        (fun n => grad_memLp hW hg hO hμv (hfv n) (hDv n)) hDw
        (fun n => memLp hW hg hO hμs (hfs n)) hgW
        (fun_tendsto hW hg hO hμv hu2 hfv h0)
        (grad_tendsto hW hg hO hμv hu2 hfv huD hDv h0 fun i k => h1 i k)
        (fun_tendsto hW hg hO hμs hg2 hfs h2) hΦ fun n => ?_
      have hs : ContDiff ℝ (⊤ : ℕ∞) fun x => W x (voltOf (fn n) x) :=
        contDiff_comp hW fun i => hφ i n
      have h := (CellC2.isTrace_smooth hO _ hs).green Φ hΦ
      rw [CellC2.smoothH1_toFun, CellC2.smoothH1_grad] at h
      have e : ∀ x, (fun i => fderiv ℝ (fun y => W y (voltOf (fn n) y)) x (Pi.single i 1)) =
          gradComp W (fn n) (Dn n) x := fun x => by
        funext k
        exact fderiv_comp hW (fun i => hφ i n) x k
      simpa only [e] using h
    obtain ⟨w, h3, h4, h5⟩ := CellC2.exists_h1_of_green hO hw hDw hgW hid
    exact ⟨w, fun x => congrFun h3 x, fun x => congrFun h4 x, h5⟩
  · intro u v g h hu hv ht w w' hwf hwg hw'f hw'g
    have hf := fun i => (v i).memL2
    have hfn := fun k i => (u k i).memL2
    have hD := fun i j => (v i).gradMemL2 j
    have hDn := fun k i j => (u k i).gradMemL2 j
    have hs := fun i => (hv i).memL2
    have hsn := fun k i => (hu k i).memL2
    have htr : ∀ i, Tendsto (fun k => eLpNorm (fun x => g k i x - h i x) 2 O.surface) atTop
        (𝓝 0) := fun i =>
      TraceBasic.tendsto_trace hO (hv i) (fun k => hu k i) (ht i).fun_tendsto (ht i).grad_tendsto
    have e1 : ∀ k, (w k).toFun = fun x => W x (valueOf (u k) x) := fun k => funext (hwf k)
    have e2 : ∀ k, (w k).grad = compGrad W (u k) := fun k => funext (hwg k)
    have e3 : w'.toFun = fun x => W x (valueOf v x) := funext hw'f
    have e4 : w'.grad = compGrad W v := funext hw'g
    refine ⟨⟨?_, fun j => ?_⟩, fun_tendsto hW hg hO hμs hs hsn htr⟩
    · simp only [e1, e3]
      exact fun_tendsto hW hg hO hμv hf hfn fun i => (ht i).fun_tendsto
    · simp only [e2, e4]
      exact grad_tendsto hW hg hO hμv hf hfn hD hDn (fun i => (ht i).fun_tendsto)
        (fun i j => (ht i).grad_tendsto j) j

end HDHC
