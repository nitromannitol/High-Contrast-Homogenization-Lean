module

public import HDHC.Statements.Walk.Redraw
public import HDHC.Proofs.Walk.RedrawBlocks

/-!
# Proof of `Redraw`

This is `RedrawBlocks` with a single block.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HDHC

theorem Redraw.proof : Redraw.Stmt := by
  intro I Ξ _ _ S _ _ near ν _ Q _ hQ P hstop
  obtain ⟨κ, hκ, hret, -, hlaw⟩ := RedrawBlocks.proof I Unit Ξ S (fun _ => ()) near ν Q
    (iIndepFun.of_subsingleton) (fun _ A B _ _ h => hQ A B h) P hstop ()
  set J₀ : Set I := (fun _ : I => ()) ⁻¹' {()} with hJ₀
  have hmem : ∀ i : I, i ∈ J₀ := fun _ => rfl
  have hrec : Measurable P.recordMap := RecordW1.measurable_recordMap P
  have hC : Measurable (restrictTo (S := S) J₀ᶜ) := RecordW1.measurable_restrictTo _
  have hJ : Measurable (restrictTo (S := S) J₀) := RecordW1.measurable_restrictTo _
  let unres : (∀ i : J₀, S i) → ∀ i, S i := fun y i => y ⟨i, hmem i⟩
  have hunres : Measurable unres := Measurable.of_eval fun i => measurable_pi_apply _
  have hWC : Measurable fun p : Ξ × ∀ i, S i => (P.recordMap p, restrictTo J₀ᶜ p.2) :=
    hrec.prodMk (hC.comp measurable_snd)
  have hf : Measurable fun r : (Ξ × ∀ i, S i) × (∀ i, S i) => P.recordMap r.1 :=
    hrec.comp measurable_fst
  have hjoint : (((ν.prod Q) ⊗ₘ κ).map fun r => (P.recordMap r.1, r.2)) =
      ((ν.prod Q).map P.recordMap).prod Q := by
    have h := congrArg (fun m => m.map (Prod.map Prod.fst unres)) hlaw
    have hΦ : Measurable fun r : (Ξ × ∀ i, S i) × (∀ i, S i) =>
        ((P.recordMap r.1, restrictTo J₀ᶜ r.1.2), restrictTo J₀ r.2) :=
      (hWC.comp measurable_fst).prodMk (hJ.comp measurable_snd)
    rw [Measure.map_map (measurable_fst.prodMap hunres) hΦ,
      ← Measure.map_prod_map _ _ measurable_fst hunres, Measure.map_map measurable_fst hWC,
      Measure.map_map hunres hJ] at h
    have hid : unres ∘ restrictTo (S := S) J₀ = id := rfl
    rw [hid, Measure.map_id] at h
    exact h
  have hsnd : ((ν.prod Q) ⊗ₘ κ).map Prod.snd = Q := by
    have h := congrArg Measure.snd hjoint
    rwa [Measure.snd_map_prodMk hf measurable_snd, Measure.snd_prod] at h
  refine ⟨κ, hκ, fun p => ?_, hsnd, ?_, hjoint⟩
  · filter_upwards [hret p] with x' hx' i hi
    exact hx' i fun _ i' hi' _ => hi i' hi'
  · refine (IndepFun_iff_Indep (fun r : (Ξ × ∀ i, S i) × (∀ i, S i) => P.recordMap r.1)
      Prod.snd _).1 ?_
    have hfst : ((ν.prod Q) ⊗ₘ κ).map (fun r => P.recordMap r.1) =
        (ν.prod Q).map P.recordMap := by
      have h := congrArg Measure.fst hjoint
      rwa [Measure.fst_map_prodMk hf measurable_snd, Measure.fst_prod] at h
    rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable measurable_snd.aemeasurable,
      hfst, hsnd]
    exact hjoint

end HDHC
