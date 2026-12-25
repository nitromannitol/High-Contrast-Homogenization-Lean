module

public import HDHC.Proofs.Cube.Solution
public import HDHC.Statements.Cube.CubeMeasurable

/-!
# The matrix of the cube problem is measurable in the rates

Target `CubeMeasurable.Stmt`, node D2.8-wp.

The solution `cubeSol` of the cube problem solves linear equations whose coefficients are
measurable functions of the maps on `F`, by an explicit matrix inverse; so it is measurable in the
maps, and so is the form at two solutions.
-/

@[expose] public section

open Matrix MeasureTheory

namespace HDHC

namespace CubeQ1

variable {d n : ℕ} {F : Finset (Fin d → ℤ)} {α : Type*} [MeasurableSpace α]

/-- The form of the cube is measurable in the maps and the two pairs. -/
theorem measurable_cubeForm {M : α → F → CellMap d n} {y y' : α → CellPair F n}
    (hM : ∀ z i j, Measurable fun a => M a z i j)
    (h1 : ∀ z x, Measurable fun a => (y a).1 z x) (h2 : ∀ z x, Measurable fun a => (y a).2 z x)
    (h1' : ∀ z x, Measurable fun a => (y' a).1 z x)
    (h2' : ∀ z x, Measurable fun a => (y' a).2 z x) :
    Measurable fun a => cubeForm F (M a) (y a) (y' a) := by
  simp only [cubeForm_apply]
  exact Finset.measurable_sum _ fun z _ =>
    measurable_priceForm (hM z) (h1 z) (h2 z) (h1' z) (h2' z)

theorem measurable_entry_map (z : F) (i j : Terminal d n) :
    Measurable fun M : F → CellMap d n => M z i j :=
  Measurable.eval_matrix (M := fun N : F → CellMap d n => N z) (measurable_pi_apply z)

theorem measurable_solCoeff (b : BlockVec d) (j) :
    Measurable fun M : F → CellMap d n => solCoeff F M b j := by
  have hform : ∀ y y' : CellPair F n, Measurable fun M => cubeForm F M y y' := fun _ _ =>
    measurable_cubeForm measurable_entry_map (fun _ _ => measurable_const)
      (fun _ _ => measurable_const) (fun _ _ => measurable_const) fun _ _ => measurable_const
  have hgram : Measurable fun M : F → CellMap d n => gram F M :=
    Measurable.of_eval_matrix _ fun j k => hform _ _
  have hinv : ∀ i k, Measurable fun M : F → CellMap d n => (gram F M)⁻¹ i k := fun _ _ =>
    (measurable_matrix_inv.comp hgram).eval_matrix
  change Measurable fun M : F → CellMap d n => ∑ k, (gram F M)⁻¹ j k *
    cubeForm F M (zeroBasis F n k).1 (flatCells F n b)
  exact Finset.measurable_sum _ fun k _ => (hinv j k).mul (hform _ _)

theorem measurable_cubeSol (b : BlockVec d) (z : F) (x : Terminal d n) :
    Measurable (fun M : F → CellMap d n => (cubeSol F M b).1 z x) ∧
      Measurable (fun M : F → CellMap d n => (cubeSol F M b).2 z x) := by
  simp only [cubeSol_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum,
    Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨measurable_const.sub (Finset.measurable_sum _ fun j _ =>
      (measurable_solCoeff b j).mul_const _),
    measurable_const.sub (Finset.measurable_sum _ fun j _ =>
      (measurable_solCoeff b j).mul_const _)⟩

end CubeQ1

open CubeQ1 in
theorem CubeMeasurable.proof : CubeMeasurable.Stmt := by
  intro d n _ F _ α β
  refine ⟨fun M => (F.card : ℝ)⁻¹ *
    cubeForm F M (cubeSol F M (blockBasis α)) (cubeSol F M (blockBasis β)), ?_,
    fun Λ hΛ => blockMatEntry_cubeMatrix hΛ α β⟩
  exact (measurable_cubeForm measurable_entry_map
    (fun z x => (measurable_cubeSol _ z x).1) (fun z x => (measurable_cubeSol _ z x).2)
    (fun z x => (measurable_cubeSol _ z x).1)
    (fun z x => (measurable_cubeSol _ z x).2)).const_mul _

end HDHC
