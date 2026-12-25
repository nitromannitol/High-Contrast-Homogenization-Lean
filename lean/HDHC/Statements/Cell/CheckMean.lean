module

public import HDHC.Defs.Cube.Surface
public import HDHC.Statements.Cell.MeshLimitMean
public import HDHC.Statements.Foundation.FiniteResponse
public import HDHC.Statements.Foundation.RescaledLaw

/-!
# The statements fit together: the expected matrices of Lemma 2.2

`MeshLimitMean.tendsto_entries`: the entries of the matrix `M_{ε,L}` are integrable and their
expectations tend to those of `A(Q_L)`. `MeshLimitMean.normalizedLaw` is this for the law of the
field in the units of Section 2, the form that the proof of Theorem 1.1 reads.
-/

@[expose] public section

open MeasureTheory Filter

namespace HDHC

/-- Lemma 2.2 for the entries of the matrices. -/
theorem MeshLimitMean.tendsto_entries (h : MeshLimitMean.Stmt) {d : ℕ} [NeZero d]
    {P : Measure (CoeffSpace d)} (hP : IsProbabilityMeasure P) (hst : IsStationaryLaw P)
    (h1 : HasFiniteResponse P (unitCell 0).toSet) {L : ℕ} (hL : Odd L)
    (hfin : HasFiniteResponse P (centeredCube d L).toSet)
    {Λ : ∀ n : ℕ, CoeffSpace d → (Fin d → ℤ) → CellMap d n}
    (hΛ : ∀ n a z, IsCellRobinMap a.field z (Λ n a z)) (α β : BlockCoord d) :
    (∀ n, Integrable (fun a =>
      blockMatEntry (cubeMatrix (Λ n a) (cubeCells (centeredBase d L) L)) α β) P) ∧
    Tendsto (fun n => blockMatEntry (meanCubeMatrix P (Λ n) (cubeCells (centeredBase d L) L)) α β)
      atTop (nhds (blockMatEntry (meanResponse P (centeredCube d L).toSet) α β)) := by
  have hof : ∀ (f : BlockCoord d → BlockCoord d → ℝ), blockMatEntry (blockMatOf f) α β = f α β := by
    intro f; cases α <;> cases β <;> rfl
  -- one load
  have hb : ∀ b : BlockVec d,
      (∀ n, Integrable (fun a => cubePrice (Λ n a) (cubeCells (centeredBase d L) L) b) P) ∧
      Integrable (fun a : CoeffSpace d => responseForm (centeredCube d L).toSet a.field b) P ∧
      Tendsto (fun n => ∫ a, cubePrice (Λ n a) (cubeCells (centeredBase d L) L) b ∂P) atTop
        (nhds (∫ a, responseForm (centeredCube d L).toSet a.field b ∂P)) := by
    intro b
    obtain ⟨h1, h2, h3⟩ := h d P hP hst h1 L hL hfin Λ hΛ b
    refine ⟨h1, h2, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) h3)⟩
    rw [← integral_sub (h1 n) h2]
    exact norm_integral_le_integral_norm _
  simp only [meanCubeMatrix, meanResponse, cubeMatrix, responseMatrix, hof]
  by_cases hαβ : α = β
  · simp only [hαβ, ite_true]
    exact ⟨(hb _).1, (hb _).2.2⟩
  · simp only [hαβ, ite_false]
    obtain ⟨i1, j1, t1⟩ := hb (blockBasis α + blockBasis β)
    obtain ⟨i2, j2, t2⟩ := hb (blockBasis α)
    obtain ⟨i3, j3, t3⟩ := hb (blockBasis β)
    refine ⟨fun n => (((i1 n).sub (i2 n)).sub (i3 n)).div_const 2, ?_⟩
    have e : ∀ {f g k : CoeffSpace d → ℝ}, Integrable f P → Integrable g P → Integrable k P →
        ∫ a, (f a - g a - k a) / 2 ∂P = (∫ a, f a ∂P - ∫ a, g a ∂P - ∫ a, k a ∂P) / 2 := by
      intro f g k hf hg hk
      have h0 : Integrable (fun a => f a - g a) P := hf.sub hg
      rw [integral_div, integral_sub h0 hk, integral_sub hf hg]
    rw [e j1 j2 j3]
    simp only [e (i1 _) (i2 _) (i3 _)]
    exact ((t1.sub t2).sub t3).div_const 2

/-- Lemma 2.2 for the law of the field in the units of Section 2. -/
theorem MeshLimitMean.normalizedLaw (h : MeshLimitMean.Stmt) (hF : FiniteResponse.Stmt)
    (hR : RescaledLaw.Stmt) {d : ℕ} [NeZero d] {P : Measure (CoeffSpace d)} {E₀ : BlockMat d}
    {γ K : ℝ} {Ψ : ℝ → ℝ} {S : CoeffSpace d → ℝ} (hP : SatisfiesP123 P E₀ γ K Ψ S) {H₀ : Mat d}
    (hH₀ : IsReferenceMinimizer E₀ H₀) (ht : 0 < balanceFactor E₀) {L : ℕ} (hL : Odd L)
    {Λ : ∀ n : ℕ, CoeffSpace d → (Fin d → ℤ) → CellMap d n}
    (hΛ : ∀ n a z, IsCellRobinMap a.field z (Λ n a z)) (α β : BlockCoord d) :
    (∀ n, Integrable (fun a => blockMatEntry (cubeMatrix (Λ n a)
      (cubeCells (centeredBase d L) L)) α β) (HDHC.normalizedLaw P E₀ H₀ hH₀ ht)) ∧
    Tendsto (fun n => blockMatEntry (meanCubeMatrix (HDHC.normalizedLaw P E₀ H₀ hH₀ ht) (Λ n)
        (cubeCells (centeredBase d L) L)) α β) atTop
      (nhds (blockMatEntry (meanResponse (HDHC.normalizedLaw P E₀ H₀ hH₀ ht)
        (centeredCube d L).toSet) α β)) := by
  obtain ⟨hm, -, hR⟩ := hR d (balanceFactor E₀) ht H₀ hH₀.1
  have hprob := hP.isProbabilityMeasure
  obtain ⟨r1, -, r3, -⟩ := hR P hprob
  have hside : (0 : ℝ) < L := Nat.cast_pos.2 hL.pos
  have hunit : (unitCell (0 : Fin d → ℤ)).toSet = (centeredCube d ((1 : ℕ) : ℝ)).toSet := by
    congr 1
    simp only [unitCell, centeredCube, Nat.cast_one]
    congr 1
    funext i
    simp [intVec]
  have f1 := hF d P E₀ γ K Ψ S hP 1 odd_one
  rw [← hunit] at f1
  have hprob' : IsProbabilityMeasure (HDHC.normalizedLaw P E₀ H₀ hH₀ ht) :=
    ⟨by rw [HDHC.normalizedLaw, Measure.map_apply (hm Set.univ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact MeshLimitMean.tendsto_entries h hprob' (r1 hP.stationary) (r3 (unitCell 0) one_pos f1) hL
    (r3 (centeredCube d L) hside (hF d P E₀ γ K Ψ S hP L hL)) hΛ α β

end HDHC
