module

public import HDHC.Proofs.Compact.SmoothedOscillation.Bounds
public import HDHC.Proofs.Compact.SmoothedOscillation.Sample
public import HDHC.Proofs.Compact.SmoothedOscillation.Terms
public import HDHC.Proofs.Compact.StationaryOscillation.Region
public import HDHC.Proofs.Compact.StationaryOscillation.Sample

/-!
# The sums over translates on the good event

Helper for `StationaryOscillation.Stmt`: C14 and C15 for a solution without loads, on the region
about a point, give the sums of `(b - P b)^2` and of `|A ∇P b|^2` over the translates of a box.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.CompactK10

open CompactK2 MeanPotential

variable {d n : ℕ} {S : Type} [MeasurableSpace S]

/-- A solution of `𝖠v = m f` solves the loaded equation with zero loads. -/
theorem solvesLoaded_zero {U : ℝ} {A : (Fin d → ℤ) → CellMap d n} {m v f : Contact d n → ℝ}
    (h : ∀ y, (globalNet A).op v y = m y * f y) (O : Set (Vec d)) :
    SolvesLoaded U A m v f 0 0 O := by
  refine ⟨fun _ => by simp [IsZeroTotal], fun z _ a => ?_⟩
  have h0 : (fun z' => A z' *ᵥ (0 : (Fin d → ℤ) → Terminal d n → ℝ) z' +
      (√U)⁻¹ • (0 : (Fin d → ℤ) → Terminal d n → ℝ) z') = 0 := by
    funext z'
    simp
  have h1 : glueSum (0 : (Fin d → ℤ) → Terminal d n → ℝ) (glue z a) = 0 := by
    unfold glueSum
    simp
  rw [h0, h1, zero_add]
  exact h _

variable {β e E K t M G C δ σ r : ℝ} {χ₀ : Vec d → ℝ} {F W : Level d n S}
  {m v f : Sample d S → Contact d n → ℝ} {x : Sample d S} {R : ℕ}
  {𝓐 : Sample d S → (Fin d → ℤ) → CellMap d n}

omit [MeasurableSpace S] in
/-- The sum of `(b - P b)^2` over the translates of a lattice point. -/
theorem sum_resid_le (hx : OscGood β e E K t M G C δ χ₀ F W m 0 x)
    (h𝓐 : 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
      Set (Sample d S → (Fin d → ℤ) → CellMap d n)))
    (heq : ∀ y, (globalNet (𝓐 x)).op (v x) y = m x y * f x y)
    (hr : W.radius β e E K ≤ r) (hrM : r ≤ (2 * K * t) ^ M) (hσ : σ = √d * R + 1)
    (hτ : 0 < (2 * K * t) ^ M) (z : Fin d → ℤ) (hz : eLen (intVec z) + σ ≤ (2 * K * t) ^ M) :
    ∑ k ∈ latticeBox R (0 : Fin d → ℤ),
        ENNReal.ofReal (resid χ₀ (r • W.A) v x (intVec z + intVec k) ^ 2) ≤
      lossFactor K t C δ * ENNReal.ofReal (r ^ 2 * F.U) *
        loadedEnergy F.U t (𝓐 x) (m x) (v x) (f x) 0 0
          (enlarge (ellipsoid (intVec z) (σ • (1 : Mat d))) (((2 * K) ^ G * r) • W.A)) := by
  have hσ0 : 0 < σ := by
    rw [hσ]
    positivity
  have h := (hx 𝓐 h𝓐 r (ellipsoid (intVec z) (σ • (1 : Mat d))) (v x) (f x) 0 0 hr hrM
    (isOpen_ball hσ0 _) (ball_subset hσ0 hτ hz)).1 (solvesLoaded_zero heq _)
  refine le_trans ?_ h.2
  have hadd : ∀ k : Fin d → ℤ, intVec (z + k) = intVec k + intVec z := by
    intro k
    funext i
    simp [intVec, add_comm]
  have h1 : ∀ k : Fin d → ℤ,
      ENNReal.ofReal (resid χ₀ (r • W.A) v x (intVec z + intVec k) ^ 2) =
        ENNReal.ofReal ((cellStep (v x) (intVec (z + k)) -
          kernelMean χ₀ (r • W.A) (cellStep (v x)) (intVec (z + k))) ^ 2) := by
    intro k
    rw [hadd, add_comm (intVec k)]
    rfl
  simp only [h1]
  refine sum_le_tsum_cells _ (fun k => z + k) (add_right_injective z) (fun k hk => ?_)
    (fun u => ENNReal.ofReal ((cellStep (v x) (intVec u) -
      kernelMean χ₀ (r • W.A) (cellStep (v x)) (intVec u)) ^ 2))
  change intVec (z + k) ∈ ellipsoid (intVec z) (σ • (1 : Mat d))
  rw [hadd, hσ]
  exact shift_mem_ball hk _

omit [MeasurableSpace S] in
/-- The sum of `|A ∇P b|^2` over the translates of a point. -/
theorem sum_grad_le (hx : GradGood β e E K G t M C δ χ₀ 0 F W m 0 x)
    (h𝓐 : 𝓐 ∈ ({fun x => F.field x, fun x z => (F.field x z)ᵀ} :
      Set (Sample d S → (Fin d → ℤ) → CellMap d n)))
    (heq : ∀ y, (globalNet (𝓐 x)).op (v x) y = m x y * f x y)
    (hr : W.radius β e E K ≤ r) (hrM : r ≤ (2 * K * t) ^ M) (hσ : σ = √d * R + 1)
    (hτ : 0 < (2 * K * t) ^ M) (y : Vec d) (hy : eLen y + σ ≤ (2 * K * t) ^ M) :
    ∑ k ∈ latticeBox R (0 : Fin d → ℤ), ENNReal.ofReal (vecNormSq
        (W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) (y + intVec k))) ≤
      lossFactor K t C δ * ENNReal.ofReal F.U *
        loadedEnergy F.U t (𝓐 x) (m x) (v x) (f x) 0 0
          (enlarge (ellipsoid y (σ • (1 : Mat d))) (((2 * K) ^ G * r) • W.A)) := by
  have hσ0 : 0 < σ := by
    rw [hσ]
    positivity
  have h := (hx 𝓐 h𝓐 r (ellipsoid y (σ • (1 : Mat d))) (v x) (f x) 0 0 hr hrM
    (isOpen_ball hσ0 _) (ball_subset hσ0 hτ hy) (solvesLoaded_zero heq _) 0 le_rfl Fin.elim0).2 y
  refine le_trans ?_ h
  have h1 : ∀ k : Fin d → ℤ, ENNReal.ofReal (vecNormSq
      (W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) (y + intVec k))) =
      ENNReal.ofReal (vecNormSq (coordDeriv (r • W.A) Fin.elim0
        (fun y' => W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) y')
        (intVec k + y))) := by
    intro k
    rw [coordDeriv_zero, add_comm y]
  simp only [h1]
  refine sum_le_tsum_cells _ (fun k : Fin d → ℤ => k) (fun _ _ h => h) (fun k hk => ?_)
    (fun u => ENNReal.ofReal (vecNormSq (coordDeriv (r • W.A) Fin.elim0
      (fun y' => W.A *ᵥ vecGrad (kernelMean χ₀ (r • W.A) (cellStep (v x))) y')
      (intVec u + y))))
  change intVec k + y ∈ ellipsoid y (σ • (1 : Mat d))
  rw [hσ]
  exact shift_mem_ball hk _

end HDHC.CompactK10
