module

public import HDHC.Statements.Network.NetworkSeparation
public import HDHC.Statements.Network.NetworkCompactness
public import HDHC.Statements.Network.ReductionTestsSuffice
public import HDHC.Statements.Network.ReductionTestsBound
public import HDHC.Statements.Network.ReductionTestsCombine
public import HDHC.Statements.Network.ReductionNoObstruction
public import HDHC.Statements.Network.ContrastReduction

/-!
# Assembly of P4.1(iii) from its lemmas
-/

@[expose] public section

namespace HDHC

noncomputable section

/-- The part of (15) with `T`, as a linear functional of `T`. -/
def ReductionTest.loadLin {d n m : ℕ} (D : ReductionTest d n m) : CellMap d n →ₗ[ℝ] ℝ where
  toFun := D.load
  map_add' S T := by
    simp only [ReductionTest.load, pairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' s T := by
    simp only [ReductionTest.load, pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply, mul_assoc]

/-- The case of one unknown network. -/
theorem NetworkSeparation.single (hsep : NetworkSeparation.Stmt) (X : Type) [Fintype X]
    [DecidableEq X] (ι : Type) [Fintype ι] (L : ι → Matrix X X ℝ →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    (∃ T : Matrix X X ℝ, IsNetwork T ∧ ∀ i, 0 ≤ L i T + b i) ∨
    ∃ s : ι → ℝ, (∀ i, 0 ≤ s i) ∧ ∑ i, s i * b i < 0 ∧
      ∀ σ : Equiv.Perm X, ∑ i, s i * L i (permNetwork σ) ≤ 0 := by
  rcases hsep Unit (fun _ => X) ι (fun i => (L i).comp (LinearMap.proj ())) b with
    ⟨T, hT, h⟩ | ⟨s, hs, hneg, h⟩
  · exact Or.inl ⟨T (), hT (), h⟩
  · exact Or.inr ⟨s, hs, hneg, fun σ => by simpa using h () σ⟩

/-- The case of one unknown network. -/
theorem NetworkCompactness.single (hcomp : NetworkCompactness.Stmt) (X : Type) [Fintype X]
    (ι : Type) (L : ι → Matrix X X ℝ →ₗ[ℝ] ℝ) (b : ι → ℝ) (S₀ : Finset ι) (M : ℝ)
    (hM : ∀ T : Matrix X X ℝ, IsNetwork T → (∀ i ∈ S₀, 0 ≤ L i T + b i) → ∀ x, T x x ≤ M)
    (hfin : ∀ S : Finset ι, ∃ T : Matrix X X ℝ, IsNetwork T ∧ ∀ i ∈ S, 0 ≤ L i T + b i) :
    ∃ T : Matrix X X ℝ, IsNetwork T ∧ ∀ i, 0 ≤ L i T + b i := by
  obtain ⟨T, hT, h⟩ := hcomp Unit (fun _ => X) ι (fun i => (L i).comp (LinearMap.proj ())) b S₀ M
    (fun T hT h _ => hM (T ()) (hT ()) h) fun S => by
      obtain ⟨T, hT, h⟩ := hfin S
      exact ⟨fun _ => T, fun _ => hT, h⟩
  exact ⟨T (), hT (), h⟩

/-- Any family of linear conditions on a network can be satisfied, if a finite subfamily bounds the
rates and no finite combination separates. -/
theorem exists_network_of_no_separation (hsep : NetworkSeparation.Stmt)
    (hcomp : NetworkCompactness.Stmt) {X : Type} [Fintype X] [DecidableEq X] {ι : Type}
    (L : ι → Matrix X X ℝ →ₗ[ℝ] ℝ) (c : ι → ℝ) (S₀ : Finset ι) (M : ℝ)
    (hM : ∀ T : Matrix X X ℝ, IsNetwork T → (∀ i ∈ S₀, 0 ≤ L i T + c i) → ∀ x, T x x ≤ M)
    (hno : ∀ (S : Finset ι) (s : S → ℝ), (∀ i, 0 ≤ s i) →
      (∀ σ : Equiv.Perm X, ∑ i, s i * L i.1 (permNetwork σ) ≤ 0) → 0 ≤ ∑ i, s i * c i.1) :
    ∃ T : Matrix X X ℝ, IsNetwork T ∧ ∀ i, 0 ≤ L i T + c i := by
  refine NetworkCompactness.single hcomp X ι L c S₀ M hM fun S => ?_
  rcases NetworkSeparation.single hsep X S (fun i => L i.1) (fun i => c i.1) with
    ⟨T, hT, h⟩ | ⟨s, hs, hneg, h⟩
  · exact ⟨T, hT, fun i hi => h ⟨i, hi⟩⟩
  · exact absurd (hno S s hs h) (not_le.2 hneg)

/-- The admissible data, for every number of components. -/
abbrev AdmissibleTest (d n : ℕ) (κ : ℝ) : Type :=
  Σ m : ℕ, {D : ReductionTest d n m // D.IsAdmissible κ}

/-- P4.1(iii) from separation, compactness and the four lemmas on the conditions (15). -/
theorem ContrastReduction_of (hsep : NetworkSeparation.Stmt) (hcomp : NetworkCompactness.Stmt)
    (hsuff : ReductionTestsSuffice.Stmt) (hbound : ReductionTestsBound.Stmt)
    (hcombine : ReductionTestsCombine.Stmt) (hno : ReductionNoObstruction.Stmt) :
    ContrastReduction.Stmt := by
  classical
  intro d hd
  obtain ⟨C₁, hC₁, hno⟩ := hno d hd
  refine ⟨C₁, hC₁, fun n l ρ B hl hlρ hB P hP => ?_⟩
  have hB₁ : 1 ≤ C₁ * B ^ 2 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hB)
  have ht : 0 ≤ l / ρ := div_nonneg (by linarith) (by linarith)
  have hκ : 0 ≤ (C₁ * B ^ 2 * l)⁻¹ := inv_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  have hb : 0 ≤ (C₁ * B ^ 2)⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨D₀, hD₀, hdiag⟩ := hbound d n hd _ _ _ hκ ht hb P hP.isNetwork
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, 128 * P x x ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun x => 128 * P x x).bddAbove
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  let test : Terminal d n → AdmissibleTest d n (C₁ * B ^ 2 * l)⁻¹ := fun x => ⟨1, D₀ x, hD₀ x⟩
  have hmem : ∀ x, test x ∈ Finset.univ.image test := fun x =>
    Finset.mem_image_of_mem _ (Finset.mem_univ x)
  obtain ⟨T, hT, h⟩ := exists_network_of_no_separation hsep hcomp
    (fun i : AdmissibleTest d n (C₁ * B ^ 2 * l)⁻¹ => i.2.1.loadLin)
    (fun i => i.2.1.bias P (l / ρ) (C₁ * B ^ 2)⁻¹) (Finset.univ.image test) M
    (fun T hT h x => (hdiag T hT (fun y => h (test y) (hmem y)) x).trans (hM x))
    (by
      intro S s hs h
      obtain ⟨k, E, hE, hbias, hload⟩ := hcombine d n _ hκ S (fun i => i.1.1)
        (fun i => i.1.2.1) s (fun i => i.1.2.2) hs
      rw [← hbias]
      exact hno n l ρ B hl hlρ hB P hP k E hE fun σ => (hload _).trans_le (h σ))
  obtain ⟨h1, h2⟩ := hsuff d n hd l (l / ρ) _ hl ht hB₁ P T hP.isNetwork hT
    fun m D hD => h ⟨m, D, hD⟩
  exact ⟨T, h1, h2⟩

end

end HDHC
