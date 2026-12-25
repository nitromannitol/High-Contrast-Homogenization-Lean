module

public import HDHC.Proofs.Cube.Admissible
public import HDHC.Proofs.Cube.BlockForm
public import HDHC.Proofs.Cube.PriceForm
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The solution of the finite cube problem

Helpers for the finite cube problem, node D2.8-wp. The pairs on the cells of `F` that are admissible
at the load zero form a finite-dimensional space that does not depend on the maps. `cubeSol F M b`
is the flat pair minus the element of that space given by the normal equations of the form `Σ_z
priceForm (M z)`. It is linear in `b`, admissible for all maps `M` on the cells, and it is the only
minimizer if the maps are irreducible networks.
-/

@[expose] public section

open Matrix

namespace HDHC.CubeQ1

noncomputable section

variable {d n : ℕ}

/-- A pair of voltages and currents on the cells of `F`. -/
abbrev CellPair (F : Finset (Fin d → ℤ)) (n : ℕ) :=
  (F → Terminal d n → ℝ) × (F → Terminal d n → ℝ)

/-- Extension by zero to all cells. -/
def extendCells (F : Finset (Fin d → ℤ)) :
    (F → Terminal d n → ℝ) →ₗ[ℝ] ((Fin d → ℤ) → Terminal d n → ℝ) where
  toFun g z := if h : z ∈ F then g ⟨z, h⟩ else 0
  map_add' g g' := by
    funext z
    by_cases h : z ∈ F <;> simp [h]
  map_smul' c g := by
    funext z
    by_cases h : z ∈ F <;> simp [h]

variable {F : Finset (Fin d → ℤ)}

theorem extendCells_of_mem (g : F → Terminal d n → ℝ) {z : Fin d → ℤ} (hz : z ∈ F) :
    extendCells F g z = g ⟨z, hz⟩ := by
  simp [extendCells, hz]

/-- The pair on the cells of `F`, extended by zero, is admissible at the load `b`. -/
def IsCellAdmissible (b : BlockVec d) (y : CellPair F n) : Prop :=
  IsAdmissiblePair F b (extendCells F y.1) (extendCells F y.2)

/-- The pairs that are admissible at the load zero. -/
def loadZero (F : Finset (Fin d → ℤ)) (n : ℕ) : Submodule ℝ (CellPair F n) where
  carrier := {y | IsCellAdmissible 0 y}
  add_mem' {y y'} hy hy' := by
    have := admissible_add hy hy'
    rw [add_zero] at this
    simpa only [Set.mem_ofPred_eq, IsCellAdmissible, Prod.fst_add, Prod.snd_add, map_add]
      using this
  zero_mem' := by
    have := admissible_smul 0 (isAdmissiblePair_flat (n := n) F (0 : BlockVec d))
    simpa only [Set.mem_ofPred_eq, IsCellAdmissible, zero_smul, Prod.fst_zero, Prod.snd_zero,
      map_zero] using this
  smul_mem' c y hy := by
    have := admissible_smul c hy
    rw [smul_zero] at this
    simpa only [Set.mem_ofPred_eq, IsCellAdmissible, Prod.smul_fst, Prod.smul_snd, map_smul]
      using this

/-- The flat pair on the cells of `F`, linear in the load. -/
def flatCells (F : Finset (Fin d → ℤ)) (n : ℕ) : BlockVec d →ₗ[ℝ] CellPair F n where
  toFun b := (fun z => flatVolt b.1 z.1, fun _ => flatCurrent b.2)
  map_add' b b' := by
    refine Prod.ext ?_ ?_ <;> funext z x
    · exact flatVolt_add _ _ _ _
    · exact flatCurrent_add _ _ _
  map_smul' c b := by
    refine Prod.ext ?_ ?_ <;> funext z x
    · exact flatVolt_smul _ _ _ _
    · exact flatCurrent_smul _ _ _

theorem isCellAdmissible_flatCells (b : BlockVec d) : IsCellAdmissible b (flatCells F n b) :=
  admissible_congr (isAdmissiblePair_flat (n := n) F b)
    (fun _ hz => extendCells_of_mem _ hz) (fun _ hz => extendCells_of_mem _ hz)

/-- The restriction of a pair to the cells of `F`. -/
def restrictPair (F : Finset (Fin d → ℤ)) (f h : (Fin d → ℤ) → Terminal d n → ℝ) : CellPair F n :=
  (fun z => f z.1, fun z => h z.1)

theorem isCellAdmissible_restrictPair {b : BlockVec d}
    {f h : (Fin d → ℤ) → Terminal d n → ℝ} (H : IsAdmissiblePair F b f h) :
    IsCellAdmissible b (restrictPair F f h) :=
  admissible_congr H (fun _ hz => extendCells_of_mem _ hz) (fun _ hz => extendCells_of_mem _ hz)

theorem sub_mem_loadZero {b : BlockVec d} {y y' : CellPair F n} (hy : IsCellAdmissible b y)
    (hy' : IsCellAdmissible b y') : y - y' ∈ loadZero F n := by
  have := admissible_sub hy hy'
  rw [sub_self] at this
  change IsCellAdmissible 0 (y - y')
  simpa only [IsCellAdmissible, Prod.fst_sub, Prod.snd_sub, map_sub] using this

theorem sum_zeroTotal {b : BlockVec d} {y : CellPair F n} (hy : IsCellAdmissible b y) (z : F) :
    IsZeroTotal (y.2 z) := by
  have := hy.zeroTotal z.1 z.2
  rwa [extendCells_of_mem _ z.2] at this

/-- The pair of one cell. -/
def cellProj (z : F) : CellPair F n →ₗ[ℝ] (Terminal d n → ℝ) × (Terminal d n → ℝ) :=
  ((LinearMap.proj z).comp (LinearMap.fst ℝ _ _)).prod
    ((LinearMap.proj z).comp (LinearMap.snd ℝ _ _))

/-- The sum of the forms of the cells, for maps `M` on the cells of `F`. -/
def cubeForm (F : Finset (Fin d → ℤ)) (M : F → CellMap d n) :
    LinearMap.BilinForm ℝ (CellPair F n) :=
  ∑ z : F, (priceForm (M z)).compl₁₂ (cellProj z) (cellProj z)

theorem cubeForm_apply (M : F → CellMap d n) (y y' : CellPair F n) :
    cubeForm F M y y' = ∑ z : F, priceForm (M z) (y.1 z, y.2 z) (y'.1 z, y'.2 z) := by
  simp only [cubeForm, LinearMap.coe_sum, Finset.sum_apply, LinearMap.compl₁₂_apply]
  rfl

theorem cubeForm_comm (M : F → CellMap d n) (y y' : CellPair F n) :
    cubeForm F M y y' = cubeForm F M y' y := by
  simp only [cubeForm_apply]
  exact Finset.sum_congr rfl fun z _ => priceForm_comm _ _ _

/-- A basis of the pairs at the load zero. -/
def zeroBasis (F : Finset (Fin d → ℤ)) (n : ℕ) :
    Module.Basis (Fin (Module.finrank ℝ (loadZero F n))) ℝ (loadZero F n) :=
  Module.finBasis ℝ (loadZero F n)

/-- The matrix of the form in the basis `zeroBasis`. -/
def gram (F : Finset (Fin d → ℤ)) (M : F → CellMap d n) :
    Matrix (Fin (Module.finrank ℝ (loadZero F n)))
      (Fin (Module.finrank ℝ (loadZero F n))) ℝ :=
  Matrix.of fun j k => cubeForm F M (zeroBasis F n j).1 (zeroBasis F n k).1

/-- The coefficients given by the normal equations. -/
def solCoeff (F : Finset (Fin d → ℤ)) (M : F → CellMap d n) :
    BlockVec d →ₗ[ℝ] (Fin (Module.finrank ℝ (loadZero F n)) → ℝ) :=
  (Matrix.mulVecLin (gram F M)⁻¹).comp
    (LinearMap.pi fun k => (cubeForm F M (zeroBasis F n k).1).comp (flatCells F n))

/-- The solution of the cube problem at the load `b` for the maps `M` on the cells of `F`. -/
def cubeSol (F : Finset (Fin d → ℤ)) (M : F → CellMap d n) : BlockVec d →ₗ[ℝ] CellPair F n :=
  flatCells F n -
    (Fintype.linearCombination ℝ fun j => (zeroBasis F n j).1).comp (solCoeff F M)

theorem cubeSol_apply (M : F → CellMap d n) (b : BlockVec d) :
    cubeSol F M b = flatCells F n b - ∑ j, solCoeff F M b j • (zeroBasis F n j).1 := by
  simp [cubeSol, Fintype.linearCombination_apply]

theorem isCellAdmissible_cubeSol (M : F → CellMap d n) (b : BlockVec d) :
    IsCellAdmissible b (cubeSol F M b) := by
  have h0 : (∑ j, solCoeff F M b j • (zeroBasis F n j).1) ∈ loadZero F n :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (zeroBasis F n j).2
  have := admissible_sub (isCellAdmissible_flatCells (F := F) (n := n) b) h0
  rw [sub_zero] at this
  rw [cubeSol_apply]
  simpa only [IsCellAdmissible, Prod.fst_sub, Prod.snd_sub, map_sub] using this

/-! ## Irreducible networks -/

variable {M : F → CellMap d n}

theorem cubeForm_self_nonneg (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z))
    {y : CellPair F n} (hy : ∀ z, IsZeroTotal (y.2 z)) : 0 ≤ cubeForm F M y y := by
  rw [cubeForm_apply]
  exact Finset.sum_nonneg fun z _ => priceForm_self_nonneg (hM z).1 (hM z).2 _ (hy z)

theorem const_of_cubeForm_self_eq_zero (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z))
    {y : CellPair F n} (hy : ∀ z, IsZeroTotal (y.2 z)) (h0 : cubeForm F M y y = 0) (z : F) :
    (∀ x x', y.1 z x = y.1 z x') ∧ y.2 z = 0 := by
  rw [cubeForm_apply] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    priceForm_self_nonneg (hM z).1 (hM z).2 _ (hy z)).1 h0 z (Finset.mem_univ z)
  exact const_of_priceForm_self_eq_zero (hM z).1 (hM z).2 (hy z) this

/-- On the pairs at the load zero the form is definite. -/
theorem eq_zero_of_cubeForm_self_eq_zero [NeZero d]
    (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z))
    {y : CellPair F n} (hy : y ∈ loadZero F n) (h0 : cubeForm F M y y = 0) : y = 0 := by
  have hc := const_of_cubeForm_self_eq_zero hM (sum_zeroTotal hy) h0
  have hv := volt_eq_zero_of_const hy fun z hz x x' => by
    rw [extendCells_of_mem _ hz]
    exact (hc ⟨z, hz⟩).1 x x'
  refine Prod.ext (funext fun z => ?_) (funext fun z => (hc z).2)
  have := hv z.1 z.2
  rwa [extendCells_of_mem _ z.2] at this

theorem isUnit_det_gram [NeZero d] (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z)) :
    IsUnit (gram F M).det := by
  have key : ∀ c, gram F M *ᵥ c = 0 → c = 0 := by
    intro c hc
    set w : loadZero F n := ∑ j, c j • zeroBasis F n j with hw
    have hw' : (w : CellPair F n) = ∑ j, c j • (zeroBasis F n j).1 := by
      simp [hw]
    have h1 : cubeForm F M w w = c ⬝ᵥ (gram F M *ᵥ c) := by
      rw [hw']
      simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        smul_eq_mul, dotProduct, mulVec, gram, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cubeForm_comm]
      ring
    rw [hc, dotProduct_zero] at h1
    have h2 : w = 0 := Subtype.ext (eq_zero_of_cubeForm_self_eq_zero hM w.2 h1)
    rw [h2, eq_comm] at hw
    exact funext fun j =>
      Fintype.linearIndependent_iff.1 (zeroBasis F n).linearIndependent c hw j
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  exact fun v w h => sub_eq_zero.1 (key _ (by rw [mulVec_sub]; exact sub_eq_zero.2 h))

/-- The normal equations: the solution is orthogonal to the pairs at the load zero. -/
theorem cubeForm_cubeSol_eq_zero [NeZero d] (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z))
    (b : BlockVec d) {v : CellPair F n} (hv : v ∈ loadZero F n) :
    cubeForm F M v (cubeSol F M b) = 0 := by
  have hbasis : ∀ k, cubeForm F M (zeroBasis F n k).1 (cubeSol F M b) = 0 := by
    intro k
    have h1 : gram F M *ᵥ solCoeff F M b =
        fun k => cubeForm F M (zeroBasis F n k).1 (flatCells F n b) := by
      have : solCoeff F M b = (gram F M)⁻¹ *ᵥ
          fun k => cubeForm F M (zeroBasis F n k).1 (flatCells F n b) := rfl
      rw [this, mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_gram hM), one_mulVec]
    have h2 := congrFun h1 k
    simp only [mulVec, dotProduct, gram, Matrix.of_apply] at h2
    rw [cubeSol_apply, map_sub, map_sum, ← h2, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h3 : ∑ k, (zeroBasis F n).repr ⟨v, hv⟩ k • (zeroBasis F n k).1 = v := by
    have := congrArg Subtype.val ((zeroBasis F n).sum_repr ⟨v, hv⟩)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
  conv_lhs => rw [← h3]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, LinearMap.smul_apply, hbasis, smul_zero]

/-- The form of an admissible pair is that of the solution plus that of the difference. -/
theorem cubeForm_eq_add [NeZero d] (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z))
    {b : BlockVec d} {y : CellPair F n} (hy : IsCellAdmissible b y) :
    cubeForm F M y y = cubeForm F M (cubeSol F M b) (cubeSol F M b) +
      cubeForm F M (y - cubeSol F M b) (y - cubeSol F M b) := by
  have h1 := cubeForm_cubeSol_eq_zero hM b
    (sub_mem_loadZero hy (isCellAdmissible_cubeSol M b))
  set v := y - cubeSol F M b with hv
  have h2 : y = cubeSol F M b + v := by rw [hv]; abel
  have h3 : cubeForm F M (cubeSol F M b) v = 0 := by rw [cubeForm_comm, h1]
  rw [h2]
  simp only [map_add, LinearMap.add_apply, h1, h3, add_zero, zero_add]

/-- A solution whose form vanishes has the load zero. -/
theorem load_eq_zero_of_cubeForm [NeZero d] (hF : F.Nonempty)
    (hM : ∀ z, IsNetwork (M z) ∧ IsIrreducible (M z)) {b : BlockVec d}
    (h0 : cubeForm F M (cubeSol F M b) (cubeSol F M b) = 0) : b = 0 := by
  have H := isCellAdmissible_cubeSol (n := n) M b
  have hc := const_of_cubeForm_self_eq_zero hM (sum_zeroTotal H) h0
  refine load_eq_zero_of_const hF H (fun z hz x x' => ?_) fun z hz => ?_
  · rw [extendCells_of_mem _ hz]
    exact (hc ⟨z, hz⟩).1 x x'
  · rw [extendCells_of_mem _ hz]
    exact (hc ⟨z, hz⟩).2

/-! ## The prices -/

variable {Λ : (Fin d → ℤ) → CellMap d n}

theorem sum_price_eq_cubeForm (hΛ : ∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z))
    {f h : (Fin d → ℤ) → Terminal d n → ℝ} (hh : ∀ z ∈ F, IsZeroTotal (h z)) :
    ∑ z ∈ F, price (Λ z) (f z) (h z) =
      cubeForm F (fun z => Λ z.1) (restrictPair F f h) (restrictPair F f h) := by
  rw [cubeForm_apply, ← Finset.sum_coe_sort F]
  exact Finset.sum_congr rfl fun z _ =>
    price_eq_priceForm (hΛ z z.2).1 (hΛ z z.2).2 _ (hh z z.2)

/-- The solution attains the least price. -/
theorem sum_price_cubeSol (hΛ : ∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z))
    (b : BlockVec d) :
    ∑ z ∈ F, price (Λ z) (extendCells F (cubeSol F (fun z => Λ z.1) b).1 z)
        (extendCells F (cubeSol F (fun z => Λ z.1) b).2 z) =
      cubeForm F (fun z => Λ z.1) (cubeSol F (fun z => Λ z.1) b)
        (cubeSol F (fun z => Λ z.1) b) := by
  have H := isCellAdmissible_cubeSol (n := n) (F := F) (fun z => Λ z.1) b
  have e : restrictPair F (extendCells F (cubeSol F (fun z => Λ z.1) b).1)
      (extendCells F (cubeSol F (fun z => Λ z.1) b).2) = cubeSol F (fun z => Λ z.1) b := by
    refine Prod.ext ?_ ?_ <;> funext z <;> exact extendCells_of_mem _ z.2
  rw [sum_price_eq_cubeForm hΛ H.zeroTotal, e]

theorem isLeast_admissiblePrices [NeZero d] (hΛ : ∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z))
    (b : BlockVec d) :
    IsLeast (admissiblePrices Λ F b) ((F.card : ℝ)⁻¹ *
      cubeForm F (fun z => Λ z.1) (cubeSol F (fun z => Λ z.1) b)
        (cubeSol F (fun z => Λ z.1) b)) := by
  have hM : ∀ z : F, IsNetwork (Λ z.1) ∧ IsIrreducible (Λ z.1) := fun z => hΛ z.1 z.2
  refine ⟨⟨_, _, isCellAdmissible_cubeSol (fun z => Λ z.1) b,
    by rw [sum_price_cubeSol hΛ]⟩, ?_⟩
  rintro r ⟨f, h, H, rfl⟩
  have H' := isCellAdmissible_restrictPair H
  rw [sum_price_eq_cubeForm hΛ H.zeroTotal, cubeForm_eq_add hM H']
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ?_) (by positivity)
  exact cubeForm_self_nonneg hM
    (sum_zeroTotal (sub_mem_loadZero H' (isCellAdmissible_cubeSol _ b)))

theorem cubePrice_eq_cubeForm [NeZero d] (hΛ : ∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z))
    (b : BlockVec d) :
    cubePrice Λ F b = (F.card : ℝ)⁻¹ *
      cubeForm F (fun z => Λ z.1) (cubeSol F (fun z => Λ z.1) b)
        (cubeSol F (fun z => Λ z.1) b) :=
  (isLeast_admissiblePrices hΛ b).csInf_eq

/-- The entries of `M_{Λ,L}` are the values of the form on the solutions at the basis loads. -/
theorem blockMatEntry_cubeMatrix [NeZero d]
    (hΛ : ∀ z ∈ F, IsNetwork (Λ z) ∧ IsIrreducible (Λ z)) (α β : BlockCoord d) :
    blockMatEntry (cubeMatrix Λ F) α β = (F.card : ℝ)⁻¹ *
      cubeForm F (fun z => Λ z.1) (cubeSol F (fun z => Λ z.1) (blockBasis α))
        (cubeSol F (fun z => Λ z.1) (blockBasis β)) := by
  rw [cubeMatrix, blockMatEntry_blockMatOf]
  by_cases h : α = β
  · subst h
    rw [ite_eq_left rfl, cubePrice_eq_cubeForm hΛ]
  · simp only [h, ite_false, cubePrice_eq_cubeForm hΛ, map_add, LinearMap.add_apply]
    rw [cubeForm_comm _ (cubeSol F _ (blockBasis β)) (cubeSol F _ (blockBasis α))]
    ring

end

end HDHC.CubeQ1
