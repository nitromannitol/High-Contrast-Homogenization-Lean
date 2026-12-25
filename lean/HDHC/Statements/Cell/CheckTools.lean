module

public import HDHC.Bridge.Response
public import HDHC.Defs.Cell.Contacts
public import HDHC.Defs.Cell.SanityTrace
public import Homogenization.Sobolev.H1.Algebra.H1Function

/-!
# Tools for the assembly of Lemma 2.1

Elementary facts about fields on a box, combinations of traces, the current of a forward extension
and the energy of the pair that is built from two extensions.
-/

@[expose] public section

open MeasureTheory Matrix Homogenization.Book.Ch02

namespace HDHC

noncomputable section

variable {d : ℕ}

/-! ## Boxes as domains, square integrable fields -/

/-- A nondegenerate box as a domain of the library. -/
def Box.domain (O : Box d) (hO : O.IsNondegenerate) : Domain d where
  carrier := O.toSet
  isDomain := ⟨O.isOpen_toSet, Homogenization.Bornology.IsBounded.isBoundedDomain
      (O.isCompact_closedSet.isBounded.subset O.toSet_subset_closedSet), by
    rw [O.toSet_eq_pi]; exact convex_pi fun _ _ => convex_Ioo _ _⟩
  nonempty := ⟨fun i => (O.lo i + O.hi i) / 2, fun i => by
    have := hO i; constructor <;> linarith⟩

theorem IsEllipticOn.exists_coeffOn {O : Box d} (hO : O.IsNondegenerate) {a : CoeffField d}
    (ha : IsEllipticOn O.toSet a) : ∃ A : CoeffOn (O.domain hO), A.toCoeffField = a := by
  obtain ⟨hm, lam, Lam, h⟩ := ha
  have hne : (ae (volume.restrict O.toSet)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero]
    exact (O.isOpen_toSet.measure_pos volume (O.domain hO).nonempty).ne'
  obtain ⟨x, hx⟩ := h.exists
  refine ⟨⟨a, lam, Lam, hx.1, hx.2.1, fun i j => (hm i j).congr ?_, h⟩, rfl⟩
  filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
  exact (congrFun (congrFun (Homogenization.restrictCoeffField_apply_of_mem
    (U := O.toSet) (a := a) hx) i) j).symm

theorem integrableOn_pairBilin_box {O : Box d} (hO : O.IsNondegenerate) {a : CoeffField d}
    (ha : IsEllipticOn O.toSet a) {X Y : Vec d → BlockVec d}
    (hX : MemLp X 2 (volume.restrict O.toSet)) (hY : MemLp Y 2 (volume.restrict O.toSet)) :
    IntegrableOn (fun x => pairBilin (a x) (X x) (Y x)) O.toSet := by
  obtain ⟨A, hA⟩ := ha.exists_coeffOn hO
  have h := Homogenization.blockPairingIntegrand_integrableOn_of_memBlockL2_of_isEllipticFieldOn
    (U := (O.domain hO).carrier) (X := ⟨fun x => (X x).1, fun x => (X x).2⟩)
    (Y := ⟨fun x => (Y x).1, fun x => (Y x).2⟩) hX hY
    (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_isEllipticFieldOn (O.domain hO) A)
  refine h.congr ?_
  filter_upwards [Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq (O.domain hO) A]
    with x hx
  rw [pairBilin_eq, ← hA, ← hx]
  rfl

theorem pairEnergy_nonneg {lam Lam : ℝ} {A : Mat d} (hA : IsEllipticMatrix lam Lam A)
    (X : BlockVec d) : 0 ≤ pairEnergy A X := by
  rw [pairEnergy_eq]
  refine le_trans ?_ (Homogenization.blockMatrixOfCoeff_coercive_of_isEllipticMatrix hA X)
  have h1 := vecNormSq_nonneg X.1
  have h2 := vecNormSq_nonneg X.2
  have h3 := hA.1
  have h4 : 0 ≤ Homogenization.blockVecDot X X := add_nonneg h1 h2
  positivity

/-- The flux of a square integrable field is square integrable. -/
theorem IsEllipticOn.memLp_flux {U : Set (Vec d)} {a : CoeffField d} (ha : IsEllipticOn U a)
    {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => matVecMul (a x) (G x)) 2 (volume.restrict U) ∧
      MemLp (fun x => matVecMul (a x)ᵀ (G x)) 2 (volume.restrict U) := by
  obtain ⟨hm, lam, Lam, h⟩ := ha
  have hG' := memLp_pi_iff.1 hG
  have hb : ∀ i j, MemLp (fun x => a x i j) ⊤ (volume.restrict U) := fun i j =>
    memLp_top_of_bound (hm i j) Lam (h.mono fun x hx => hx.abs_entry_le i j)
  constructor <;> refine memLp_pi_iff.2 fun i => memLp_finsetSum _ fun j _ => ?_
  · exact (hb i j).fun_mul (hG' j)
  · exact (hb j i).fun_mul (hG' j)

theorem integrable_vecDot {μ : Measure (Vec d)} {F G : Vec d → Vec d} (hF : MemLp F 2 μ)
    (hG : MemLp G 2 μ) : Integrable (fun x => vecDot (F x) (G x)) μ :=
  integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 hF i).integrable_mul (memLp_pi_iff.1 hG i)

theorem integrable_mul_of_memLp {μ : Measure (Vec d)} {f g : Vec d → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg

/-! ## Pointwise algebra -/

/-- The energy of the pair `(G + θ H, A G - θ Aᵀ H)`, `θ = ± 1`: the mixed terms cancel. -/
theorem pairEnergy_exchange {lam Lam : ℝ} {A : Mat d} (hA : IsEllipticMatrix lam Lam A)
    {θ : ℝ} (hθ : θ ^ 2 = 1) (G H : Vec d) :
    pairEnergy A (G + θ • H, matVecMul A G - θ • matVecMul Aᵀ H) =
      2 * vecDot G (matVecMul A G) + 2 * vecDot H (matVecMul A H) := by
  set s := symmPart A with hs
  set k := skewPart A with hk
  have hAsk : A = s + k := by
    ext i j; simp only [hs, hk, symmPart, skewPart, Matrix.add_apply]; ring
  have hst : sᵀ = s := by ext i j; simp only [hs, symmPart, transpose_apply]; ring
  have hkt : kᵀ = -k := by
    ext i j; simp only [hk, skewPart, transpose_apply, Matrix.neg_apply]; ring
  have hskew : IsSkewMat k := hkt
  have hkG : ∀ ξ : Vec d, ξ ⬝ᵥ (k *ᵥ ξ) = 0 := fun ξ => vecDot_skew hskew ξ
  have hdet : IsUnit s.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h0 : s *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero.2 hxy]
    have h1 := hA.2.2.1 (x - y)
    have h2 : vecDot (x - y) (matVecMul A (x - y)) = 0 := by
      rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hAsk, Matrix.add_mulVec, dotProduct_add,
        hkG, h0, dotProduct_zero, add_zero]
    rw [h2] at h1
    exact sub_eq_zero.1 (vecNormSq_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right h1 hA.1) (vecNormSq_nonneg _)))
  have hy : (matVecMul A G - θ • matVecMul Aᵀ H) - matVecMul k (G + θ • H) =
      s *ᵥ (G - θ • H) := by
    simp only [matVecMul_eq_mulVec]
    rw [show Aᵀ = s - k by rw [hAsk, transpose_add, hst, hkt, sub_eq_add_neg]]
    conv_lhs => rw [hAsk]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, smul_sub]
    abel
  have hsym : ∀ x y : Vec d, x ⬝ᵥ (s *ᵥ y) = y ⬝ᵥ (s *ᵥ x) := fun x y => by
    rw [dotProduct_comm, vecDot_mulVec_left, hst]
  have hinv : ∀ w : Vec d, (s *ᵥ w) ⬝ᵥ (s⁻¹ *ᵥ (s *ᵥ w)) = w ⬝ᵥ (s *ᵥ w) := fun w => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, dotProduct_comm]
  have hform : ∀ ξ : Vec d, ξ ⬝ᵥ (A *ᵥ ξ) = ξ ⬝ᵥ (s *ᵥ ξ) := fun ξ => by
    conv_lhs => rw [hAsk]
    rw [Matrix.add_mulVec, dotProduct_add, hkG, add_zero]
  unfold pairEnergy
  rw [← hs, ← hk]
  dsimp only
  rw [hy]
  simp only [vecDot_eq_dotProduct, matVecMul_eq_mulVec, hinv, hform]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add,
    dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  linear_combination (2 * H ⬝ᵥ (s *ᵥ H)) * hθ

/-! ## Smooth functions and combinations -/

/-- A smooth function as an element of `H¹(O)`. -/
def H1Function.ofSmooth {O : Box d} (hO : O.IsNondegenerate) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : H1Function O.toSet :=
  H1Function.ofLib (Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
    (O.domain hO).isDomain (hφ.of_le (by exact_mod_cast le_top)))

theorem H1Function.ofSmooth_grad {O : Box d} (hO : O.IsNondegenerate) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : Vec d) :
    (H1Function.ofSmooth hO hφ).grad x = fun i => (fderiv ℝ φ x) (Pi.single i 1) := rfl

theorem isTrace_ofSmooth {O : Box d} (hO : O.IsNondegenerate) {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : IsTrace O (H1Function.ofSmooth hO hφ) φ :=
  isTrace_of_continuousOn hO (H1Function.ofSmooth hO hφ) hφ.continuous.continuousOn
    (fun x _ => hφ.differentiable (by simp) x) fun _ _ _ => rfl

/-- The combination `u + θ v` in `H¹(U)`. -/
def H1Function.comb {U : Set (Vec d)} (u v : H1Function U) (θ : ℝ) : H1Function U :=
  H1Function.ofLib (u.toLib + θ • v.toLib)

theorem H1Function.comb_toFun {U : Set (Vec d)} (u v : H1Function U) (θ : ℝ) (x : Vec d) :
    (u.comb v θ).toFun x = u.toFun x + θ * v.toFun x := rfl

theorem H1Function.comb_grad {U : Set (Vec d)} (u v : H1Function U) (θ : ℝ) (x : Vec d) :
    (u.comb v θ).grad x = u.grad x + θ • v.grad x := rfl

theorem Box.memLp_of_continuous (O : Box d) {f : Vec d → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict O.toSet) := by
  have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict O.toSet) :=
    ⟨by simpa using O.volume_ne_top.lt_top⟩
  obtain ⟨C, hC⟩ := O.isCompact_closedSet.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx
  exact hC x (O.toSet_subset_closedSet hx)

theorem Box.memLp_surface_of_continuous {O : Box d} (hO : O.IsNondegenerate) {f : Vec d → ℝ}
    (hf : Continuous f) : MemLp f 2 O.surface :=
  O.memLp_surface_of_continuousOn hO hf.continuousOn 2

theorem Box.measurable_outerNormal (O : Box d) (i : Fin d) :
    Measurable fun x => O.outerNormal x i := by
  unfold Box.outerNormal
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
    measurable_const (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i)
      measurable_const) measurable_const measurable_const)

theorem Box.memLp_normal {O : Box d} (hO : O.IsNondegenerate) {Φ : Vec d → Vec d}
    (hΦ : Continuous Φ) : MemLp (fun x => vecDot (Φ x) (O.outerNormal x)) 2 O.surface := by
  refine memLp_finsetSum _ fun i _ => ?_
  have h1 : MemLp (fun x => O.outerNormal x i) ⊤ O.surface := by
    refine memLp_top_of_bound (O.measurable_outerNormal i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    unfold Box.outerNormal
    split_ifs <;> simp
  exact (Box.memLp_surface_of_continuous hO ((continuous_apply i).comp hΦ)).fun_mul h1

theorem IsTrace.comb {O : Box d} (hO : O.IsNondegenerate) {u v : H1Function O.toSet}
    {g h : Vec d → ℝ} (hu : IsTrace O u g) (hv : IsTrace O v h) (θ : ℝ) :
    IsTrace O (u.comb v θ) (fun x => g x + θ * h x) := by
  refine ⟨hu.memL2.add (hv.memL2.const_mul θ), fun Φ hΦ => ?_⟩
  have hdiv : Continuous (divergence Φ) := by
    unfold divergence
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp
      ((hΦ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hΦ2 : MemLp Φ 2 (volume.restrict O.toSet) :=
    memLp_pi_iff.2 fun i => O.memLp_of_continuous ((continuous_apply i).comp hΦ.continuous)
  have hi : ∀ w : H1Function O.toSet, IntegrableOn
      (fun x => w.toFun x * divergence Φ x + vecDot (w.grad x) (Φ x)) O.toSet := fun w =>
    (w.memL2.integrable_mul (O.memLp_of_continuous hdiv)).add
      (integrable_vecDot w.memLp_grad hΦ2)
  have hN := Box.memLp_normal hO hΦ.continuous
  have h1 : ∀ x, (u.comb v θ).toFun x * divergence Φ x + vecDot ((u.comb v θ).grad x) (Φ x) =
      (u.toFun x * divergence Φ x + vecDot (u.grad x) (Φ x)) +
        θ * (v.toFun x * divergence Φ x + vecDot (v.grad x) (Φ x)) := by
    intro x
    simp only [H1Function.comb_toFun, H1Function.comb_grad, vecDot_eq_dotProduct, add_dotProduct,
      smul_dotProduct, smul_eq_mul]
    ring
  have h2 : ∀ x, (g x + θ * h x) * vecDot (Φ x) (O.outerNormal x) =
      g x * vecDot (Φ x) (O.outerNormal x) + θ * (h x * vecDot (Φ x) (O.outerNormal x)) :=
    fun x => by ring
  simp only [h1, h2]
  rw [integral_add (hi u) ((hi v).const_mul θ), integral_add (integrable_mul_of_memLp hu.memL2 hN)
    ((integrable_mul_of_memLp hv.memL2 hN).const_mul θ), integral_const_mul, integral_const_mul,
    hu.green Φ hΦ, hv.green Φ hΦ]

theorem IsNormalTrace.comb {O : Box d} (hO : O.IsNondegenerate) {i j : Vec d → Vec d}
    {b c : Vec d → ℝ} (hi : IsNormalTrace O i b) (hj : IsNormalTrace O j c) (θ : ℝ) :
    IsNormalTrace O (fun x => i x + θ • j x) (fun x => b x + θ * c x) := by
  refine ⟨hi.field_memL2.add (hj.field_memL2.const_smul θ), hi.memL2.add (hj.memL2.const_mul θ),
    fun φ hφ => ?_⟩
  have hφ2 : MemLp (fun x i => (fderiv ℝ φ x) (Pi.single i 1)) 2 (volume.restrict O.toSet) :=
    (H1Function.ofSmooth hO hφ).memLp_grad
  have hφ3 := Box.memLp_surface_of_continuous hO hφ.continuous
  have h1 : ∀ x (w : Vec d), vecDot (i x + θ • j x) w = vecDot (i x) w + θ * vecDot (j x) w := by
    intro x w
    simp only [vecDot_eq_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have h2 : ∀ x, (b x + θ * c x) * φ x = b x * φ x + θ * (c x * φ x) := fun x => by ring
  simp only [h1, h2]
  rw [integral_add (integrable_vecDot hi.field_memL2 hφ2)
    ((integrable_vecDot hj.field_memL2 hφ2).const_mul θ),
    integral_add (integrable_mul_of_memLp hi.memL2 hφ3)
      ((integrable_mul_of_memLp hj.memL2 hφ3).const_mul θ),
    integral_const_mul, integral_const_mul, hi.green φ hφ, hj.green φ hφ]

/-! ## Contact systems -/

namespace ContactSystem

variable {X : Type*} [Fintype X] {𝒦 : ContactSystem d X} {O : Box d}

/-- A boundary integral is the sum of the integrals over the patches. -/
theorem IsValid.integral_eq_sum (h : 𝒦.IsValid O) {F : Vec d → ℝ} (hF : Integrable F O.surface) :
    ∫ y, F y ∂O.surface = ∑ x, ∫ y in 𝒦.patch x, F y ∂O.surface := by
  rw [← integral_iUnion_fintype h.measurable h.disjoint fun x => hF.integrableOn,
    ← setIntegral_univ]
  refine setIntegral_congr_set ?_
  exact (ae_eq_univ.2 h.cover).symm

/-- The density `σ_x (f(x) - g)` on the patch of `x`: the normal current through the contacts. -/
def density (𝒦 : ContactSystem d X) (f : X → ℝ) (g : Vec d → ℝ) (y : Vec d) : ℝ :=
  ∑ x, (𝒦.patch x).indicator (fun y => 𝒦.cond x * (f x - g y)) y

omit [Fintype X] in
theorem IsValid.eq_of_mem (h : 𝒦.IsValid O) {x x' : X} {y : Vec d} (hx : y ∈ 𝒦.patch x)
    (hx' : y ∈ 𝒦.patch x') : x' = x := by
  by_contra hne
  exact Set.disjoint_left.1 (h.disjoint hne) hx' hx

theorem IsValid.density_eq (h : 𝒦.IsValid O) (f : X → ℝ) (g : Vec d → ℝ) {x : X} {y : Vec d}
    (hy : y ∈ 𝒦.patch x) : 𝒦.density f g y = 𝒦.cond x * (f x - g y) := by
  rw [density, Finset.sum_eq_single_of_mem x (Finset.mem_univ x), Set.indicator_of_mem hy]
  exact fun x' _ hne => Set.indicator_of_notMem (fun hy' => hne (h.eq_of_mem hy hy')) _

theorem IsValid.memLp_density (h : 𝒦.IsValid O) (f : X → ℝ) {g : Vec d → ℝ}
    (hg : MemLp g 2 O.surface) : MemLp (𝒦.density f g) 2 O.surface :=
  memLp_finsetSum _ fun x _ =>
    (((memLp_const (f x)).sub hg).const_mul (𝒦.cond x)).indicator (h.measurable x)

end ContactSystem

/-- The current `𝐚 ∇u` of a forward extension has the normal trace `σ_x (f(x) - g)`. This uses that
the trace of a smooth function is its restriction. -/
theorem IsForwardExtension.isNormalTrace {O : Box d} (hO : O.IsNondegenerate) {X : Type*}
    [Fintype X] {𝒦 : ContactSystem d X} (h𝒦 : 𝒦.IsValid O) {a : CoeffField d}
    (ha : ∀ G : Vec d → Vec d, MemLp G 2 (volume.restrict O.toSet) →
      MemLp (fun x => matVecMul (a x) (G x)) 2 (volume.restrict O.toSet)) {f : X → ℝ}
    {u : H1Function O.toSet} {g : Vec d → ℝ} (h : IsForwardExtension O 𝒦 a f u g) :
    IsNormalTrace O (fun x => matVecMul (a x) (u.grad x)) (𝒦.density f g) := by
  have hd := h𝒦.memLp_density f h.trace.memL2
  refine ⟨ha _ u.memLp_grad, hd, fun φ hφ => ?_⟩
  have h1 := h.weak _ _ (isTrace_ofSmooth hO hφ)
  have h2 : ∀ x, vecDot (matVecMul (a x) (u.grad x)) (fun i => (fderiv ℝ φ x) (Pi.single i 1)) =
      vecDot ((H1Function.ofSmooth hO hφ).grad x) (matVecMul (a x) (u.grad x)) := fun x => by
    rw [H1Function.ofSmooth_grad, vecDot_eq_dotProduct, vecDot_eq_dotProduct, dotProduct_comm]
  simp only [h2]
  rw [h1, h𝒦.integral_eq_sum (integrable_mul_of_memLp hd
    (Box.memLp_surface_of_continuous hO hφ.continuous))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (h𝒦.measurable x) fun y hy => ?_
  simp only [h𝒦.density_eq f g hy]
  ring

end

end HDHC
