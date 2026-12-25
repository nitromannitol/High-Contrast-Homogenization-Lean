module

public import HDHC.Proofs.Cell.PatchPairing
public import HDHC.Statements.Cell.CellContacts
public import HDHC.Statements.Cell.TraceExists
public import HDHC.Statements.Cell.TraceSubBox

/-!
# The currents of (3.6) on a patch

The extension on the cell, restricted to a patch, and an extension on the cut patch both have a
normal trace off `Γ`, which on each old square is `ε⁻¹` times the jump of the contact.
-/

public section

open MeasureTheory Set

namespace HDHC.C6

variable {d : ℕ} {z : Fin d → ℤ} {k n N : ℕ} {O : Box d}

/-- A smooth function, as an element of `H¹` of a box, with its trace. -/
theorem exists_smooth_trace {O : Box d} (hO : O.IsNondegenerate) (φ : Vec d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∃ u : H1Function O.toSet, u.toFun = φ ∧
      u.grad = (fun x i => (fderiv ℝ φ x) (Pi.single i 1)) ∧ IsTrace O u φ := by
  have hdom : Homogenization.IsOpenBoundedConvexDomain O.toSet := by
    refine ⟨O.isOpen_toSet, ?_, ?_⟩
    · exact Homogenization.Bornology.IsBounded.isBoundedDomain
        (O.isCompact_closedSet.isBounded.subset O.toSet_subset_closedSet)
    · rw [O.toSet_eq_pi]
      exact convex_pi fun _ _ => convex_Ioo _ _
  set u : H1Function O.toSet :=
    H1Function.ofLib (Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
      hdom (hφ.of_le (by exact_mod_cast le_top))) with hu
  have h1 : u.toFun = φ := by
    rw [hu]
    unfold H1Function.ofLib Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
      Homogenization.H1Function.ofContDiffOnIsSobolevRegularDomain
    rfl
  have h2 : u.grad = fun x i => (fderiv ℝ φ x) (Pi.single i 1) := by
    rw [hu]
    unfold H1Function.ofLib Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain
      Homogenization.H1Function.ofContDiffOnIsSobolevRegularDomain
    rfl
  refine ⟨u, h1, h2, ?_⟩
  have h := isTrace_of_continuousOn hO u (by rw [h1]; exact hφ.continuous.continuousOn)
    (fun x _ => by rw [h1]; exact hφ.differentiable (by simp) x)
    (fun x _ i => by rw [h2, h1])
  rwa [h1] at h

/-- The function on the boundary that is `f x` on the `x`-th set. -/
noncomputable def squareSum {X : Type*} [Fintype X] (S : X → Set (Vec d)) (f : X → Vec d → ℝ)
    (y : Vec d) : ℝ :=
  ∑ x, (S x).indicator (f x) y

theorem squareSum_of_mem {X : Type*} [Fintype X] {S : X → Set (Vec d)}
    (hS : Pairwise fun x y => Disjoint (S x) (S y)) (f : X → Vec d → ℝ) {x : X} {y : Vec d}
    (hy : y ∈ S x) : squareSum S f y = f x y := by
  unfold squareSum
  rw [Finset.sum_eq_single x, indicator_of_mem hy]
  · intro x' _ h
    exact indicator_of_notMem (fun h' => (hS h).le_bot ⟨h', hy⟩) _
  · simp

theorem memLp_squareSum {X : Type*} [Fintype X] {S : X → Set (Vec d)}
    (hS : ∀ x, MeasurableSet (S x)) {f : X → Vec d → ℝ} {μ : Measure (Vec d)}
    (hf : ∀ x, MemLp (f x) 2 μ) : MemLp (squareSum S f) 2 μ :=
  memLp_finsetSum _ fun x _ => (hf x).indicator (hS x)

theorem integral_squareSum_mul {X : Type*} [Fintype X] {S : X → Set (Vec d)}
    (hS : ∀ x, MeasurableSet (S x)) {f : X → Vec d → ℝ} {μ : Measure (Vec d)}
    (hf : ∀ x, MemLp (f x) 2 μ) {φ : Vec d → ℝ} (hφ : MemLp φ 2 μ) :
    ∫ y, squareSum S f y * φ y ∂μ = ∑ x, ∫ y in S x, φ y * f x y ∂μ := by
  have e : ∀ y, squareSum S f y * φ y = ∑ x, (S x).indicator (fun y => φ y * f x y) y := by
    intro y
    unfold squareSum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : y ∈ S x
    · rw [indicator_of_mem h, indicator_of_mem h, mul_comm]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum]
  · exact Finset.sum_congr rfl fun x _ => integral_indicator (hS x)
  · exact fun x _ => (hφ.integrable_mul (hf x)).indicator (hS x)

theorem isNormalTraceOff_neg {Γ : Set (Vec d)} {j : Vec d → Vec d} {b : Vec d → ℝ}
    (h : IsNormalTraceOff O Γ j b) : IsNormalTraceOff O Γ (fun x => -j x) (fun y => -b y) where
  field_memL2 := h.field_memL2.neg
  memL2 := h.memL2.neg
  green φ hφ h0 := by
    have e1 : ∀ x, vecDot (-j x) (fun i => (fderiv ℝ φ x) (Pi.single i 1)) =
        -vecDot (j x) (fun i => (fderiv ℝ φ x) (Pi.single i 1)) := fun x => by
      simp [vecDot]
    simp only [e1, neg_mul, integral_neg, h.green φ hφ h0]

theorem memLp_flux_field {U : Set (Vec d)} {A : CoeffField d} (hA : IsEllipticOn U A)
    (u : H1Function U) :
    MemLp (fun x => matVecMul (A x) (u.grad x)) 2 (volume.restrict U) :=
  memLp_pi_iff.2 fun i => memLp_flux hA u.gradMemL2 i

/-- The extension on the cell, on a patch: its trace and the normal trace of its current. -/
theorem cell_current [NeZero d] (hTE : TraceExists.Stmt) (hTS : TraceSubBox.Stmt)
    (hCC : CellContacts.Stmt) (hO : O.IsNondegenerate) {a : CoeffField d}
    (ha : IsEllipticOn (unitCell z).toBox.toSet a)
    {f : Terminal d n → ℝ} {F : H1Function (unitCell z).toBox.toSet} {gF : Vec d → ℝ}
    (hF : IsForwardExtension (unitCell z).toBox ((unitCell z).contacts n (mesh n)⁻¹) a f F gF)
    (hsub : O.toSet ⊆ (unitCell z).toBox.toSet) :
    ∃ h : Vec d → ℝ, IsTrace O (restrictH1 hsub F) h ∧
      h =ᵐ[O.surface.restrict (unitCell z).toBox.boundary] gF ∧
      IsNormalTraceOff O (O.boundary \ (unitCell z).toBox.boundary)
        (fun x => matVecMul (a x) (F.grad x))
        (squareSum (unitCell z).square fun x y => (mesh n)⁻¹ * (f x - h y)) := by
  have hQnd : (unitCell z).toBox.IsNondegenerate := cell_nondeg z
  obtain ⟨h, hh⟩ := (hTE d O hO).1 (restrictH1 hsub F)
  have hts := hTS d O (unitCell z).toBox hO hQnd hsub
  have hgF := hts.2.1 F gF hF.trace _ h hh Filter.EventuallyEq.rfl
  have hSm : ∀ x : Terminal d n, MeasurableSet ((unitCell z).square x) := fun x =>
    square_measurableSet hCC z x
  have hfh : ∀ x, MemLp (fun y => (mesh n)⁻¹ * (f x - h y)) 2 O.surface := fun x =>
    ((memLp_const (f x)).sub hh.memL2).const_mul _
  have hjm : MemLp (fun x => matVecMul (a x) (F.grad x)) 2 (volume.restrict O.toSet) :=
    (memLp_flux_field ha F).mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨h, hh, hgF, hjm, (memLp_squareSum hSm hfh).mono_measure Measure.restrict_le_self,
    fun φ hφ h0 => ?_⟩
  obtain ⟨u, hu1, hu2, hutr⟩ := exists_smooth_trace hO φ hφ
  have h0' : φ =ᵐ[O.surface.restrict (O.boundary \ (unitCell z).toBox.boundary)] 0 :=
    ae_restrict_of_forall_mem
      ((measurableSet_boundary O).diff (measurableSet_boundary (unitCell z).toBox))
      fun y hy => h0 y hy
  obtain ⟨w, _, hw2, hwtr⟩ := hts.2.2 u φ hutr h0'
  have hweak := hF.weak w _ hwtr
  set μ := O.surface.restrict (unitCell z).toBox.boundary with hμ
  rw [surface_restrict_compl_cut hO, ← hμ,
    integral_squareSum_mul hSm (fun x => (hfh x).mono_measure Measure.restrict_le_self)
      ((O.memLp_surface_of_continuousOn hO hφ.continuous.continuousOn 2).mono_measure
        Measure.restrict_le_self)]
  have eL : ∫ x in (unitCell z).toBox.toSet, vecDot (w.grad x) (matVecMul (a x) (F.grad x)) =
      ∫ x in O.toSet, vecDot (matVecMul (a x) (F.grad x))
        (fun i => (fderiv ℝ φ x) (Pi.single i 1)) := by
    have e : (fun x => vecDot (w.grad x) (matVecMul (a x) (F.grad x))) =
        O.toSet.indicator fun x => vecDot (matVecMul (a x) (F.grad x))
          (fun i => (fderiv ℝ φ x) (Pi.single i 1)) := by
      funext x
      rw [hw2]
      by_cases hx : x ∈ O.toSet
      · rw [indicator_of_mem hx, indicator_of_mem hx, hu2]
        exact dotProduct_comm _ _
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
        simp [vecDot]
    rw [e, setIntegral_indicator O.measurableSet_toSet, inter_eq_right.2 hsub]
  rw [← eL, hweak]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : (unitCell z).square x ⊆ (unitCell z).toBox.boundary :=
    square_subset_cell_boundary z x
  have hμsq : μ.restrict ((unitCell z).square x) =
      O.surface.restrict ((unitCell z).square x) := by
    rw [hμ, Measure.restrict_restrict_of_subset hsq]
  have hQsq : ((unitCell z).toBox.surface.restrict ((unitCell z).square x)).restrict O.boundary =
      μ.restrict ((unitCell z).square x) := by
    rw [Measure.restrict_restrict (measurableSet_boundary O), inter_comm,
      ← Measure.restrict_restrict (hSm x), ← hts.1]
  change (mesh n)⁻¹ * ∫ y in (unitCell z).square x,
    O.boundary.indicator φ y * (f x - gF y) ∂(unitCell z).toBox.surface = _
  have eR : (fun y => O.boundary.indicator φ y * (f x - gF y)) =
      O.boundary.indicator fun y => φ y * (f x - gF y) := by
    funext y
    by_cases hy : y ∈ O.boundary
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  rw [eR, integral_indicator (measurableSet_boundary O), hQsq, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hae : h =ᵐ[μ.restrict ((unitCell z).square x)] gF :=
    ae_restrict_of_ae hgF
  filter_upwards [hae] with y hy
  rw [hy]
  ring

/-- An extension on the cut patch: the normal trace of its current off `Γ`. -/
theorem patch_current [NeZero d] (hTS : TraceSubBox.Stmt) (hCC : CellContacts.Stmt)
    (hcu : IsCellUnion (unitCell z) (mesh k) N O) (hO : O.IsNondegenerate) (hkn : k ≤ n)
    {J : Type*} [Fintype J] {P : J → Set (Vec d)} {τ : J → ℝ}
    (hval : (cutContacts (unitCell z) n O P τ).IsValid O) {A : CoeffField d}
    (hA : IsEllipticOn O.toSet A) {f : cutTerminals (unitCell z) n O ⊕ J → ℝ}
    {W : H1Function O.toSet} {gW : Vec d → ℝ}
    (hW : IsForwardExtension O (cutContacts (unitCell z) n O P τ) A f W gW) :
    IsNormalTraceOff O (O.boundary \ (unitCell z).toBox.boundary)
      (fun x => matVecMul (A x) (W.grad x))
      (squareSum (fun x : cutTerminals (unitCell z) n O => (unitCell z).square x.1)
        fun x y => (mesh n)⁻¹ * (f (Sum.inl x) - gW y)) := by
  have hSm : ∀ x : cutTerminals (unitCell z) n O, MeasurableSet ((unitCell z).square x.1) :=
    fun x => square_measurableSet hCC z x.1
  have hfg : ∀ x : cutTerminals (unitCell z) n O,
      MemLp (fun y => (mesh n)⁻¹ * (f (Sum.inl x) - gW y)) 2 O.surface := fun x =>
    ((memLp_const (f (Sum.inl x))).sub hW.trace.memL2).const_mul _
  refine ⟨memLp_flux_field hA W,
    (memLp_squareSum hSm hfg).mono_measure Measure.restrict_le_self, fun φ hφ h0 => ?_⟩
  obtain ⟨u, _, hu2, hutr⟩ := exists_smooth_trace hO φ hφ
  have hweak := hW.weak u φ hutr
  set μ := O.surface.restrict (unitCell z).toBox.boundary with hμ
  rw [surface_restrict_compl_cut hO, ← hμ,
    integral_squareSum_mul hSm (fun x => (hfg x).mono_measure Measure.restrict_le_self)
      ((O.memLp_surface_of_continuousOn hO hφ.continuous.continuousOn 2).mono_measure
        Measure.restrict_le_self)]
  have eL : ∫ x in O.toSet, vecDot (matVecMul (A x) (W.grad x))
        (fun i => (fderiv ℝ φ x) (Pi.single i 1)) =
      ∫ x in O.toSet, vecDot (u.grad x) (matVecMul (A x) (W.grad x)) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change _ = vecDot (u.grad x) (matVecMul (A x) (W.grad x))
    rw [hu2]
    exact dotProduct_comm _ _
  rw [eL, hweak, Fintype.sum_sum_type]
  -- the new contacts are inside the cell, where `φ` vanishes
  have hnew : ∀ i : J, (cutContacts (unitCell z) n O P τ).cond (Sum.inr i) *
      ∫ y in (cutContacts (unitCell z) n O P τ).patch (Sum.inr i),
        φ y * (f (Sum.inr i) - gW y) ∂O.surface = 0 := by
    intro i
    change τ i * ∫ y in P i, φ y * (f (Sum.inr i) - gW y) ∂O.surface = 0
    have hPm : MeasurableSet (P i) := hval.measurable (Sum.inr i)
    have h1 : ∀ᵐ y ∂O.surface, y ∈ P i → φ y = 0 := by
      have h2 := (ae_restrict_iff' (measurableSet_boundary (unitCell z).toBox)).1
        (ae_mem_square hTS hCC hcu hO hkn)
      filter_upwards [h2, Box.ae_surface_mem_boundary hO] with y hy hyO hyP
      refine h0 y ⟨hyO, fun hyQ => ?_⟩
      obtain ⟨x, hx⟩ := hy hyQ
      have hd : Disjoint ((unitCell z).square x.1) (P i) :=
        hval.disjoint (show (Sum.inl x : cutTerminals (unitCell z) n O ⊕ J) ≠ Sum.inr i by simp)
      exact hd.le_bot ⟨hx, hyP⟩
    rw [integral_eq_zero_of_ae, mul_zero]
    filter_upwards [(ae_restrict_iff' hPm).2 h1] with y hy
    rw [hy, zero_mul, Pi.zero_apply]
  rw [Finset.sum_congr rfl fun i _ => hnew i, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : (unitCell z).square x.1 ⊆ (unitCell z).toBox.boundary :=
    square_subset_cell_boundary z x.1
  have hμsq : μ.restrict ((unitCell z).square x.1) =
      O.surface.restrict ((unitCell z).square x.1) := by
    rw [hμ, Measure.restrict_restrict_of_subset hsq]
  change (mesh n)⁻¹ * ∫ y in (unitCell z).square x.1,
    φ y * (f (Sum.inl x) - gW y) ∂O.surface = _
  rw [hμsq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  ring

/-- The energy (2.3) of a current of a forward extension, with its old contacts. -/
theorem contactEnergy_current (z : Fin d → ℤ) (n : ℕ) (O : Box d) {a A : CoeffField d}
    {U : H1Function O.toSet} {J : Vec d → Vec d} {h b : Vec d → ℝ}
    {f : cutTerminals (unitCell z) n O → ℝ} (hCC : CellContacts.Stmt)
    (hpe : ∀ᵐ x ∂volume.restrict O.toSet,
      pairEnergy (a x) (U.grad x, J x) = 2 * vecDot (U.grad x) (matVecMul (A x) (U.grad x)))
    (hb : ∀ x : cutTerminals (unitCell z) n O, ∀ y ∈ (unitCell z).square x.1,
      b y ^ 2 = ((mesh n)⁻¹ * (f x - h y)) ^ 2) :
    contactEnergy O (oldContacts (unitCell z) n O) a (fun x => (U.grad x, J x)) f h b =
      2 * ((∫ x in O.toSet, vecDot (U.grad x) (matVecMul (A x) (U.grad x))) +
        ∑ x : cutTerminals (unitCell z) n O, (mesh n)⁻¹ *
          ∫ y in (unitCell z).square x.1, (f x - h y) ^ 2 ∂O.surface) := by
  rw [contactEnergy_old, integral_congr_ae hpe, integral_const_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∫ y in (unitCell z).square x.1, b y ^ 2 ∂O.surface =
      ((mesh n)⁻¹) ^ 2 * ∫ y in (unitCell z).square x.1, (f x - h y) ^ 2 ∂O.surface := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (square_measurableSet hCC z x.1) fun y hy => ?_
    rw [hb x y hy, mul_pow]
  rw [e]
  have hm := (mesh_pos n).ne'
  field_simp
  ring

end HDHC.C6
