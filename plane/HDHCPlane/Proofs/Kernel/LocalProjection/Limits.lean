import HDHCPlane.Proofs.Kernel.LocalProjection.Hilbert
import HDHCPlane.Proofs.Kernel.AverageMeasurable.Norms

/-!
# Solutions, restrictions, and the passage to the limit in the gradients

Helper of `LocalProjection.Stmt`: "convergence in `𝒜_U` implies convergence in `H¹_loc(U)`".
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace HDHC.Plane.P9

variable {U : Set (Vec 2)} (hUb : Bornology.IsBounded U) (hUm : MeasurableSet U)
  (a : CoeffSpace 2)

/-! ## Solutions as a subspace -/

/-- The solutions in `H¹(U)`, as a subspace of the triples. -/
noncomputable def solSpace : Submodule ℝ (Triple U) where
  carrier := solutions hUb hUm a
  zero_mem' := ⟨(sobolev U).zero_mem, fun v _ => by rw [map_zero, zero_apply]⟩
  add_mem' := fun {f g} hf hg => ⟨(sobolev U).add_mem hf.1 hg.1, fun v hv => by
    rw [map_add, add_apply, hf.2 v hv, hg.2 v hv, add_zero]⟩
  smul_mem' := fun c f hf => ⟨(sobolev U).smul_mem c hf.1, fun v hv => by
    rw [map_smul, smul_apply, hf.2 v hv, smul_zero]⟩

/-- The gradient of a triple. -/
noncomputable def gradOf (h : Triple U) : Vec 2 → Vec 2 := fun x i => comp U i.succ h x

theorem memLp_grad_gradOf (h : Triple U) (i : Fin 2) :
    MemLp (fun x => gradOf h x i) 2 (volume.restrict U) := Lp.memLp _

/-- The graph of a test function. -/
theorem exists_testGraph {φ : Vec 2 → ℝ} (hφ : IsLocalTest U φ) :
    ∃ v ∈ testGraphs U, ∀ i : Fin 2,
      comp U i.succ v =ᵐ[volume.restrict U] fun x => grad φ x i := by
  set f : Fin 3 → Lp ℝ 2 (volume.restrict U) :=
    Fin.cons ((memLp_test hφ).toLp _) fun i => (memLp_dtest hφ i).toLp _ with hf
  have h0 : comp U 0 (mkTriple f) =ᵐ[volume.restrict U] φ := by
    rw [comp_mkTriple]
    exact (memLp_test hφ).coeFn_toLp
  have h1 : ∀ i : Fin 2, comp U i.succ (mkTriple f) =ᵐ[volume.restrict U]
      fun x => fderiv ℝ φ x (Pi.single i 1) := by
    intro i
    rw [comp_mkTriple, hf, Fin.cons_succ]
    exact (memLp_dtest hφ i).coeFn_toLp
  exact ⟨mkTriple f, ⟨φ, hφ, h0, h1⟩, h1⟩

/-- A solution in the sense of the triples is a weak solution. -/
theorem isWeakSol_of_mem_solSpace {h : Triple U} (hh : h ∈ solSpace hUb hUm a) :
    IsWeakSol a.field U (gradOf h) := by
  intro φ hφ
  obtain ⟨v, hv, hgrad⟩ := exists_testGraph hφ
  have h0 := hh.2 v (subset_closure hv)
  rwa [form_eq_integral hUb hUm a h v (g := gradOf h) (g' := grad φ)
    (fun _ => EventuallyEq.rfl) hgrad] at h0

/-- A weak solution in `H¹(U)` is a solution in the sense of the triples. -/
theorem ofH1_mem_solSpace (w : H1Function U) (hw : IsWeakSol a.field U w.grad) :
    ofH1 w ∈ solSpace hUb hUm a := by
  refine ⟨ofH1_mem w, fun v hv => ?_⟩
  have hcl : IsClosed {v : Triple U | form hUb hUm a (ofH1 w) v = 0} :=
    isClosed_eq (form hUb hUm a (ofH1 w)).continuous continuous_const
  refine closure_minimal (s := (testGraphs U : Set (Triple U))) ?_ hcl hv
  rintro v ⟨φ, hφ, -, h1⟩
  change form hUb hUm a (ofH1 w) v = 0
  rw [form_eq_integral hUb hUm a _ v (g := w.grad) (g' := grad φ) (comp_ofH1_succ w) h1]
  exact hw φ hφ

/-! ## Restriction to a smaller set -/

/-- A function of `H¹_loc(U)` on a set with compact closure in `U` belongs to `H¹`. -/
noncomputable def restrictH1 {V L : Set (Vec 2)} {u : Vec 2 → ℝ} {du : Vec 2 → Vec 2}
    (h : IsH1Loc U u du) (hL : IsCompact L) (hVL : V ⊆ L)
    (hLU : L ⊆ U) : H1Function V where
  toFun := u
  grad := du
  memL2 := (h.memL2 L hL hLU).mono_measure (Measure.restrict_mono hVL le_rfl)
  gradMemL2 i := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp_memLp'
    (h.gradMemL2 L hL hLU)).mono_measure (Measure.restrict_mono hVL le_rfl)
  hasWeakGradient i φ hφ hc hs := by
    have hVU : V ⊆ U := hVL.trans hLU
    have key : ∀ F : Vec 2 → ℝ, (∀ x, x ∉ V → F x = 0) → ∫ x in V, F x = ∫ x in U, F x := by
      intro F hF
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun hxV => hx (hVU hxV)]
    have h1 : ∀ x, x ∉ V → u x * fderiv ℝ φ x (Pi.single i 1) = 0 := by
      intro x hx
      rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hs h), zero_apply, mul_zero]
    have h2 : ∀ x, x ∉ V → du x i * φ x = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero]
    rw [key _ h1, key _ h2]
    exact h.hasWeakGradient i φ hφ hc (hs.trans hVU)

theorem isH1Loc_of_mem_sobolev {h : Triple U} (hh : h ∈ sobolev U) :
    IsH1Loc U (fun x => comp U 0 h x) (gradOf h) := by
  refine ⟨fun K _ hK => (Lp.memLp (comp U 0 h)).mono_measure (Measure.restrict_mono hK le_rfl),
    fun K _ hK => ?_, fun i φ hφ hc hs => hh i φ ⟨hφ, hc, hs⟩⟩
  exact MemLp.of_eval fun i => (memLp_grad_gradOf h i).mono_measure
    (Measure.restrict_mono hK le_rfl)

/-! ## Caccioppoli for the difference with a solution -/

/-- `∫_K |du - ∇s|² ≤ C ‖u - s‖²_{L²(U)}` for a solution `u ∈ H¹_loc(U)` and a solution
`s ∈ H¹(U)`. -/
theorem exists_grad_sub_le {Q : Cube 2} (hQ : 0 < Q.side) (a : CoeffSpace 2) {K : Set (Vec 2)}
    (hK : IsCompact K) (hKQ : K ⊆ Q.toSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec 2 → ℝ) (du : Vec 2 → Vec 2), IsH1Loc Q.toSet u du →
      IsWeakSol a.field Q.toSet du → ∀ (hu : MemLp u 2 (volume.restrict Q.toSet)),
      ∀ s ∈ solSpace Q.isBounded Q.measurableSet a, ∀ i : Fin 2,
        IntegrableOn (fun x => (du x i - gradOf s x i) ^ 2) K ∧
        ∫ x in K, (du x i - gradOf s x i) ^ 2 ≤ C * ‖hu.toLp u - comp Q.toSet 0 s‖ ^ 2 := by
  obtain ⟨V, L, C, hVo, hL, hKV, hVL, hLU, hC, hcac⟩ := exists_caccioppoli a hQ hK hKQ
  refine ⟨C, hC, fun u du hloc hsol hu s hs i => ?_⟩
  have hVm := hVo.measurableSet
  have hVU : V ⊆ Q.toSet := hVL.trans hLU
  have hVb : Bornology.IsBounded V := Q.isBounded.subset hVU
  set w₁ := restrictH1 hloc hL hVL hLU with hw₁
  set w₂ := restrictH1 (isH1Loc_of_mem_sobolev hs.1) hL hVL hLU with hw₂
  set w : H1Function V :=
    { toFun := fun x => w₁.toFun x - w₂.toFun x
      grad := fun x i => w₁.grad x i - w₂.grad x i
      memL2 := w₁.memL2.sub w₂.memL2
      gradMemL2 := fun i => (w₁.gradMemL2 i).sub (w₂.gradMemL2 i)
      hasWeakGradient := fun i φ h1 h2 h3 => by
        have hφ : IsLocalTest V φ := ⟨h1, h2, h3⟩
        have i1 : ∀ F : Vec 2 → ℝ, MemLp F 2 (volume.restrict V) →
            Integrable (fun x => F x * fderiv ℝ φ x (Pi.single i 1)) (volume.restrict V) :=
          fun F hF => hF.integrable_mul (memLp_dtest hφ i)
        have i2 : ∀ F : Vec 2 → ℝ, MemLp F 2 (volume.restrict V) →
            Integrable (fun x => F x * φ x) (volume.restrict V) :=
          fun F hF => hF.integrable_mul (memLp_test hφ)
        simp only [sub_mul]
        rw [integral_sub (i1 _ w₁.memL2) (i1 _ w₂.memL2),
          integral_sub (i2 _ (w₁.gradMemL2 i)) (i2 _ (w₂.gradMemL2 i)),
          w₁.hasWeakGradient i φ h1 h2 h3, w₂.hasWeakGradient i φ h1 h2 h3]
        ring } with hw
  have hflux : ∀ (g : Vec 2 → Vec 2), (∀ j, MemLp (fun x => g x j) 2 (volume.restrict V)) →
      ∀ φ : Vec 2 → ℝ, IsLocalTest V φ →
        Integrable (fun x => vecDot (matVecMul (a.field x) (g x)) (grad φ x))
          (volume.restrict V) := by
    intro g hg φ hφ
    exact P2.integrable_vecDot_of_memLp
      (MemLp.of_eval fun i => memLp_flux a hVb hVm hg i)
      (MemLp.of_eval fun i => memLp_dtest hφ i)
  have htoU : ∀ (g : Vec 2 → Vec 2), IsWeakSol a.field Q.toSet g → ∀ φ : Vec 2 → ℝ,
      IsLocalTest V φ → ∫ x in V, vecDot (matVecMul (a.field x) (g x)) (grad φ x) = 0 := by
    intro g hg φ hφ
    have h0 : ∀ x, x ∉ V → vecDot (matVecMul (a.field x) (g x)) (grad φ x) = 0 := by
      intro x hx
      have : grad φ x = 0 := by
        funext j
        simp [grad, fderiv_of_notMem_tsupport ℝ fun h => hx (hφ.tsupport_subset h)]
      rw [this]
      simp [vecDot]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q.toSet)
        fun x hx => h0 x fun hxV => hx (hVU hxV)]
    exact hg φ ⟨hφ.contDiff, hφ.hasCompactSupport, hφ.tsupport_subset.trans hVU⟩
  have hwsol : IsWeakSol a.field V w.grad := by
    intro φ hφ
    have e : (fun x => vecDot (matVecMul (a.field x) (w.grad x)) (grad φ x)) =
        fun x => vecDot (matVecMul (a.field x) (du x)) (grad φ x) -
          vecDot (matVecMul (a.field x) (gradOf s x)) (grad φ x) := by
      funext x
      change vecDot (matVecMul (a.field x) (du x - gradOf s x)) (grad φ x) = _
      simp only [vecDot, matVecMul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_mul]
    have e1 := integral_sub (hflux du w₁.gradMemL2 φ hφ) (hflux (gradOf s) w₂.gradMemL2 φ hφ)
    rw [e, e1, htoU _ hsol φ hφ, htoU _ (isWeakSol_of_mem_solSpace _ _ a hs) φ hφ, sub_zero]
  have h1 := hcac w hwsol
  have hgi : ∀ j, IntegrableOn (fun x => w.grad x j ^ 2) K := fun j =>
    IntegrableOn.mono_set (w.gradMemL2 j).integrable_sq hKV
  have hsum : IntegrableOn (fun x => vecNormSq (w.grad x)) K := by
    simp only [vecNormSq, vecDot, ← sq]
    exact integrable_finsetSum _ fun j _ => hgi j
  refine ⟨hgi i, ?_⟩
  have h2 : ∫ x in K, w.grad x i ^ 2 ≤ ∫ x in K, vecNormSq (w.grad x) := by
    refine integral_mono (hgi i) hsum fun x => ?_
    change w.grad x i ^ 2 ≤ ∑ j, w.grad x j * w.grad x j
    rw [sq]
    exact Finset.single_le_sum (f := fun j => w.grad x j * w.grad x j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  refine h2.trans (h1.trans (mul_le_mul_of_nonneg_left ?_ hC))
  have h3 : ∫ x in V, w.toFun x ^ 2 ≤ ∫ x in Q.toSet, (u x - comp Q.toSet 0 s x) ^ 2 :=
    setIntegral_mono_set (hu.sub (Lp.memLp (comp Q.toSet 0 s))).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _) hVU.eventuallyLE
  refine h3.trans (le_of_eq ?_)
  rw [real_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hu.toLp u) (comp Q.toSet 0 s), hu.coeFn_toLp] with x h4 h5
  rw [h4, Pi.sub_apply, h5]

/-! ## Passing to the limit -/

/-- `L²` convergence on a set of finite measure implies `L¹` convergence. -/
theorem tendsto_integral_norm_of_sq {K : Set (Vec 2)} [IsFiniteMeasure (volume.restrict K)]
    {f : ℕ → Vec 2 → ℝ} (hf : ∀ n, MemLp (f n) 2 (volume.restrict K))
    (h : Tendsto (fun n => ∫ x in K, f n x ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in K, ‖f n x‖) atTop (𝓝 0) := by
  have h1 : MemLp (fun _ => (1 : ℝ)) 2 (volume.restrict K) := memLp_const 1
  have lim := (h.sqrt.const_mul ‖h1.toLp _‖)
  rw [Real.sqrt_zero, mul_zero] at lim
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) lim
  have h2 := real_inner_le_norm (h1.toLp _) ((hf n).norm.toLp _)
  have e1 : ⟪h1.toLp _, (hf n).norm.toLp _⟫ = ∫ x in K, ‖f n x‖ := by
    rw [real_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, (hf n).norm.coeFn_toLp] with x h3 h4
    rw [h3, h4, one_mul]
  have e2 : ‖(hf n).norm.toLp _‖ = √(∫ x in K, f n x ^ 2) := by
    rw [norm_toLp_eq_intNorm, intNorm]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  rwa [e1, e2] at h2

/-- `∫ κ f_n → ∫ κ g` if `f_n → g` in `L²(K)` and `κ` is bounded on `K`. -/
theorem tendsto_integral_mul_of_sq {K : Set (Vec 2)} [IsFiniteMeasure (volume.restrict K)]
    {f : ℕ → Vec 2 → ℝ} {g κ : Vec 2 → ℝ} (hf : ∀ n, MemLp (f n) 2 (volume.restrict K))
    (hg : MemLp g 2 (volume.restrict K)) (hκ : AEStronglyMeasurable κ (volume.restrict K))
    {B : ℝ} (hB : ∀ᵐ x ∂volume.restrict K, ‖κ x‖ ≤ B)
    (h : Tendsto (fun n => ∫ x in K, (g x - f n x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in K, κ x * f n x) atTop (𝓝 (∫ x in K, κ x * g x)) := by
  have h1 := tendsto_integral_norm_of_sq (f := fun n x => g x - f n x) (fun n => hg.sub (hf n)) h
  have lim := h1.const_mul B
  rw [mul_zero] at lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  have hi : ∀ F : Vec 2 → ℝ, MemLp F 2 (volume.restrict K) →
      Integrable (fun x => κ x * F x) (volume.restrict K) := fun F hF =>
    (hF.integrable one_le_two).bdd_mul hκ hB
  rw [← integral_sub (hi _ (hf n)) (hi _ hg), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.sub (hf n)).integrable one_le_two |>.norm.const_mul B)
    ?_
  filter_upwards [hB] with x hx
  rw [← mul_sub, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The limit of the integrals of gradients and fluxes: if `∂_i h_n → du_i` in `L²(K)` and `κ`
is bounded and vanishes off `K`, then `∫ κ ∂_j h_n` and `∫ κ (𝐚 ∇h_n)_j` converge. -/
theorem tendsto_weighted (a : CoeffSpace 2) {K : Set (Vec 2)} (hK : IsCompact K) (hKU : K ⊆ U)
    {du : Vec 2 → Vec 2} (hdu : ∀ i, MemLp (fun x => du x i) 2 (volume.restrict K))
    {h : ℕ → Triple U}
    (hlim : ∀ i : Fin 2, Tendsto (fun n => ∫ x in K, (du x i - gradOf (h n) x i) ^ 2) atTop
      (𝓝 0))
    {κ : Vec 2 → ℝ} (hκ : AEStronglyMeasurable κ volume) {B : ℝ} (hB : ∀ x, |κ x| ≤ B)
    (h0 : ∀ x, x ∉ K → κ x = 0) (j : Fin 2) :
    Tendsto (fun n => ∫ x in K, κ x * gradOf (h n) x j) atTop (𝓝 (∫ x, κ x * du x j)) ∧
    Tendsto (fun n => ∑ l : Fin 2, ∫ x in K, a.field x j l * (κ x * gradOf (h n) x l)) atTop
      (𝓝 (∫ x, κ x * matVecMul (a.field x) (du x) j)) := by
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hf : ∀ n (l : Fin 2), MemLp (fun x => gradOf (h n) x l) 2 (volume.restrict K) :=
    fun n l => (memLp_grad_gradOf (h n) l).mono_measure (Measure.restrict_mono hKU le_rfl)
  have hzero : ∀ F : Vec 2 → ℝ, ∫ x, κ x * F x = ∫ x in K, κ x * F x := fun F =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [h0 x hx, zero_mul]).symm
  constructor
  · rw [hzero fun x => du x j]
    exact tendsto_integral_mul_of_sq (fun n => hf n j) (hdu j) hκ.restrict
      (ae_of_all _ hB) (hlim j)
  have hent : ∀ l : Fin 2, MemLp (fun x => a.field x j l) ∞ (volume.restrict K) := fun l =>
    memLp_top_entry a hK.isBounded hK.measurableSet j l
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Vec 2)
  obtain ⟨lam, Lam, -, -, hell⟩ := a.2 (max R 1) (lt_max_of_lt_right one_pos)
  have hbd : ∀ l : Fin 2, ∀ᵐ x ∂volume.restrict K, ‖a.field x j l * κ x‖ ≤ Lam * B := by
    intro l
    filter_upwards [ae_restrict_of_ae hell, ae_restrict_mem hK.measurableSet] with x hx hxK
    have h1 := IsEllipticMatrix.abs_entry_le
      (hx (Metric.ball_subset_ball (le_max_left _ _) (hR hxK))) j l
    rw [norm_mul]
    exact mul_le_mul h1 (hB x) (norm_nonneg _) ((abs_nonneg _).trans h1)
  have hm : ∀ l : Fin 2, AEStronglyMeasurable (fun x => a.field x j l * κ x)
      (volume.restrict K) := fun l => (hent l).aestronglyMeasurable.mul hκ.restrict
  have hi : ∀ l : Fin 2, Integrable (fun x => a.field x j l * κ x * du x l)
      (volume.restrict K) := fun l =>
    ((hdu l).integrable one_le_two).bdd_mul (hm l) (hbd l)
  have e : ∫ x, κ x * matVecMul (a.field x) (du x) j =
      ∑ l : Fin 2, ∫ x in K, a.field x j l * κ x * du x l := by
    rw [hzero, ← integral_finsetSum _ fun l _ => hi l]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [matVecMul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  refine tendsto_finsetSum _ fun l _ => ?_
  have h2 := tendsto_integral_mul_of_sq (fun n => hf n l) (hdu l) (hm l) (hbd l) (hlim l)
  simp only [mul_assoc] at h2 ⊢
  exact h2

end HDHC.Plane.P9
