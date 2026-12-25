module

public import HDHC.Proofs.Cube.BlockForm
public import HDHC.Statements.Cell.MeshLimitMean
public import HDHC.Statements.Cube.CubeWellPosed
public import HDHC.Statements.Cube.SurfaceToContrast
public import HDHC.Statements.Cube.SurfaceEstimateHigh
public import HDHC.Statements.Cube.SurfaceEstimateThree
public import HDHC.Statements.Cell.CellContacts
public import HDHC.Statements.Cell.RobinNetwork
public import HDHC.Statements.Foundation.ContrastBoundHigh
public import HDHC.Statements.Foundation.ContrastBoundThree
public import HDHC.Statements.Foundation.ContrastMinimizers
public import HDHC.Statements.Foundation.ContrastOrder
public import HDHC.Statements.Foundation.ContrastSelfDual
public import HDHC.Statements.Foundation.FiniteResponse
public import HDHC.Statements.Foundation.ReferenceContrastGeOne
public import HDHC.Statements.Foundation.RescaledLaw

/-!
# Assembly of the contrast bounds from the surface estimate
-/

@[expose] public section

open MeasureTheory Matrix Filter

namespace HDHC

noncomputable section

variable {d n : ℕ}

/-! ## Forms and their means -/

/-- The form of the matrix of expectations is the expectation of the form. -/
theorem integrable_blockForm {P : Measure (CoeffSpace d)}
    {Λ : CoeffSpace d → (Fin d → ℤ) → CellMap d n} {F : Finset (Fin d → ℤ)}
    (h : ∀ α β, Integrable (fun a => blockMatEntry (cubeMatrix (Λ a) F) α β) P)
    (b : BlockVec d) :
    Integrable (fun a => blockForm (cubeMatrix (Λ a) F) b) P ∧
      blockForm (meanCubeMatrix P Λ F) b = ∫ a, blockForm (cubeMatrix (Λ a) F) b ∂P := by
  have h1 : ∀ α β, Integrable (fun a => blockCoordOf b α *
      (blockMatEntry (cubeMatrix (Λ a) F) α β * blockCoordOf b β)) P :=
    fun α β => ((h α β).mul_const _).const_mul _
  have h2 : ∀ α, Integrable (fun a => ∑ β, blockCoordOf b α *
      (blockMatEntry (cubeMatrix (Λ a) F) α β * blockCoordOf b β)) P :=
    fun α => integrable_finsetSum _ fun β _ => h1 α β
  simp only [blockForm_eq_sum]
  refine ⟨integrable_finsetSum _ fun α _ => h2 α, ?_⟩
  rw [integral_finsetSum _ fun α _ => h2 α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => h1 α β]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_const_mul, integral_mul_const, meanCubeMatrix, blockMatEntry_blockMatOf]

theorem isSymmetric_meanCubeMatrix (P : Measure (CoeffSpace d))
    (Λ : CoeffSpace d → (Fin d → ℤ) → CellMap d n) (F : Finset (Fin d → ℤ)) :
    IsSymmetricBlockMat (meanCubeMatrix P Λ F) := by
  intro α β
  simp only [meanCubeMatrix, blockMatEntry_blockMatOf, cubeMatrix]
  congr 1
  funext a
  by_cases h : α = β
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm (blockBasis β)]
    ring

/-! ## Lemma 2.2 for the entries -/

/-- Polarization is linear: convergence and integrability of the forms give those of the entries. -/
theorem entries_of_forms {P : Measure (CoeffSpace d)} {M : ℕ → CoeffSpace d → BlockVec d → ℝ}
    {A : CoeffSpace d → BlockVec d → ℝ}
    (h : ∀ b, (∀ n, Integrable (fun a => M n a b) P) ∧ Integrable (fun a => A a b) P ∧
      Tendsto (fun n => ∫ a, |M n a b - A a b| ∂P) atTop (nhds 0)) (α β : BlockCoord d) :
    let pol : (BlockVec d → ℝ) → ℝ := fun F => if α = β then F (blockBasis α) else
      (F (blockBasis α + blockBasis β) - F (blockBasis α) - F (blockBasis β)) / 2
    (∀ n, Integrable (fun a => pol (M n a)) P) ∧
      Tendsto (fun n => ∫ a, pol (M n a) ∂P) atTop (nhds (∫ a, pol (A a) ∂P)) := by
  intro pol
  have hlim : ∀ b, Tendsto (fun n => ∫ a, M n a b ∂P) atTop (nhds (∫ a, A a b ∂P)) := by
    intro b
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (h b).2.2
    rw [← integral_sub ((h b).1 n) (h b).2.1]
    exact norm_integral_le_integral_norm _
  by_cases hαβ : α = β
  · simp only [pol, hαβ, ite_true]
    exact ⟨fun n => (h _).1 n, hlim _⟩
  · simp only [pol, hαβ, ite_false]
    refine ⟨fun n => (((h _).1 n).sub ((h _).1 n) |>.sub ((h _).1 n)).div_const 2, ?_⟩
    have e : ∀ F : CoeffSpace d → BlockVec d → ℝ, (∀ b, Integrable (fun a => F a b) P) →
        ∫ a, (F a (blockBasis α + blockBasis β) - F a (blockBasis α) - F a (blockBasis β)) / 2 ∂P =
          (∫ a, F a (blockBasis α + blockBasis β) ∂P - ∫ a, F a (blockBasis α) ∂P -
            ∫ a, F a (blockBasis β) ∂P) / 2 := by
      intro F hF
      have e1 := (hF (blockBasis α + blockBasis β)).sub (hF (blockBasis α))
      rw [integral_div, ← integral_sub (hF _) (hF _)]
      exact congrArg (· / 2) (integral_sub e1 (hF _))
    rw [e A fun b => (h b).2.1]
    simp only [e (M _) fun b => (h b).1 _]
    exact (((hlim _).sub (hlim _)).sub (hlim _)).div_const 2

/-! ## The Robin maps of a field -/

theorem CoeffSpace.isEllipticOn_unitCell (a : CoeffSpace d) (z : Fin d → ℤ) :
    IsEllipticOn (unitCell z).toBox.toSet a.field := by
  refine ⟨fun i j => ?_, ?_⟩
  · have h : Continuous fun A : Mat d => A i j := continuous_id.matrix_elem i j
    exact (h.comp_aestronglyMeasurable a.1.aestronglyMeasurable).restrict
  · obtain ⟨lam, Lam, -, -, h⟩ := a.2 (‖intVec z‖ + 1) (by positivity)
    refine ⟨lam, Lam, ?_⟩
    have hsub : (unitCell z).toBox.toSet ⊆ Metric.ball (0 : Vec d) (‖intVec z‖ + 1) := by
      intro x hx
      rw [mem_ball_zero_iff]
      have h1 : ‖x - intVec z‖ ≤ 1 / 2 := by
        refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
        have h2 := hx i
        simp only [Cube.toBox, unitCell] at h2
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> simp only [Pi.sub_apply] <;> linarith [h2.1, h2.2]
      have h3 := norm_le_norm_add_norm_sub' x (intVec z)
      linarith
    have hmeas : MeasurableSet (unitCell z).toBox.toSet := by
      have h2 : (unitCell z).toBox.toSet =
          Set.univ.pi fun i => Set.Ioo ((unitCell z).toBox.lo i) ((unitCell z).toBox.hi i) := by
        ext x; simp [Box.toSet, Set.mem_pi]
      rw [h2]
      exact MeasurableSet.univ_pi fun i => measurableSet_Ioo
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hmeas] with x hx hxm
    exact hx (hsub hxm)

/-- Every cell has one Robin map, and it is an irreducible network. -/
theorem exists_robin (hrob : RobinNetwork.Stmt) (hcon : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (z : Fin d → ℤ) (n : ℕ) :
    ∃ Λ : CellMap d n, IsCellRobinMap a.field z Λ ∧ IsNetwork Λ ∧ IsIrreducible Λ ∧
      ∀ Λ' : CellMap d n, IsCellRobinMap a.field z Λ' → Λ' = Λ := by
  have hO : (unitCell z).toBox.IsNondegenerate := fun i => by
    simp only [Cube.toBox, unitCell]; linarith
  have hε : 0 < (mesh n)⁻¹ := inv_pos.2 (by unfold mesh; positivity)
  obtain ⟨⟨Λ, h1, h2⟩, h3⟩ := hrob d (unitCell z).toBox hO a.field (a.isEllipticOn_unitCell z)
    (Terminal d n) ((unitCell z).contacts n (mesh n)⁻¹)
    (hcon d (unitCell z) one_pos n (mesh n)⁻¹ hε).1
  exact ⟨Λ, h1, (h3 Λ h1).1, (h3 Λ h1).2.1, h2⟩

/-! ## The deduction -/

/-- The two cases `V = R` and `V = L^{1/ξ} < R`, for the contrast `t²` of `t G`. -/
theorem contrast_arith {C R L ξ : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hL : 1 ≤ L) (hξ : 1 ≤ ξ) :
    ∃ V : ℝ, 1 ≤ V ∧ V ≤ R ∧
      (V = R → (1 + C * V ^ ξ / L) ^ 2 ≤ 1 + 7 * C ^ 4 * (R ^ ξ / L)) ∧
      (V < R → (C * √(R / V) * (1 + C * V ^ ξ / L)) ^ 2 ≤ 1 + 7 * C ^ 4 * (R ^ ξ / L)) := by
  have hξ0 : 0 < ξ := by linarith
  have hL0 : 0 < L := by linarith
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hC3 : C ≤ C ^ 4 := le_self_pow₀ hC (by norm_num)
  have hC4 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have hC5 : C ^ 3 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have hW1 : 1 ≤ L ^ (1 / ξ) := Real.one_le_rpow hL (by positivity)
  have hWξ : (L ^ (1 / ξ)) ^ ξ = L := by
    rw [← Real.rpow_mul hL0.le, one_div_mul_cancel hξ0.ne', Real.rpow_one]
  refine ⟨min R (L ^ (1 / ξ)), le_min hR hW1, min_le_left _ _, fun h => ?_, fun h => ?_⟩
  · have h1 : R ≤ L ^ (1 / ξ) := by rw [← h]; exact min_le_right _ _
    rw [h]
    have h2 : R ^ ξ ≤ L := by
      rw [← hWξ]; exact Real.rpow_le_rpow (by linarith) h1 hξ0.le
    have h3 : R ^ ξ / L ≤ 1 := (div_le_one hL0).2 h2
    have h4 : 0 ≤ R ^ ξ / L := by positivity
    rw [mul_div_assoc]
    set x := R ^ ξ / L
    have h5 : C ^ 2 * x * x ≤ C ^ 2 * x * 1 := by gcongr
    have h6 : C * x ≤ C ^ 4 * x := by gcongr
    have h7 : C ^ 2 * x ≤ C ^ 4 * x := by gcongr
    have h8 : 0 ≤ C ^ 4 * x := by positivity
    linarith
  · have h1 : min R (L ^ (1 / ξ)) = L ^ (1 / ξ) :=
      min_eq_right (le_of_lt ((min_lt_iff.1 h).resolve_left (lt_irrefl _)))
    rw [h1] at h ⊢
    set W := L ^ (1 / ξ) with hW
    have hW0 : 0 < W := by linarith
    rw [hWξ, mul_div_assoc, div_self hL0.ne', mul_one, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
    have h2 : 1 ≤ R / W := (one_le_div hW0).2 h.le
    have h3 : R / W ≤ R ^ ξ / L := by
      calc R / W = (R / W) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (R / W) ^ ξ := Real.rpow_le_rpow_of_exponent_le h2 hξ
        _ = R ^ ξ / L := by rw [Real.div_rpow (by linarith) hW0.le, hWξ]
    have h4 : 0 ≤ R ^ ξ / L := by positivity
    calc C ^ 2 * (R / W) * (1 + C) ^ 2 ≤ C ^ 2 * (R ^ ξ / L) * (1 + C) ^ 2 := by gcongr
      _ = (C ^ 2 + 2 * C ^ 3 + C ^ 4) * (R ^ ξ / L) := by ring
      _ ≤ (7 * C ^ 4) * (R ^ ξ / L) := by gcongr; linarith
      _ ≤ _ := by linarith

/-- The contrast bound at one length, in normalized units. -/
theorem contrast_le_of_surface [NeZero d] (hrob : RobinNetwork.Stmt) (hcon : CellContacts.Stmt)
    (hwell : CubeWellPosed.Stmt) (hord : ContrastOrder.Stmt) (hself : ContrastSelfDual.Stmt)
    {P : Measure (CoeffSpace d)} [IsProbabilityMeasure P] {L : ℕ} (hL : 1 ≤ L)
    (hfin : HasFiniteResponse P (centeredCube d L).toSet)
    {R ξ C : ℝ} (hR : 1 ≤ R) (hC : 1 ≤ C) (hξ : 1 ≤ ξ)
    (href : ∀ Λ : ∀ n : ℕ, CoeffSpace d → (Fin d → ℤ) → CellMap d n,
      (∀ n a z, IsCellRobinMap a.field z (Λ n a z)) → ∀ α β : BlockCoord d,
        (∀ n, Integrable (fun a => blockMatEntry
          (cubeMatrix (Λ n a) (cubeCells (centeredBase d L) L)) α β) P) ∧
        Tendsto (fun n => blockMatEntry
          (meanCubeMatrix P (Λ n) (cubeCells (centeredBase d L) L)) α β) atTop
          (nhds (blockMatEntry (meanResponse P (centeredCube d L).toSet) α β)))
    (hsurf : ∀ V : ℝ, 1 ≤ V → V ≤ R → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ n →
      ∃ (rule : CoeffSpace d → CellMap d n) (G : BlockMat d),
        IsSurfaceChoice P R V ξ C rule G) :
    sampleContrast P L ≤ 1 + 7 * C ^ 4 * (R ^ ξ / L) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨V, hV1, hVR, hV2, hV3⟩ := contrast_arith hC hR hL1 hξ
  have hV0 : 0 < V := by linarith
  choose Λ hΛ hnet hirr huniq using fun n (a : CoeffSpace d) z => exists_robin hrob hcon a z n
  set z₀ := centeredBase d L
  set Q := cubeCells z₀ L
  have hQ : Q.Nonempty := Fintype.piFinset_nonempty.2 fun i => by simp; omega
  set F : ℕ → BlockMat d := fun n => meanCubeMatrix P (Λ n) Q with hF
  have hFsymm : ∀ n, IsSymmetricBlockMat (F n) := fun n => isSymmetric_meanCubeMatrix P (Λ n) Q
  have hlim : Tendsto (fun n => blockContrast (F n)) atTop (nhds (sampleContrast P L)) :=
    (hord d _ hfin.isSymm hfin.posDef).2.2 F hFsymm fun α β => (href Λ hΛ α β).2
  obtain ⟨n₀, hn₀⟩ := hsurf V hV1 hVR
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (max n₀ 1)] with n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨rule, G, h⟩ := hn₀ n ((le_max_left _ _).trans hn) hn1
  have hint : ∀ α β, Integrable (fun a => blockMatEntry (cubeMatrix (Λ n a) Q) α β) P :=
    fun α β => (href Λ hΛ α β).1 n
  have hW := fun a => (hwell d n Q hQ).2 (Λ n a) fun z _ => ⟨hnet n a z, hirr n a z⟩
  have hFpos : BlockPosDef (F n) := by
    intro b hb
    have hpos : ∀ a, 0 < blockForm (cubeMatrix (Λ n a) Q) b := fun a => (hW a).2.2.2.1 b hb
    rw [hF, (integrable_blockForm hint b).2, integral_pos_iff_support_of_nonneg
      (fun a => (hpos a).le) (integrable_blockForm hint b).1]
    have hsupp : Function.support (fun a => blockForm (cubeMatrix (Λ n a) Q) b) = Set.univ :=
      Set.eq_univ_of_forall fun a => (hpos a).ne'
    rw [hsupp, measure_univ]
    exact one_pos
  obtain ⟨T, K, hT, hK, hG⟩ := h.isSelfDual.2
  obtain ⟨hGpos, hG1⟩ := hself d G T K h.isSelfDual.1 hT hK hG
  -- a bound by a multiple of `G` bounds the contrast
  have hcontrast : ∀ t : ℝ, 0 < t → (∀ b, blockForm (F n) b ≤ t * blockForm G b) →
      blockContrast (F n) ≤ t ^ 2 := by
    intro t ht hle
    have hsymm : IsSymmetricBlockMat (blockScale t G) := by
      intro α β
      have h1 := h.isSelfDual.1 α β
      have h2 : ∀ α β, blockMatEntry (blockScale t G) α β = t * blockMatEntry G α β := by
        intro α β
        cases α <;> cases β <;> rfl
      rw [h2, h2, h1]
    have h1 := (hord d (F n) (hFsymm n) hFpos).1 (blockScale t G) hsymm fun b => by
      rw [blockForm_blockScale]; exact hle b
    rwa [(hord d G h.isSelfDual.1 hGpos).2.1 t ht, hG1, mul_one] at h1
  have hs : 0 < 1 + C * V ^ ξ / L := by positivity
  rcases hVR.eq_or_lt with hVR' | hVR'
  · refine (hcontrast _ hs fun b => ?_).trans (hV2 hVR')
    have hmean : F n = meanCubeMatrix P (cellField rule) Q := by
      simp only [hF, meanCubeMatrix]
      congr 1
      funext α β
      refine integral_congr_ae ?_
      filter_upwards [h.top hVR'] with a ha
      have h1 : cellField rule a = Λ n a := funext fun z => huniq n a z _ (ha z)
      rw [h1]
    rw [hmean]
    exact h.mean_le z₀ L hL b
  · have hq : 0 < C * √(R / V) := mul_pos (by linarith) (Real.sqrt_pos.2 (by positivity))
    refine (hcontrast _ (mul_pos hq hs) fun b => ?_).trans (hV3 hVR')
    have hint' := h.integrable z₀ L hL
    calc blockForm (F n) b
        = ∫ a, blockForm (cubeMatrix (Λ n a) Q) b ∂P := (integrable_blockForm hint b).2
      _ ≤ ∫ a, C * √(R / V) * blockForm (cubeMatrix (cellField rule a) Q) b ∂P := by
          refine integral_mono_ae (integrable_blockForm hint b).1
            ((integrable_blockForm hint' b).1.const_mul _) ?_
          filter_upwards [h.isNetwork, h.price_le] with a ha hp
          have h1 := (hwell d n Q hQ).2 (cellField rule a) fun z _ => ha z
          rw [(hW a).2.1 b, h1.2.1 b]
          exact (hW a).2.2.2.2 (cellField rule a) _ hq.le (fun z _ => ha z)
            (fun z _ => hp z (Λ n a z) (hΛ n a z)) b
      _ = C * √(R / V) * blockForm (meanCubeMatrix P (cellField rule) Q) b := by
          rw [integral_const_mul, (integrable_blockForm hint' b).2]
      _ ≤ C * √(R / V) * ((1 + C * V ^ ξ / L) * blockForm G b) :=
          mul_le_mul_of_nonneg_left (h.mean_le z₀ L hL b) hq.le
      _ = _ := by ring

theorem SurfaceToContrast_of (hrob : RobinNetwork.Stmt) (hcon : CellContacts.Stmt)
    (hwell : CubeWellPosed.Stmt) (hord : ContrastOrder.Stmt) (hself : ContrastSelfDual.Stmt)
    (hmin : ContrastMinimizers.Stmt) (hge : ReferenceContrastGeOne.Stmt)
    (hfin : FiniteResponse.Stmt) (hresc : RescaledLaw.Stmt) (hmesh : MeshLimitMean.Stmt) :
    SurfaceToContrast.Stmt := by
  intro d _ γ ξ hγ hγ1 hξ hsurf
  obtain ⟨C₀, hsurf⟩ := hsurf
  refine ⟨3 + 2 * ξ + 4 * C₀, fun K hK => ?_⟩
  obtain ⟨C, hC, hCle, hsurf⟩ := hsurf K hK
  have hK0 : (0 : ℝ) < 2 * K := by linarith
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  refine ⟨7 * C ^ 4 * 4 ^ ξ, by positivity, ?_, fun P E₀ Ψ S hP L hL => ?_⟩
  · have h1 : (7 : ℝ) ≤ (2 * K) ^ (3 : ℝ) := by
      have h3 : (2 : ℝ) ^ (3 : ℝ) ≤ (2 * K) ^ (3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) h2K (by norm_num)
      have h4 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      linarith
    have h2 : (4 : ℝ) ^ ξ ≤ (2 * K) ^ (2 * ξ) := by
      rw [Real.rpow_mul hK0.le]
      refine Real.rpow_le_rpow (by norm_num) ?_ (by linarith)
      rw [Real.rpow_two]
      nlinarith
    have h3 : C ^ 4 ≤ (2 * K) ^ (4 * C₀) := by
      rw [mul_comm 4 C₀, Real.rpow_mul hK0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) hCle 4
    calc 7 * C ^ 4 * 4 ^ ξ
        ≤ (2 * K) ^ (3 : ℝ) * (2 * K) ^ (4 * C₀) * (2 * K) ^ (2 * ξ) := by gcongr
      _ = (2 * K) ^ (3 + 2 * ξ + 4 * C₀) := by
          rw [← Real.rpow_add hK0, ← Real.rpow_add hK0]; congr 1; ring
  · have hprob := hP.isProbabilityMeasure
    have hsymm := hP.coarse.E₀_isSymm
    have hpos := hP.coarse.E₀_posDef
    obtain ⟨⟨H₀, hH₀⟩, -, -, -, -, ht⟩ := hmin d E₀ hsymm hpos
    have hPi : 1 ≤ referenceContrast E₀ := hge d P E₀ γ K Ψ S hprob hP.coarse
    obtain ⟨hmeas, -, hr⟩ := hresc d (balanceFactor E₀) ht H₀ hH₀.1
    obtain ⟨hr0, -, hr1, hr2⟩ := hr P hprob
    have hfinL := hfin d P E₀ γ K Ψ S hP L hL
    have hLpos : 0 < L := hL.pos
    have hprob' : IsProbabilityMeasure (normalizedLaw P E₀ H₀ hH₀ ht) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas Set.univ).aemeasurable).2 hprob
    have hside : 0 < (centeredCube d L).side := by
      simp only [centeredCube]; exact_mod_cast hLpos
    have hcell : unitCell (0 : Fin d → ℤ) = centeredCube d ((1 : ℕ) : ℝ) := by
      simp only [unitCell, centeredCube, Nat.cast_one]
      congr 1
      funext i
      simp [intVec]
    have hfin0 := hr1 (unitCell 0) one_pos (hcell ▸ hfin d P E₀ γ K Ψ S hP 1 odd_one)
    have h1 := contrast_le_of_surface hrob hcon hwell hord hself hLpos (hr1 _ hside hfinL)
      (by linarith : 1 ≤ 4 * referenceContrast E₀) hC hξ
      (fun Λ hΛ α β => by
        have h2 := entries_of_forms
          (hmesh d _ hprob' (hr0 hP.stationary) hfin0 L hL (hr1 _ hside hfinL) Λ hΛ) α β
        simpa only [meanCubeMatrix, meanResponse, blockMatEntry_blockMatOf, cubeMatrix,
          responseMatrix, normalizedLaw] using h2)
      (hsurf P E₀ Ψ S hP H₀ hH₀ ht)
    have h2 : sampleContrast (normalizedLaw P E₀ H₀ hH₀ ht) L = sampleContrast P L :=
      hr2 L hLpos hfinL
    replace h1 := h2.symm.trans_le h1
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    calc sampleContrast P L - 1
        ≤ 7 * C ^ 4 * (4 ^ ξ * referenceContrast E₀ ^ ξ / L) := by linarith
      _ = _ := by ring

/-- The bound of Theorem `r:1.1` on `Θ_L` from Proposition 2.3. -/
theorem ContrastBoundHigh_of (h : SurfaceToContrast.Stmt) (hs : SurfaceEstimateHigh.Stmt) :
    ContrastBoundHigh.Stmt := by
  intro d hd γ hγ hγ1
  have : NeZero d := ⟨by omega⟩
  simpa only [Real.rpow_one] using h d γ 1 hγ hγ1 le_rfl (hs d hd γ hγ hγ1)

/-- The bound of Theorem `t:three` on `Θ_L` from the surface estimate with the exponent `1 + ε`. -/
theorem ContrastBoundThree_of (h : SurfaceToContrast.Stmt) (hs : SurfaceEstimateThree.Stmt) :
    ContrastBoundThree.Stmt := fun ε hε γ hγ hγ1 =>
  h 3 γ (1 + ε) hγ hγ1 (by linarith) (hs ε hε γ hγ hγ1)

end

end HDHC
