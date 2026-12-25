import HDHCPlane.Statements.Iteration.Orthogonality
import HDHCPlane.Statements.Iteration.Oscillation
import HDHCPlane.Proofs.Iteration.Orthogonality.Bounds

/-!
# Lemma `l:orth`: orthogonality

Target `Orthogonality.Stmt`. `𝔼 ∫_{C_0} v · w = 0` (`Orthogonality/Divergence.lean`) and the
symmetry of `s̄` give the first bound; the second one is `V_{r'} = g_1 * V_r` and the periodized
kernel at time `1` (`Orthogonality/Bounds.lean`).

The inputs `Oscillation.Stmt`, `Growth.Stmt`, `AverageStationary.Stmt` and `AverageMeasurable.Stmt`
are hypotheses; `PeriodicKernel.Stmt` and `HeatPotential.Stmt` are proved.
-/

open MeasureTheory
open scoped ENNReal

namespace HDHC.Plane

open P11 in
/-- S23, `l:orth`, from `Oscillation.Stmt`, `Growth.Stmt`, `AverageStationary.Stmt` and
`AverageMeasurable.Stmt`. -/
theorem Orthogonality.proof_of (hO : Oscillation.Stmt) (hG : Growth.Stmt)
    (hS : AverageStationary.Stmt) (hM : AverageMeasurable.Stmt) : Orthogonality.Stmt := by
  intro c hc M
  obtain ⟨m, hO⟩ := hO c hc
  obtain ⟨CO, _, hO⟩ := hO M 2 le_rfl (by norm_num)
  obtain ⟨c₀, CG, _, _, hper⟩ := PeriodicKernel.proof
  set CG' := max CG 0 with hCG'
  refine ⟨max 2 (2 * √(2 * CG')), le_trans one_le_two (le_max_left _ _),
    fun Λ P D h α M' hα hα' hM' hR r hr => ?_⟩
  set C := max 2 (2 * √(2 * CG')) with hC
  have F := facts hG hS hM hc h
  have := F.prob
  have hM0 : 0 ≤ M' := zero_le_one.trans hM'
  have hr1 : 1 ≤ r := le_trans (Real.one_le_sqrt.2 one_le_two) hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hΛ := F.matrix.one_le
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  -- `𝔼 ∫_{C_0} v · w = 0`
  have hcross (i : Fin 2) : ∫ y in cell, ∫ a, cross D r i y a ∂P = 0 := by
    have hm := ((hM c M Λ P D hc h).2 D.phi (Or.inl rfl) (Pi.single i 1)).1 (r ^ 2) (pow_pos hr0 2)
    refine setIntegral_cross_eq_zero F hα hM0 hR hr1 i hm (K := CO * Λ ^ m * M')
      fun ϱ x hrϱ hx => ?_
    have h1 := (hO Λ P D h α M' hα hα' hM' hR (Pi.single i 1)).2 r ϱ x hr hrϱ hx
    have e : vecLen (Pi.single i 1 : Vec 2) = 1 := by
      have : vecNormSq (Pi.single i 1 : Vec 2) = 1 := by
        rw [P7.vecNormSq_two]
        fin_cases i <;> simp
      rw [vecLen, this, Real.sqrt_one]
    rwa [e, mul_one] at h1
  have hmain := setIntegral_sqVW_le F hM0 hR hr1 hcross
  have hei := integrableOn_integral_sqVW F hM0 hR hr1
  have hdi := integrableOn_integral_sqD F hM0 hR hr1
  have he0 (y : Vec 2) : 0 ≤ ∫ a, sqVW D r y a ∂P := integral_nonneg fun a => sqVW_nonneg _ _ _ a
  have hd0 (y : Vec 2) : 0 ≤ ∫ a, sqD D r y a ∂P := integral_nonneg fun a => sqD_nonneg _ _ _ a
  have hC2 : 2 ≤ C := le_max_left _ _
  -- `|D_r|²` in entries is at most `2 |D_r|²`
  have hcol (y : Vec 2) (a : CoeffSpace 2) (ha : a ∈ D.Ω) :
      sqD D r y a ≤ 2 * opNorm (D.Dev r y a) ^ 2 := by
    have h0 := sum_sq_col_le (D.Dev r y a) 0
    have h1 := sum_sq_col_le (D.Dev r y a) 1
    simp only [sqD, Dm, Set.indicator_of_mem ha, Fin.sum_univ_two] at h0 h1 ⊢
    linarith
  constructor
  · -- the first bound
    have hL : ∫⁻ y in (unitCell (0 : Fin 2 → ℤ)).toSet, ∫⁻ a,
        ENNReal.ofReal (opNorm (D.V r y a) ^ 2 + opNorm (D.W r y a) ^ 2) ∂P ≤
          ENNReal.ofReal (∫ y in cell, ∫ a, sqVW D r y a ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hei (Filter.Eventually.of_forall he0)]
      refine lintegral_mono fun y => ?_
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_sqVW F hM0 hR hr1 y)
        (Filter.Eventually.of_forall fun a => sqVW_nonneg _ _ _ a)]
      refine lintegral_mono_ae ?_
      filter_upwards [F.ae_mem] with a ha
      refine ENNReal.ofReal_le_ofReal ?_
      refine (add_le_add (sq_opNorm_le _) (sq_opNorm_le _)).trans (le_of_eq ?_)
      simp [sqVW, Vm, Wm, ha, Finset.sum_add_distrib]
    have hR' : ENNReal.ofReal (∫ y in cell, (∫ a, sqD D r y a ∂P) / 2) ≤
        ∫⁻ y in (unitCell (0 : Fin 2 → ℤ)).toSet, ∫⁻ a,
          ENNReal.ofReal (opNorm (D.Dev r y a) ^ 2) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal (hdi.div_const 2)
        (Filter.Eventually.of_forall fun y => div_nonneg (hd0 y) zero_le_two)]
      refine lintegral_mono fun y => ?_
      rw [← integral_div, ofReal_integral_eq_lintegral_ofReal
        ((integrable_sqD F hM0 hR hr1 y).div_const 2)
        (Filter.Eventually.of_forall fun a => div_nonneg (sqD_nonneg _ _ _ a) zero_le_two)]
      refine lintegral_mono_ae ?_
      filter_upwards [F.ae_mem] with a ha
      exact ENNReal.ofReal_le_ofReal (by linarith [hcol y a ha])
    refine hL.trans (le_trans ?_ (mul_le_mul_right hR' _))
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (hmain.trans ?_)
    have hd' : 0 ≤ ∫ y in cell, ∫ a, sqD D r y a ∂P := integral_nonneg hd0
    rw [integral_div]
    have := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (sq_nonneg Λ) hd')
    linarith
  · -- the second bound
    intro y
    set N := ⨆ z : Vec 2, eLpNorm (fun a => opNorm (D.Dev r z a)) 2 P with hN
    have hC0 : 0 < C * Λ := mul_pos (by linarith) (one_pos.trans_le hΛ)
    by_cases htop : N = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC0).ne']
      exact le_top
    set n := N.toReal with hn
    have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
    have hdz (z : Vec 2) : ∫ a, sqD D r z a ∂P ≤ 2 * n ^ 2 := by
      have h1 : eLpNorm (fun a => opNorm (D.Dev r z a)) 2 P ≤ ENNReal.ofReal n := by
        rw [hn, ENNReal.ofReal_toReal htop, hN]
        exact le_iSup (fun z => eLpNorm (fun a => opNorm (D.Dev r z a)) 2 P) z
      have h2 : MemLp (fun a => opNorm (D.Dev r z a)) 2 P := h1.trans_lt ENNReal.ofReal_lt_top
      have h3 := integral_sq_le_of_eLpNorm_le h2 hn0 h1
      have i1 : Integrable (fun a => 2 * opNorm (D.Dev r z a) ^ 2) P := h2.integrable_sq.const_mul 2
      refine (integral_mono_ae (integrable_sqD F hM0 hR hr1 z) i1 ?_).trans ?_
      · filter_upwards [F.ae_mem] with a ha
        exact hcol z a ha
      · rw [integral_const_mul]
        linarith
    have hdc : ∫ z in cell, ∫ a, sqD D r z a ∂P ≤ 2 * n ^ 2 := by
      have i1 : IntegrableOn (fun _ : Vec 2 => 2 * n ^ 2) cell := integrable_const _
      refine (integral_mono hdi i1 hdz).trans (le_of_eq ?_)
      rw [integral_const, probReal_univ, one_smul]
    have hec : ∫ z in cell, ∫ a, sqVW D r z a ∂P ≤ Λ ^ 2 * (2 * n ^ 2) :=
      hmain.trans (mul_le_mul_of_nonneg_left hdc (sq_nonneg _))
    have hq : IsShape D.q Λ := F.matrix.isShape
    have hper' (x : Vec 2) : ∑' k : Fin 2 → ℤ, gauss D.q 1 (x + intVec k) ≤ CG' :=
      (hper Λ D.q hq 1 le_rfl x).2.2.trans (le_max_left _ _)
    have hCG0 : 0 ≤ CG' := le_max_right _ _
    set r' := √(r ^ 2 + 1) with hr'
    have hr'e : r' = √(r ^ 2 + 1 ^ 2) := by rw [one_pow]
    set K := √(2 * CG') * Λ * n with hK
    have hK0 : 0 ≤ K := by positivity
    have hKK : CG' * (Λ ^ 2 * (2 * n ^ 2)) ≤ K ^ 2 := by
      refine le_of_eq ?_
      rw [hK, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hVW (z : Vec 2) (j i : Fin 2) := memLp_VW F hM0 hR hr1 z j i
    have hVb : eLpNorm (fun a => opNorm (D.V r' y a)) 2 P ≤ ENNReal.ofReal K := by
      refine eLpNorm_opNorm_conv_le F hCG0 hper' y (X := fun z j i => Vm D r z j i)
        (Z := fun j i => Vm D r' y j i) (fun j i => measurable_Vm F hr0 j i)
        (fun z j i => (hVW z j i).1.1) (fun z j i => (hVW z j i).1.2)
        (fun z k j i a => Vm_translate F hr0 z k j i a) (fun j i a => ?_)
        (fun j i => (Vm_ae F r' y j i).symm) hei (fun z => ?_) hec hK0 hKK
      · have := (Vm_semigroup F hr0 one_pos y j i a).2
        rwa [← hr'e, one_pow] at this
      · rw [integral_sqVW F hM0 hR hr1]
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        exact integral_mono (hVW z j i).1.1.integrable_sq (integrable_sq_add F hM0 hR hr1 z j i)
          fun a => le_add_of_nonneg_right (sq_nonneg _)
    have hWb : eLpNorm (fun a => opNorm (D.W r' y a)) 2 P ≤ ENNReal.ofReal K := by
      refine eLpNorm_opNorm_conv_le F hCG0 hper' y (X := fun z j i => Wm D r z j i)
        (Z := fun j i => Wm D r' y j i) (fun j i => measurable_Wm F hr0 j i)
        (fun z j i => (hVW z j i).2.1) (fun z j i => (hVW z j i).2.2)
        (fun z k j i a => Wm_translate F hr0 z k j i a) (fun j i a => ?_)
        (fun j i => (Wm_ae F r' y j i).symm) hei (fun z => ?_) hec hK0 hKK
      · have := (Wm_semigroup F hr0 one_pos y j i a).2
        rwa [← hr'e, one_pow] at this
      · rw [integral_sqVW F hM0 hR hr1]
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
        exact integral_mono (hVW z j i).2.1.integrable_sq (integrable_sq_add F hM0 hR hr1 z j i)
          fun a => le_add_of_nonneg_left (sq_nonneg _)
    refine (add_le_add hVb hWb).trans ?_
    have eN : N = ENNReal.ofReal n := (ENNReal.ofReal_toReal htop).symm
    rw [eN, ← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_add hK0 hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 * √(2 * CG') ≤ C := le_max_right _ _
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hΛ0 hn0)
    rw [hK]
    linarith

end HDHC.Plane
