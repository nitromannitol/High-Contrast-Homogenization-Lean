module

public import HDHC.Proofs.Cell.ForwardExtension.Form
public import HDHC.Statements.Cell.ForwardExtension
public import HDHC.Statements.Cell.TraceOperations

/-!
# `HDHC.ForwardExtension.Stmt`: the forward problem on a box with contacts

Lax-Milgram on `H¹(O)` for the form `b` of `ForwardExtension/Form.lean`; the sign is obtained by
testing with `(-u)_+`. The three facts on traces are taken as hypotheses.
-/

public section

open MeasureTheory

namespace HDHC

open C3

theorem ForwardExtension.proof_of (hE : TraceExists.Stmt) (hU : TraceUnique.Stmt)
    (hOps : TraceOperations.Stmt) : ForwardExtension.Stmt := by
  intro d _ O hO a ha X _ 𝒦 h𝒦 f
  obtain ⟨D⟩ := nonempty_traceData O hO hE hU
  have hB := isCoercive_form D hO h𝒦 ha
  obtain ⟨z, hz, huniq⟩ := existsUnique_of_isCoercive hB ((load O 𝒦 f).comp D.T)
  have hsol : ∀ (u : H1Function O.toSet) (g : Vec d → ℝ), IsForwardExtension O 𝒦 a f u g →
      toSpace u = z := fun u g h => huniq _ ((isForwardExtension_iff D ha f u g).1 h).2
  have hsame : ∀ (u v : H1Function O.toSet) (g h : Vec d → ℝ), IsForwardExtension O 𝒦 a f u g →
      IsForwardExtension O 𝒦 a f v h →
      u.toFun =ᵐ[volume.restrict O.toSet] v.toFun ∧
        u.grad =ᵐ[volume.restrict O.toSet] v.grad ∧ g =ᵐ[O.surface] h := by
    intro u v g h hu hv
    have he : toSpace u = toSpace v := (hsol u g hu).trans (hsol v h hv).symm
    refine ⟨?_, ?_, ?_⟩
    · refine (val_toSpace_toFun u).symm.trans ?_
      rw [he]
      exact val_toSpace_toFun v
    · refine (val_toSpace_grad u).symm.trans ?_
      rw [he]
      exact val_toSpace_grad v
    · refine (D.ae_eq u g hu.trace).trans ?_
      rw [he]
      exact (D.ae_eq v h hv.trace).symm
  refine ⟨⟨val z, D.T z, (isForwardExtension_iff D ha f _ _).2 ⟨D.isTrace z, fun w => ?_⟩⟩,
    fun u g hu => ⟨fun v h hv => hsame u v g h hu hv, fun hf => ?_, fun c hc => ?_⟩⟩
  · rw [toSpace_val]
    exact hz w
  swap
  · have hfc : f = fun _ => c := funext hc
    have hcst : IsForwardExtension O 𝒦 a f (const O c) fun _ => c := by
      rw [hfc]
      exact isForwardExtension_const hO c
    obtain ⟨h1, -, h3⟩ := hsame u _ g _ hu hcst
    exact ⟨h1.trans (ae_of_all _ fun _ => by simp [const]), h3⟩
  -- the sign: test with `(-u)_+`
  have htr := isTrace_smul (-1) hu.trace
  obtain ⟨w, hwf, hwg, hwt⟩ := (hOps d O hO _ _ htr).2 0
  set φ : Vec d → ℝ := fun x => max (-1 * g x - 0) 0 with hφ
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => le_max_right _ _
  have hweak := hu.weak w φ hwt
  have hflux : ∫ x in O.toSet, vecDot (w.grad x) (matVecMul (a x) (u.grad x)) =
      -∫ x in O.toSet, vecDot (w.grad x) (matVecMul (a x) (w.grad x)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hwg x]
    by_cases hx : x ∈ {y | 0 < (smul (-1) u).toFun y}
    · rw [Set.indicator_of_mem hx]
      simp [smul, vecDot, matVecMul, Finset.sum_neg_distrib]
    · rw [Set.indicator_of_notMem hx]
      simp [vecDot, matVecMul]
  have hbdry : ∀ x, ∫ y in 𝒦.patch x, φ y * φ y ∂O.surface ≤
      ∫ y in 𝒦.patch x, φ y * (f x - g y) ∂O.surface := by
    intro x
    refine integral_mono ((hwt.memL2.restrict _).integrable_mul (hwt.memL2.restrict _))
      (integrable_patch hu.trace.memL2 hwt.memL2 _) fun y => ?_
    rcases le_total (-1 * g y - 0) 0 with h | h
    · have h1 : φ y = 0 := max_eq_right h
      simp [h1]
    · have h1 : φ y = -1 * g y - 0 := max_eq_left h
      refine mul_le_mul_of_nonneg_left ?_ (hφ0 y)
      linarith only [h1, hf x]
  have hT : D.T (toSpace w) =ᵐ[O.surface] φ := (D.ae_eq w φ hwt).symm
  have hform : form D 𝒦 a ha (toSpace w) (toSpace w) ≤ 0 := by
    have h1 : flux a (toSpace w) (toSpace w) =
        ∫ x in O.toSet, vecDot (w.grad x) (matVecMul (a x) (w.grad x)) :=
      integral_congr_ae ((val_toSpace_grad w).mono fun x hx => by simp only [hx])
    have h2 : ∀ x, ∫ y in 𝒦.patch x, D.T (toSpace w) y * D.T (toSpace w) y ∂O.surface =
        ∫ y in 𝒦.patch x, φ y * φ y ∂O.surface := fun x =>
      integral_congr_ae (ae_restrict_of_ae (hT.mono fun y hy => by simp only [hy]))
    have h3 : ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, φ y * φ y ∂O.surface ≤
        ∑ x, 𝒦.cond x * ∫ y in 𝒦.patch x, φ y * (f x - g y) ∂O.surface :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hbdry x) (h𝒦.cond_pos x).le
    rw [form_apply, h1]
    simp only [h2]
    linarith only [h3, hweak, hflux]
  have hw0 : toSpace w = 0 := by
    obtain ⟨c, hc, h⟩ := hB
    have h1 := (h (toSpace w)).trans hform
    rw [mul_assoc] at h1
    exact norm_eq_zero.1 (mul_self_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (mul_self_nonneg _)))
  constructor
  · have h1 : w.toFun =ᵐ[volume.restrict O.toSet] 0 := by
      refine (val_toSpace_toFun w).symm.trans ?_
      rw [hw0, val_toFun]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [h1] with x hx
    have h2 : max (-1 * u.toFun x - 0) 0 = 0 := (hwf x).symm.trans hx
    have h3 := le_max_left (-1 * u.toFun x - 0) 0
    linarith only [h2, h3]
  · have h1 : φ =ᵐ[O.surface] 0 := by
      refine hT.symm.trans ?_
      rw [hw0, map_zero]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [h1] with x hx
    have h2 : max (-1 * g x - 0) 0 = 0 := hx
    have h3 := le_max_left (-1 * g x - 0) 0
    linarith only [h2, h3]

end HDHC
