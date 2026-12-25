module

public import HDHC.Statements.Foundation.PairingIdentity
public import HDHC.Bridge.Response

/-!
# Proof of `HDHC.PairingIdentity.Stmt`: the `𝕁`-pairing of compatible pairs

The pair `(p + ∇u, q + F)` is compatible. In the pairing with a compatible pair `(∇w, j)` the two
cross terms `∫ ∇u · j` and `∫ F · ∇w` vanish by the two orthogonality relations.
-/

public section

open MeasureTheory

namespace HDHC

namespace F1

variable {d : ℕ} {U : Set (Vec d)}

private theorem integrable_vecDot {f g : Vec d → Vec d} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => vecDot (f x) (g x)) (volume.restrict U) :=
  integrable_finsetSum _ fun i _ => (hf.eval i).integrable_mul (hg.eval i)

/-- The integral of `q · g` is `q · ∫ g`. -/
private theorem setIntegral_const_vecDot (q : Vec d) {g : Vec d → Vec d}
    (hg : Integrable g (volume.restrict U)) :
    ∫ x in U, vecDot q (g x) = vecDot q (∫ x in U, g x) := by
  have hi : ∀ i, Integrable (fun x => g x i) (volume.restrict U) := Integrable.eval hg
  simp only [vecDot]
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, eval_integral hi]

end F1

theorem PairingIdentity.proof : PairingIdentity.Stmt := by
  intro d _ Q hQ b u F hF Y hY
  have : IsFiniteMeasure (volume.restrict Q.toSet) := ⟨by simpa using Q.volume_ne_top.lt_top⟩
  obtain ⟨p, q⟩ := b
  obtain ⟨⟨w, hw⟩, hflux, horth⟩ := hY
  have hgu := u.toH1Function.memLp_grad
  have hX1 := memLp_const_add Q.volume_ne_top hgu p
  have hX2 := memLp_const_add Q.volume_ne_top hF.memL2 q
  have hY1 : MemLp (fun x => (Y x).1) 2 (volume.restrict Q.toSet) :=
    w.memLp_grad.ae_eq hw.symm
  have hi1 : Integrable (fun x => (Y x).1) (volume.restrict Q.toSet) := hY1.integrable (by norm_num)
  have hi2 : Integrable (fun x => (Y x).2) (volume.restrict Q.toSet) :=
    hflux.integrable (by norm_num)
  have hcompat : IsCompatiblePair Q.toSet (fun x => (p + u.grad x, q + F x)) := by
    refine ⟨⟨H1Function.ofLib ((H1Function.linear Q p).toLib + u.toH1Function.toLib),
      Filter.EventuallyEq.rfl⟩, hX2, fun v => ?_⟩
    have hgv := v.toH1Function.memLp_grad
    have hq : MemLp (fun _ : Vec d => q) 2 (volume.restrict Q.toSet) := memLp_const q
    have e : (fun x => vecDot (q + F x) (v.grad x)) =
        fun x => vecDot q (v.grad x) + vecDot (F x) (v.grad x) := by
      funext x
      simp only [vecDot_eq_dotProduct, add_dotProduct]
    have h0 : ∫ x in Q.toSet, v.grad x = 0 := by
      have hi : ∀ i, Integrable (fun x => v.grad x i) (volume.restrict Q.toSet) := fun i =>
        (v.gradMemL2 i).integrable (by norm_num)
      funext i
      rw [eval_integral hi, v.integral_grad Q.volume_ne_top, Pi.zero_apply]
    rw [e, integral_add (F1.integrable_vecDot hq hgv) (F1.integrable_vecDot hF.memL2 hgv),
      F1.setIntegral_const_vecDot q (hgv.integrable (by norm_num)), h0,
      hF.orthogonal v.toH1Function, add_zero]
    simp [vecDot]
  have e : (fun x => blockVecDot (p + u.grad x, q + F x) (swapPair (Y x))) = fun x =>
      (vecDot p (Y x).2 + vecDot (Y x).2 (u.grad x)) +
        (vecDot q (Y x).1 + vecDot (F x) (Y x).1) := by
    funext x
    simp only [blockVecDot, swapPair, vecDot_eq_dotProduct, add_dotProduct,
      dotProduct_comm (u.grad x)]
  have hp : MemLp (fun _ : Vec d => p) 2 (volume.restrict Q.toSet) := memLp_const p
  have hq : MemLp (fun _ : Vec d => q) 2 (volume.restrict Q.toSet) := memLp_const q
  have h1 := F1.integrable_vecDot hp hflux
  have h2 := F1.integrable_vecDot hflux hgu
  have h3 := F1.integrable_vecDot hq hY1
  have h4 := F1.integrable_vecDot hF.memL2 hY1
  have h12 : Integrable (fun x => vecDot p (Y x).2 + vecDot (Y x).2 (u.grad x))
      (volume.restrict Q.toSet) := h1.add h2
  have h34 : Integrable (fun x => vecDot q (Y x).1 + vecDot (F x) (Y x).1)
      (volume.restrict Q.toSet) := h3.add h4
  have hF0 : ∫ x in Q.toSet, vecDot (F x) (Y x).1 = 0 := by
    rw [← hF.orthogonal w]
    refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    rw [hx]
  refine ⟨hcompat, ?_, hi1.prodMk hi2, ?_⟩
  · rw [e]
    exact h12.add h34
  · have hfst : (∫ x in Q.toSet, Y x).1 = ∫ x in Q.toSet, (Y x).1 := fst_integral (hi1.prodMk hi2)
    have hsnd : (∫ x in Q.toSet, Y x).2 = ∫ x in Q.toSet, (Y x).2 := snd_integral (hi1.prodMk hi2)
    rw [e, integral_add h12 h34, integral_add h1 h2, integral_add h3 h4, horth u, hF0,
      add_zero, add_zero, F1.setIntegral_const_vecDot p hi2,
      F1.setIntegral_const_vecDot q hi1]
    simp only [blockVecDot, swapPair, hfst, hsnd]

end HDHC
