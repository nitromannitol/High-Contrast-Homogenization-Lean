import HDHCPlane.Statements.Kernel.AverageStationary
import HDHCPlane.Proofs.Kernel.Growth
import HDHCPlane.Proofs.Kernel.HeatPotential

/-!
# Lemma `l:avg` (i): proof of `AverageStationary.Stmt`

The averages are written with the gradients, by clause 7 of `HeatPotential.Stmt`; the gradients of
the correctors are stationary by (D5), and then those of the stream functions by `W_e = R ∇σ_e`.
-/

open MeasureTheory

namespace HDHC.Plane

namespace P8

/-- `V_r` and `W_r` through the gradients. -/
theorem heatGrad_eq_integral_grad {Λ r : ℝ} {q : Mat 2} {f : Potential} (hq : IsShape q Λ)
    (hf : HasGrowth q f) (hr : 0 < r) (y : Vec 2) (j i : Fin 2) :
    Integrable (fun s => ∫ x, bump q s (x - y) * f.grad i x j) (mixLaw r) ∧
      heatGrad q r f y j i = ∫ s, (∫ x, bump q s (x - y) * f.grad i x j) ∂(mixLaw r) :=
  (HeatPotential.proof Λ q f hq hf i).2.2.2.2.2.2 r hr y j

theorem heatGrad_eq_of_grad_translate {Λ r : ℝ} {q : Mat 2} {f g : Potential} (hq : IsShape q Λ)
    (hf : HasGrowth q f) (hg : HasGrowth q g) (hr : 0 < r) (v : Vec 2)
    (h : ∀ i, g.grad i =ᵐ[volume] fun x => f.grad i (x + v)) (y : Vec 2) :
    heatGrad q r g y = heatGrad q r f (y + v) := by
  ext j i
  rw [(heatGrad_eq_integral_grad hq hg hr y j i).2,
    (heatGrad_eq_integral_grad hq hf hr (y + v) j i).2]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← integral_add_right_eq_self (μ := volume)
    (fun x => bump q s (x - (y + v)) * f.grad i x j) v]
  refine integral_congr_ae ?_
  filter_upwards [h i] with x hx
  rw [hx, add_sub_add_right_eq_sub]

theorem gradAt_single (f : Potential) (i : Fin 2) (x : Vec 2) :
    f.gradAt (Pi.single i 1) x = f.grad i x := by
  simp [Potential.gradAt, Pi.single_apply, ite_smul]

/-- The gradients of the stream functions are stationary. -/
theorem sig_grad_stationary {c : Consts} {M : ENNReal → ℝ} {Λ : ℝ}
    {P : Measure (CoeffSpace 2)} {D : HomData} (h : IsHomLaw c M Λ P D) {a : CoeffSpace 2}
    (ha : a ∈ D.Ω) (n : Fin 2 → ℤ) (i : Fin 2) :
    (D.sig (translateCoeff n a)).grad i =ᵐ[volume] fun x => (D.sig a).grad i (x + intVec n) := by
  have hb : translateCoeff n a ∈ D.Ω := by
    have h1 : a ∈ translateCoeff n ⁻¹' D.Ω := by rwa [h.invariant n]
    exact h1
  have htr : (translateCoeff n a).field =ᵐ[volume] fun x => a.field (x + intVec n) :=
    translateField_ae n a.1
  have h1 := (h.isHomSample _ hb).stream (Pi.single i 1)
  have h2 := (measurePreserving_add_right (volume : Measure (Vec 2))
    (intVec n)).quasiMeasurePreserving.ae ((h.isHomSample a ha).stream (Pi.single i 1))
  filter_upwards [h1, h2, htr, h.grad_stationary a ha n i] with x x1 x2 x3 x4
  have e : matVecMul rot ((D.sig (translateCoeff n a)).grad i x) =
      matVecMul rot ((D.sig a).grad i (x + intVec n)) := by
    rw [← gradAt_single (D.sig (translateCoeff n a)), ← gradAt_single (D.sig a), ← x1, ← x2]
    simp only [fluxError, gradAt_single, x3, x4]
  have hrot : ∀ v : Vec 2, matVecMul rot v 0 = -v 1 ∧ matVecMul rot v 1 = v 0 := by
    intro v
    simp [matVecMul, rot]
  funext k
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  rw [(hrot _).1, (hrot _).1] at e0
  rw [(hrot _).2, (hrot _).2] at e1
  fin_cases k
  · exact e1
  · exact neg_injective e0

end P8

open P8 in
/-- S17 (i), stationarity. -/
theorem AverageStationary.proof : AverageStationary.Stmt := by
  intro c M Λ P D hc h a ha n r y hr
  have hb : translateCoeff n a ∈ D.Ω := by
    have h1 : a ∈ translateCoeff n ⁻¹' D.Ω := by rwa [h.invariant n]
    exact h1
  have hsa := h.isHomSample a ha
  have hsb := h.isHomSample _ hb
  have hq : IsShape D.q Λ := hsa.isHomMatrix.isShape
  have ga := hasGrowth_of_isHomSample hc hsa
  have gb := hasGrowth_of_isHomSample hc hsb
  refine ⟨heatGrad_eq_of_grad_translate hq ga.1 gb.1 hr _ (h.grad_stationary a ha n) y, ?_⟩
  exact congrArg (rot * ·)
    (heatGrad_eq_of_grad_translate hq ga.2 gb.2 hr _ (sig_grad_stationary h ha n) y)

end HDHC.Plane
