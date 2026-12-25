module

public import HDHC.Defs.Three.Tests
public import HDHC.Proofs.Compact.RandomLoads.Measurable
public import HDHC.Proofs.Compact.SmoothedGradient.Loads

/-!
# The load of a unit test

Helpers for `UnitTestSize.Stmt`: the load `ψ(v) w` with `ψ(v) = (det L)⁻¹ χ(L⁻¹ (x₀ - v))` for a
kernel `χ`, its support and the sum of its patch integrals.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.H7

open CompactK10

variable {d : ℕ}

/-- The load `ψ(v) w` of a unit test. -/
noncomputable def unitLoad (χ : Vec d → ℝ) (L : Mat d) (x₀ : Vec d) (w : BlockVec d)
    (v : Vec d) : BlockVec d :=
  testFun χ L x₀ v • w

theorem isLoadField_unitLoad {χ : Vec d → ℝ} {h' : ℕ} (hχ : IsKernel h' χ) {L : Mat d}
    (hL : L.det ≠ 0) (x₀ : Vec d) (w : BlockVec d) (h : ℕ) :
    IsLoadField h (unitLoad χ L x₀ w) := by
  have h1 : ContDiff ℝ ∞ (testFun χ L x₀) := contDiff_testFun hχ.contDiff L x₀
  have hs : tsupport χ ⊆ ellipsoid 0 1 := hχ.support
  have h2 : HasCompactSupport (testFun χ L x₀) := hasCompactSupport_testFun hs hL x₀
  refine ⟨(h1.of_le (by exact_mod_cast le_top)).smul contDiff_const, ?_⟩
  exact h2.smul_right

theorem tsupport_unitLoad_subset {χ : Vec d → ℝ} {h' : ℕ} (hχ : IsKernel h' χ) {L : Mat d}
    (hL : L.det ≠ 0) (x₀ : Vec d) (w : BlockVec d) :
    tsupport (unitLoad χ L x₀ w) ⊆ ellipsoid x₀ ((1 : ℝ) • L) :=
  (tsupport_smul_subset_left _ _).trans (tsupport_testFun_subset hχ.support hL x₀)

/-- The derivatives of a kernel are bounded by `d^h`. -/
theorem norm_iteratedFDeriv_kernel_le (hd : 1 ≤ d) {χ : Vec d → ℝ} {h h' : ℕ}
    (hχ : IsKernel h' χ) (hh : h ≤ h') : ∀ i ≤ h, ∀ u, ‖iteratedFDeriv ℝ i χ u‖ ≤ (d : ℝ) ^ h := by
  intro i hi u
  have h1 := CompactK5.norm_multilinear_le_sum (iteratedFDeriv ℝ i χ u)
  have h2 : ∀ j : Fin i → Fin d,
      ‖iteratedFDeriv ℝ i χ u fun l => Pi.single (j l) 1‖ ≤ 1 := by
    intro j
    have h3 := hχ.deriv_le i (hi.trans hh) j u
    rwa [coordDeriv_one_apply] at h3
  refine h1.trans ((Finset.sum_le_sum fun j _ => h2 j).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast hd) hi

/-- The patch integrals of the load of a unit test add up to at most a constant over `det L`. -/
theorem tsum_patchIntegral_unitLoad_le (hd : 1 ≤ d) {χ : Vec d → ℝ} {h h' : ℕ}
    (hχ : IsKernel h' χ) (hh : h ≤ h') {L : Mat d} (hL : 0 < L.det) (x₀ : Vec d)
    (form : BlockVec d → ℝ) (w : BlockVec d) (hform : ∀ q : ℝ, form (q • w) ≤ q ^ 2) :
    ∑' k, patchIntegral form L h (unitLoad χ L x₀ w) k ≤
      ENNReal.ofReal (costConst d h * ((d : ℝ) ^ h) ^ 2 / L.det) := by
  set w₀ : Vec d := Pi.single ⟨0, hd⟩ 1 with hw₀
  set form' : BlockVec d → ℝ := fun c => vecNormSq c.2 with hform'
  have hw₀1 : vecNormSq w₀ = 1 := by
    rw [hw₀]
    simp [vecNormSq, vecDot, Pi.single_apply]
  have hq : ∀ q : ℝ, form' (0, q • w₀) = q ^ 2 := by
    intro q
    have : vecNormSq (q • w₀) = q ^ 2 * vecNormSq w₀ := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hform']
    simp only [this, hw₀1, mul_one]
  have hψ : ContDiff ℝ ∞ (testFun χ L x₀) := contDiff_testFun hχ.contDiff L x₀
  have hle : ∀ k, patchIntegral form L h (unitLoad χ L x₀ w) k ≤
      1 * patchIntegral form' L h (testLoad (testFun χ L x₀) 1 w₀) k := by
    intro k
    rw [one_mul]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => lintegral_mono fun y => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : coordDeriv L j (unitLoad χ L x₀ w) y =
        coordDeriv L j (testFun χ L x₀) y • w :=
      coordDeriv_clm (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) w) L j hψ y
    rw [h1, coordDeriv_testLoad hψ, one_mul, hq]
    exact hform _
  refine (ENNReal.tsum_le_tsum hle).trans ?_
  have h2 := tsum_patchIntegral_testLoad_le (d := d) hd (La := L) (L := L) (r := 1)
    (Mφ := (d : ℝ) ^ h) (Λz := 1) (σ := 1) zero_le_one le_rfl (one_smul ℝ L).symm hL.ne' hL
    (form := form') (w := w₀) hq (Or.inl rfl) hχ.contDiff hχ.support (h := h)
    (norm_iteratedFDeriv_kernel_le hd hχ hh) x₀ (Z := fun _ => 1) zero_le_one
    (fun _ _ => by rw [ENNReal.ofReal_one])
  rwa [one_mul] at h2

end HDHC.H7
