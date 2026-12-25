import HDHCPlane.Statements.Kernel.PeriodicKernel
import HDHCPlane.Proofs.Kernel.GaussKernel.Basic

/-!
# Lemma `l:kernel` (iii): proof of `PeriodicKernel.Stmt`

The proof compares the value at `x + n` with the values on the unit cell about `x + n` and
integrates, with `∫ g_t = 1`: `g_t(x + n) ≤ 2 e^{1/8} g_{2t}(x + z)` and `g_{t/2}(x + z) ≤ 2 e^{1/4}
g_t(x + n)` for `z` in the cell of `n` and `t ≥ 1`.
-/

open MeasureTheory Set

namespace HDHC.Plane

namespace P7

variable {q : Mat 2} {Λ t : ℝ}

/-- The half-open unit cube about `n`. -/
def unitBox (n : Fin 2 → ℤ) : Set (Vec 2) :=
  univ.pi fun i => Ico ((n i : ℝ) - 1 / 2) ((n i : ℝ) - 1 / 2 + 1)

theorem measurableSet_unitBox (n : Fin 2 → ℤ) : MeasurableSet (unitBox n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_unitBox (n : Fin 2 → ℤ) : volume (unitBox n) = 1 := by
  simp [unitBox, volume_pi_pi, Real.volume_Ico]

theorem mem_unitBox_iff (n : Fin 2 → ℤ) (z : Vec 2) :
    z ∈ unitBox n ↔ (fun i => ⌊z i + 1 / 2⌋) = n := by
  simp only [unitBox, mem_univ_pi, mem_Ico, funext_iff, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem hasSum_integral_unitBox {f : Vec 2 → ℝ} (hf : Integrable f) :
    HasSum (fun n => ∫ z in unitBox n, f z) (∫ z, f z) := by
  have hU : ⋃ n, unitBox n = univ :=
    eq_univ_of_forall fun z => mem_iUnion.2 ⟨_, (mem_unitBox_iff _ z).2 rfl⟩
  have := hasSum_integral_iUnion (f := f) (μ := volume) measurableSet_unitBox
    (fun m n hmn => disjoint_left.2 fun z hm hn => hmn
      (((mem_unitBox_iff m z).1 hm).symm.trans ((mem_unitBox_iff n z).1 hn)))
    hf.integrableOn
  rwa [hU, setIntegral_univ] at this

theorem gaugeSq_add_le (q : Mat 2) (a b : Vec 2) :
    gaugeSq q (a + b) ≤ 2 * gaugeSq q a + 2 * gaugeSq q b := by
  simp only [gaugeSq, vecNormSq_two, matVecMul, Fin.sum_univ_two, Pi.add_apply, mul_add]
  nlinarith [sq_nonneg (q⁻¹ 0 0 * a 0 + q⁻¹ 0 1 * a 1 - (q⁻¹ 0 0 * b 0 + q⁻¹ 0 1 * b 1)),
    sq_nonneg (q⁻¹ 1 0 * a 0 + q⁻¹ 1 1 * a 1 - (q⁻¹ 1 0 * b 0 + q⁻¹ 1 1 * b 1))]

theorem gaugeSq_cell (h : IsShape q Λ) (x : Vec 2) {n : Fin 2 → ℤ} {z : Vec 2}
    (hz : z ∈ unitBox n) :
    gaugeSq q (x + z) ≤ 2 * gaugeSq q (x + intVec n) + 1 ∧
      gaugeSq q (x + intVec n) ≤ 2 * gaugeSq q (x + z) + 1 := by
  have hsmall : vecNormSq (z - intVec n) ≤ 1 / 2 := by
    have hc (i : Fin 2) : (z i - (n i : ℝ)) ^ 2 ≤ 1 / 4 := by
      have := hz i (mem_univ i)
      rw [mem_Ico] at this
      nlinarith [this.1, this.2]
    rw [vecNormSq_two]
    simp only [intVec, Pi.sub_apply]
    linarith [hc 0, hc 1]
  have h1 : gaugeSq q (z - intVec n) ≤ 1 / 2 := (gaugeSq_le h _).trans hsmall
  have h2 : gaugeSq q (intVec n - z) ≤ 1 / 2 := by
    rwa [← gaugeSq_neg, neg_sub]
  constructor
  · have e : x + z = (x + intVec n) + (z - intVec n) := by abel
    rw [e]
    refine (gaugeSq_add_le q _ _).trans ?_
    linarith
  · have e : x + intVec n = (x + z) + (intVec n - z) := by abel
    rw [e]
    refine (gaugeSq_add_le q _ _).trans ?_
    linarith

theorem gauss_le_gauss_two (h : IsShape q Λ) (ht : 1 ≤ t) (x : Vec 2) {n : Fin 2 → ℤ}
    {z : Vec 2} (hz : z ∈ unitBox n) :
    gauss q t (x + intVec n) ≤ 2 * Real.exp (1 / 8) * gauss q (2 * t) (x + z) := by
  have hd := det_pos' h
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have e : 2 * Real.exp (1 / 8) * gauss q (2 * t) (x + z) =
      (4 * Real.pi * t * q.det)⁻¹ *
        (Real.exp (1 / 8) * Real.exp (-gaugeSq q (x + z) / (8 * t))) := by
    rw [gauss, show 4 * (2 * t) = 8 * t by ring]
    field_simp
  rw [e, gauss, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 := (gaugeSq_cell h x hz).1
  have h2 := gaugeSq_nonneg q (x + intVec n)
  rw [show (1 : ℝ) / 8 + -gaugeSq q (x + z) / (8 * t) = (t - gaugeSq q (x + z)) / (8 * t) by
    field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h1, h2, ht, mul_le_mul_of_nonneg_left h1 ht0.le,
    mul_le_mul_of_nonneg_left ht ht0.le]

theorem gauss_half_le_gauss (h : IsShape q Λ) (ht : 1 ≤ t) (x : Vec 2) {n : Fin 2 → ℤ}
    {z : Vec 2} (hz : z ∈ unitBox n) :
    gauss q (t / 2) (x + z) ≤ 2 * Real.exp (1 / 4) * gauss q t (x + intVec n) := by
  have hd := det_pos' h
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have e : gauss q (t / 2) (x + z) =
      (2 * Real.pi * t * q.det)⁻¹ * Real.exp (-gaugeSq q (x + z) / (2 * t)) := by
    rw [gauss, show 4 * (t / 2) = 2 * t by ring,
      show 4 * Real.pi * (t / 2) * q.det = 2 * Real.pi * t * q.det by ring]
  have e' : 2 * Real.exp (1 / 4) * gauss q t (x + intVec n) =
      (2 * Real.pi * t * q.det)⁻¹ *
        (Real.exp (1 / 4) * Real.exp (-gaugeSq q (x + intVec n) / (4 * t))) := by
    rw [gauss]
    field_simp
    ring
  rw [e, e', ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h1 := (gaugeSq_cell h x hz).2
  have h2 := gaugeSq_nonneg q (x + z)
  rw [show (1 : ℝ) / 4 + -gaugeSq q (x + intVec n) / (4 * t) =
    (t - gaugeSq q (x + intVec n)) / (4 * t) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h1, h2, ht, mul_le_mul_of_nonneg_left h1 ht0.le,
    mul_le_mul_of_nonneg_left ht ht0.le]

/-- `c₀ ≤ ∑_n g_t(x + n) ≤ C` for `t ≥ 1`, with explicit constants. -/
theorem periodic_bounds (h : IsShape q Λ) (ht : 1 ≤ t) (x : Vec 2) :
    Summable (fun n : Fin 2 → ℤ => gauss q t (x + intVec n)) ∧
      (2 * Real.exp (1 / 4))⁻¹ ≤ ∑' n : Fin 2 → ℤ, gauss q t (x + intVec n) ∧
      ∑' n : Fin 2 → ℤ, gauss q t (x + intVec n) ≤ 2 * Real.exp (1 / 8) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hint (s : ℝ) (hs : 0 < s) : Integrable fun z => gauss q s (x + z) :=
    (integrable_gauss h hs).comp_add_left x
  have hsum (s : ℝ) (hs : 0 < s) : HasSum (fun n => ∫ z in unitBox n, gauss q s (x + z)) 1 := by
    have := hasSum_integral_unitBox (hint s hs)
    rwa [integral_add_left_eq_self (gauss q s), integral_gauss h hs] at this
  have hconst (n : Fin 2 → ℤ) (c : ℝ) : ∫ _ in unitBox n, c = c := by
    rw [setIntegral_const, measureReal_def, volume_unitBox, ENNReal.toReal_one, one_smul]
  have hfin (n : Fin 2 → ℤ) : volume (unitBox n) ≠ ⊤ := by rw [volume_unitBox]; simp
  have hup (n : Fin 2 → ℤ) : gauss q t (x + intVec n) ≤
      2 * Real.exp (1 / 8) * ∫ z in unitBox n, gauss q (2 * t) (x + z) := by
    have := setIntegral_mono_on (integrableOn_const (C := gauss q t (x + intVec n)) (hfin n))
      (((hint (2 * t) (by positivity)).const_mul (2 * Real.exp (1 / 8))).integrableOn)
      (measurableSet_unitBox n) fun z hz => gauss_le_gauss_two h ht x hz
    rwa [hconst, integral_const_mul] at this
  have hlo (n : Fin 2 → ℤ) : ∫ z in unitBox n, gauss q (t / 2) (x + z) ≤
      2 * Real.exp (1 / 4) * gauss q t (x + intVec n) := by
    have := setIntegral_mono_on (hint (t / 2) (by positivity)).integrableOn
      (integrableOn_const (C := 2 * Real.exp (1 / 4) * gauss q t (x + intVec n)) (hfin n))
      (measurableSet_unitBox n) fun z hz => gauss_half_le_gauss h ht x hz
    rwa [hconst] at this
  have hS2 := (hsum (2 * t) (by positivity)).mul_left (2 * Real.exp (1 / 8))
  have hs : Summable fun n : Fin 2 → ℤ => gauss q t (x + intVec n) :=
    Summable.of_nonneg_of_le (fun n => gauss_nonneg h ht0 _) hup hS2.summable
  refine ⟨hs, ?_, ?_⟩
  · have := hasSum_le hlo (hsum (t / 2) (by positivity)) (hs.hasSum.mul_left _)
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    linarith
  · have := hasSum_le hup hs.hasSum hS2
    linarith

end P7

open P7 in
/-- `l:kernel` (iii). -/
theorem PeriodicKernel.proof : PeriodicKernel.Stmt := by
  refine ⟨(2 * Real.exp (1 / 4))⁻¹, 2 * Real.exp (1 / 8), by positivity, ?_,
    fun _ _ h _ ht x => periodic_bounds h ht x⟩
  refine inv_lt_one_of_one_lt₀ ?_
  have := Real.one_le_exp (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  linarith

end HDHC.Plane
