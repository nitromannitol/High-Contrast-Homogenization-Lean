module

public import HDHC.Defs.Cell.Boundary
public import HDHC.Proofs.Cell.PatchPairing.Elliptic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The boundary terms of (3.5)

The two contact terms, and the size of `V` on a patch from its mean on `∂O ∩ ∂Q`. The squares of the
patch enter only through `IsTiling`.
-/

public section

open MeasureTheory Set

namespace HDHC.C6

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The measures `ν i` of area `α` add up to `μ`. -/
structure IsTiling (μ : Measure (Vec d)) (ν : ι → Measure (Vec d)) (α : ℝ) : Prop where
  area : ∀ i, (ν i).real univ = α
  le : ∀ i, ν i ≤ μ
  sum : ∀ f : Vec d → ℝ, Integrable f μ → ∫ y, f y ∂μ = ∑ i, ∫ y, f y ∂ν i

theorem abs_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ∫ x, |f x * g x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
    Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) h
  exact abs_mul _ _

variable {μ : Measure (Vec d)} [IsFiniteMeasure μ] {ν : ι → Measure (Vec d)} {α : ℝ}

/-- The term `∫ χ ((v - g) q + (w - e) b)` over the squares. -/
theorem abs_sum_contact_le (ht : IsTiling μ ν α) {χ g e q b : Vec d → ℝ} {κ ε X Y CX CY : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hχ : ∀ y, |χ y| ≤ κ) (hg : MemLp g 2 μ) (he : MemLp e 2 μ)
    (hq : MemLp q 2 μ) (hb : MemLp b 2 μ) (v w : ι → ℝ)
    (sumP : ∑ i, ε⁻¹ * ∫ y, (v i - g y) ^ 2 ∂ν i ≤ CX)
    (sumB : ∑ i, ε * ∫ y, b y ^ 2 ∂ν i ≤ CX)
    (sumP' : ∑ i, ε⁻¹ * ∫ y, (w i - e y) ^ 2 ∂ν i ≤ CY)
    (sumQ : ∑ i, ε * ∫ y, q y ^ 2 ∂ν i ≤ CY) (hCX : CX ≤ X) (hCY : CY ≤ Y) :
    |∑ i, ∫ y, χ y * ((v i - g y) * q y + (w i - e y) * b y) ∂ν i| ≤ 2 * κ * (√X * √Y) := by
  have hfin : ∀ i, IsFiniteMeasure (ν i) := fun i => isFiniteMeasure_of_le μ (ht.le i)
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  have hL2 : ∀ (i : ι) (f : Vec d → ℝ), MemLp f 2 μ → MemLp f 2 (ν i) := fun i f hf =>
    hf.mono_measure (ht.le i)
  have hx : ∀ i, |∫ y, χ y * ((v i - g y) * q y + (w i - e y) * b y) ∂ν i| ≤
      κ * (√(ε⁻¹ * ∫ y, (v i - g y) ^ 2 ∂ν i) * √(ε * ∫ y, q y ^ 2 ∂ν i) +
        √(ε⁻¹ * ∫ y, (w i - e y) ^ 2 ∂ν i) * √(ε * ∫ y, b y ^ 2 ∂ν i)) := by
    intro i
    have hvg : MemLp (fun y => v i - g y) 2 (ν i) := (memLp_const (v i)).sub (hL2 i g hg)
    have hwe : MemLp (fun y => w i - e y) 2 (ν i) := (memLp_const (w i)).sub (hL2 i e he)
    have i1 : Integrable (fun y => |(v i - g y) * q y|) (ν i) :=
      (hvg.integrable_mul (hL2 i q hq)).abs
    have i2 : Integrable (fun y => |(w i - e y) * b y|) (ν i) :=
      (hwe.integrable_mul (hL2 i b hb)).abs
    have e1 : ∀ s t : ℝ, √(ε⁻¹ * s) * √(ε * t) = √s * √t := by
      intro s t
      rw [Real.sqrt_mul hεi, Real.sqrt_mul hε.le, mul_mul_mul_comm, ← Real.sqrt_mul hεi,
        inv_mul_cancel₀ hε.ne', Real.sqrt_one, one_mul]
    have i3 : Integrable (fun y => κ * (|(v i - g y) * q y| + |(w i - e y) * b y|)) (ν i) :=
      (i1.add i2).const_mul κ
    rw [e1, e1, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i3 (ae_of_all _ fun y => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hχ y) (abs_add_le _ _) (abs_nonneg _) hκ
    · rw [integral_const_mul, integral_add i1 i2]
      exact mul_le_mul_of_nonneg_left (add_le_add (abs_integral_mul_le hvg (hL2 i q hq))
        (abs_integral_mul_le hwe (hL2 i b hb))) hκ
  have hsq : ∀ (i : ι) (f : Vec d → ℝ), 0 ≤ ∫ y, f y ^ 2 ∂ν i := fun i f =>
    integral_nonneg fun _ => sq_nonneg _
  have h1 : ∑ i, √(ε⁻¹ * ∫ y, (v i - g y) ^ 2 ∂ν i) * √(ε * ∫ y, q y ^ 2 ∂ν i) ≤
      √X * √Y := by
    refine (Real.sum_sqrt_mul_sqrt_le _ (fun i => mul_nonneg hεi (hsq i _))
      fun i => mul_nonneg hε.le (hsq i _)).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt (sumP.trans hCX)) (Real.sqrt_le_sqrt (sumQ.trans hCY))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h2 : ∑ i, √(ε⁻¹ * ∫ y, (w i - e y) ^ 2 ∂ν i) * √(ε * ∫ y, b y ^ 2 ∂ν i) ≤
      √X * √Y := by
    refine (Real.sum_sqrt_mul_sqrt_le _ (fun i => mul_nonneg hεi (hsq i _))
      fun i => mul_nonneg hε.le (hsq i _)).trans ?_
    rw [mul_comm (√X)]
    exact mul_le_mul (Real.sqrt_le_sqrt (sumP'.trans hCY)) (Real.sqrt_le_sqrt (sumB.trans hCX))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hx i).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hκ).trans_eq ?_
  ring

/-- The term `∫ (ψ_T - χ) (v q + w b)` over the squares. -/
theorem abs_sum_jump_le (ht : IsTiling μ ν α) (hα : 0 ≤ α) {χ q b : Vec d → ℝ}
    {κ ε r ζ X Y Nv Nw : ℝ} (hκ : 0 ≤ κ) (hε : 0 < ε) (hεr : ε ≤ r) (hr1 : r ≤ 1)
    (hζ : 1 / 2 ≤ ζ) (hq : MemLp q 2 μ) (hb : MemLp b 2 μ) (p v w : ι → ℝ)
    (hclose : ∀ i, ∀ᵐ y ∂ν i, |p i - χ y| ≤ κ / r * (ε / 2))
    (sumB : ∑ i, ε * ∫ y, b y ^ 2 ∂ν i ≤ X) (sumQ : ∑ i, ε * ∫ y, q y ^ 2 ∂ν i ≤ Y)
    (hNv : Nv = ∑ i, α * v i ^ 2) (hNw : Nw = ∑ i, α * w i ^ 2) :
    |∑ i, ∫ y, (p i - χ y) * (v i * q y + w i * b y) ∂ν i| ≤
      κ * r ^ (-ζ) * (√Nv * √Y + √Nw * √X) := by
  have hr0 : 0 < r := lt_of_lt_of_le hε hεr
  have hfin : ∀ i, IsFiniteMeasure (ν i) := fun i => isFiniteMeasure_of_le μ (ht.le i)
  have hεi : 0 ≤ ε⁻¹ := inv_nonneg.2 hε.le
  have hL2 : ∀ (i : ι) (f : Vec d → ℝ), MemLp f 2 μ → MemLp f 2 (ν i) := fun i f hf =>
    hf.mono_measure (ht.le i)
  have hsq : ∀ (i : ι) (f : Vec d → ℝ), 0 ≤ ∫ y, f y ^ 2 ∂ν i := fun i f =>
    integral_nonneg fun _ => sq_nonneg _
  set c : ℝ := κ / r * (ε / 2) with hc
  have hc0 : 0 ≤ c := mul_nonneg (div_nonneg hκ hr0.le) (by positivity)
  have h1 : ∀ (i : ι) (s : ℝ) (f : Vec d → ℝ), MemLp f 2 μ →
      |s| * ∫ y, |f y| ∂ν i ≤ √(α * s ^ 2) * √(∫ y, f y ^ 2 ∂ν i) := by
    intro i s f hf
    have h2 := abs_integral_mul_le (memLp_const (1 : ℝ)) (hL2 i f hf)
    simp only [one_mul, one_pow, integral_const, ht.area i, smul_eq_mul, mul_one] at h2
    refine (mul_le_mul_of_nonneg_left h2 (abs_nonneg s)).trans_eq ?_
    rw [Real.sqrt_mul hα, Real.sqrt_sq_eq_abs]
    ring
  have hx : ∀ i, |∫ y, (p i - χ y) * (v i * q y + w i * b y) ∂ν i| ≤
      c * (√(α * v i ^ 2) * √(∫ y, q y ^ 2 ∂ν i) +
        √(α * w i ^ 2) * √(∫ y, b y ^ 2 ∂ν i)) := by
    intro i
    have i1 : Integrable (fun y => |v i| * |q y|) (ν i) :=
      (((hL2 i q hq).integrable one_le_two).abs).const_mul _
    have i2 : Integrable (fun y => |w i| * |b y|) (ν i) :=
      (((hL2 i b hb).integrable one_le_two).abs).const_mul _
    have i3 : Integrable (fun y => c * (|v i| * |q y| + |w i| * |b y|)) (ν i) :=
      (i1.add i2).const_mul c
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le i3 ?_).trans ?_
    · filter_upwards [hclose i] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul hy ?_ (abs_nonneg _) hc0
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    · rw [integral_const_mul, integral_add i1 i2, integral_const_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (h1 i _ q hq) (h1 i _ b hb)) hc0
  have key : ∀ (f : ι → ℝ) (g : Vec d → ℝ) (Nf Z : ℝ), (∑ i, ε * ∫ y, g y ^ 2 ∂ν i ≤ Z) →
      Nf = ∑ i, α * f i ^ 2 →
      ∑ i, √(α * f i ^ 2) * √(∫ y, g y ^ 2 ∂ν i) ≤ √Nf * (√(ε⁻¹) * √Z) := by
    intro f g Nf Z hZ hNf
    refine (Real.sum_sqrt_mul_sqrt_le _ (fun i => mul_nonneg hα (sq_nonneg _))
      fun i => hsq i g).trans ?_
    rw [← hNf, ← Real.sqrt_mul hεi]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    rw [← Finset.mul_sum] at hZ
    calc ∑ i, ∫ y, g y ^ 2 ∂ν i = ε⁻¹ * (ε * ∑ i, ∫ y, g y ^ 2 ∂ν i) := by
          rw [inv_mul_cancel_left₀ hε.ne']
      _ ≤ ε⁻¹ * Z := mul_le_mul_of_nonneg_left hZ hεi
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hx i).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (key v q Nv Y sumQ hNv)
    (key w b Nw X sumB hNw)) hc0).trans ?_
  have hpow : ε / r * √(ε⁻¹) ≤ r ^ (-ζ) := by
    have h3 : ε * √(ε⁻¹) = √ε := by rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
    have h4 : √ε / r ≤ r ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hr0.le, ← Real.sqrt_eq_rpow, div_le_iff₀ hr0]
      refine (Real.sqrt_le_sqrt hεr).trans_eq ?_
      rw [inv_mul_eq_div, eq_div_iff (Real.sqrt_ne_zero'.2 hr0), Real.mul_self_sqrt hr0.le]
    rw [div_mul_eq_mul_div, h3]
    exact h4.trans (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (neg_le_neg hζ))
  have e2 : c * (√Nv * (√(ε⁻¹) * √Y) + √Nw * (√(ε⁻¹) * √X)) =
      κ / 2 * (ε / r * √(ε⁻¹)) * (√Nv * √Y + √Nw * √X) := by rw [hc]; ring
  rw [e2]
  have h5 : 0 ≤ ε / r * √(ε⁻¹) := mul_nonneg (div_nonneg hε.le hr0.le) (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (half_le_self hκ) hpow h5 hκ) (by positivity)

/-- The size of a function on a patch, from the Poincaré inequality with the mean of its trace on
`∂O ∩ ∂Q` and from its contacts there. -/
theorem size_bound (ht : IsTiling μ ν α) (hα : 0 ≤ α) {O : Box d} {U gU : Vec d → ℝ}
    (hU : MemLp U 2 (volume.restrict O.toSet)) (hgU : MemLp gU 2 μ) (vv : ι → ℝ)
    {γ N r ε c EU CU Nu : ℝ} (hγ : 0 ≤ γ) (hd : 1 ≤ d) (hN : 1 ≤ N) (hε : 0 < ε) (hεr : ε ≤ r)
    (hr1 : r ≤ 1) (hc : 1 ≤ c) (hEU : 0 ≤ EU) (hCU : 0 ≤ CU)
    (harea : r ^ (d - 1) ≤ μ.real univ) (hvol : volume.real O.toSet ≤ N * r ^ d)
    (hpo : ∫ x in O.toSet, (U x - (μ.real univ)⁻¹ * ∫ y, gU y ∂μ) ^ 2 ≤ c * r ^ (2 - γ) * EU)
    (hsum : ∑ i, ε⁻¹ * ∫ y, (vv i - gU y) ^ 2 ∂ν i ≤ CU) (hNu : Nu = ∑ i, α * vv i ^ 2) :
    c * r ^ (2 - γ) * EU + ∫ x in O.toSet, U x ^ 2 ≤
      5 * N * (r * Nu + c * r ^ (2 - γ) * (EU + CU)) := by
  have hr0 : 0 < r := lt_of_lt_of_le hε hεr
  have hfin : ∀ i, IsFiniteMeasure (ν i) := fun i => isFiniteMeasure_of_le μ (ht.le i)
  have hfinO : IsFiniteMeasure (volume.restrict O.toSet) :=
    ⟨by simpa using O.volume_ne_top.lt_top⟩
  have hL2 : ∀ i, MemLp gU 2 (ν i) := fun i => hgU.mono_measure (ht.le i)
  set A := μ.real univ with hA
  set mT := A⁻¹ * ∫ y, gU y ∂μ with hmT
  have hA0 : 0 < A := lt_of_lt_of_le (pow_pos hr0 _) harea
  have h2 : mT ^ 2 * A ≤ ∫ y, gU y ^ 2 ∂μ := by
    have h3 := abs_integral_mul_le (memLp_const (1 : ℝ)) hgU
    simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one] at h3
    rw [← hA] at h3
    have h5 : |∫ y, gU y ∂μ| ≤ √A * √(∫ y, gU y ^ 2 ∂μ) :=
      abs_integral_le_integral_abs.trans h3
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hA0.le,
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h6
    have e : mT ^ 2 * A = (∫ y, gU y ∂μ) ^ 2 / A := by
      rw [hmT]; field_simp
    rw [e, div_le_iff₀ hA0, mul_comm]
    exact h6
  have h8 : ∫ y, gU y ^ 2 ∂μ ≤ 2 * Nu + 2 * (ε * CU) := by
    rw [ht.sum _ hgU.integrable_sq]
    have h9 : ∀ i, ∫ y, gU y ^ 2 ∂ν i ≤
        2 * (α * vv i ^ 2) + 2 * ∫ y, (vv i - gU y) ^ 2 ∂ν i := by
      intro i
      have i0 : Integrable (fun y => (vv i - gU y) ^ 2) (ν i) :=
        ((memLp_const (vv i)).sub (hL2 i)).integrable_sq
      have i1 : Integrable (fun _ : Vec d => 2 * vv i ^ 2) (ν i) := integrable_const _
      have i2 : Integrable (fun y => 2 * vv i ^ 2 + 2 * (vv i - gU y) ^ 2) (ν i) :=
        i1.add (i0.const_mul 2)
      refine (integral_mono (hL2 i).integrable_sq i2 fun y => ?_).trans_eq ?_
      · change gU y ^ 2 ≤ 2 * vv i ^ 2 + 2 * (vv i - gU y) ^ 2
        nlinarith only [sq_nonneg (gU y - 2 * vv i)]
      · rw [integral_add i1 (i0.const_mul 2), integral_const, ht.area i, integral_const_mul,
          smul_eq_mul]
        ring
    refine (Finset.sum_le_sum fun i _ => h9 i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hNu, ← Finset.mul_sum]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [← Finset.mul_sum] at hsum
    calc ∑ i, ∫ y, (vv i - gU y) ^ 2 ∂ν i
        = ε * (ε⁻¹ * ∑ i, ∫ y, (vv i - gU y) ^ 2 ∂ν i) := by rw [mul_inv_cancel_left₀ hε.ne']
      _ ≤ ε * CU := mul_le_mul_of_nonneg_left hsum hε.le
  have h10 : mT ^ 2 * volume.real O.toSet ≤ N * r * (2 * Nu + 2 * (ε * CU)) := by
    have h12 : r ^ d = r * r ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
    have h13 : volume.real O.toSet ≤ N * r * A := by
      refine hvol.trans ?_
      rw [h12, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left harea (mul_nonneg (by linarith) hr0.le)
    have h14 : 0 ≤ ∫ y, gU y ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    calc mT ^ 2 * volume.real O.toSet ≤ mT ^ 2 * (N * r * A) :=
          mul_le_mul_of_nonneg_left h13 (sq_nonneg _)
      _ = N * r * (mT ^ 2 * A) := by ring
      _ ≤ N * r * (2 * Nu + 2 * (ε * CU)) :=
          mul_le_mul_of_nonneg_left (h2.trans h8) (mul_nonneg (by linarith) hr0.le)
  have h15 : ∫ x in O.toSet, U x ^ 2 ≤
      2 * (∫ x in O.toSet, (U x - mT) ^ 2) + 2 * (mT ^ 2 * volume.real O.toSet) := by
    have i0 : Integrable (fun x => (U x - mT) ^ 2) (volume.restrict O.toSet) :=
      (hU.sub (memLp_const mT)).integrable_sq
    have i1 : Integrable (fun _ : Vec d => 2 * mT ^ 2) (volume.restrict O.toSet) :=
      integrable_const _
    have i2 : Integrable (fun x => 2 * (U x - mT) ^ 2 + 2 * mT ^ 2) (volume.restrict O.toSet) :=
      (i0.const_mul 2).add i1
    refine (integral_mono hU.integrable_sq i2 fun x => ?_).trans_eq ?_
    · change U x ^ 2 ≤ 2 * (U x - mT) ^ 2 + 2 * mT ^ 2
      nlinarith only [sq_nonneg (U x - 2 * mT)]
    · rw [integral_add (i0.const_mul 2) i1, integral_const_mul, integral_const,
        measureReal_restrict_apply_univ, smul_eq_mul]
      ring
  have hrr : r * ε ≤ r ^ (2 - γ) := by
    have h16 : r * ε ≤ r ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq]; exact mul_le_mul_of_nonneg_left hεr hr0.le
    exact h16.trans (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith))
  have hrg : 0 ≤ r ^ (2 - γ) := Real.rpow_nonneg hr0.le _
  have hNu0 : 0 ≤ Nu := hNu ▸ Finset.sum_nonneg fun _ _ => mul_nonneg hα (sq_nonneg _)
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have h17 : r * ε * CU ≤ c * r ^ (2 - γ) * CU :=
    mul_le_mul_of_nonneg_right (hrr.trans (le_mul_of_one_le_left hrg hc)) hCU
  have h18 : 0 ≤ c * r ^ (2 - γ) * EU := mul_nonneg (mul_nonneg hc0 hrg) hEU
  have h19 : 0 ≤ c * r ^ (2 - γ) * CU := mul_nonneg (mul_nonneg hc0 hrg) hCU
  have h20 : N * r * (2 * Nu + 2 * (ε * CU)) = 2 * N * (r * Nu) + 2 * N * (r * ε * CU) := by ring
  have h21 : 4 * N * (r * ε * CU) ≤ 4 * N * (c * r ^ (2 - γ) * CU) :=
    mul_le_mul_of_nonneg_left h17 (by linarith)
  have h23 : 3 * (c * r ^ (2 - γ) * EU) ≤ 5 * N * (c * r ^ (2 - γ) * EU) :=
    mul_le_mul_of_nonneg_right (by linarith) h18
  have h24 : 4 * N * (c * r ^ (2 - γ) * CU) ≤ 5 * N * (c * r ^ (2 - γ) * CU) :=
    mul_le_mul_of_nonneg_right (by linarith) h19
  have h25 : 4 * N * (r * Nu) ≤ 5 * N * (r * Nu) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hr0.le hNu0)
  have h26 : 5 * N * (r * Nu + c * r ^ (2 - γ) * (EU + CU)) =
      5 * N * (r * Nu) + 5 * N * (c * r ^ (2 - γ) * EU) + 5 * N * (c * r ^ (2 - γ) * CU) := by
    ring
  linarith only [h10, h15, hpo, h20, h21, h23, h24, h25, h26]

end HDHC.C6
