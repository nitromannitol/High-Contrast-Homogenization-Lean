module

public import HDHC.Defs.Walk.Environment
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Stationary random functions on the lattice

Helper for `SeparateMoments.Stmt`: square integrable random functions on `ℤ^d` that commute with the
shifts. Averages against finitely many weights, the integration by parts, and limits in `L²`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace HDHC.T4

variable {d : ℕ} {S : Type*} [MeasurableSpace S] {Q : Measure (Sample d S)}

/-- The law is invariant under the shifts. -/
def ShiftInvariant (Q : Measure (Sample d S)) : Prop :=
  ∀ a, MeasurePreserving (shiftSample (S := S) a) Q Q

/-- A square integrable stationary random function on the lattice. -/
structure LatStat (Q : Measure (Sample d S)) (X : Sample d S → (Fin d → ℤ) → ℝ) : Prop where
  memLp_zero : MemLp (fun x => X x 0) 2 Q
  shift : ∀ a, ∀ᵐ x ∂Q, ∀ z, X (shiftSample a x) z = X x (z + a)

namespace LatStat

variable {X Y : Sample d S → (Fin d → ℤ) → ℝ}

theorem ae_eq_comp (h : LatStat Q X) (z : Fin d → ℤ) :
    ∀ᵐ x ∂Q, X x z = X (shiftSample z x) 0 := by
  filter_upwards [h.shift z] with x hx
  rw [hx 0, zero_add]

theorem memLp (h : LatStat Q X) (hQ : ShiftInvariant Q) (z : Fin d → ℤ) :
    MemLp (fun x => X x z) 2 Q :=
  (h.memLp_zero.comp_measurePreserving (hQ z)).ae_eq
    ((h.ae_eq_comp z).mono fun _ hx => hx.symm)

theorem add (hX : LatStat Q X) (hY : LatStat Q Y) :
    LatStat Q fun x z => X x z + Y x z where
  memLp_zero := hX.memLp_zero.add hY.memLp_zero
  shift a := by
    filter_upwards [hX.shift a, hY.shift a] with x h1 h2 z
    rw [h1, h2]

theorem sub (hX : LatStat Q X) (hY : LatStat Q Y) :
    LatStat Q fun x z => X x z - Y x z where
  memLp_zero := hX.memLp_zero.sub hY.memLp_zero
  shift a := by
    filter_upwards [hX.shift a, hY.shift a] with x h1 h2 z
    rw [h1, h2]

theorem const_mul (hX : LatStat Q X) (c : ℝ) : LatStat Q fun x z => c * X x z where
  memLp_zero := hX.memLp_zero.const_mul c
  shift a := by
    filter_upwards [hX.shift a] with x h1 z
    rw [h1]

theorem const [IsFiniteMeasure Q] (c : ℝ) : LatStat Q fun _ _ => c where
  memLp_zero := memLp_const c
  shift _ := .of_forall fun _ _ => rfl

theorem translate (hX : LatStat Q X) (hQ : ShiftInvariant Q) (b : Fin d → ℤ) :
    LatStat Q fun x z => X x (z + b) where
  memLp_zero := hX.memLp hQ _
  shift a := by
    filter_upwards [hX.shift a] with x h1 z
    rw [h1, add_right_comm]

theorem sum {ι : Type*} (s : Finset ι) {X : ι → Sample d S → (Fin d → ℤ) → ℝ}
    (hX : ∀ i ∈ s, LatStat Q (X i)) : LatStat Q fun x z => ∑ i ∈ s, X i x z where
  memLp_zero := memLp_finsetSum s fun i hi => (hX i hi).memLp_zero
  shift a := by
    have h : ∀ᵐ x ∂Q, ∀ i ∈ s, ∀ z, X i (shiftSample a x) z = X i x (z + a) :=
      (ae_ball_iff s.countable_toSet).2 fun i hi => (hX i hi).shift a
    filter_upwards [h] with x hx z
    exact Finset.sum_congr rfl fun i hi => hx i hi z

/-- The average `Σ_{b ∈ D} c_b X(z + b)` against fixed weights. -/
theorem average (hX : LatStat Q X) (hQ : ShiftInvariant Q) (D : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℝ) : LatStat Q fun x z => ∑ b ∈ D, c b * X x (z + b) :=
  sum D fun b _ => (hX.translate hQ b).const_mul (c b)

theorem integral_mul_shift (hQ : ShiftInvariant Q) (hX : LatStat Q X) (hY : LatStat Q Y)
    (a z z' : Fin d → ℤ) :
    ∫ x, X x z * Y x z' ∂Q = ∫ x, X x (z + a) * Y x (z' + a) ∂Q := by
  have hm : AEStronglyMeasurable (fun x => X x z * Y x z') Q :=
    (hX.memLp hQ z).aestronglyMeasurable.mul (hY.memLp hQ z').aestronglyMeasurable
  have h1 := integral_map (μ := Q) (φ := shiftSample (S := S) a) (hQ a).aemeasurable
    (f := fun x => X x z * Y x z') (by rwa [(hQ a).map_eq])
  rw [(hQ a).map_eq] at h1
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [hX.shift a, hY.shift a] with x h2 h3
  rw [h2, h3]

/-- The integration by parts for stationary functions on the lattice. -/
theorem integral_by_parts (hQ : ShiftInvariant Q) (hX : LatStat Q X) (hY : LatStat Q Y)
    (a : Fin d → ℤ) :
    ∫ x, X x 0 * (Y x a - Y x 0) ∂Q = ∫ x, (X x (-a) - X x 0) * Y x 0 ∂Q := by
  have i1 : ∀ z z', Integrable (fun x => X x z * Y x z') Q := fun z z' =>
    (hX.memLp hQ z).integrable_mul (hY.memLp hQ z')
  have h1 := integral_mul_shift hQ hX hY (-a) 0 a
  rw [zero_add, add_neg_cancel] at h1
  simp only [mul_sub, sub_mul]
  rw [integral_sub (i1 _ _) (i1 _ _), integral_sub (i1 _ _) (i1 _ _), h1]

end LatStat

/-! ## Finitely many weights -/

theorem integral_sq_sum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (D : Finset ι)
    (c : ι → ℝ) {f : ι → Ω → ℝ} (hf : ∀ i ∈ D, MemLp (f i) 2 μ) :
    ∫ x, (∑ i ∈ D, c i * f i x) ^ 2 ∂μ ≤
      (∑ i ∈ D, |c i|) * ∑ i ∈ D, |c i| * ∫ x, f i x ^ 2 ∂μ := by
  have h1 : ∀ x, (∑ i ∈ D, c i * f i x) ^ 2 ≤
      (∑ i ∈ D, |c i|) * ∑ i ∈ D, |c i| * f i x ^ 2 := by
    intro x
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul D (fun i _ => abs_nonneg _)
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) fun i _ => le_of_eq ?_
    rw [mul_pow, ← sq_abs (c i)]
    ring
  have h2 : Integrable (fun x => (∑ i ∈ D, c i * f i x) ^ 2) μ :=
    (memLp_finsetSum D fun i hi => (hf i hi).const_mul (c i)).integrable_sq
  have h3 : ∀ i ∈ D, Integrable (fun x => |c i| * f i x ^ 2) μ := fun i hi =>
    ((hf i hi).integrable_sq).const_mul _
  refine (integral_mono h2 ((integrable_finsetSum D h3).const_mul _) h1).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum D h3]
  simp only [integral_const_mul]

/-- The second moment of an average of a stationary function. -/
theorem integral_sq_average_le {X : Sample d S → (Fin d → ℤ) → ℝ} (hQ : ShiftInvariant Q)
    (hX : LatStat Q X) (D : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) :
    ∫ x, (∑ z ∈ D, c z * X x z) ^ 2 ∂Q ≤
      (∑ z ∈ D, |c z|) ^ 2 * ∫ x, X x 0 ^ 2 ∂Q := by
  refine (integral_sq_sum_le D c (f := fun z x => X x z) fun z _ => hX.memLp hQ z).trans
    (le_of_eq ?_)
  have h : ∀ z, ∫ x, X x z ^ 2 ∂Q = ∫ x, X x 0 ^ 2 ∂Q := by
    intro z
    have h1 := LatStat.integral_mul_shift hQ hX hX z 0 0
    simp only [zero_add, ← sq] at h1
    exact h1.symm
  simp only [h]
  rw [← Finset.sum_mul, sq, mul_assoc]

/-! ## Limits in `L²` -/

section Limits

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem tendsto_integral_sq_sum (D : Finset ι) (c : ι → ℝ) {f : ι → ℕ → Ω → ℝ}
    (hf : ∀ i ∈ D, ∀ k, MemLp (f i k) 2 μ)
    (h : ∀ i ∈ D, Tendsto (fun k => ∫ x, f i k x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, (∑ i ∈ D, c i * f i k x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => (∑ i ∈ D, |c i|) * ∑ i ∈ D, |c i| * ∫ x, f i k x ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have h2 := (tendsto_finsetSum D fun i hi => (h i hi).const_mul |c i|).const_mul
      (∑ i ∈ D, |c i|)
    simpa using h2
  refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _) (fun k => ?_) h1
  exact integral_sq_sum_le D c fun i hi => hf i hi k

theorem sq_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) + (2 * ∫ x, f x * g x ∂μ) * t +
      ∫ x, g x ^ 2 ∂μ := by
    intro t
    have i1 : Integrable (fun x => f x ^ 2 * (t * t)) μ := hf.integrable_sq.mul_const _
    have i2 : Integrable (fun x => 2 * (f x * g x) * t) μ :=
      ((hf.integrable_mul hg).const_mul 2).mul_const t
    have h1 : ∫ x, (f x * t + g x) ^ 2 ∂μ = (∫ x, f x ^ 2 ∂μ) * (t * t) +
        (2 * ∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
      have h2 : (fun x => (f x * t + g x) ^ 2) =
          fun x => (f x ^ 2 * (t * t) + 2 * (f x * g x) * t) + g x ^ 2 := by
        funext x
        ring
      rw [h2, integral_add ?_ hg.integrable_sq, integral_add i1 i2, integral_mul_const,
        integral_mul_const, integral_const_mul]
      exact i1.add i2
    rw [← h1]
    exact integral_nonneg fun x => sq_nonneg _
  have h3 := discrim_le_zero h
  rw [discrim] at h3
  nlinarith only [h3]

theorem tendsto_integral_mul {f g : Ω → ℝ} {gk : ℕ → Ω → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hgk : ∀ k, MemLp (gk k) 2 μ)
    (h : Tendsto (fun k => ∫ x, (gk k x - g x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f x * gk k x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have h1 : Tendsto (fun k => √((∫ x, f x ^ 2 ∂μ) * ∫ x, (gk k x - g x) ^ 2 ∂μ))
      atTop (𝓝 0) := by
    have h2 := (h.const_mul (∫ x, f x ^ 2 ∂μ)).sqrt
    rwa [mul_zero, Real.sqrt_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h1
  have h3 : (∫ x, f x * gk k x ∂μ) - ∫ x, f x * g x ∂μ = ∫ x, f x * (gk k x - g x) ∂μ := by
    have i1 : Integrable (fun x => f x * gk k x) μ := hf.integrable_mul (hgk k)
    have i2 : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (.of_forall fun x => (mul_sub _ _ _).symm)
  rw [h3, Real.norm_eq_abs]
  exact Real.abs_le_sqrt (sq_integral_mul_le hf ((hgk k).sub hg))

end Limits

/-! ## Summation by parts -/

theorem sum_mul_sub_shift (Θ : Finset (Fin d → ℤ)) {θ : (Fin d → ℤ) → ℝ}
    (hθ : ∀ z ∉ Θ, θ z = 0) (a : Fin d → ℤ) (f : (Fin d → ℤ) → ℝ) :
    ∑ z ∈ Θ, θ z * (f (z - a) - f z) =
      ∑ z ∈ Θ ∪ Θ.image (fun z => z - a), (θ (z + a) - θ z) * f z := by
  set D := Θ ∪ Θ.image (fun z => z - a) with hD
  have h1 : ∑ z ∈ Θ, θ z * f z = ∑ z ∈ D, θ z * f z :=
    Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hθ z hz, zero_mul]
  have h2 : ∑ z ∈ Θ, θ z * f (z - a) = ∑ z ∈ D, θ (z + a) * f z := by
    have h3 : ∑ z ∈ Θ, θ z * f (z - a) =
        ∑ w ∈ Θ.image (fun z => z - a), θ (w + a) * f w := by
      rw [Finset.sum_image fun _ _ _ _ h => sub_left_injective h]
      exact Finset.sum_congr rfl fun z _ => by rw [sub_add_cancel]
    rw [h3]
    refine Finset.sum_subset Finset.subset_union_right fun w _ hw => ?_
    rw [hθ (w + a) fun h => hw (Finset.mem_image.2 ⟨w + a, h, add_sub_cancel_right _ _⟩),
      zero_mul]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h1, h2]

/-! ## Divergence free fields against gradients -/

/-- Averages of a divergence free stationary field are orthogonal to the averages of the limits of
gradients of stationary functions, against the same weights. -/
theorem sum_integral_average_eq_zero (hQ : ShiftInvariant Q)
    {X g : Fin d → Sample d S → (Fin d → ℤ) → ℝ} {β : ℕ → Sample d S → (Fin d → ℤ) → ℝ}
    {err : Fin d → ℕ → Sample d S → (Fin d → ℤ) → ℝ}
    (hX : ∀ i, LatStat Q (X i)) (hg : ∀ i, LatStat Q (g i)) (hβ : ∀ k, LatStat Q (β k))
    (herr : ∀ i k, LatStat Q (err i k))
    (hdiv : ∀ᵐ x ∂Q, ∀ z, ∑ i, (X i x (z - Pi.single i 1) - X i x z) = 0)
    (hgrad : ∀ i k x z, β k x (z + Pi.single i 1) - β k x z = g i x z + err i k x z)
    (hlim : ∀ i, Tendsto (fun k => ∫ x, err i k x 0 ^ 2 ∂Q) atTop (𝓝 0))
    (D : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) :
    ∑ i, ∫ x, (∑ z ∈ D, c z * X i x z) * (∑ z ∈ D, c z * g i x z) ∂Q = 0 := by
  set XA : Fin d → Sample d S → (Fin d → ℤ) → ℝ :=
    fun i x w => ∑ z ∈ D, c z * X i x (w + z) with hXA
  set GA : Fin d → Sample d S → (Fin d → ℤ) → ℝ :=
    fun i x w => ∑ z ∈ D, c z * g i x (w + z) with hGA
  set YA : ℕ → Sample d S → (Fin d → ℤ) → ℝ :=
    fun k x w => ∑ z ∈ D, c z * β k x (w + z) with hYA
  have sXA : ∀ i, LatStat Q (XA i) := fun i => (hX i).average hQ D c
  have sGA : ∀ i, LatStat Q (GA i) := fun i => (hg i).average hQ D c
  have sYA : ∀ k, LatStat Q (YA k) := fun k => (hβ k).average hQ D c
  have hz : ∀ (f : Sample d S → (Fin d → ℤ) → ℝ) x,
      ∑ z ∈ D, c z * f x (0 + z) = ∑ z ∈ D, c z * f x z := fun f x => by simp only [zero_add]
  have hstep : ∀ k, ∑ i, ∫ x, XA i x 0 * (YA k x (Pi.single i 1) - YA k x 0) ∂Q = 0 := by
    intro k
    simp only [LatStat.integral_by_parts hQ (sXA _) (sYA k)]
    have hint : ∀ i, Integrable (fun x => (XA i x (-Pi.single i 1) - XA i x 0) * YA k x 0) Q :=
      fun i => (((sXA i).memLp hQ _).sub ((sXA i).memLp hQ _)).integrable_mul
        ((sYA k).memLp hQ _)
    rw [← integral_finsetSum _ fun i _ => hint i]
    refine integral_eq_zero_of_ae (hdiv.mono fun x hx => ?_)
    have h1 : ∑ i, (XA i x (-Pi.single i 1) - XA i x 0) = 0 := by
      have h2 : ∀ i, XA i x (-Pi.single i 1) - XA i x 0 =
          ∑ z ∈ D, c z * (X i x (z - Pi.single i 1) - X i x z) := by
        intro i
        simp only [hXA, zero_add, mul_sub, Finset.sum_sub_distrib, neg_add_eq_sub]
      simp only [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [← Finset.mul_sum, hx z, mul_zero]
    simp only [Pi.zero_apply, ← Finset.sum_mul, h1, zero_mul]
  have hlimA : ∀ i, Tendsto (fun k => ∫ x, XA i x 0 * (YA k x (Pi.single i 1) - YA k x 0) ∂Q)
      atTop (𝓝 (∫ x, XA i x 0 * GA i x 0 ∂Q)) := by
    intro i
    refine tendsto_integral_mul ((sXA i).memLp hQ _) ((sGA i).memLp hQ _)
      (fun k => ((sYA k).memLp hQ _).sub ((sYA k).memLp hQ _)) ?_
    have h1 : ∀ k x, YA k x (Pi.single i 1) - YA k x 0 - GA i x 0 =
        ∑ z ∈ D, c z * err i k x z := by
      intro k x
      simp only [hYA, hGA, zero_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [add_comm (Pi.single i 1) z]
      linear_combination c z * hgrad i k x z
    simp only [h1]
    refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _)
      (fun k => integral_sq_average_le hQ (herr i k) D c) ?_
    simpa using (hlim i).const_mul ((∑ z ∈ D, |c z|) ^ 2)
  have h := tendsto_finsetSum Finset.univ fun i _ => hlimA i
  simp only [hstep] at h
  have h0 := tendsto_nhds_unique h tendsto_const_nhds
  simpa only [hXA, hGA, zero_add] using h0

end HDHC.T4
