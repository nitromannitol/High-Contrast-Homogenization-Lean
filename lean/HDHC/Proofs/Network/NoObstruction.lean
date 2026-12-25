module

public import HDHC.Defs.Network.Facts
public import HDHC.Statements.Network.CyclicPotential
public import HDHC.Statements.Network.PerturbedMinimizer
public import HDHC.Statements.Network.ReductionNoObstruction

/-!
# Steps 2 and 3 of Proposition A.4.1, from the two lemmas of convex analysis

The constant is `C₁ = 144 d`.
-/

@[expose] public section

namespace HDHC

noncomputable section

variable {d n m : ℕ}

/-- Step 2: the voltage `f` of a separating datum is recovered from `z` by the minimizers `u(x, a)`,
which form a voltage gradient on `Q̄`. -/
theorem exists_minimizers (hcyc : CyclicPotential.Stmt) (hmin : PerturbedMinimizer.Stmt)
    {κ : ℝ} {D : ReductionTest d n m} (hD : D.IsAdmissible κ)
    (h : ∀ σ : Equiv.Perm (Terminal d n), D.load (permNetwork σ) ≤ 0) :
    ∃ u : Vec d → Volt m → Volt m, IsVoltageGradient u ∧
      (∀ x : Terminal d n, u x.point (D.z x) = D.f x) ∧
      (∀ x ∈ closedCell d, ∀ a b, ‖u x a - u x b‖ ≤ 2 * ‖a - b‖) ∧
      ∀ x ∈ closedCell d, ∀ y ∈ closedCell d, ∀ a,
        ‖u x a - u y a‖ ≤ 2 * (κ * eucDist x y * (D.δ + ‖u y a‖)) := by
  classical
  obtain ⟨H, hH, hsub⟩ := hcyc (Terminal d n) m D.f (fun x => D.z x + D.G x.point (D.f x))
    fun σ => by
      have h1 : D.source = fun x => D.f x + (D.z x + D.G x.point (D.f x)) :=
        funext fun x => add_assoc _ _ _
      simpa only [ReductionTest.load, h1] using h σ
  obtain ⟨Φ, hΦ⟩ := hD.isTest.isGradient
  obtain ⟨u, φ, -, -, hlip, hgrad, hspace, hval⟩ := hmin m H hH (closedCell d)
    (fun y => Φ y) (fun y => D.G y) (fun y a => hΦ y y.2 a)
    (fun y a b => hD.isTest.lipschitz y y.2 a b)
  refine ⟨fun x a => if hx : x ∈ closedCell d then u ⟨x, hx⟩ a else 0,
    ⟨fun x a => if hx : x ∈ closedCell d then φ ⟨x, hx⟩ a else 0, fun x hx a => ?_⟩,
    fun x => ?_, fun x hx a b => ?_, fun x hx y hy a => ?_⟩
  · simpa only [hx, dite_true] using hgrad ⟨x, hx⟩ a
  · simpa only [x.point_mem, dite_true] using hval ⟨x.point, x.point_mem⟩ (D.z x) (D.f x) (hsub x)
  · simpa only [hx, dite_true] using hlip ⟨x, hx⟩ a b
  · simp only [hx, hy, dite_true]
    exact (hspace ⟨x, hx⟩ ⟨y, hy⟩ a).trans
      (mul_le_mul_of_nonneg_left (hD.isTest.spatial x hx y hy _) (by norm_num))

/-- The minimizer at zero voltage: `|u(x, 0)| ≤ 3 ‖z‖_ω + δ / 70`. -/
theorem minimizer_zero_le (hd : 1 ≤ d) {κ N δ : ℝ} {z f : Terminal d n → Volt m}
    {u : Vec d → Volt m → Volt m} (hf : areaMean f = 0) (hδ : 0 ≤ δ) (hκ : 0 ≤ κ)
    (hκd : κ * √(d : ℝ) ≤ 1 / 144) (hN : 0 ≤ N) (hzN : areaNormSq z ≤ N ^ 2)
    (huf : ∀ x : Terminal d n, u x.point (z x) = f x)
    (hlip : ∀ x ∈ closedCell d, ∀ a b, ‖u x a - u x b‖ ≤ 2 * ‖a - b‖)
    (hspace : ∀ x ∈ closedCell d, ∀ y ∈ closedCell d, ∀ a,
      ‖u x a - u y a‖ ≤ 2 * (κ * eucDist x y * (δ + ‖u y a‖)))
    {x : Vec d} (hx : x ∈ closedCell d) : ‖u x 0‖ ≤ 3 * N + δ / 70 := by
  have h1 : u x 0 = areaMean (fun y : Terminal d n => u x 0 - u y.point 0) +
      areaMean (fun y : Terminal d n => u y.point 0 - f y) := by
    rw [areaMean_sub, areaMean_sub, hf, areaMean_const hd]
    abel
  have h2 : ‖areaMean (fun y : Terminal d n => u x 0 - u y.point 0)‖ ≤
      1 / 72 * (δ + ‖u x 0‖) := by
    refine norm_areaMean_le_of_le hd fun y => ?_
    rw [norm_sub_rev]
    refine (hspace _ y.point_mem x hx 0).trans ?_
    have h3 : κ * eucDist y.point x ≤ 1 / 144 :=
      (mul_le_mul_of_nonneg_left (eucDist_le_of_mem y.point_mem hx) hκ).trans hκd
    have h4 : 0 ≤ δ + ‖u x 0‖ := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    linarith
  have h3 : ‖areaMean (fun y : Terminal d n => u y.point 0 - f y)‖ ≤ 2 * N := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (norm_areaMean_sq_le hd _).trans ?_
    calc areaNormSq (fun y : Terminal d n => u y.point 0 - f y)
        ≤ ∑ y, 4 * (contactArea d n * ‖z y‖ ^ 2) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h4 : ‖u y.point 0 - f y‖ ≤ 2 * ‖z y‖ := by
            simpa [huf] using hlip _ y.point_mem 0 (z y)
          have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
          have h6 := mul_le_mul_of_nonneg_left h5 (contactArea_pos d n).le
          linarith
      _ = 4 * areaNormSq z := by rw [← Finset.mul_sum, areaNormSq]
      _ ≤ (2 * N) ^ 2 := by linarith
  have h4 : ‖u x 0‖ ≤ 1 / 72 * (δ + ‖u x 0‖) + 2 * N :=
    (congrArg norm h1).trans_le ((norm_add_le _ _).trans (add_le_add h2 h3))
  linarith

/-- The area norm of `f`: `‖f‖²_ω ≤ 80 d ‖z‖²_ω + d δ² / 600`. -/
theorem areaNormSq_le_of_pointwise (hd : 1 ≤ d) {N δ : ℝ} {z f : Terminal d n → Volt m}
    (hzN : areaNormSq z ≤ N ^ 2)
    (h : ∀ x, ‖f x‖ ≤ 3 * N + δ / 70 + 2 * ‖z x‖) :
    areaNormSq f ≤ 80 * d * N ^ 2 + d * δ ^ 2 / 600 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : areaNormSq f ≤ ∑ x : Terminal d n,
      (contactArea d n * (36 * N ^ 2 + 4 * δ ^ 2 / 4900) + 8 * (contactArea d n * ‖z x‖ ^ 2)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h x) 2
    have h3 : ‖f x‖ ^ 2 ≤ 36 * N ^ 2 + 4 * δ ^ 2 / 4900 + 8 * ‖z x‖ ^ 2 := by
      linarith [sq_nonneg (3 * N + δ / 70 - 2 * ‖z x‖), sq_nonneg (3 * N - δ / 70)]
    have h4 := mul_le_mul_of_nonneg_left h3 (contactArea_pos d n).le
    linarith
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_contactArea, ← Finset.mul_sum] at h1
  change _ ≤ _ + 8 * areaNormSq z at h1
  have h5 : 0 ≤ (d - 1) * N ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h6 : 0 ≤ d * δ ^ 2 := by positivity
  linarith

theorem ReductionNoObstruction_of (hcyc : CyclicPotential.Stmt)
    (hmin : PerturbedMinimizer.Stmt) : ReductionNoObstruction.Stmt := by
  intro d hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨144 * d, by linarith, fun n l ρ B hl hlρ hB P hP m D hD hload => ?_⟩
  obtain ⟨u, ⟨φ, hφ⟩, huf, hlip, hspace⟩ := exists_minimizers hcyc hmin hD hload
  have hρ : 0 < ρ := by linarith
  have hl0 : 0 < l := by linarith
  have hB0 : 0 < B := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hE : 0 ≤ energy P D.z := by
    have := (areaNormSq_nonneg D.z).trans (hP.areaNormSq_le hD.mean_z)
    exact nonneg_of_mul_nonneg_right this hB0
  have hδ := hD.nonneg
  set δ := D.δ with hδdef
  set e := √(energy P D.z) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he2 : e ^ 2 = energy P D.z := Real.sq_sqrt hE
  set N := √(B * energy P D.z) with hNdef
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N ^ 2 = B * e ^ 2 := by rw [he2]; exact Real.sq_sqrt (mul_nonneg hB0.le hE)
  have hNe : N ≤ B * e := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hN2, mul_pow]
    exact mul_le_mul_of_nonneg_right hBB (sq_nonneg _)
  have hzN : areaNormSq D.z ≤ N ^ 2 := by
    rw [hN2, he2]; exact hP.areaNormSq_le hD.mean_z
  set κ := (144 * d * B ^ 2 * l)⁻¹ with hκdef
  have hκ : 0 ≤ κ := by positivity
  have hκd : κ * √(d : ℝ) ≤ 1 / 144 := by
    have h1 : √(d : ℝ) ≤ d := Real.sqrt_le_iff.2 ⟨hd0.le, by nlinarith⟩
    have h2 : 1 ≤ B ^ 2 * l := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hl
    rw [hκdef, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hzero : ∀ x ∈ closedCell d, ‖u x 0‖ ≤ 3 * N + δ / 70 := fun x hx =>
    minimizer_zero_le hd hD.mean_f hδ hκ hκd hN0 hzN huf hlip hspace hx
  -- the area norm of `f`
  have hfN : areaNormSq D.f ≤ 80 * d * N ^ 2 + d * δ ^ 2 / 600 := by
    refine areaNormSq_le_of_pointwise hd hzN fun x => ?_
    have h1 : ‖u x.point (D.z x) - u x.point 0‖ ≤ 2 * ‖D.z x‖ := by
      simpa using hlip _ x.point_mem (D.z x) 0
    rw [huf] at h1
    have h2 := norm_le_norm_add_norm_sub' (D.f x) (u x.point 0)
    linarith [hzero _ x.point_mem]
  have hfb : (144 * d * B ^ 2)⁻¹ * areaNormSq D.f ≤ e ^ 2 + δ ^ 2 / 4 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine hfN.trans ?_
    rw [hN2]
    have h1 : d * (B * e ^ 2) ≤ d * (B ^ 2 * e ^ 2) := by gcongr
    have h2 : d * (1 * δ ^ 2) ≤ d * (B ^ 2 * δ ^ 2) := by gcongr; exact one_le_pow₀ hB
    have h3 : 0 ≤ d * (B ^ 2 * e ^ 2) := by positivity
    have h4 : 0 ≤ d * (1 * δ ^ 2) := by positivity
    linarith
  -- the test of `P` with `(t / 2) u`
  have ht : l / ρ ≤ 1 := (div_le_one hρ).2 hlρ.le
  have ht0 : 0 ≤ l / ρ := by positivity
  have htest : IsTestFunction (d := d) (B * ρ)⁻¹ 1 (e + δ / 8)
      (fun x a => (l / ρ / 2) • u x a) := by
    refine ⟨⟨fun x a => l / ρ / 2 * φ x a, fun x hx a => ?_⟩, fun x hx a b => ?_,
      fun x hx y hy a => ?_⟩
    · have h1 := (hφ x hx a).hasFDerivAt.const_mul (l / ρ / 2)
      rw [hasGradientAt_iff_hasFDerivAt]
      simpa using h1
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hlip x hx a b) (by positivity : 0 ≤ l / ρ / 2)
      have h2 := mul_le_mul_of_nonneg_right ht (norm_nonneg (a - b))
      linarith
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖u y a‖ ≤ 3 * (B * e) + δ / 70 + 2 * ‖a‖ := by
        have h2 : ‖u y a - u y 0‖ ≤ 2 * ‖a‖ := by simpa using hlip y hy a 0
        have h3 := norm_le_norm_add_norm_sub' (u y a) (u y 0)
        linarith [hzero y hy]
      have h2 := eucDist_nonneg x y
      have h3 : l / ρ * κ = (B * ρ)⁻¹ * (144 * d * B)⁻¹ := by
        rw [hκdef]; field_simp
      have h4 : (144 * d * B)⁻¹ * (δ + ‖u y a‖) ≤ e + δ / 8 + ‖a‖ := by
        rw [inv_mul_le_iff₀ (by positivity)]
        have h5 : 1 ≤ d * B := one_le_mul_of_one_le_of_one_le hd1 hB
        have h6 : 1 * (δ / 8 + ‖a‖) ≤ d * B * (δ / 8 + ‖a‖) := by gcongr
        have h7 : 1 * (B * e) ≤ d * (B * e) := by gcongr
        have h8 := norm_nonneg a
        linarith
      calc l / ρ / 2 * ‖u x a - u y a‖
          ≤ l / ρ / 2 * (2 * (κ * eucDist x y * (δ + ‖u y a‖))) := by
            gcongr; exact hspace x hx y hy a
        _ = l / ρ * κ * (eucDist x y * (δ + ‖u y a‖)) := by ring
        _ = (B * ρ)⁻¹ * eucDist x y * ((144 * d * B)⁻¹ * (δ + ‖u y a‖)) := by rw [h3]; ring
        _ ≤ (B * ρ)⁻¹ * eucDist x y * (e + δ / 8 + ‖a‖) := by gcongr
  have h1 := hP.test m D.z (e + δ / 8) _ (by positivity) htest
  have h2 : pairing P (fun x => (l / ρ / 2) • u x.point (D.z x)) D.z =
      l / ρ / 2 * pairing P D.f D.z := by
    simp only [huf, pairing, inner_smul_left, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h2, hD.mean_z, norm_zero, ← he2] at h1
  have h3 := (abs_le.1 h1).1
  have h4 := sq_nonneg (e - δ / 8)
  rw [ReductionTest.bias, ← he2, ← hδdef]
  have h5 : 0 ≤ δ ^ 2 := sq_nonneg _
  have h6 : 0 ≤ e ^ 2 := sq_nonneg _
  linarith

end

end HDHC
