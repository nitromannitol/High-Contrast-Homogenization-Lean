module

public import HDHC.Proofs.Cell.MeshDomination.Competitor
public import HDHC.Proofs.Cell.MeshDomination.Tiling
public import HDHC.Proofs.Foundation.PairMatrixSwap

/-!
# The lower bound of `M_{ε,L}` by a smooth pair

Helpers for `MeshLimit.Stmt`, the lower bound of Proposition `c:l2.2`. For a smooth compatible pair
`Ỹ = (∇w, m)` on the cube and every admissible pair of terminal data, `2 ∫ b · 𝕁 Ỹ - ∫ |Ỹ|²_𝓜 - C √ε
≤ Σ_C 𝒬_C`. No compactness and no gluing of traces is used: in each cell the minimizer of Lemma 2.1
is tested against `Ỹ`, and the sums over the shared squares cancel.
-/

public section

open MeasureTheory Matrix

namespace HDHC.MeshLimit

open MeshDomination

variable {d n : ℕ}

theorem step_opposite (z : Fin d → ℤ) (x : Terminal d n) :
    z + x.step + x.opposite.step = z := by
  have h : x.opposite.step = -x.step := by
    unfold Terminal.step Terminal.opposite
    cases x.positive <;> simp [← Pi.single_neg]
  rw [h, add_neg_cancel_right]

/-- **Cancellation on the shared squares.** For an admissible pair, and for numbers `φ` that
change sign and `ψ` that do not change when a shared terminal is named from the other cell, the
sum of `f φ + h ψ` does not differ from that of the flat pair. -/
theorem sum_sub_flat_eq_zero (F : Finset (Fin d → ℤ)) (b : BlockVec d)
    (f h φ ψ : (Fin d → ℤ) → Terminal d n → ℝ) (H : IsAdmissiblePair F b f h)
    (hφ : ∀ z x, φ (z + x.step) x.opposite = -φ z x)
    (hψ : ∀ z x, ψ (z + x.step) x.opposite = ψ z x) :
    ∑ z ∈ F, ∑ x, ((f z x - flatVolt b.1 z x) * φ z x +
      (h z x - flatCurrent b.2 x) * ψ z x) = 0 := by
  classical
  rw [← Finset.sum_product' F Finset.univ (fun z x =>
    (f z x - flatVolt b.1 z x) * φ z x + (h z x - flatCurrent b.2 x) * ψ z x)]
  have hzero : ∀ p : (Fin d → ℤ) × Terminal d n, p.1 ∈ F → p.1 + p.2.step ∉ F →
      (f p.1 p.2 - flatVolt b.1 p.1 p.2) * φ p.1 p.2 +
        (h p.1 p.2 - flatCurrent b.2 p.2) * ψ p.1 p.2 = 0 := by
    intro p hp hn
    rw [H.voltage_exterior p.1 hp p.2 hn, H.current_exterior p.1 hp p.2 hn]
    ring
  refine Finset.sum_involution (fun p _ => if p.1 + p.2.step ∈ F then
    (p.1 + p.2.step, p.2.opposite) else p) (fun p hp => ?_) (fun p hp hne => ?_)
    (fun p hp => ?_) (fun p hp => ?_)
  · have hp1 := (Finset.mem_product.1 hp).1
    split_ifs with hin
    · rw [H.voltage_shared p.1 hp1 p.2 hin, H.current_shared p.1 hp1 p.2 hin, flatVolt_step,
        flatCurrent_opposite, hφ, hψ]
      ring
    · rw [hzero p hp1 hin, add_zero]
  · have hp1 := (Finset.mem_product.1 hp).1
    split_ifs with hin
    · intro hc
      have h1 := congrArg (fun q : (Fin d → ℤ) × Terminal d n => q.2.positive) hc
      simp [Terminal.opposite] at h1
    · exact (hne (hzero p hp1 hin)).elim
  · have hp1 := (Finset.mem_product.1 hp).1
    split_ifs with hin
    · exact Finset.mem_product.2 ⟨hin, Finset.mem_univ _⟩
    · exact hp
  · have hp1 := (Finset.mem_product.1 hp).1
    by_cases hin : p.1 + p.2.step ∈ F
    · simp only [hin, ite_true, step_opposite, Terminal.opposite_opposite]
      rw [ite_eq_left hp1]
    · simp only [hin, ite_false]

/-- Young's inequality for the four errors on one square. -/
theorem error_le {ε D μ B ν δ κ M N P R : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hμ : |μ| ≤ M)
    (hν : |ν| ≤ N * ε) (hδ : |δ| ≤ P * ε) (hκ : |κ| ≤ R) (hN : 0 ≤ N) (hP : 0 ≤ P) :
    D * μ + B * ν + δ * μ + κ * ν ≤
      √ε / 2 * (ε⁻¹ * D ^ 2 + ε * B ^ 2) + √ε * (M ^ 2 / 2 + N ^ 2 / 2 + P * M + R * N) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hμ
  have hR : 0 ≤ R := (abs_nonneg _).trans hκ
  set s := √ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hε
  have hss : s ^ 2 = ε := Real.sq_sqrt hε.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hε1
  have hεs : ε ≤ s := by nlinarith
  have h1 : D * μ ≤ s / 2 * (ε⁻¹ * D ^ 2) + s * (M ^ 2 / 2) := by
    have h2 : 0 ≤ (D - s * μ) ^ 2 / (2 * s) := by positivity
    have h3 : (D - s * μ) ^ 2 / (2 * s) = s / 2 * (ε⁻¹ * D ^ 2) + s * (μ ^ 2 / 2) - D * μ := by
      rw [← hss]; field_simp; ring
    have h4 : μ ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 hμ).1 (abs_le.1 hμ).2
    have h5 := mul_le_mul_of_nonneg_left h4 hs0.le
    linarith
  have h6 : B * ν ≤ s / 2 * (ε * B ^ 2) + s * (N ^ 2 / 2) := by
    have h7 : 0 ≤ (s ^ 3 * B - ν) ^ 2 / (2 * s ^ 3) := by positivity
    have h8 : (s ^ 3 * B - ν) ^ 2 / (2 * s ^ 3) =
        s / 2 * (ε * B ^ 2) + ν ^ 2 / (2 * s ^ 3) - B * ν := by
      rw [← hss]; field_simp; ring
    have h9 : ν ^ 2 ≤ (N * ε) ^ 2 := sq_le_sq' (abs_le.1 hν).1 (abs_le.1 hν).2
    have h10 : ν ^ 2 / (2 * s ^ 3) ≤ s * (N ^ 2 / 2) := by
      rw [div_le_iff₀ (by positivity)]
      refine h9.trans (le_of_eq ?_)
      rw [← hss]; ring
    linarith
  have h11 : δ * μ ≤ s * (P * M) := by
    have h12 : |δ * μ| ≤ (P * ε) * M := by
      rw [abs_mul]
      exact mul_le_mul hδ hμ (abs_nonneg _) (mul_nonneg hP hε.le)
    refine (le_abs_self _).trans (h12.trans ?_)
    have h13 := mul_le_mul_of_nonneg_right hεs (mul_nonneg hP hM)
    linarith
  have h14 : κ * ν ≤ s * (R * N) := by
    have h15 : |κ * ν| ≤ R * (N * ε) := by
      rw [abs_mul]
      exact mul_le_mul hκ hν (abs_nonneg _) hR
    refine (le_abs_self _).trans (h15.trans ?_)
    have h16 := mul_le_mul_of_nonneg_right hεs (mul_nonneg hR hN)
    linarith
  linarith

/-- The pairing of a pair `(∇u, j)` with a smooth compatible pair, on one cell, through the
boundary. -/
theorem setIntegral_pairing (z : Fin d → ℤ) {u : H1Function (unitCell z).toBox.toSet}
    {g B : Vec d → ℝ} {j : Vec d → Vec d} (hu : IsTrace (unitCell z).toBox u g)
    (hj : IsNormalTrace (unitCell z).toBox j B) {w : Vec d → ℝ} {m : Vec d → Vec d}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hdiv : ∀ x ∈ (unitCell z).toSet, divergence m x = 0) :
    ∫ y in (unitCell z).toSet, (vecDot (u.grad y) (m y) + vecDot (j y) (smoothGrad w y)) =
      ∫ y, (g y * vecDot (m y) ((unitCell z).toBox.outerNormal y) + B y * w y)
        ∂(unitCell z).toBox.surface := by
  have hO := unitCell_isNondegenerate (d := d) z
  have hfin := isFiniteMeasure_surface (d := d) z
  have hmL : MemLp m 2 (volume.restrict (unitCell z).toBox.toSet) := memLp_pi_iff.2 fun i =>
    (unitCell z).toBox.memLp_of_continuous ((continuous_apply i).comp hm.continuous)
  have hwL : MemLp (smoothGrad w) 2 (volume.restrict (unitCell z).toBox.toSet) :=
    (H1Function.ofSmooth hO hw).memLp_grad
  have i1 := integrable_vecDot u.memLp_grad hmL
  have i2 := integrable_vecDot hj.field_memL2 hwL
  have i3 := integrable_mul_of_memLp hu.memL2 (Box.memLp_normal hO hm.continuous)
  have i4 := integrable_mul_of_memLp hj.memL2 (Box.memLp_surface_of_continuous hO hw.continuous)
  have h1 : ∫ y in (unitCell z).toSet, vecDot (u.grad y) (m y) =
      ∫ y, g y * vecDot (m y) ((unitCell z).toBox.outerNormal y)
        ∂(unitCell z).toBox.surface := by
    refine Eq.trans ?_ (hu.green m hm)
    refine setIntegral_congr_fun (unitCell z).toBox.measurableSet_toSet fun y hy => ?_
    rw [hdiv y hy, mul_zero, zero_add]
  have h2 : ∫ y in (unitCell z).toSet, vecDot (j y) (smoothGrad w y) =
      ∫ y, B y * w y ∂(unitCell z).toBox.surface := hj.green w hw
  change ∫ y in (unitCell z).toBox.toSet, _ = _
  rw [integral_add i1 i2, integral_add i3 i4]
  exact congrArg₂ (· + ·) h1 h2

/-- **One cell.** -/
theorem cell_lower_bound (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (z : Fin d → ℤ) {Λ : CellMap d n} (hΛ : IsCellRobinMap a.field z Λ)
    (b : BlockVec d) {w : Vec d → ℝ} {m : Vec d → Vec d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hdiv : ∀ x ∈ (unitCell z).toSet, divergence m x = 0)
    {M N : ℝ} (hN : 0 ≤ N)
    (hM : ∀ x : Terminal d n, ∀ y ∈ (unitCell z).square x, ∀ i, |m y i| ≤ M)
    (hL : ∀ x : Terminal d n, ∀ y ∈ (unitCell z).square x,
      |w y - w (intVec z + x.point)| ≤ N * mesh n)
    (f h : Terminal d n → ℝ) (hh : IsZeroTotal h) :
    2 * ∫ y in (unitCell z).toSet, (vecDot b.1 (m y) + vecDot b.2 (smoothGrad w y)) ≤
      price Λ f h +
      (∫ y in (unitCell z).toSet, pairEnergy (a.field y) (smoothGrad w y, m y)) -
      2 * ∑ x, ((f x - flatVolt b.1 z x) *
          (∫ y in (unitCell z).square x, vecDot (m y) x.normal ∂(unitCell z).toBox.surface) +
        (h x - flatCurrent b.2 x) * w (intVec z + x.point)) +
      4 * d * (M ^ 2 / 2 + N ^ 2 / 2 + (∑ i, |b.1 i|) * M + (∑ i, |b.2 i|) * N) *
        √(mesh n) := by
  have hO := unitCell_isNondegenerate (d := d) z
  have hfin := isFiniteMeasure_surface (d := d) z
  have hv := isValid_contacts (d := d) hc z n
  have hε := mesh_pos n
  have hε1 := mesh_le_one n
  obtain ⟨u, g, j, B, hu, hj, hB, he⟩ := (isLeast_price hP hc a z hΛ f h hh).1
  obtain ⟨-, lam, Lam, hell⟩ := isEllipticOn_unitCell a z
  set σ := (unitCell z).toBox.surface with hσ
  set P := ∑ i, |b.1 i| with hPdef
  set R := ∑ i, |b.2 i| with hRdef
  set C1 := M ^ 2 / 2 + N ^ 2 / 2 + P * M + R * N with hC1
  have hwL : MemLp w 2 σ := Box.memLp_surface_of_continuous hO hw.continuous
  have hpc : ContDiff ℝ (⊤ : ℕ∞) fun y : Vec d => vecDot b.1 y :=
    ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i)
  have hpL : MemLp (fun y => vecDot b.1 y) 2 σ :=
    Box.memLp_surface_of_continuous hO hpc.continuous
  -- the flat fields on the cell
  have hq : IsNormalTrace (unitCell z).toBox (fun _ => b.2)
      (fun y => vecDot b.2 ((unitCell z).toBox.outerNormal y)) := by
    refine isNormalTrace_smooth z contDiff_const fun x _ => ?_
    simp [divergence]
  have hpt : IsTrace (unitCell z).toBox (H1Function.ofSmooth hO hpc) fun y => vecDot b.1 y :=
    isTrace_ofSmooth hO hpc
  have hpg : ∀ y, (H1Function.ofSmooth hO hpc).grad y = b.1 := by
    intro y
    have h1 : HasFDerivAt (fun w : Vec d => vecDot b.1 w)
        (∑ i, b.1 i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        ((hasFDerivAt_apply (𝕜 := ℝ) i y).const_mul (b.1 i))
    funext i
    rw [H1Function.ofSmooth_grad, h1.fderiv]
    simp [Pi.single_apply]
  have hX := setIntegral_pairing z hu hj hw hm hdiv
  have hflat := setIntegral_pairing z hpt hq hw hm hdiv
  simp only [hpg] at hflat
  -- the boundary integrals, square by square
  have hmn := Box.memLp_normal hO hm.continuous
  have iX : Integrable (fun y => g y * vecDot (m y) ((unitCell z).toBox.outerNormal y) +
      B y * w y) σ :=
    (integrable_mul_of_memLp hu.memL2 hmn).add (integrable_mul_of_memLp hj.memL2 hwL)
  have iF : Integrable (fun y => vecDot b.1 y *
      vecDot (m y) ((unitCell z).toBox.outerNormal y) +
      vecDot b.2 ((unitCell z).toBox.outerNormal y) * w y) σ :=
    (integrable_mul_of_memLp hpL hmn).add (integrable_mul_of_memLp hq.memL2 hwL)
  replace hX := hX.trans (show _ = ∑ x : Terminal d n, ∫ y in (unitCell z).square x,
      (g y * vecDot (m y) ((unitCell z).toBox.outerNormal y) + B y * w y) ∂σ from
    hv.integral_eq_sum iX)
  replace hflat := hflat.trans (show _ = ∑ x : Terminal d n, ∫ y in (unitCell z).square x,
      (vecDot b.1 y * vecDot (m y) ((unitCell z).toBox.outerNormal y) +
        vecDot b.2 ((unitCell z).toBox.outerNormal y) * w y) ∂σ from
    hv.integral_eq_sum iF)
  have hsq : ∀ x : Terminal d n,
      (∫ y in (unitCell z).square x, (vecDot b.1 y *
          vecDot (m y) ((unitCell z).toBox.outerNormal y) +
          vecDot b.2 ((unitCell z).toBox.outerNormal y) * w y) ∂σ) -
        (∫ y in (unitCell z).square x, (g y *
          vecDot (m y) ((unitCell z).toBox.outerNormal y) + B y * w y) ∂σ) +
        ((f x - flatVolt b.1 z x) *
            (∫ y in (unitCell z).square x, vecDot (m y) x.normal ∂σ) +
          (h x - flatCurrent b.2 x) * w (intVec z + x.point)) ≤
      √(mesh n) / 2 * ((mesh n)⁻¹ * (∫ y in (unitCell z).square x, (f x - g y) ^ 2 ∂σ) +
          mesh n * ∫ y in (unitCell z).square x, B y ^ 2 ∂σ) +
        √(mesh n) * C1 * σ.real ((unitCell z).square x) := by
    intro x
    set S := (unitCell z).square x with hS
    have hSm : MeasurableSet S := measurableSet_square z x
    set μ : Vec d → ℝ := fun y => vecDot (m y) x.normal with hμ
    have hμc : Continuous μ := by
      rw [hμ]
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp hm.continuous).mul continuous_const
    have hμL : MemLp μ 2 σ := Box.memLp_surface_of_continuous hO hμc
    set W := w (intVec z + x.point) with hW
    set ζ := vecDot b.1 (intVec z + x.point) with hζ
    set κ := vecDot b.2 x.normal with hκ
    have r := fun {φ : Vec d → ℝ} (hφ : Integrable φ σ) => hφ.restrict (s := S)
    have iμ : Integrable μ (σ.restrict S) := r (hμL.integrable one_le_two)
    have iB : Integrable B (σ.restrict S) := r (hj.memL2.integrable one_le_two)
    have iw : Integrable w (σ.restrict S) := r (hwL.integrable one_le_two)
    have igμ : Integrable (fun y => g y * μ y) (σ.restrict S) :=
      r (integrable_mul_of_memLp hu.memL2 hμL)
    have ipμ : Integrable (fun y => vecDot b.1 y * μ y) (σ.restrict S) :=
      r (integrable_mul_of_memLp hpL hμL)
    have iBw : Integrable (fun y => B y * w y) (σ.restrict S) :=
      r (integrable_mul_of_memLp hj.memL2 hwL)
    have e1 : ∫ y in S, (vecDot b.1 y * vecDot (m y) ((unitCell z).toBox.outerNormal y) +
        vecDot b.2 ((unitCell z).toBox.outerNormal y) * w y) ∂σ =
        ∫ y in S, (vecDot b.1 y * μ y + κ * w y) ∂σ :=
      setIntegral_congr_fun hSm fun y hy => by
        simp only [outerNormal_square z x hy, hμ, hκ]
    have e2 : ∫ y in S, (g y * vecDot (m y) ((unitCell z).toBox.outerNormal y) +
        B y * w y) ∂σ = ∫ y in S, (g y * μ y + B y * w y) ∂σ :=
      setIntegral_congr_fun hSm fun y hy => by
        simp only [outerNormal_square z x hy, hμ]
    have hcur : flatCurrent b.2 x = σ.real S * κ := by
      rw [hS, hσ, surface_real_square hc]
      rfl
    have iD : Integrable (fun y => (f x - g y) ^ 2) (σ.restrict S) :=
      r (((memLp_const (f x)).sub hu.memL2).integrable_sq)
    have iB2 : Integrable (fun y => B y ^ 2) (σ.restrict S) := r hj.memL2.integrable_sq
    have i1 : Integrable (fun y => vecDot b.1 y * μ y + κ * w y) (σ.restrict S) :=
      ipμ.add (iw.const_mul κ)
    have i2 : Integrable (fun y => g y * μ y + B y * w y) (σ.restrict S) := igμ.add iBw
    have i3 : Integrable (fun y => (f x - ζ) * μ y) (σ.restrict S) := iμ.const_mul _
    have i4 : Integrable (fun y => B y * W - κ * W) (σ.restrict S) :=
      (iB.mul_const W).sub (integrableOn_const (C := κ * W) (measure_ne_top _ _))
    have e3 : (∫ y in S, (vecDot b.1 y * μ y + κ * w y) ∂σ) -
        (∫ y in S, (g y * μ y + B y * w y) ∂σ) +
        ((f x - flatVolt b.1 z x) * (∫ y in S, μ y ∂σ) + (h x - flatCurrent b.2 x) * W) =
        ∫ y in S, ((f x - g y) * μ y + B y * (W - w y) + (vecDot b.1 y - ζ) * μ y +
          (-κ) * (W - w y)) ∂σ := by
      have h5 : (h x - flatCurrent b.2 x) * W = ∫ y in S, (B y * W - κ * W) ∂σ := by
        rw [integral_sub (iB.mul_const W) (integrableOn_const (C := κ * W) (measure_ne_top _ _)),
          integral_mul_const, hB x, setIntegral_const, smul_eq_mul, hcur]
        ring
      have h6 : (f x - flatVolt b.1 z x) * (∫ y in S, μ y ∂σ) =
          ∫ y in S, (f x - ζ) * μ y ∂σ := (integral_const_mul _ _).symm
      have i5 : Integrable (fun y => (vecDot b.1 y * μ y + κ * w y) -
          (g y * μ y + B y * w y)) (σ.restrict S) := i1.sub i2
      have i6 : Integrable (fun y => (f x - ζ) * μ y + (B y * W - κ * W)) (σ.restrict S) :=
        i3.add i4
      rw [h5, h6, ← integral_sub i1 i2, ← integral_add i3 i4, ← integral_add i5 i6]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      ring
    rw [e1, e2, e3]
    have hbound : Integrable (fun y => √(mesh n) / 2 * ((mesh n)⁻¹ * (f x - g y) ^ 2 +
        mesh n * B y ^ 2) + √(mesh n) * C1) (σ.restrict S) :=
      (((iD.const_mul _).add (iB2.const_mul _)).const_mul _).add
        (integrableOn_const (C := √(mesh n) * C1) (measure_ne_top _ _))
    refine (setIntegral_mono_on ?_ hbound hSm fun y hy => ?_).trans (le_of_eq ?_)
    · have j1 : Integrable (fun y => (f x - g y) * μ y) (σ.restrict S) :=
        r (integrable_mul_of_memLp ((memLp_const (f x)).sub hu.memL2) hμL)
      have j2 : Integrable (fun y => B y * (W - w y)) (σ.restrict S) :=
        r (integrable_mul_of_memLp hj.memL2 ((memLp_const W).sub hwL))
      have j3 : Integrable (fun y => (vecDot b.1 y - ζ) * μ y) (σ.restrict S) :=
        r (integrable_mul_of_memLp (hpL.sub (memLp_const ζ)) hμL)
      have j4 : Integrable (fun y => (-κ) * (W - w y)) (σ.restrict S) :=
        r ((((memLp_const W).sub hwL).integrable one_le_two).const_mul (-κ))
      exact ((j1.add j2).add j3).add j4
    · have hμb : |μ y| ≤ M := by
        have h7 : μ y = m y x.dir * x.sign := by
          change m y ⬝ᵥ Pi.single x.dir x.sign = _
          rw [dotProduct_single]
        have h8 : |x.sign| = 1 := by
          unfold Terminal.sign
          split_ifs <;> simp
        rw [h7, abs_mul, h8, mul_one]
        exact hM x y hy x.dir
      have hνb : |W - w y| ≤ N * mesh n := by
        rw [abs_sub_comm]
        exact hL x y hy
      have hδb : |vecDot b.1 y - ζ| ≤ P * mesh n := by
        have h9 : vecDot b.1 y - ζ = ∑ i, b.1 i * (y i - (intVec z + x.point) i) := by
          simp only [hζ, vecDot, mul_sub, Finset.sum_sub_distrib]
        rw [h9, hPdef, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h10 := (mem_square_iff z x y).1 hy
        by_cases hi : i = x.dir
        · subst hi
          rw [h10.1, sub_self, abs_zero]
          exact hε.le
        · exact (h10.2 i hi).le.trans (by linarith)
      have hκb : |-κ| ≤ R := by
        rw [abs_neg]
        have h11 : κ = b.2 x.dir * x.sign := by
          change b.2 ⬝ᵥ Pi.single x.dir x.sign = _
          rw [dotProduct_single]
        have h12 : |x.sign| = 1 := by
          unfold Terminal.sign
          split_ifs <;> simp
        rw [h11, abs_mul, h12, mul_one]
        exact Finset.single_le_sum (f := fun i => |b.2 i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ x.dir)
      exact error_le hε hε1 hμb hνb hδb hκb hN
        (Finset.sum_nonneg fun i _ => abs_nonneg _)
    · rw [integral_add, integral_const_mul, integral_add, integral_const_mul, integral_const_mul,
        setIntegral_const, smul_eq_mul]
      · ring
      · exact iD.const_mul _
      · exact iB2.const_mul _
      · exact ((iD.const_mul _).add (iB2.const_mul _)).const_mul _
      · exact integrableOn_const (C := √(mesh n) * C1) (measure_ne_top _ _)
  -- the sum over the squares
  have harea : ∑ x : Terminal d n, σ.real ((unitCell z).square x) = 2 * d := by
    have h1 := hv.integral_eq_sum (F := fun _ => (1 : ℝ)) (integrable_const _)
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h1
    rw [hσ, ← surface_real_univ (d := d) z, h1]
    rfl
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hsq x
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hX, ← hflat] at hsum
  simp only [Finset.sum_add_distrib (s := Finset.univ) (f := fun x : Terminal d n =>
    √(mesh n) / 2 * ((mesh n)⁻¹ * (∫ y in (unitCell z).square x, (f x - g y) ^ 2 ∂σ) +
      mesh n * ∫ y in (unitCell z).square x, B y ^ 2 ∂σ))] at hsum
  rw [← Finset.mul_sum, ← Finset.mul_sum, harea] at hsum
  -- the energies
  set K := ∑ x, ((mesh n)⁻¹ * (∫ y in (unitCell z).square x, (f x - g y) ^ 2 ∂σ) +
    mesh n * ∫ y in (unitCell z).square x, B y ^ 2 ∂σ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun x _ => add_nonneg
    (mul_nonneg (inv_nonneg.2 hε.le) (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg hε.le (integral_nonneg fun _ => sq_nonneg _))
  have hprice : price Λ f h =
      (∫ y in (unitCell z).toSet, pairEnergy (a.field y) (u.grad y, j y)) + K := by
    rw [he, hK]
    unfold contactEnergy
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => ?_)
    change (mesh n)⁻¹ * _ + (mesh n)⁻¹⁻¹ * _ = _
    rw [inv_inv]
    rfl
  have hmL : MemLp m 2 (volume.restrict (unitCell z).toBox.toSet) := memLp_pi_iff.2 fun i =>
    (unitCell z).toBox.memLp_of_continuous ((continuous_apply i).comp hm.continuous)
  have hwg : MemLp (smoothGrad w) 2 (volume.restrict (unitCell z).toBox.toSet) :=
    (H1Function.ofSmooth hO hw).memLp_grad
  have hXm : MemLp (fun y => (u.grad y, j y)) 2 (volume.restrict (unitCell z).toBox.toSet) :=
    memLp_prodMk u.memLp_grad hj.field_memL2
  have hYm : MemLp (fun y => (smoothGrad w y, m y)) 2
      (volume.restrict (unitCell z).toBox.toSet) := memLp_prodMk hwg hmL
  have iEX := integrableOn_pairEnergy hO (isEllipticOn_unitCell a z) hXm
  have iEY := integrableOn_pairEnergy hO (isEllipticOn_unitCell a z) hYm
  have hyoung : 2 * (∫ y in (unitCell z).toSet,
      (vecDot (u.grad y) (m y) + vecDot (j y) (smoothGrad w y))) ≤
      (∫ y in (unitCell z).toSet, pairEnergy (a.field y) (u.grad y, j y)) +
      ∫ y in (unitCell z).toSet, pairEnergy (a.field y) (smoothGrad w y, m y) := by
    have i12 : IntegrableOn (fun y => vecDot (u.grad y) (m y) + vecDot (j y) (smoothGrad w y))
        (unitCell z).toSet :=
      (integrable_vecDot u.memLp_grad hmL).add (integrable_vecDot hj.field_memL2 hwg)
    have iEsum : IntegrableOn (fun y => pairEnergy (a.field y) (u.grad y, j y) +
        pairEnergy (a.field y) (smoothGrad w y, m y)) (unitCell z).toSet := iEX.add iEY
    rw [← integral_const_mul]
    refine le_trans (integral_mono_ae (i12.const_mul 2) iEsum ?_) (le_of_eq (integral_add iEX iEY))
    filter_upwards [hell] with y hy
    have hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < vecDot ξ (matVecMul (a.field y) ξ) := fun ξ hξ =>
      (mul_pos hy.1 (lt_of_le_of_ne (vecNormSq_nonneg ξ)
        fun h0 => hξ (vecNormSq_eq_zero.1 h0.symm))).trans_le (hy.2.2.1 ξ)
    have h1 := (PairMatrixSwap.proof d (a.field y) hpos (u.grad y, j y)
      (smoothGrad w y, m y)).2.2.2.2.2
    have h2 := pairEnergy_nonneg hy (u.grad y, j y)
    have h3 := pairEnergy_nonneg hy (smoothGrad w y, m y)
    have h4 : blockVecDot (u.grad y, j y) (swapPair (smoothGrad w y, m y)) =
        vecDot (u.grad y) (m y) + vecDot (j y) (smoothGrad w y) := rfl
    rw [h4] at h1
    refine le_of_sq_le_sq ?_ (add_nonneg h2 h3)
    nlinarith [sq_nonneg (pairEnergy (a.field y) (u.grad y, j y) -
      pairEnergy (a.field y) (smoothGrad w y, m y))]
  have hsK : √(mesh n) * K ≤ K :=
    mul_le_of_le_one_left hK0 (Real.sqrt_le_one.2 hε1)
  rw [hprice]
  linarith

/-- **The lower bound.** -/
theorem exists_lower_bound (hP : CellPrice.Stmt) (hc : CellContacts.Stmt) [NeZero d]
    (a : CoeffSpace d) (o : Fin d → ℤ) (L : ℕ) (b : BlockVec d) {w : Vec d → ℝ}
    {m : Vec d → Vec d} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    (hdiv : ∀ x ∈ (cubeOfCells o L).toSet, divergence m x = 0) (hQ : (0 : ℝ) < L) :
    ∃ C : ℝ, ∀ (n : ℕ) (Λ : (Fin d → ℤ) → CellMap d n),
      (∀ z, IsCellRobinMap a.field z (Λ z)) →
      ∀ f h : (Fin d → ℤ) → Terminal d n → ℝ, IsAdmissiblePair (cubeCells o L) b f h →
        2 * (∫ y in (cubeOfCells o L).toSet,
            (vecDot b.1 (m y) + vecDot b.2 (smoothGrad w y))) -
          (∫ y in (cubeOfCells o L).toSet, pairEnergy (a.field y) (smoothGrad w y, m y)) -
          C * √(mesh n) ≤ ∑ z ∈ cubeCells o L, price (Λ z) (f z) (h z) := by
  set Q := cubeOfCells o L with hQdef
  have hQnd : Q.toBox.IsNondegenerate := fun i => by
    change Q.center i - (L : ℝ) / 2 < Q.center i + (L : ℝ) / 2
    linarith
  have hcpt := Q.toBox.isCompact_closedSet
  have hconv : Convex ℝ Q.toBox.closedSet := by
    rw [Box.closedSet_eq_Icc]
    exact convex_Icc _ _
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hm.continuous.continuousOn
  obtain ⟨N, hN⟩ := hcpt.exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  set N' := max N 0 with hN'
  have hLip : ∀ x ∈ Q.toBox.closedSet, ∀ y ∈ Q.toBox.closedSet, |w y - w x| ≤ N' * ‖y - x‖ :=
    fun x hx y hy => hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hw.differentiable (by simp) z)
      (fun z hz => (hN z hz).trans (le_max_left _ _)) hx hy
  set C0 := 4 * d * (M ^ 2 / 2 + N' ^ 2 / 2 + (∑ i, |b.1 i|) * M + (∑ i, |b.2 i|) * N')
  refine ⟨((cubeCells o L).card : ℝ) * C0, fun n Λ hΛ f h H => ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict Q.toSet) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Q.volume_ne_top.lt_top⟩
  have hfin' : IsFiniteMeasure (volume.restrict Q.toBox.toSet) := hfin
  have ha : IsEllipticOn Q.toBox.toSet a.field := by
    refine ⟨fun i j => ?_, ?_⟩
    · have h1 : Continuous fun A : Mat d => A i j := continuous_id.matrix_elem i j
      exact (h1.comp_aestronglyMeasurable a.1.aestronglyMeasurable).restrict
    · obtain ⟨lam, Lam, -, -, h1⟩ := a.exists_elliptic Q
      exact ⟨lam, Lam, h1⟩
  have hmL : MemLp m 2 (volume.restrict Q.toBox.toSet) := memLp_pi_iff.2 fun i =>
    Q.toBox.memLp_of_continuous ((continuous_apply i).comp hm.continuous)
  have hwL : MemLp (smoothGrad w) 2 (volume.restrict Q.toBox.toSet) :=
    (H1Function.ofSmooth hQnd hw).memLp_grad
  have iB : IntegrableOn (fun y => vecDot b.1 (m y) + vecDot b.2 (smoothGrad w y)) Q.toSet :=
    (integrable_vecDot (memLp_const b.1) hmL).add (integrable_vecDot (memLp_const b.2) hwL)
  have iE : IntegrableOn (fun y => pairEnergy (a.field y) (smoothGrad w y, m y)) Q.toSet :=
    integrableOn_pairEnergy hQnd ha (memLp_prodMk hwL hmL)
  set φ : (Fin d → ℤ) → Terminal d n → ℝ := fun z x =>
    ∫ y in (unitCell z).square x, vecDot (m y) x.normal ∂(unitCell z).toBox.surface with hφ
  set ψ : (Fin d → ℤ) → Terminal d n → ℝ := fun z x => w (intVec z + x.point) with hψ
  have hcancel := sum_sub_flat_eq_zero (cubeCells o L) b f h φ ψ H
    (fun z x => by
      simp only [hφ]
      rw [surface_restrict_step, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Terminal.normal_opposite, vecDot_eq_dotProduct, dotProduct_neg])
    (fun z x => by simp only [hψ, position_step])
  have hcell : ∀ z ∈ cubeCells o L,
      2 * (∫ y in (unitCell z).toSet, (vecDot b.1 (m y) + vecDot b.2 (smoothGrad w y))) ≤
        price (Λ z) (f z) (h z) +
        (∫ y in (unitCell z).toSet, pairEnergy (a.field y) (smoothGrad w y, m y)) -
        2 * (∑ x, ((f z x - flatVolt b.1 z x) * φ z x +
          (h z x - flatCurrent b.2 x) * ψ z x)) + C0 * √(mesh n) := by
    intro z hz
    have hsq := square_subset_closed (n := n) hz
    have hpos : ∀ x : Terminal d n, intVec z + x.point ∈ (unitCell z).square x := by
      intro x
      rw [mem_square_iff]
      refine ⟨rfl, fun j _ => ?_⟩
      rw [sub_self, abs_zero]
      exact half_pos (mesh_pos n)
    refine cell_lower_bound hP hc a z (hΛ z) b hw hm
      (fun x hx => hdiv x (unitCell_subset_cube hz hx)) (M := M) (N := N') (le_max_right _ _)
      (fun x y hy i => ?_) (fun x y hy => ?_) (f z) (h z) (H.zeroTotal z hz)
    · exact (norm_le_pi_norm (m y) i).trans (hM y (hsq x hy))
    · refine (hLip _ (hsq x (hpos x)) y (hsq x hy)).trans
        (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      refine (pi_norm_le_iff_of_nonneg (mesh_pos n).le).2 fun j => ?_
      have h1 := (mem_square_iff z x y).1 hy
      rw [Pi.sub_apply, Real.norm_eq_abs]
      by_cases hj : j = x.dir
      · subst hj
        rw [h1.1, sub_self, abs_zero]
        exact (mesh_pos n).le
      · exact (h1.2 j hj).le.trans (by linarith [mesh_pos n])
  have hsum := Finset.sum_le_sum hcell
  rw [← Finset.mul_sum, sum_setIntegral_unitCell o L iB, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcancel,
    sum_setIntegral_unitCell o L iE, Finset.sum_const, nsmul_eq_mul, mul_zero, sub_zero] at hsum
  rw [← hQdef] at hsum
  linarith

end HDHC.MeshLimit
