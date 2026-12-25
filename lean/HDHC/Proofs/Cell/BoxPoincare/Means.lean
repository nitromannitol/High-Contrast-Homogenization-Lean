module

public import HDHC.Proofs.Cell.BoxPoincare.Cube
public import HDHC.Proofs.Cell.PairMeanBound
public import HDHC.Bridge.Descendants
public import Homogenization.Sobolev.W1p.ZeroExtensionGraph

/-!
# The means of `u` on the triadic descendants

Helper file of `HDHC.BoxPoincare.proof_of`, proof of (3.2), steps 1-4: (3.1) on a descendant, the
estimate with an affine weight, neighbors and children, and the two inductions over the depth for
the volume and for a face.
-/

public section

open MeasureTheory Filter Topology

namespace HDHC

namespace BoxPoincare

variable {d : ℕ}

/-! ## The variance identity -/

theorem integral_sub_const_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : MemLp f 2 μ) {m : ℝ} (hm : μ.real Set.univ * m = ∫ x, f x ∂μ) (c : ℝ) :
    ∫ x, (f x - c) ^ 2 ∂μ = (∫ x, (f x - m) ^ 2 ∂μ) + μ.real Set.univ * (m - c) ^ 2 := by
  have h1 : Integrable (fun x => (f x - m) ^ 2) μ := (hf.sub (memLp_const m)).integrable_sq
  have h2 : Integrable (fun x => f x - m) μ :=
    (hf.sub (memLp_const m)).integrable one_le_two
  have h3 : ∫ x, (f x - m) ∂μ = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const m), integral_const,
      smul_eq_mul, hm, sub_self]
  have h4 : ∀ x, (f x - c) ^ 2 =
      (f x - m) ^ 2 + 2 * (m - c) * (f x - m) + (m - c) ^ 2 := fun x => by ring
  simp only [h4]
  rw [integral_add, integral_add, integral_const_mul, h3, integral_const, smul_eq_mul]
  · ring
  · exact h1
  · exact h2.const_mul _
  · exact h1.add (h2.const_mul _)
  · exact integrable_const _

/-! ## The scales -/

/-- The factor of (3.1) on a cube of side `b`. -/
@[expose] noncomputable def beta (d : ℕ) (γ ρ H b : ℝ) : ℝ := √(ρ * H * b ^ (-γ) * b ^ d)

/-- The bound for the jump of the mean between two neighbors of side `b`. -/
@[expose] noncomputable def delta (d : ℕ) (γ ρ H b : ℝ) : ℝ := 3 * (b * beta d γ ρ H b) / b ^ d

/-- The increment of the volume estimate at side `b`. -/
@[expose] noncomputable def gainVol (d : ℕ) (γ ρ H b : ℝ) : ℝ :=
  b ^ d * (4 * d * delta d γ ρ H (b / 3)) ^ 2

/-- The ratio of the face estimate. -/
@[expose] noncomputable def ratio (γ : ℝ) : ℝ := √((3 : ℝ) ^ γ / 3)

variable {γ ρ H b : ℝ}

theorem beta_nonneg (d : ℕ) (γ ρ H b : ℝ) : 0 ≤ beta d γ ρ H b := Real.sqrt_nonneg _

theorem delta_nonneg (hb : 0 ≤ b) : 0 ≤ delta d γ ρ H b := by
  unfold delta; have := beta_nonneg d γ ρ H b; positivity

theorem gainVol_nonneg (hb : 0 ≤ b) : 0 ≤ gainVol d γ ρ H b := by
  unfold gainVol; positivity

theorem beta_third (hb : 0 < b) :
    beta d γ ρ H (b / 3) * √((3 : ℝ) ^ d) = beta d γ ρ H b * √((3 : ℝ) ^ γ) := by
  unfold beta
  rw [← Real.sqrt_mul' (ρ * H * (b / 3) ^ (-γ) * (b / 3) ^ d) (by positivity : (0 : ℝ) ≤ 3 ^ d),
    ← Real.sqrt_mul' (ρ * H * b ^ (-γ) * b ^ d) (by positivity : (0 : ℝ) ≤ 3 ^ γ)]
  congr 1
  have h : (b / 3) ^ (-γ) = b ^ (-γ) * (3 : ℝ) ^ γ := by
    rw [Real.div_rpow hb.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
      div_inv_eq_mul]
  rw [h, div_pow]
  field_simp

theorem delta_third (hb : 0 < b) :
    delta d γ ρ H (b / 3) = delta d γ ρ H b * (√((3 : ℝ) ^ γ) * √((3 : ℝ) ^ d) / 3) := by
  have h := beta_third (d := d) (γ := γ) (ρ := ρ) (H := H) hb
  have h3 : √((3 : ℝ) ^ d) * √((3 : ℝ) ^ d) = 3 ^ d := Real.mul_self_sqrt (by positivity)
  have h4 : beta d γ ρ H (b / 3) * 3 ^ d =
      beta d γ ρ H b * √((3 : ℝ) ^ γ) * √((3 : ℝ) ^ d) := by
    linear_combination √((3 : ℝ) ^ d) * h - beta d γ ρ H (b / 3) * h3
  unfold delta
  have h5 : beta d γ ρ H (b / 3) =
      beta d γ ρ H b * √((3 : ℝ) ^ γ) * √((3 : ℝ) ^ d) / 3 ^ d := by
    rw [← h4]; field_simp
  rw [h5, div_pow]
  field_simp

theorem gainVol_third (hb : 0 < b) :
    gainVol d γ ρ H (b / 3) = (3 : ℝ) ^ γ / 9 * gainVol d γ ρ H b := by
  unfold gainVol
  rw [delta_third (b := b / 3) (by positivity), div_pow b]
  have h1 : √((3 : ℝ) ^ γ) ^ 2 = 3 ^ γ := Real.sq_sqrt (by positivity)
  have h2 : √((3 : ℝ) ^ d) ^ 2 = 3 ^ d := Real.sq_sqrt (by positivity)
  simp only [mul_pow, div_pow, h1, h2]
  field_simp
  ring

/-- The increment at side `b`, in closed form. -/
theorem gainVol_le (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (hγ : γ ≤ 1) (hb : 0 < b) :
    gainVol d γ ρ H b ≤ 48 * d ^ 2 * 3 ^ d * (ρ * H * b ^ (2 - γ)) := by
  have h0 : gainVol d γ ρ H b = 16 * d ^ 2 * 3 ^ d * 3 ^ γ * (ρ * H * (b ^ 2 * b ^ (-γ))) := by
    unfold gainVol
    rw [delta_third hb]
    unfold delta beta
    have h1 : √((3 : ℝ) ^ γ) ^ 2 = 3 ^ γ := Real.sq_sqrt (by positivity)
    have h2 : √((3 : ℝ) ^ d) ^ 2 = 3 ^ d := Real.sq_sqrt (by positivity)
    have h3 : √(ρ * H * b ^ (-γ) * b ^ d) ^ 2 = ρ * H * b ^ (-γ) * b ^ d :=
      Real.sq_sqrt (by positivity)
    simp only [mul_pow, div_pow, h1, h2, h3]
    field_simp
    ring
  have h4 : b ^ 2 * b ^ (-γ) = b ^ (2 - γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_two]
  have h5 : (3 : ℝ) ^ γ ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγ
  have h6 : 0 ≤ ρ * H * b ^ (2 - γ) := by positivity
  rw [h0, h4]
  have h7 : 16 * (d : ℝ) ^ 2 * 3 ^ d * 3 ^ γ ≤ 48 * d ^ 2 * 3 ^ d := by
    calc _ ≤ 16 * (d : ℝ) ^ 2 * 3 ^ d * 3 := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right h7 h6

theorem ratio_sq (γ : ℝ) : ratio γ ^ 2 = 3 ^ γ / 3 := Real.sq_sqrt (by positivity)

theorem one_lt_three_mul_ratio (hγ : 0 ≤ γ) : 1 < 3 * ratio γ := by
  have h1 : (1 : ℝ) ≤ 3 ^ γ := Real.one_le_rpow (by norm_num) hγ
  have h2 := ratio_sq γ
  have h3 : 0 ≤ ratio γ := Real.sqrt_nonneg _
  by_contra h
  nlinarith

theorem ratio_lt_one (hγ : γ < 1) : ratio γ < 1 := by
  have h1 : (3 : ℝ) ^ γ < 3 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hγ
  have h2 := ratio_sq γ
  have h3 : 0 ≤ ratio γ := Real.sqrt_nonneg _
  by_contra h
  nlinarith

/-! ## The data -/

/-- A unit cell with (2.1) and a compatible pair `(∇u, j)` on a box `O`. -/
structure Data (d : ℕ) where
  γ : ℝ
  ρ : ℝ
  H : ℝ
  z : Fin d → ℤ
  a : CoeffSpace d
  bound : HasDescendantBound γ ρ H (unitCell z) a
  O : Box d
  nondeg : O.IsNondegenerate
  u : H1Function O.toSet
  j : Vec d → Vec d
  pair : IsCompatiblePair O.toSet (fun x => (u.grad x, j x))

variable (D : Data d)

/-- The descendants of the cell that lie in `O`. -/
structure Data.IsPiece (Q : Cube d) : Prop where
  desc : IsTriadicDescendant (unitCell D.z) Q
  subset : Q.toSet ⊆ D.O.toSet

/-- The energy of the pair on `Q`. -/
@[expose] noncomputable def Data.energy (Q : Cube d) : ℝ :=
  ∫ x in Q.toSet, pairEnergy (D.a.field x) (D.u.grad x, D.j x)

/-- The mean of `u` on `Q`. -/
@[expose] noncomputable def Data.mean (Q : Cube d) : ℝ := volumeAverage Q.toSet D.u.toFun

/-- `∫_Q |∇u|²`. -/
@[expose] noncomputable def Data.dirichlet (Q : Cube d) : ℝ :=
  ∫ x in Q.toSet, vecNormSq (D.u.grad x)

variable {D} {Q : Cube d}

theorem Data.IsPiece.side_pos (h : D.IsPiece Q) : 0 < Q.side :=
  h.desc.side_pos one_pos

theorem Data.IsPiece.third (h : D.IsPiece Q) (e : Fin d → Fin 3) : D.IsPiece (Q.third e) :=
  ⟨h.desc.third e, (third_subset h.side_pos e).trans h.subset⟩

theorem Data.IsPiece.restrict_le (h : D.IsPiece Q) :
    volume.restrict Q.toSet ≤ volume.restrict D.O.toSet := Measure.restrict_mono h.subset le_rfl

theorem Data.IsPiece.memLp_partial (h : D.IsPiece Q) (i : Fin d) :
    MemLp (fun x => D.u.grad x i) 2 (volume.restrict Q.toSet) :=
  (D.u.gradMemL2 i).mono_measure h.restrict_le

theorem Data.IsPiece.memLp_u (h : D.IsPiece Q) : MemLp D.u.toFun 2 (volume.restrict Q.toSet) :=
  D.u.memL2.mono_measure h.restrict_le

theorem Data.IsPiece.memLp_pair (h : D.IsPiece Q) :
    MemLp (fun x => (D.u.grad x, D.j x)) 2 (volume.restrict Q.toSet) :=
  memLp_prodMk (memLp_pi_iff.2 h.memLp_partial) (D.pair.flux_memL2.mono_measure h.restrict_le)

theorem Data.IsPiece.integrableOn_energy (h : D.IsPiece Q) :
    IntegrableOn (fun x => pairEnergy (D.a.field x) (D.u.grad x, D.j x)) Q.toSet :=
  integrableOn_pairBilin D.a Q h.side_pos h.memLp_pair h.memLp_pair

theorem Data.IsPiece.energy_nonneg (_h : D.IsPiece Q) : 0 ≤ D.energy Q := by
  obtain ⟨lam, Lam, hell⟩ := D.a.exists_elliptic Q
  exact integral_nonneg_of_ae (hell.2.2.mono fun x hx => pairEnergy_nonneg hx _)

theorem Data.IsPiece.integrableOn_dirichlet (h : D.IsPiece Q) :
    IntegrableOn (fun x => vecNormSq (D.u.grad x)) Q.toSet := by
  unfold vecNormSq vecDot
  exact integrable_finsetSum _ fun i _ => (h.memLp_partial i).integrable_mul (h.memLp_partial i)

theorem Data.dirichlet_nonneg (D : Data d) (Q : Cube d) : 0 ≤ D.dirichlet Q :=
  integral_nonneg fun _ => vecNormSq_nonneg _

theorem Data.IsPiece.sum_energy (h : D.IsPiece Q) :
    ∑ e, D.energy (Q.third e) = D.energy Q :=
  (setIntegral_thirds h.side_pos h.integrableOn_energy).symm

theorem Data.IsPiece.sum_dirichlet (h : D.IsPiece Q) :
    ∑ e, D.dirichlet (Q.third e) = D.dirichlet Q :=
  (setIntegral_thirds h.side_pos h.integrableOn_dirichlet).symm

theorem Data.IsPiece.volume_mul_mean (h : D.IsPiece Q) :
    Q.side ^ d * D.mean Q = ∫ x in Q.toSet, D.u.toFun x := by
  have hv : (volume Q.toSet).toReal = Q.side ^ d := volume_real_cube h.side_pos
  have := pow_pos h.side_pos d
  rw [Data.mean, volumeAverage, hv]
  field_simp

theorem Data.IsPiece.variance (h : D.IsPiece Q) (c : ℝ) :
    ∫ x in Q.toSet, (D.u.toFun x - c) ^ 2 =
      (∫ x in Q.toSet, (D.u.toFun x - D.mean Q) ^ 2) + Q.side ^ d * (D.mean Q - c) ^ 2 := by
  have hv : (volume.restrict Q.toSet).real Set.univ = Q.side ^ d := by
    rw [measureReal_restrict_apply_univ, volume_real_cube h.side_pos]
  rw [← hv]
  exact integral_sub_const_sq h.memLp_u (by rw [hv]; exact h.volume_mul_mean) c

/-! ## (3.1) on a piece -/

theorem Data.IsPiece.abs_integral_partial_le [NeZero d] (h : D.IsPiece Q) (i : Fin d) :
    |∫ x in Q.toSet, D.u.grad x i| ≤ beta d D.γ D.ρ D.H Q.side * √(D.energy Q) := by
  have hpair : IsCompatiblePair Q.toSet (fun x => (D.u.grad x, D.j x)) := by
    refine ⟨⟨H1Function.ofLib (D.u.toLib.restrict (Cube.isOpen Q) h.subset),
        Filter.EventuallyEq.rfl⟩, D.pair.flux_memL2.mono_measure h.restrict_le, fun v => ?_⟩
    have hQm : MeasurableSet Q.toSet := (Cube.isOpen Q).measurableSet
    set w := H10Function.ofLib (v.toLib.extendByZeroToOpenSuperset hQm
      D.O.isOpen_toSet h.subset) with hw
    have h1 := D.pair.flux_orthogonal w
    have h2 : ∀ x, vecDot (D.j x) (w.grad x) =
        Q.toSet.indicator (fun x => vecDot (D.j x) (v.grad x)) x := fun x => by
      have h3 : w.grad x = Q.toSet.indicator v.grad x := rfl
      rw [h3]
      by_cases hx : x ∈ Q.toSet
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, vecDot]
    simp only [h2] at h1
    rwa [setIntegral_indicator hQm, Set.inter_eq_self_of_subset_right h.subset] at h1
  obtain ⟨hint, -, hle⟩ := PairMeanBound.proof d D.γ D.ρ D.H (unitCell D.z) D.a one_pos D.bound
    Q h.desc _ hpair
  have hfst : (∫ x in Q.toSet, (D.u.grad x, D.j x)).1 = ∫ x in Q.toSet, D.u.grad x :=
    fst_integral hint
  have hi : (∫ x in Q.toSet, D.u.grad x) i = ∫ x in Q.toSet, D.u.grad x i :=
    eval_integral (fun k => (h.memLp_partial k).integrable one_le_two) i
  have hsq : (∫ x in Q.toSet, D.u.grad x i) ^ 2 ≤
      D.ρ * D.H * Q.side ^ (-D.γ) * Q.side ^ d * D.energy Q := by
    refine le_trans ?_ hle
    rw [hfst]
    refine le_add_of_le_of_nonneg ?_ (vecNormSq_nonneg _)
    rw [← hi, sq]
    exact Finset.single_le_sum (f := fun k => (∫ x in Q.toSet, D.u.grad x) k *
      (∫ x in Q.toSet, D.u.grad x) k) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h4 := Real.abs_le_sqrt hsq
  rwa [Real.sqrt_mul' _ h.energy_nonneg] at h4

/-! ## The affine weight -/

private theorem sum_sqrt_energy_le (h : D.IsPiece Q) :
    ∑ e, √(D.energy (Q.third e)) ≤ √((3 : ℝ) ^ d) * √(D.energy Q) := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun e : Fin d → Fin 3 => √(D.energy (Q.third e)))
  have h2 : ∀ e : Fin d → Fin 3, √(D.energy (Q.third e)) ^ 2 = D.energy (Q.third e) := fun e =>
    Real.sq_sqrt (h.third e).energy_nonneg
  simp only [h2, h.sum_energy, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at h1
  rw [← Real.sqrt_mul' _ h.energy_nonneg]
  exact Real.le_sqrt_of_sq_le h1

private theorem abs_weight_sub_le [NeZero d] (hγ : D.γ ≤ 1) {w : Vec d → ℝ} (hw : Continuous w)
    {i : Fin d} {σ τ : ℝ} (hσ : |σ| = 1) (hwσ : ∀ x, w x = σ * (x i - τ)) (l : ℕ) :
    ∀ Q : Cube d, D.IsPiece Q →
      |∫ x in Q.toSet, (w x - w Q.center) * D.u.grad x i| ≤
        2 * (Q.side * beta d D.γ D.ρ D.H Q.side) * √(D.energy Q) +
          Q.side / 3 ^ l * ∫ x in Q.toSet, |D.u.grad x i| := by
  have hint : ∀ R : Cube d, D.IsPiece R → ∀ c : ℝ,
      IntegrableOn (fun x => (w x - c) * D.u.grad x i) R.toSet := fun R hR c => by
    have hm : MemLp (fun x => w x - c) 2 (volume.restrict R.toSet) := by
      rw [← Cube.toBox_toSet]; exact R.toBox.memLp_of_continuous (hw.sub continuous_const)
    exact hm.integrable_mul (hR.memLp_partial i)
  have habs : ∀ R : Cube d, D.IsPiece R → IntegrableOn (fun x => |D.u.grad x i|) R.toSet :=
    fun R hR => ((hR.memLp_partial i).integrable one_le_two).abs
  have hdiff : ∀ x y : Vec d, w x - w y = σ * (x i - y i) := fun x y => by
    rw [hwσ, hwσ]; ring
  induction l with
  | zero =>
    intro Q hQ
    have hs := hQ.side_pos
    have h1 : |∫ x in Q.toSet, (w x - w Q.center) * D.u.grad x i| ≤
        ∫ x in Q.toSet, Q.side * |D.u.grad x i| := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((habs Q hQ).const_mul _) ?_
      filter_upwards [ae_restrict_mem (Cube.isOpen Q).measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, hdiff, abs_mul, hσ, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := hx i
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    rw [integral_const_mul] at h1
    rw [pow_zero, div_one]
    refine h1.trans (le_add_of_nonneg_left ?_)
    have := beta_nonneg d D.γ D.ρ D.H Q.side
    positivity
  | succ l ih =>
    intro Q hQ
    have hs := hQ.side_pos
    have hs3 : 0 < Q.side / 3 := by positivity
    set A := Q.side / 3 * beta d D.γ D.ρ D.H (Q.side / 3) with hA
    have hA0 : 0 ≤ A := mul_nonneg hs3.le (beta_nonneg _ _ _ _ _)
    have hstep : ∀ e : Fin d → Fin 3,
        |∫ x in (Q.third e).toSet, (w x - w Q.center) * D.u.grad x i| ≤
          3 * A * √(D.energy (Q.third e)) +
            Q.side / 3 ^ (l + 1) * ∫ x in (Q.third e).toSet, |D.u.grad x i| := by
      intro e
      have he := hQ.third e
      have hsplit : ∫ x in (Q.third e).toSet, (w x - w Q.center) * D.u.grad x i =
          (∫ x in (Q.third e).toSet, (w x - w (Q.third e).center) * D.u.grad x i) +
            (w (Q.third e).center - w Q.center) * ∫ x in (Q.third e).toSet, D.u.grad x i := by
        rw [← integral_const_mul, ← integral_add (hint _ he _)
          (((he.memLp_partial i).integrable one_le_two).const_mul _)]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
      have h1 := ih (Q.third e) he
      have h2 : |w (Q.third e).center - w Q.center| ≤ Q.side / 3 := by
        rw [hdiff, abs_mul, hσ, one_mul]
        have h3 : (Q.third e).center i - Q.center i =
            (((e i : ℕ) : ℝ) - 1) * (Q.side / 3) := by simp only [Cube.third]; ring
        rw [h3, abs_mul, abs_of_pos hs3]
        refine mul_le_of_le_one_left hs3.le ?_
        have h4 : ((e i : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast Nat.lt_succ_iff.1 (e i).2
        have h5 : (0 : ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
      have h6 := he.abs_integral_partial_le i
      have hside : (Q.third e).side = Q.side / 3 := rfl
      rw [hside, ← hA] at h1
      rw [hside] at h6
      have h7 : Q.side / 3 / 3 ^ l = Q.side / 3 ^ (l + 1) := by
        rw [div_div, pow_succ']
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, ← h7]
      have h8 := mul_le_mul h2 h6 (abs_nonneg _) hs3.le
      have h9 : Q.side / 3 * (beta d D.γ D.ρ D.H (Q.side / 3) * √(D.energy (Q.third e))) =
          A * √(D.energy (Q.third e)) := by rw [hA]; ring
      linarith
    have hsum : ∫ x in Q.toSet, (w x - w Q.center) * D.u.grad x i =
        ∑ e : Fin d → Fin 3, ∫ x in (Q.third e).toSet, (w x - w Q.center) * D.u.grad x i :=
      setIntegral_thirds hs (hint Q hQ _)
    have habssum : ∑ e : Fin d → Fin 3, ∫ x in (Q.third e).toSet, |D.u.grad x i| =
        ∫ x in Q.toSet, |D.u.grad x i| := (setIntegral_thirds hs (habs Q hQ)).symm
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => hstep e).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, habssum]
    refine add_le_add ?_ le_rfl
    have h1 := mul_le_mul_of_nonneg_left (sum_sqrt_energy_le hQ) (by positivity : 0 ≤ 3 * A)
    refine h1.trans ?_
    have h2 : 3 * A * (√((3 : ℝ) ^ d) * √(D.energy Q)) =
        √((3 : ℝ) ^ D.γ) * (Q.side * beta d D.γ D.ρ D.H Q.side) * √(D.energy Q) := by
      have h3 := beta_third (d := d) (γ := D.γ) (ρ := D.ρ) (H := D.H) hs
      rw [hA]
      linear_combination (Q.side * √(D.energy Q)) * h3
    have h4 : √((3 : ℝ) ^ D.γ) ≤ 2 := by
      have h5 : (3 : ℝ) ^ D.γ ≤ 3 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγ
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    rw [h2]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 ?_) (Real.sqrt_nonneg _)
    exact mul_nonneg hs.le (beta_nonneg _ _ _ _ _)

private theorem tendsto_third_pow (c M : ℝ) :
    Tendsto (fun l : ℕ => c / 3 ^ l * M) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (c * M)
  rw [mul_zero] at h
  refine h.congr fun l => ?_
  rw [div_pow, one_pow]
  ring

theorem Data.IsPiece.abs_integral_weight_le [NeZero d] (h : D.IsPiece Q) (hγ : D.γ ≤ 1)
    {w : Vec d → ℝ} (hw : Continuous w) {i : Fin d} {σ τ : ℝ} (hσ : |σ| = 1)
    (hwσ : ∀ x, w x = σ * (x i - τ))
    (hcenter : |w Q.center| ≤ Q.side) :
    |∫ x in Q.toSet, w x * D.u.grad x i| ≤
      3 * (Q.side * beta d D.γ D.ρ D.H Q.side) * √(D.energy Q) := by
  have hs := h.side_pos
  have hV : |∫ x in Q.toSet, (w x - w Q.center) * D.u.grad x i| ≤
      2 * (Q.side * beta d D.γ D.ρ D.H Q.side) * √(D.energy Q) := by
    refine ge_of_tendsto' (x := (atTop : Filter ℕ)) ?_ fun l => abs_weight_sub_le hγ hw hσ hwσ l Q h
    have := (tendsto_third_pow Q.side (∫ x in Q.toSet, |D.u.grad x i|)).const_add
      (2 * (Q.side * beta d D.γ D.ρ D.H Q.side) * √(D.energy Q))
    rwa [add_zero] at this
  have hint : IntegrableOn (fun x => (w x - w Q.center) * D.u.grad x i) Q.toSet := by
    have hm : MemLp (fun x => w x - w Q.center) 2 (volume.restrict Q.toSet) := by
      rw [← Cube.toBox_toSet]; exact Q.toBox.memLp_of_continuous (hw.sub continuous_const)
    exact hm.integrable_mul (h.memLp_partial i)
  have hsplit : ∫ x in Q.toSet, w x * D.u.grad x i =
      (∫ x in Q.toSet, (w x - w Q.center) * D.u.grad x i) +
        w Q.center * ∫ x in Q.toSet, D.u.grad x i := by
    rw [← integral_const_mul, ← integral_add hint
      (((h.memLp_partial i).integrable one_le_two).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only []; ring)
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h2 := mul_le_mul hcenter (h.abs_integral_partial_le i) (abs_nonneg _) hs.le
  rw [← abs_mul] at h2
  linear_combination hV + h2

/-! ## Neighbors and children -/

theorem abs_mean_neighbor_le [NeZero d] (hγ : D.γ ≤ 1) {Q Q' : Cube d} (h : D.IsPiece Q)
    (h' : D.IsPiece Q') {i : Fin d} (hside : Q'.side = Q.side)
    (hc : ∀ k, Q'.center k = Q.center k + if k = i then Q.side else 0) :
    |D.mean Q' - D.mean Q| ≤
      delta d D.γ D.ρ D.H Q.side * (√(D.energy Q) + √(D.energy Q')) := by
  have hs := h.side_pos
  have hpow := pow_pos hs d
  have key : ∀ (R : Cube d), D.IsPiece R → ∀ s : Bool,
      |∫ x in R.toSet, faceWeight R i s x * D.u.grad x i| ≤
        3 * (R.side * beta d D.γ D.ρ D.H R.side) * √(D.energy R) := by
    intro R hR s
    refine hR.abs_integral_weight_le hγ (continuous_faceWeight R i s) (i := i) (σ := 1)
      (τ := if s then R.toBox.lo i else R.toBox.hi i) abs_one (fun x => (one_mul _).symm)
      ?_
    have := hR.side_pos
    exact abs_faceWeight_le i s (Cube.center_mem R this)
  have h1 := neighbor_identity D.nondeg D.u hs hside hc h.subset h'.subset
  rw [← h.volume_mul_mean, ← h'.volume_mul_mean, hside, ← mul_sub] at h1
  have h2 := key Q h true
  have h3 := key Q' h' false
  rw [hside] at h3
  have h4 : |Q.side ^ d * (D.mean Q' - D.mean Q)| ≤
      3 * (Q.side * beta d D.γ D.ρ D.H Q.side) * (√(D.energy Q) + √(D.energy Q')) := by
    rw [h1, mul_add]
    exact (abs_sub _ _).trans (add_le_add h2 h3)
  rw [abs_mul, abs_of_pos hpow] at h4
  unfold delta
  rw [div_mul_eq_mul_div, le_div_iff₀ hpow, mul_comm]
  exact h4

/-- Values on a grid that jump by at most `δ` between neighbors. -/
theorem abs_grid_sub_le {n : Fin d → ℕ} (f : (Fin d → ℕ) → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j ∈ gridIdx n, ∀ i, j i + 1 < n i → |f (Function.update j i (j i + 1)) - f j| ≤ δ)
    {j j' : Fin d → ℕ} (hj : j ∈ gridIdx n) (hj' : j' ∈ gridIdx n) :
    |f j' - f j| ≤ (∑ i, ((n i : ℝ) - 1)) * δ := by
  rw [mem_gridIdx] at hj hj'
  have hline : ∀ (l : Fin d → ℕ), l ∈ gridIdx n → ∀ i a b, a ≤ b → b < n i →
      |f (Function.update l i b) - f (Function.update l i a)| ≤ ((b : ℝ) - a) * δ := by
    intro l hl i a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      intro hb
      have hb' : b < n i := Nat.lt_of_succ_lt hb
      have hmem : Function.update l i b ∈ gridIdx n := by
        refine mem_gridIdx.2 fun k => ?_
        rw [Function.update_apply]
        split_ifs with hk
        · exact hk ▸ hb'
        · exact mem_gridIdx.1 hl k
      have h1 := h _ hmem i (by rwa [Function.update_self])
      rw [Function.update_self, Function.update_idem] at h1
      have h2 := abs_sub_le (f (Function.update l i (b + 1))) (f (Function.update l i b))
        (f (Function.update l i a))
      have h3 := ih hb'
      push_cast
      linarith
  have hstep : ∀ (l : Fin d → ℕ), l ∈ gridIdx n → ∀ i b, b < n i →
      |f (Function.update l i b) - f l| ≤ ((n i : ℝ) - 1) * δ := by
    intro l hl i b hb
    have hl' := mem_gridIdx.1 hl i
    have key : ∀ a c : ℕ, a ≤ c → c < n i → ((c : ℝ) - a) * δ ≤ ((n i : ℝ) - 1) * δ := by
      intro a c _ hc
      have h1 : (c : ℝ) + 1 ≤ n i := by exact_mod_cast hc
      have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (by linarith) hδ
    have hself : Function.update l i (l i) = l := Function.update_eq_self i l
    rcases le_total (l i) b with hab | hab
    · have h1 := hline l hl i (l i) b hab hb
      rw [hself] at h1
      exact h1.trans (key _ _ hab hb)
    · have h1 := hline l hl i b (l i) hab hl'
      rw [hself, abs_sub_comm] at h1
      exact h1.trans (key _ _ hab hl')
  have hmix : ∀ S : Finset (Fin d),
      |f (fun i => if i ∈ S then j' i else j i) - f j| ≤ (∑ i ∈ S, ((n i : ℝ) - 1)) * δ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      set l := fun i => if i ∈ S then j' i else j i with hl
      have hlmem : l ∈ gridIdx n := mem_gridIdx.2 fun k => by
        simp only [hl]; split_ifs; exacts [hj' k, hj k]
      have hupd : (fun i => if i ∈ insert a S then j' i else j i) =
          Function.update l a (j' a) := by
        funext k
        rw [Function.update_apply]
        by_cases hk : k = a
        · subst hk; simp
        · simp [hl, hk]
      rw [hupd, Finset.sum_insert ha, add_mul]
      exact (abs_sub_le _ (f l) _).trans (add_le_add (hstep l hlmem a _ (hj' a)) ih)
  simpa using hmix Finset.univ

/-- The means on two cubes of a grid of pieces. -/
theorem abs_mean_grid_sub_le [NeZero d] (hγ : D.γ ≤ 1) {c : Vec d} {r M : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) {n : Fin d → ℕ} (hp : ∀ j ∈ gridIdx n, D.IsPiece (gridCube c r j))
    (hE : ∀ j ∈ gridIdx n, √(D.energy (gridCube c r j)) ≤ M)
    {j j' : Fin d → ℕ} (hj : j ∈ gridIdx n) (hj' : j' ∈ gridIdx n) :
    |D.mean (gridCube c r j') - D.mean (gridCube c r j)| ≤
      (∑ i, ((n i : ℝ) - 1)) * (delta d D.γ D.ρ D.H r * (2 * M)) := by
  have hδ := delta_nonneg (d := d) (γ := D.γ) (ρ := D.ρ) (H := D.H) hr.le
  refine abs_grid_sub_le (fun j => D.mean (gridCube c r j))
    (mul_nonneg hδ (by positivity)) (fun l hl i hi => ?_) hj hj'
  have hmem : Function.update l i (l i + 1) ∈ gridIdx n := by
    refine mem_gridIdx.2 fun k => ?_
    rw [Function.update_apply]
    split_ifs with hk
    · exact hk ▸ hi
    · exact mem_gridIdx.1 hl k
  have h := abs_mean_neighbor_le hγ (hp l hl) (hp _ hmem) (i := i) rfl (fun k => by
    change c k + r * ((Function.update l i (l i + 1) k : ℕ) + 1 / 2) =
      c k + r * ((l k : ℝ) + 1 / 2) + if k = i then r else 0
    rw [Function.update_apply]
    split_ifs with hk
    · subst hk; push_cast; ring
    · ring)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ)
  have h1 := hE l hl
  have h2 := hE _ hmem
  linarith

theorem abs_mean_third_sub_le [NeZero d] (hγ : D.γ ≤ 1) (h : D.IsPiece Q) (e : Fin d → Fin 3) :
    |D.mean (Q.third e) - D.mean Q| ≤
      4 * d * delta d D.γ D.ρ D.H (Q.side / 3) * √(D.energy Q) := by
  have hs := h.side_pos
  have hs3 : 0 < Q.side / 3 := by positivity
  set B := 4 * d * delta d D.γ D.ρ D.H (Q.side / 3) * √(D.energy Q) with hB
  have hpair : ∀ e' : Fin d → Fin 3, |D.mean (Q.third e) - D.mean (Q.third e')| ≤ B := by
    intro e'
    have hmem : ∀ e : Fin d → Fin 3, (fun i => (e i : ℕ)) ∈ gridIdx (d := d) (fun _ => 3) :=
      fun e => mem_gridIdx.2 fun i => (e i).2
    have hpiece : ∀ j ∈ gridIdx (d := d) (fun _ => 3),
        ∃ e : Fin d → Fin 3, gridCube Q.toBox.lo (Q.side / 3) j = Q.third e := fun j hj =>
      ⟨fun i => ⟨j i, mem_gridIdx.1 hj i⟩, by rw [third_eq_gridCube]⟩
    have h1 := abs_mean_grid_sub_le (D := D) hγ (c := Q.toBox.lo) (M := √(D.energy Q)) hs3
      (Real.sqrt_nonneg _) (n := fun _ => 3)
      (fun j hj => by obtain ⟨e, he⟩ := hpiece j hj; rw [he]; exact h.third e)
      (fun j hj => by
        obtain ⟨e, he⟩ := hpiece j hj
        rw [he, ← h.sum_energy]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun e => D.energy (Q.third e))
          (fun e _ => (h.third e).energy_nonneg) (Finset.mem_univ e)))
      (hmem e') (hmem e)
    rw [← third_eq_gridCube, ← third_eq_gridCube] at h1
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB]
    push_cast
    ring
  have hN : (0 : ℝ) < 3 ^ d := by positivity
  have hsum : ∑ e' : Fin d → Fin 3, D.mean (Q.third e') = 3 ^ d * D.mean Q := by
    have h1 := setIntegral_thirds hs (f := D.u.toFun) (h.memLp_u.integrable one_le_two)
    have h2 : ∀ e' : Fin d → Fin 3, (∫ x in (Q.third e').toSet, D.u.toFun x) =
        (Q.side / 3) ^ d * D.mean (Q.third e') := fun e' => (h.third e').volume_mul_mean.symm
    rw [← h.volume_mul_mean, Finset.sum_congr rfl fun e' _ => h2 e', ← Finset.mul_sum,
      div_pow] at h1
    have h3 := pow_pos hs d
    field_simp at h1
    linear_combination -h1
  have h1 : ∑ e' : Fin d → Fin 3, (D.mean (Q.third e) - D.mean (Q.third e')) =
      3 ^ d * (D.mean (Q.third e) - D.mean Q) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, hsum]
    push_cast
    ring
  have h2 : |3 ^ d * (D.mean (Q.third e) - D.mean Q)| ≤ 3 ^ d * B := by
    rw [← h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e' _ => hpair e').trans
      (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [abs_mul, abs_of_pos hN] at h2
  exact le_of_mul_le_mul_left h2 hN

theorem sq_mean_third_sub_le [NeZero d] (hγ : D.γ ≤ 1) (h : D.IsPiece Q) (e : Fin d → Fin 3) :
    (D.mean (Q.third e) - D.mean Q) ^ 2 ≤
      (4 * d * delta d D.γ D.ρ D.H (Q.side / 3)) ^ 2 * D.energy Q := by
  have h1 := abs_mean_third_sub_le hγ h e
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rwa [sq_abs, mul_pow _ (√(D.energy Q)), Real.sq_sqrt h.energy_nonneg] at h2

/-! ## The volume -/

private theorem volume_induction [NeZero d] (hγ : D.γ ≤ 1) (M : ℕ) :
    ∀ Q : Cube d, D.IsPiece Q → ∫ x in Q.toSet, (D.u.toFun x - D.mean Q) ^ 2 ≤
      2 * gainVol d D.γ D.ρ D.H Q.side * D.energy Q +
        poincareConst d * (Q.side / 3 ^ M) ^ 2 * D.dirichlet Q := by
  induction M with
  | zero =>
    intro Q hQ
    have hs := hQ.side_pos
    have h := cube_poincare hs (H1Function.ofLib (D.u.toLib.restrict (Cube.isOpen Q) hQ.subset))
    rw [pow_zero, div_one]
    refine h.trans (le_add_of_nonneg_left ?_)
    exact mul_nonneg (mul_nonneg zero_le_two (gainVol_nonneg hs.le)) hQ.energy_nonneg
  | succ M ih =>
    intro Q hQ
    have hs := hQ.side_pos
    have hs3 : 0 < Q.side / 3 := by positivity
    set G := gainVol d D.γ D.ρ D.H Q.side with hG
    have hG0 : 0 ≤ G := gainVol_nonneg hs.le
    set J := (4 * d * delta d D.γ D.ρ D.H (Q.side / 3)) ^ 2 with hJ
    have hGJ : G = Q.side ^ d * J := rfl
    have hstep : ∀ e : Fin d → Fin 3,
        ∫ x in (Q.third e).toSet, (D.u.toFun x - D.mean Q) ^ 2 ≤
          2 * gainVol d D.γ D.ρ D.H (Q.side / 3) * D.energy (Q.third e) +
            poincareConst d * (Q.side / 3 ^ (M + 1)) ^ 2 * D.dirichlet (Q.third e) +
              (Q.side / 3) ^ d * (J * D.energy Q) := by
      intro e
      have he := hQ.third e
      have h1 := ih _ he
      have hside : (Q.third e).side = Q.side / 3 := rfl
      have h7 : Q.side / 3 / 3 ^ M = Q.side / 3 ^ (M + 1) := by rw [div_div, pow_succ']
      rw [hside, h7] at h1
      rw [he.variance (D.mean Q), hside]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left (sq_mean_third_sub_le hγ hQ e)
        (pow_nonneg hs3.le _))
    have hint : IntegrableOn (fun x => (D.u.toFun x - D.mean Q) ^ 2) Q.toSet :=
      (hQ.memLp_u.sub (memLp_const _)).integrable_sq
    rw [setIntegral_thirds hs hint]
    refine (Finset.sum_le_sum fun e _ => hstep e).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hQ.sum_energy, hQ.sum_dirichlet, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ((3 ^ d : ℕ) : ℝ) * ((Q.side / 3) ^ d * (J * D.energy Q)) = G * D.energy Q := by
      rw [hGJ, div_pow]
      push_cast
      field_simp
    have h4 : gainVol d D.γ D.ρ D.H (Q.side / 3) ≤ G / 3 := by
      rw [gainVol_third hs]
      have h5 : (3 : ℝ) ^ D.γ ≤ 3 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hγ
      have := mul_le_mul_of_nonneg_right h5 hG0
      rw [← hG]
      linarith
    have h6 := mul_le_mul_of_nonneg_right h4 hQ.energy_nonneg
    have h7 := mul_nonneg hG0 hQ.energy_nonneg
    rw [h3]
    linarith

/-- The volume part of (3.2) on one piece. -/
theorem Data.IsPiece.integral_sq_sub_mean_le [NeZero d] (h : D.IsPiece Q) (hγ : D.γ ≤ 1) :
    ∫ x in Q.toSet, (D.u.toFun x - D.mean Q) ^ 2 ≤
      2 * gainVol d D.γ D.ρ D.H Q.side * D.energy Q := by
  refine ge_of_tendsto' (x := (atTop : Filter ℕ)) ?_ fun M => volume_induction hγ M Q h
  have h1 := (tendsto_third_pow Q.side 1).pow 2
  simp only [mul_one] at h1
  have h2 := ((h1.const_mul (poincareConst d)).mul_const (D.dirichlet Q)).const_add
    (2 * gainVol d D.γ D.ρ D.H Q.side * D.energy Q)
  simpa using h2

/-! ## A face -/

private theorem add_sq_le_of_ratio {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x y : ℝ) :
    (x + y) ^ 2 ≤ q⁻¹ * x ^ 2 + (1 - q)⁻¹ * y ^ 2 := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : q⁻¹ * x ^ 2 + (1 - q)⁻¹ * y ^ 2 - (x + y) ^ 2 =
      ((1 - q) * x - q * y) ^ 2 / (q * (1 - q)) := by
    field_simp
    ring
  have h3 : 0 ≤ ((1 - q) * x - q * y) ^ 2 / (q * (1 - q)) :=
    div_nonneg (sq_nonneg _) (mul_pos hq0 h1).le
  linarith

private theorem face_induction [NeZero d] (hT : TraceExists.Stmt) (hγ0 : 0 ≤ D.γ)
    (hγ1 : D.γ < 1) {g : Vec d → ℝ} (hg : IsTrace D.O D.u g) {i : Fin d} {s : Bool} (M : ℕ) :
    ∀ Q : Cube d, D.IsPiece Q → boxFace Q.toBox i s ≤ D.O.surface →
      ∫ x, (g x - D.mean Q) ^ 2 ∂boxFace Q.toBox i s ≤
        ((1 - ratio D.γ) ^ 2)⁻¹ * (gainVol d D.γ D.ρ D.H Q.side / Q.side) * D.energy Q +
          (2 * poincareConst d + 1) * Q.side * (1 / (3 * ratio D.γ)) ^ M * D.dirichlet Q := by
  have hq1 := ratio_lt_one hγ1
  have hq3 := one_lt_three_mul_ratio hγ0
  have hq0 : 0 < ratio D.γ := by linarith
  have hq1' : 0 < 1 - ratio D.γ := by linarith
  induction M with
  | zero =>
    intro Q hQ hface
    have hs := hQ.side_pos
    have h := trace_poincare hT D.nondeg hg hs hQ.subset hface
    rw [pow_zero, mul_one]
    refine h.trans (le_add_of_nonneg_left ?_)
    have h1 := gainVol_nonneg (d := d) (γ := D.γ) (ρ := D.ρ) (H := D.H) hs.le
    have h2 := hQ.energy_nonneg
    positivity
  | succ M ih =>
    intro Q hQ hface
    have hs := hQ.side_pos
    have hs3 : 0 < Q.side / 3 := by positivity
    set q := ratio D.γ with hq
    set C := (2 * poincareConst d + 1) with hC
    have hC0 : 0 ≤ C := by have := poincareConst_nonneg d; positivity
    set G := gainVol d D.γ D.ρ D.H Q.side / Q.side with hG
    have hG0 : 0 ≤ G := div_nonneg (gainVol_nonneg hs.le) hs.le
    set J := (4 * d * delta d D.γ D.ρ D.H (Q.side / 3)) ^ 2 with hJ
    have hJ0 : 0 ≤ J := sq_nonneg _
    set K := ((1 - q) ^ 2)⁻¹ with hK
    have hK0 : 0 ≤ K := by positivity
    have hG3 : gainVol d D.γ D.ρ D.H (Q.side / 3) / (Q.side / 3) = q ^ 2 * G := by
      rw [gainVol_third hs, hq, ratio_sq, hG]
      field_simp
      ring
    have hmem : ∀ (R : Cube d), boxFace R.toBox i s ≤ D.O.surface → ∀ c : ℝ,
        MemLp (fun x => g x - c) 2 (boxFace R.toBox i s) := fun R hR c =>
      (hg.memL2.mono_measure hR).sub (memLp_const c)
    have hsub : ∀ e ∈ faceThirds i s, boxFace (Q.third e).toBox i s ≤ D.O.surface :=
      fun e he => (boxFace_third_le hs he).trans hface
    have hstep : ∀ e ∈ faceThirds i s,
        ∫ x, (g x - D.mean Q) ^ 2 ∂boxFace (Q.third e).toBox i s ≤
          q⁻¹ * (K * (q ^ 2 * G) * D.energy (Q.third e) +
              C * (Q.side / 3) * (1 / (3 * q)) ^ M * D.dirichlet (Q.third e)) +
            (1 - q)⁻¹ * ((boxFace (Q.third e).toBox i s).real Set.univ * (J * D.energy Q)) := by
      intro e he
      have hp := hQ.third e
      have h1 := ih _ hp (hsub e he)
      have hside : (Q.third e).side = Q.side / 3 := rfl
      rw [hside, hG3] at h1
      set m := D.mean (Q.third e) with hm
      have h2 : ∫ x, (g x - D.mean Q) ^ 2 ∂boxFace (Q.third e).toBox i s ≤
          ∫ x, (q⁻¹ * (g x - m) ^ 2 + (1 - q)⁻¹ * (m - D.mean Q) ^ 2)
            ∂boxFace (Q.third e).toBox i s := by
        refine integral_mono (hmem _ (hsub e he) _).integrable_sq
          (((hmem _ (hsub e he) m).integrable_sq.const_mul _).add (integrable_const _))
          fun x => ?_
        have := add_sq_le_of_ratio hq0 hq1 (g x - m) (m - D.mean Q)
        rwa [sub_add_sub_cancel] at this
      rw [integral_add ((hmem _ (hsub e he) m).integrable_sq.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul] at h2
      refine h2.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hq0.le)) ?_)
      have h3 := sq_mean_third_sub_le hγ1.le hQ e
      rw [← hm, ← hJ] at h3
      have h4 := mul_le_mul_of_nonneg_left h3
        (measureReal_nonneg (μ := boxFace (Q.third e).toBox i s) (s := Set.univ))
      have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hq1'.le)
      linear_combination h5
    have harea : ∑ e ∈ faceThirds i s, (boxFace (Q.third e).toBox i s).real Set.univ =
        Q.side ^ (d - 1) := by
      have h := integral_boxFace_thirds hs i s (f := fun _ => (1 : ℝ)) (integrable_const _)
      simp only [integral_const, smul_eq_mul, mul_one] at h
      rw [← h, boxFace_real_univ Q hs.le]
    have hsumle : ∀ f : (Fin d → Fin 3) → ℝ, (∀ e, 0 ≤ f e) →
        ∑ e ∈ faceThirds i s, f e ≤ ∑ e, f e := fun f hf =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hf e
    have hE := hsumle _ fun e => (hQ.third e).energy_nonneg
    rw [hQ.sum_energy] at hE
    have hD := hsumle _ fun e => D.dirichlet_nonneg (Q.third e)
    rw [hQ.sum_dirichlet] at hD
    have hgJ : Q.side ^ (d - 1) * J = G := by
      have hd : Q.side ^ (d - 1) * Q.side = Q.side ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))]
      rw [hG, eq_div_iff hs.ne']
      change _ = Q.side ^ d * J
      rw [← hd]; ring
    rw [integral_boxFace_thirds hs i s (hmem Q hface _).integrable_sq]
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, harea]
    have h1 : q⁻¹ * (K * (q ^ 2 * G) * ∑ e ∈ faceThirds i s, D.energy (Q.third e)) ≤
        K * q * G * D.energy Q := by
      have h2 := mul_le_mul_of_nonneg_left hE (show 0 ≤ q⁻¹ * (K * (q ^ 2 * G)) by positivity)
      have h3 : q⁻¹ * (K * (q ^ 2 * G)) = K * q * G := by field_simp
      rw [h3] at h2
      rwa [← mul_assoc, h3]
    have h4 : q⁻¹ * (C * (Q.side / 3) * (1 / (3 * q)) ^ M *
          ∑ e ∈ faceThirds i s, D.dirichlet (Q.third e)) ≤
        C * Q.side * (1 / (3 * q)) ^ (M + 1) * D.dirichlet Q := by
      have h5 := mul_le_mul_of_nonneg_left hD
        (show 0 ≤ q⁻¹ * (C * (Q.side / 3) * (1 / (3 * q)) ^ M) by positivity)
      have h6 : q⁻¹ * (C * (Q.side / 3) * (1 / (3 * q)) ^ M) =
          C * Q.side * (1 / (3 * q)) ^ (M + 1) := by
        rw [pow_succ]; field_simp
      rw [h6] at h5
      rwa [← mul_assoc, h6]
    have h7 : K * q * G * D.energy Q + (1 - q)⁻¹ * (Q.side ^ (d - 1) * (J * D.energy Q)) =
        K * G * D.energy Q := by
      rw [← mul_assoc (Q.side ^ (d - 1)), hgJ, hK]
      field_simp
      ring
    rw [mul_add q⁻¹]
    linarith

/-- The face part of (3.2) on one piece. -/
theorem Data.IsPiece.integral_face_sq_sub_mean_le [NeZero d] (h : D.IsPiece Q)
    (hT : TraceExists.Stmt) (hγ0 : 0 ≤ D.γ) (hγ1 : D.γ < 1) {g : Vec d → ℝ}
    (hg : IsTrace D.O D.u g) {i : Fin d} {s : Bool} (hface : boxFace Q.toBox i s ≤ D.O.surface) :
    ∫ x, (g x - D.mean Q) ^ 2 ∂boxFace Q.toBox i s ≤
      ((1 - ratio D.γ) ^ 2)⁻¹ * (gainVol d D.γ D.ρ D.H Q.side / Q.side) * D.energy Q := by
  refine ge_of_tendsto' (x := (atTop : Filter ℕ)) ?_ fun M =>
    face_induction hT hγ0 hγ1 hg M Q h hface
  have hq3 := one_lt_three_mul_ratio hγ0
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / (3 * ratio D.γ))
    (div_nonneg zero_le_one (by linarith)) ((div_lt_one (by linarith)).2 hq3)
  have h2 := ((h1.const_mul ((2 * poincareConst d + 1) * Q.side)).mul_const
    (D.dirichlet Q)).const_add
    (((1 - ratio D.γ) ^ 2)⁻¹ * (gainVol d D.γ D.ρ D.H Q.side / Q.side) * D.energy Q)
  simpa using h2

end BoxPoincare

end HDHC
