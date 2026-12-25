import HDHCPlane.Statements.Kernel.Growth
import HDHCPlane.Proofs.Kernel.Growth.Basic
import HDHCPlane.Proofs.Cube.PoincareCube
import HDHCPlane.Proofs.Cube.Caccioppoli.Translate
import HDHCPlane.Defs.Kernel

/-!
# Lemma `l:growth`: proof of `Growth.Stmt`

Poincaré's inequality on the good squares `n + Q_{3^i}` and a telescoping sum. The file also gives
`HasGrowth` for the correctors and stream functions.
-/

open MeasureTheory

namespace HDHC.Plane

namespace P8

/-- `|s e|² ≤ Λ² |e|²` for the homogenized matrix. -/
theorem vecNormSq_matVecMul_le_of_isHomMatrix {Λ : ℝ} {s : Mat 2} (h : IsHomMatrix Λ s)
    (e : Vec 2) : vecNormSq (matVecMul s e) ≤ Λ ^ 2 * vecNormSq e := by
  have hΛ : 0 < Λ := one_pos.trans_le h.one_le
  have h01 : s 1 0 = s 0 1 := by
    have := congrFun (congrFun h.isSymm 0) 1
    simpa using this
  have hpos : ∀ x : Vec 2, 0 ≤ vecDot x (matVecMul s x) := fun x =>
    (mul_nonneg (inv_nonneg.2 hΛ.le) (vecNormSq_nonneg x)).trans (h.ge x)
  set z := matVecMul s e with hz
  set A := vecDot z (matVecMul s z) with hA
  set B := vecNormSq z with hB
  set C := vecDot e (matVecMul s e) with hC
  have hB0 : 0 ≤ B := vecNormSq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A * (t * t) + 2 * B * t + C := by
    intro t
    have := hpos (e + t • z)
    have e1 : vecDot (e + t • z) (matVecMul s (e + t • z)) = A * (t * t) + 2 * B * t + C := by
      simp only [hA, hB, hC, hz, vecNormSq, vecDot, matVecMul, Fin.sum_univ_two, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, h01]
      ring
    linarith [e1]
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  have hA' : A ≤ Λ * B := h.le z
  have hC' : C ≤ Λ * vecNormSq e := h.le e
  have hC0 : 0 ≤ C := hpos e
  have h1 : B * B ≤ (Λ ^ 2 * vecNormSq e) * B := by
    have h2 : A * C ≤ (Λ * B) * (Λ * vecNormSq e) :=
      mul_le_mul hA' hC' hC0 (mul_nonneg hΛ.le hB0)
    nlinarith
  rcases hB0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
  · exact le_of_mul_le_mul_right h1 h0

private theorem latticeCube_toSet_subset (n : Fin 2 → ℤ) {i j : ℕ} (hij : i ≤ j) :
    (latticeCube n i).toSet ⊆ (latticeCube n j).toSet := by
  intro x hx k
  obtain ⟨h1, h2⟩ := hx k
  have h3 : (3 : ℝ) ^ (i : ℤ) ≤ 3 ^ (j : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hij)
  simp only [latticeCube] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

private theorem latticeCube_side (n : Fin 2 → ℤ) (i : ℕ) : (latticeCube n i).side = 3 ^ i := by
  simp [latticeCube]

private theorem volume_latticeCube (n : Fin 2 → ℤ) (i : ℕ) :
    (volume (latticeCube n i).toSet).toReal = 9 ^ i := by
  rw [Cube.volume_toSet, latticeCube_side, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The telescoping sum over the squares `n + Q_{3^i}`, `i ≥ i₀`. -/
private theorem integral_sq_sub_le_of_oscNorm (n : Fin 2 → ℤ) {f : Vec 2 → ℝ} {K : ℝ}
    (hK : 0 ≤ K) {i₀ : ℕ}
    (hf : ∀ i, i₀ ≤ i → MemLp f 2 (volume.restrict (latticeCube n i).toSet))
    (hosc : ∀ i, i₀ ≤ i → oscNorm (latticeCube n i).toSet f ≤ K * 3 ^ i) (i : ℕ) (hi : i₀ ≤ i) :
    ∫ x in (latticeCube n i).toSet,
        (f x - volumeAverage (latticeCube n i₀).toSet f) ^ 2 ≤ 43 * K ^ 2 * 81 ^ i := by
  set a : ℕ → ℝ := fun i => volumeAverage (latticeCube n i).toSet f with ha
  have hfin : ∀ j, IsFiniteMeasure (volume.restrict (latticeCube n j).toSet) := fun j =>
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Cube.volume_ne_top _).lt_top⟩
  have hsq : ∀ j, i₀ ≤ j → ∀ c : ℝ,
      Integrable (fun x => (f x - c) ^ 2) (volume.restrict (latticeCube n j).toSet) := by
    intro j hj c
    have := hfin j
    exact ((hf j hj).sub (memLp_const c)).integrable_sq
  have hosc' : ∀ j, i₀ ≤ j →
      ∫ x in (latticeCube n j).toSet, (f x - a j) ^ 2 ≤ 9 ^ j * (K * 3 ^ j) ^ 2 := by
    intro j hj
    have h1 := hosc j hj
    have h2 : oscNorm (latticeCube n j).toSet f ^ 2 =
        (9 ^ j)⁻¹ * ∫ x in (latticeCube n j).toSet, (f x - a j) ^ 2 := by
      have h3 : volumeAverage (latticeCube n j).toSet (fun x => (f x - a j) ^ 2) =
          (9 ^ j)⁻¹ * ∫ x in (latticeCube n j).toSet, (f x - a j) ^ 2 := by
        rw [volumeAverage, volume_latticeCube]
      rw [oscNorm, l2Norm, Real.sq_sqrt, ← h3]
      rw [h3]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
    have h4 := pow_le_pow_left₀ (show 0 ≤ oscNorm (latticeCube n j).toSet f from
      Real.sqrt_nonneg _) h1 2
    rw [h2] at h4
    exact (inv_mul_le_iff₀ (by positivity)).1 h4
  -- consecutive averages
  have hstep : ∀ j, i₀ ≤ j → |a j - a (j + 1)| ≤ 3 * (K * 3 ^ (j + 1)) := by
    intro j hj
    have := hfin j
    have hsub := latticeCube_toSet_subset n (Nat.le_succ j)
    have hfj := hf j hj
    have hj1 : i₀ ≤ j + 1 := hj.trans (Nat.le_succ j)
    have h1 : ∫ x in (latticeCube n j).toSet, (f x - a (j + 1)) ^ 2 ≤
        9 ^ (j + 1) * (K * 3 ^ (j + 1)) ^ 2 :=
      (setIntegral_mono_set (hsq _ hj1 _) (ae_of_all _ fun _ => sq_nonneg _)
        hsub.eventuallyLE).trans (hosc' _ hj1)
    have h2 := P2.integralAverage_sq_sub_le (U := (latticeCube n j).toSet) (Cube.volume_ne_top _)
      hfj (a (j + 1))
    have h3 : (a j - a (j + 1)) ^ 2 ≤ (3 * (K * 3 ^ (j + 1))) ^ 2 := by
      have hV : (0 : ℝ) < 9 ^ j := by positivity
      -- the variance identity
      have hint : Integrable f (volume.restrict (latticeCube n j).toSet) :=
        hfj.integrable one_le_two
      have h4 : ∫ x in (latticeCube n j).toSet, (f x - a (j + 1)) ^ 2 =
          (∫ x in (latticeCube n j).toSet, (f x - a j) ^ 2) + 9 ^ j * (a j - a (j + 1)) ^ 2 := by
        have h5 : ∫ x in (latticeCube n j).toSet, (f x - a j) = 0 := by
          rw [integral_sub hint (integrable_const _), setIntegral_const, measureReal_def,
            volume_latticeCube, smul_eq_mul, ha]
          simp only [volumeAverage, volume_latticeCube]
          rw [mul_inv_cancel_left₀ hV.ne', sub_self]
        have i1 := hsq j hj (a j)
        have i2 : Integrable (fun x => 2 * (a j - a (j + 1)) * (f x - a j))
            (volume.restrict (latticeCube n j).toSet) :=
          (hint.sub (integrable_const _)).const_mul _
        have e : (fun x => (f x - a (j + 1)) ^ 2) = fun x =>
            (f x - a j) ^ 2 + 2 * (a j - a (j + 1)) * (f x - a j) + (a j - a (j + 1)) ^ 2 := by
          funext x
          ring
        have i12 : Integrable (fun x => (f x - a j) ^ 2 + 2 * (a j - a (j + 1)) * (f x - a j))
            (volume.restrict (latticeCube n j).toSet) := i1.add i2
        have s1 := integral_add i12 (integrable_const (μ := volume.restrict (latticeCube n j).toSet)
          ((a j - a (j + 1)) ^ 2))
        have s2 := integral_add i1 i2
        rw [e, s1, s2, integral_const_mul, h5, mul_zero, add_zero, setIntegral_const,
          measureReal_def, volume_latticeCube, smul_eq_mul]
      have h6 : 0 ≤ ∫ x in (latticeCube n j).toSet, (f x - a j) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have h7 : 9 ^ j * (a j - a (j + 1)) ^ 2 ≤ 9 ^ j * (3 * (K * 3 ^ (j + 1))) ^ 2 := by
        have e : 9 ^ (j + 1) * (K * 3 ^ (j + 1)) ^ 2 =
            9 ^ j * (3 * (K * 3 ^ (j + 1))) ^ 2 := by
          rw [pow_succ (9 : ℝ)]
          ring
        linarith
      exact le_of_mul_le_mul_left h7 hV
    exact abs_le_of_sq_le_sq h3 (by positivity)
  have htel : ∀ j, i₀ ≤ j → |a j - a i₀| ≤ 9 / 2 * (K * 3 ^ j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      rw [sub_self, abs_zero]
      positivity
    | succ j hj ih =>
      have h1 := hstep j hj
      rw [abs_sub_comm] at h1
      have h2 := abs_sub_le (a (j + 1)) (a j) (a i₀)
      have e : 9 / 2 * (K * 3 ^ (j + 1)) = 3 * (K * 3 ^ (j + 1)) + 9 / 2 * (K * 3 ^ j) := by
        rw [pow_succ]
        ring
      linarith
  -- conclusion
  have := hfin i
  change ∫ x in (latticeCube n i).toSet, (f x - a i₀) ^ 2 ≤ _
  have h1 : ∫ x in (latticeCube n i).toSet, (f x - a i₀) ^ 2 ≤
      ∫ x in (latticeCube n i).toSet, (2 * (f x - a i) ^ 2 + 2 * (a i - a i₀) ^ 2) := by
    refine integral_mono (hsq i hi _) (((hsq i hi _).const_mul 2).add (integrable_const _))
      fun x => ?_
    change (f x - a i₀) ^ 2 ≤ 2 * (f x - a i) ^ 2 + 2 * (a i - a i₀) ^ 2
    nlinarith [sq_nonneg (f x - a i - (a i - a i₀))]
  rw [integral_add ((hsq i hi _).const_mul 2) (integrable_const _), integral_const_mul,
    setIntegral_const, measureReal_def, volume_latticeCube, smul_eq_mul] at h1
  have h2 := hosc' i hi
  have h3 : (a i - a i₀) ^ 2 ≤ (9 / 2 * (K * 3 ^ i)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (htel i hi) 2
  have h81 : (81 : ℝ) ^ i = 9 ^ i * (3 ^ i) ^ 2 := by
    rw [← pow_mul, mul_comm i 2, pow_mul, ← mul_pow]
    norm_num
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 9 ^ i by positivity)
  have h5 : 0 ≤ K ^ 2 * 81 ^ i := by positivity
  rw [h81] at h5 ⊢
  nlinarith

/-- Poincaré's inequality for `f` whose difference with `f + b · x` is affine. -/
private theorem oscNorm_sub_linear_le (n : Fin 2 → ℤ) (i : ℕ) (b : Vec 2) {F : Vec 2 → ℝ}
    (hF : MemLp F 2 (volume.restrict (latticeCube n i).toSet)) :
    oscNorm (latticeCube n i).toSet (fun x => F x - vecDot b x) ≤
      oscNorm (latticeCube n i).toSet F + vecLen b * 3 ^ i := by
  set Q := latticeCube n i with hQ
  have : IsFiniteMeasure (volume.restrict Q.toSet) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Cube.volume_ne_top _).lt_top⟩
  set c := volumeAverage Q.toSet F with hc
  set f : Vec 2 → ℝ := fun x => F x - vecDot b x with hf
  have hlin : MemLp (fun x => vecDot b x) 2 (volume.restrict Q.toSet) :=
    (H1Function.linear Q b).memL2
  have hfm : MemLp f 2 (volume.restrict Q.toSet) := hF.sub hlin
  set c' := c - vecDot b (intVec n) with hc'
  have h1 := P2.integralAverage_sq_sub_le (U := Q.toSet) (Cube.volume_ne_top _) hfm c'
  -- the two parts
  set u : Vec 2 → ℝ := fun x => F x - c with hu
  set v : Vec 2 → ℝ := fun x => vecDot b x - vecDot b (intVec n) with hv
  have hum : MemLp u 2 (volume.restrict Q.toSet) := hF.sub (memLp_const _)
  have hvm : MemLp v 2 (volume.restrict Q.toSet) := hlin.sub (memLp_const _)
  have hvb : ∀ x ∈ Q.toSet, |v x| ≤ vecLen b * 3 ^ i := by
    intro x hx
    have hx' : ∀ k, |x k - intVec n k| ≤ 3 ^ i / 2 := by
      intro k
      obtain ⟨h2, h3⟩ := hx k
      simp only [hQ, latticeCube, zpow_natCast] at h2 h3
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have e : v x = b 0 * (x 0 - intVec n 0) + b 1 * (x 1 - intVec n 1) := by
      simp only [hv, vecDot, Fin.sum_univ_two]
      ring
    have h4 : |v x| ≤ (|b 0| + |b 1|) * (3 ^ i / 2) := by
      rw [e, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx' 0) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx' 1) (abs_nonneg _)
    have h5 : |b 0| + |b 1| ≤ 2 * vecLen b := by
      have h6 : ∀ k, |b k| ≤ vecLen b := by
        intro k
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs, vecNormSq, vecDot, Fin.sum_univ_two, sq]
        fin_cases k
        · exact le_add_of_nonneg_right (mul_self_nonneg _)
        · exact le_add_of_nonneg_left (mul_self_nonneg _)
      linarith [h6 0, h6 1]
    refine h4.trans (le_trans (mul_le_mul_of_nonneg_right h5 (by positivity)) (le_of_eq (by ring)))
  have hav : ∀ (w : Vec 2 → ℝ), l2Norm Q.toSet w =
      √((9 ^ i)⁻¹) * √(∫ x in Q.toSet, w x ^ 2) := by
    intro w
    rw [l2Norm, volumeAverage, hQ, volume_latticeCube, Real.sqrt_mul (by positivity)]
  have hmink : √(∫ x in Q.toSet, (u x - v x) ^ 2) ≤
      √(∫ x in Q.toSet, u x ^ 2) + √(∫ x in Q.toSet, v x ^ 2) := by
    have key : ∀ {w : Vec 2 → ℝ} (hw : MemLp w 2 (volume.restrict Q.toSet)),
        √(∫ x in Q.toSet, w x ^ 2) = ‖hw.toLp w‖ := by
      intro w hw
      rw [Real.sqrt_eq_iff_mul_self_eq (integral_nonneg fun _ => sq_nonneg _) (norm_nonneg _),
        ← sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp] with x hx
      rw [hx, sq]
      rfl
    have h7 : MemLp (fun x => u x - v x) 2 (volume.restrict Q.toSet) := hum.sub hvm
    rw [key h7, key hum, key hvm]
    exact norm_sub_le (hum.toLp u) (hvm.toLp v)
  have hv2 : l2Norm Q.toSet v ≤ vecLen b * 3 ^ i := by
    have hvol : (volume Q.toSet).toReal = 9 ^ i := volume_latticeCube n i
    refine (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (by positivity))).2 ?_
    rw [volumeAverage, hvol, inv_mul_le_iff₀ (by positivity)]
    have h8 : ∫ x in Q.toSet, v x ^ 2 ≤ ∫ _ in Q.toSet, (vecLen b * 3 ^ i) ^ 2 := by
      refine setIntegral_mono_on hvm.integrable_sq (integrable_const _) Q.measurableSet
        fun x hx => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hvb x hx) 2
    rwa [setIntegral_const, measureReal_def, hvol, smul_eq_mul] at h8
  calc oscNorm Q.toSet f ≤ l2Norm Q.toSet fun x => f x - c' := Real.sqrt_le_sqrt h1
    _ = l2Norm Q.toSet fun x => u x - v x := by
      congr 1
      funext x
      simp only [hf, hc', hu, hv]
      ring
    _ ≤ l2Norm Q.toSet u + l2Norm Q.toSet v := by
      rw [hav, hav, hav, ← mul_add]
      exact mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
    _ ≤ oscNorm Q.toSet F + vecLen b * 3 ^ i := add_le_add le_rfl hv2

end P8

open P8 in
/-- S16, `l:growth`. -/
theorem Growth.proof : Growth.Stmt := by
  intro c hc
  obtain ⟨CP, hCP1, hCP⟩ := PoincareCube.proof c.γ hc.γ_nonneg hc.γ_lt_one
  set D : ℝ := 4 * CP * c.C + 1 with hD
  have hC0 : 0 ≤ c.C := zero_le_one.trans hc.one_le_C
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 * c.m + 8, max 1 (86 * 24 ^ 4 * D ^ 2), le_max_left _ _, ?_⟩
  intro Λ sbar a φ σ X H h y e
  set n := nearest 1 y with hn
  set q := shape sbar with hq
  have hsh : IsShape q Λ := h.isHomMatrix.isShape
  have hΛ1 : 1 ≤ Λ := h.isHomMatrix.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hX1 : 1 ≤ X n := h.one_le_X n
  -- the first square
  have hex : ∃ i : ℕ, X n ≤ 3 ^ i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (X n) (by norm_num : (1 : ℝ) < 3)
    exact ⟨i, hi.le⟩
  classical
  set i₀ := Nat.find hex with hi₀
  have hXi : ∀ i, i₀ ≤ i → X n ≤ 3 ^ i := fun i hi =>
    (Nat.find_spec hex).trans (pow_le_pow_right₀ (by norm_num) hi)
  set K : ℝ := D * Λ ^ (c.m + 2) * vecLen e with hK
  have hlen : 0 ≤ vecLen e := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by positivity
  -- the squares
  have hnear : ∀ k, |y k - intVec n k| ≤ 1 / 2 := by
    intro k
    have e1 : intVec n k = (⌊y k + 1 / 2⌋ : ℝ) := by
      simp [hn, nearest, intVec]
    have h1 := Int.floor_le (y k + 1 / 2)
    have h2 := Int.lt_floor_add_one (y k + 1 / 2)
    rw [e1, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hbd : ∀ i, Bornology.IsBounded (latticeCube n i).toSet := fun i => Cube.isBounded _
  set e' : Vec 2 := matVecMul sbar e with he'
  set b : Vec 2 := ![e' 1, -e' 0] with hb
  have hw : IsH1Loc Set.univ (fun x => vecDot e x + φ.valAt e x)
      (fun x => e + φ.gradAt e x) := by
    have := isH1Loc_add (isH1Loc_linear e) (isH1Loc_valAt h.isH1Loc e) 1 1
    simpa only [one_mul, one_smul] using this
  have hs : IsH1Loc Set.univ (fun x => vecDot b x + σ.valAt e x) (fun x => b + σ.gradAt e x) := by
    have := isH1Loc_add (isH1Loc_linear b) (isH1Loc_valAt h.stream_isH1Loc e) 1 1
    simpa only [one_mul, one_smul] using this
  have hlenb : vecLen b ≤ Λ * vecLen e := by
    have h1 : vecNormSq b = vecNormSq e' := by
      simp only [hb, vecNormSq, vecDot, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    rw [vecLen, vecLen, h1, ← Real.sqrt_sq hΛ, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (vecNormSq_matVecMul_le_of_isHomMatrix h.isHomMatrix e)
  have hosc : ∀ i, i₀ ≤ i →
      oscNorm (latticeCube n i).toSet (φ.valAt e) ≤ K * 3 ^ i ∧
      oscNorm (latticeCube n i).toSet (σ.valAt e) ≤ K * 3 ^ i := by
    intro i hi
    set Q := latticeCube n i with hQ
    have hgood : IsGood c.γ Λ Q a := h.cube_good n i (by rw [zpow_natCast]; exact hXi i hi)
    set w : H1Function Q.toSet := toH1 (hbd i) hw with hwdef
    set f : H1Function Q.toSet := toH1 (hbd i) hs with hfdef
    have hsol : IsWeakSol a.field Q.toSet w.grad :=
      P3.isWeakSol_mono (h.equation e) (Set.subset_univ _)
    -- the energy
    set R : ℝ := 2 * 3 ^ i with hR
    have hR0 : 0 ≤ R := by positivity
    have h3i : (1 : ℝ) ≤ 3 ^ i := one_le_pow₀ (by norm_num)
    have hQE : Q.toSet ⊆ ellipse q y R := by
      intro x hx
      have h1 : gaugeSq q (x - y) = ‖WithLp.toLp 2 (q⁻¹.mulVec (x - y))‖ ^ 2 :=
        P3.gaugeSq_eq_norm_sq _ _
      refine (P3.mem_ellipse_iff q y x hR0).2 ?_
      refine lt_of_le_of_lt (P3.norm_inv_mulVec_le hsh _) ?_
      refine (sq_lt_sq₀ (norm_nonneg _) hR0).1 ?_
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      have h2 : ∀ k, |x k - y k| < 3 ^ i / 2 + 1 / 2 := by
        intro k
        obtain ⟨h3, h4⟩ := hx k
        simp only [hQ, latticeCube, zpow_natCast] at h3 h4
        have h5 : |x k - intVec n k| < 3 ^ i / 2 := by
          rw [abs_lt]
          exact ⟨by linarith, by linarith⟩
        have h6 := abs_sub_le (x k) (intVec n k) (y k)
        rw [abs_sub_comm (intVec n k)] at h6
        linarith [hnear k]
      have h7 : ∀ k, (x k - y k) ^ 2 ≤ (3 ^ i) ^ 2 := by
        intro k
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [h2 k]) 2
      have h8 : (0 : ℝ) < (3 ^ i) ^ 2 := by positivity
      rw [hR]
      nlinarith [h7 0, h7 1]
    have hEm : MeasurableSet (ellipse q y R) := P1.measurableSet_ellipse q y R
    set big : Cube 2 := ⟨y, 2 * Λ * R + 1⟩ with hbig
    have hbig0 : 0 < big.side := by
      change (0 : ℝ) < 2 * Λ * R + 1
      positivity
    have hEbig : ellipse q y R ⊆ big.toSet :=
      ellipse_subset_cube hsh hΛ hR0 fun k => by
        rw [sub_self, abs_zero]
        linarith
    have hEbd : Bornology.IsBounded (ellipse q y R) :=
      P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) y R
    obtain ⟨-, hint, hnn⟩ := P3.energy_of_subset_cube a big hbig0 hEm hEbig
      (g := fun x => e + φ.gradAt e x)
      (memLp_restrict_of_isBounded hEbd fun K hK => hw.gradMemL2 K hK (Set.subset_univ _))
    have hQm : MeasurableSet Q.toSet := Q.measurableSet
    have hnnQ := ae_restrict_of_ae_restrict_of_subset hQE hnn
    have hEpos : (volume (ellipse q y R)).toReal ≠ 0 := by
      refine (ENNReal.toReal_pos (ne_of_gt ?_) (volume_ellipse_ne_top hsh y R)).ne'
      exact lt_of_lt_of_le (lt_of_le_of_ne zero_le
        (Ne.symm ((Q.isOpen.measure_pos volume ⟨_, Q.center_mem
          (by rw [hQ, latticeCube_side]; positivity)⟩).ne'))) (measure_mono hQE)
    have hZ : pairNorm a.field Q.toSet (solPair a.field w.grad) ≤
        4 * Λ * (c.C * Λ ^ c.m * vecLen e) := by
      have hE := h.energy y R (by
        have := hXi i hi
        linarith) e
      change pairNorm a.field (ellipse q y R) (solPair a.field w.grad) ≤ _ at hE
      have hwg : w.grad = fun x => e + φ.gradAt e x := rfl
      rw [hwg] at hE ⊢
      have h1 : pairNorm a.field Q.toSet (solPair a.field fun x => e + φ.gradAt e x) ^ 2 ≤
          (4 * Λ) ^ 2 *
            pairNorm a.field (ellipse q y R) (solPair a.field fun x => e + φ.gradAt e x) ^ 2 := by
        rw [P3.pairNorm_sq hnnQ, P3.pairNorm_sq (U := ellipse q y R) hnn]
        set F := fun x => pairEnergy (a.field x)
          (solPair a.field (fun x => e + φ.gradAt e x) x) with hF
        have hmono : ∫ x in Q.toSet, F x ≤ ∫ x in ellipse q y R, F x :=
          setIntegral_mono_set hint hnn hQE.eventuallyLE
        have hE0 : 0 ≤ ∫ x in ellipse q y R, F x := integral_nonneg_of_ae hnn
        have hvol := volume_ellipse_le hsh hΛ hR0 y
        rw [measureReal_def] at hvol
        have h9 : (volume Q.toSet).toReal = 9 ^ i := volume_latticeCube n i
        rw [volumeAverage, volumeAverage, h9]
        refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hE0
        have h10 : (volume (ellipse q y R)).toReal ≤ (4 * Λ) ^ 2 * 9 ^ i := by
          refine hvol.trans (le_of_eq ?_)
          rw [hR, show (9 : ℝ) ^ i = (3 ^ i) ^ 2 by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          ring
        have h11 : 0 < (volume (ellipse q y R)).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg hEpos.symm
        rw [← div_eq_mul_inv, le_div_iff₀ h11, inv_mul_le_iff₀ (by positivity), mul_comm]
        exact h10.trans (le_of_eq (by ring))
      rw [← mul_pow] at h1
      have h12 : 0 ≤ pairNorm a.field (ellipse q y R)
          (solPair a.field fun x => e + φ.gradAt e x) := Real.sqrt_nonneg _
      refine le_trans ((pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity)
        two_ne_zero).1 h1) ?_
      exact mul_le_mul_of_nonneg_left hE (by positivity)
    have hP : ∀ g : H1Function Q.toSet,
        (g.grad =ᵐ[volume.restrict Q.toSet] w.grad ∨
          (fun x => matVecMul rot (g.grad x)) =ᵐ[volume.restrict Q.toSet]
            fun x => matVecMul (a.field x) (w.grad x)) →
        oscNorm Q.toSet g.toFun ≤ 4 * CP * c.C * Λ ^ (c.m + 2) * vecLen e * 3 ^ i := by
      intro g hg
      refine (hCP Λ Q a hgood w hsol g hg).trans ?_
      have hsq : √Λ ≤ Λ := by
        rw [Real.sqrt_le_left hΛ]
        nlinarith
      rw [show Q.side = 3 ^ i from latticeCube_side n i]
      calc CP * √Λ * 3 ^ i * pairNorm a.field Q.toSet (solPair a.field w.grad)
          ≤ CP * Λ * 3 ^ i * (4 * Λ * (c.C * Λ ^ c.m * vecLen e)) := by
            have hCP0 : 0 ≤ CP := zero_le_one.trans hCP1
            exact mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq hCP0) (by positivity)) hZ (Real.sqrt_nonneg _)
              (by positivity)
        _ = 4 * CP * c.C * Λ ^ (c.m + 2) * vecLen e * 3 ^ i := by ring
    have hsum : ∀ t : ℝ, t ≤ Λ * vecLen e →
        4 * CP * c.C * Λ ^ (c.m + 2) * vecLen e * 3 ^ i + t * 3 ^ i ≤ K * 3 ^ i := by
      intro t ht
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h1 : Λ * vecLen e ≤ Λ ^ (c.m + 2) * vecLen e := by
        refine mul_le_mul_of_nonneg_right ?_ hlen
        exact le_self_pow₀ hΛ1 (by omega)
      rw [hK, hD]
      nlinarith
    constructor
    · have h1 := oscNorm_sub_linear_le n i e (F := w.toFun) w.memL2
      have e1 : (fun x => w.toFun x - vecDot e x) = φ.valAt e := by
        funext x
        change vecDot e x + φ.valAt e x - vecDot e x = _
        ring
      rw [e1] at h1
      refine h1.trans ((add_le_add (hP w (Or.inl Filter.EventuallyEq.rfl)) le_rfl).trans
        (hsum _ ?_))
      nlinarith
    · have h1 := oscNorm_sub_linear_le n i b (F := f.toFun) f.memL2
      have e1 : (fun x => f.toFun x - vecDot b x) = σ.valAt e := by
        funext x
        change vecDot b x + σ.valAt e x - vecDot b x = _
        ring
      rw [e1] at h1
      have hrot : (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
          fun x => matVecMul (a.field x) (w.grad x) := by
        refine ae_restrict_of_ae ?_
        filter_upwards [h.stream e] with x hx
        change matVecMul rot (b + σ.gradAt e x) = matVecMul (a.field x) (e + φ.gradAt e x)
        have e2 : matVecMul rot (b + σ.gradAt e x) =
            matVecMul rot b + matVecMul rot (σ.gradAt e x) := by
          funext k
          simp only [matVecMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        have e3 : matVecMul rot b = e' := by
          funext k
          fin_cases k <;> simp [matVecMul, rot, hb]
        rw [e2, e3, ← hx, fluxError, ← he']
        abel
      exact h1.trans ((add_le_add (hP f (Or.inr hrot)) le_rfl).trans (hsum _ hlenb))
  -- the bound for one function
  have hmem : ∀ (g : Potential), (∀ k, IsH1Loc Set.univ (g.val k) (g.grad k)) →
      ∀ U : Set (Vec 2), Bornology.IsBounded U → MemLp (g.valAt e) 2 (volume.restrict U) :=
    fun g hg U hU => memLp_restrict_of_isBounded hU fun K hK =>
      (isH1Loc_valAt hg e).memL2 K hK (Set.subset_univ _)
  refine ⟨volumeAverage (latticeCube n i₀).toSet (φ.valAt e),
    volumeAverage (latticeCube n i₀).toSet (σ.valAt e), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hX1.trans hr
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have h8 : 1 ≤ 8 * Λ * r := by nlinarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near h8 (by norm_num : (1 : ℝ) < 3)
  set I := m + 1 with hI
  have hI1 : 8 * Λ * r < 3 ^ I := hm2
  have hI2 : (3 : ℝ) ^ I ≤ 24 * Λ * r := by
    rw [hI, pow_succ]
    linarith
  have hi0I : i₀ ≤ I := Nat.find_min' hex (by
    refine hr.trans (le_trans ?_ hI1.le)
    nlinarith)
  have hEQ : ellipse q y r ⊆ (latticeCube n I).toSet := by
    have h1 : ellipse q y r ⊆ (⟨intVec n, (3 : ℝ) ^ I⟩ : Cube 2).toSet := by
      refine ellipse_subset_cube hsh hΛ hr0 fun k => ?_
      have := hnear k
      nlinarith
    intro x hx k
    have := h1 hx k
    simpa [latticeCube] using this
  have hone : ∀ (g : Potential), (∀ k, IsH1Loc Set.univ (g.val k) (g.grad k)) →
      (∀ i, i₀ ≤ i → oscNorm (latticeCube n i).toSet (g.valAt e) ≤ K * 3 ^ i) →
      Integrable (fun x => (g.valAt e x - volumeAverage (latticeCube n i₀).toSet (g.valAt e)) ^ 2)
        (volume.restrict (ellipse q y r)) ∧
      ∫ x in ellipse q y r,
          (g.valAt e x - volumeAverage (latticeCube n i₀).toSet (g.valAt e)) ^ 2 ≤
        43 * K ^ 2 * (24 * Λ * r) ^ 4 := by
    intro g hg hgo
    have : IsFiniteMeasure (volume.restrict (latticeCube n I).toSet) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (Cube.volume_ne_top _).lt_top⟩
    have hi : Integrable
        (fun x => (g.valAt e x - volumeAverage (latticeCube n i₀).toSet (g.valAt e)) ^ 2)
        (volume.restrict (latticeCube n I).toSet) :=
      ((hmem g hg _ (hbd I)).sub (memLp_const _)).integrable_sq
    refine ⟨hi.mono_measure (Measure.restrict_mono hEQ le_rfl), ?_⟩
    refine (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _) hEQ.eventuallyLE).trans ?_
    refine (integral_sq_sub_le_of_oscNorm n hK0 (fun i _ => hmem g hg _ (hbd i)) hgo I
      hi0I).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e81 : (81 : ℝ) ^ I = (3 ^ I) ^ 4 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e81]
    exact pow_le_pow_left₀ (by positivity) hI2 4
  obtain ⟨i1, b1⟩ := hone φ h.isH1Loc fun i hi => (hosc i hi).1
  obtain ⟨i2, b2⟩ := hone σ h.stream_isH1Loc fun i hi => (hosc i hi).2
  rw [integral_add i1 i2]
  refine (add_le_add b1 b2).trans ?_
  have hsq : vecLen e ^ 2 = vecNormSq e := Real.sq_sqrt (vecNormSq_nonneg e)
  have e1 : 43 * K ^ 2 * (24 * Λ * r) ^ 4 + 43 * K ^ 2 * (24 * Λ * r) ^ 4 =
      86 * 24 ^ 4 * D ^ 2 * Λ ^ (2 * c.m + 8) * vecNormSq e * r ^ 4 := by
    rw [← hsq, hK]
    ring
  rw [e1]
  have : 0 ≤ Λ ^ (2 * c.m + 8) := by positivity
  have : 0 ≤ vecNormSq e := vecNormSq_nonneg e
  gcongr
  exact le_max_right _ _

namespace P8

/-- The correctors and the stream functions have polynomial growth, so the convolutions with `g_t`
apply to them. -/
theorem hasGrowth_of_isHomSample {c : Consts} (hc : c.IsValid) {Λ : ℝ} {sbar : Mat 2}
    {a : CoeffSpace 2} {φ σ : Potential} {X H : (Fin 2 → ℤ) → ℝ}
    (h : IsHomSample c Λ sbar a φ σ X H) :
    HasGrowth (shape sbar) φ ∧ HasGrowth (shape sbar) σ := by
  obtain ⟨m, C, hC, hG⟩ := Growth.proof c hc
  set q := shape sbar with hq
  have hsh : IsShape q Λ := h.isHomMatrix.isShape
  have hΛ : 0 ≤ Λ := zero_le_one.trans h.isHomMatrix.one_le
  have key : ∀ (g : Potential), (∀ k, IsH1Loc Set.univ (g.val k) (g.grad k)) → ∀ i : Fin 2,
      (∃ k₀ : ℝ, ∀ r : ℝ, X (nearest 1 0) ≤ r →
        ∫ x in ellipse q 0 r, (g.val i x - k₀) ^ 2 ≤
          C * Λ ^ m * vecNormSq (Pi.single i 1) * r ^ 4) →
      ∃ (B : ℝ) (k : ℕ), ∀ r : ℝ, 1 ≤ r → ∫ x in ellipse q 0 r, g.val i x ^ 2 ≤ B * r ^ k := by
    intro g hg i ⟨k₀, hk⟩
    set X₀ := X (nearest 1 0) with hX₀
    have hX1 : 1 ≤ X₀ := h.one_le_X _
    set A : ℝ := C * Λ ^ m * vecNormSq (Pi.single i 1 : Vec 2) with hA
    have hA0 : 0 ≤ A := by
      have := vecNormSq_nonneg (Pi.single i 1 : Vec 2)
      have : 0 ≤ C := zero_le_one.trans hC
      positivity
    set B : ℝ := 2 * A + 2 * k₀ ^ 2 * (2 * Λ) ^ 2 with hB
    have hmain : ∀ r : ℝ, X₀ ≤ r → ∫ x in ellipse q 0 r, g.val i x ^ 2 ≤ B * r ^ 4 := by
      intro r hr
      have hr1 : 1 ≤ r := hX1.trans hr
      have hr0 : 0 ≤ r := zero_le_one.trans hr1
      have hbd : Bornology.IsBounded (ellipse q 0 r) :=
        P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) 0 r
      have : IsFiniteMeasure (volume.restrict (ellipse q 0 r)) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact (volume_ellipse_ne_top hsh 0 r).lt_top⟩
      have hm : MemLp (g.val i) 2 (volume.restrict (ellipse q 0 r)) :=
        memLp_restrict_of_isBounded hbd fun K hK => (hg i).memL2 K hK (Set.subset_univ _)
      have hs : Integrable (fun x => (g.val i x - k₀) ^ 2) (volume.restrict (ellipse q 0 r)) :=
        (hm.sub (memLp_const _)).integrable_sq
      have h1 : ∫ x in ellipse q 0 r, g.val i x ^ 2 ≤
          ∫ x in ellipse q 0 r, (2 * (g.val i x - k₀) ^ 2 + 2 * k₀ ^ 2) := by
        refine integral_mono hm.integrable_sq ((hs.const_mul 2).add (integrable_const _))
          fun x => ?_
        change g.val i x ^ 2 ≤ 2 * (g.val i x - k₀) ^ 2 + 2 * k₀ ^ 2
        nlinarith [sq_nonneg (g.val i x - 2 * k₀)]
      rw [integral_add (hs.const_mul 2) (integrable_const _), integral_const_mul,
        setIntegral_const, smul_eq_mul] at h1
      have h2 := hk r hr
      have h3 := volume_ellipse_le hsh hΛ hr0 0
      have h4 : r ^ 2 ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
      have h5 : volume.real (ellipse q 0 r) * (2 * k₀ ^ 2) ≤
          2 * k₀ ^ 2 * (2 * Λ) ^ 2 * r ^ 4 := by
        calc volume.real (ellipse q 0 r) * (2 * k₀ ^ 2)
            ≤ (2 * Λ * r) ^ 2 * (2 * k₀ ^ 2) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = 2 * k₀ ^ 2 * (2 * Λ) ^ 2 * r ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      rw [hB, add_mul]
      linarith
    have hB0 : 0 ≤ B := by positivity
    refine ⟨B * X₀ ^ 4, 4, fun r hr => ?_⟩
    have hmax := hmain (max r X₀) (le_max_right _ _)
    have hbd : Bornology.IsBounded (ellipse q 0 (max r X₀)) :=
      P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) 0 _
    have hm : MemLp (g.val i) 2 (volume.restrict (ellipse q 0 (max r X₀))) :=
      memLp_restrict_of_isBounded hbd fun K hK => (hg i).memL2 K hK (Set.subset_univ _)
    have hsub : ellipse q 0 r ⊆ ellipse q 0 (max r X₀) := fun x hx =>
      lt_of_lt_of_le hx (pow_le_pow_left₀ (zero_le_one.trans hr) (le_max_left _ _) 2)
    refine (setIntegral_mono_set hm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      hsub.eventuallyLE).trans (hmax.trans ?_)
    have h1 : max r X₀ ≤ X₀ * r := by
      refine max_le ?_ ?_
      · exact le_mul_of_one_le_left (zero_le_one.trans hr) hX1
      · exact le_mul_of_one_le_right (zero_le_one.trans hX1) hr
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (le_trans (zero_le_one.trans hr) (le_max_left _ _)) h1 4) hB0
  have hval : ∀ (g : Potential) (i : Fin 2), g.valAt (Pi.single i 1) = g.val i := by
    intro g i
    funext x
    simp [Potential.valAt, Pi.single_apply]
  have both : ∀ i : Fin 2, ∃ c₁ c₂ : ℝ, ∀ r : ℝ, X (nearest 1 0) ≤ r →
      ∫ x in ellipse q 0 r, (φ.val i x - c₁) ^ 2 ≤
        C * Λ ^ m * vecNormSq (Pi.single i 1) * r ^ 4 ∧
      ∫ x in ellipse q 0 r, (σ.val i x - c₂) ^ 2 ≤
        C * Λ ^ m * vecNormSq (Pi.single i 1) * r ^ 4 := by
    intro i
    obtain ⟨c₁, c₂, h12⟩ := hG Λ sbar a φ σ X H h 0 (Pi.single i 1)
    refine ⟨c₁, c₂, fun r hr => ?_⟩
    have h1 := h12 r hr
    simp only [hval] at h1
    rw [← hq] at h1
    have hbd : Bornology.IsBounded (ellipse q 0 r) :=
      P3.isBounded_ellipse_of_isUnit (P3.isUnit_det_of_isShape hsh) 0 r
    have : IsFiniteMeasure (volume.restrict (ellipse q 0 r)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (volume_ellipse_ne_top hsh 0 r).lt_top⟩
    have hi : ∀ (g : Potential), (∀ k, IsH1Loc Set.univ (g.val k) (g.grad k)) → ∀ d : ℝ,
        Integrable (fun x => (g.val i x - d) ^ 2) (volume.restrict (ellipse q 0 r)) :=
      fun g hg d => ((memLp_restrict_of_isBounded hbd fun K hK =>
        (hg i).memL2 K hK (Set.subset_univ _)).sub (memLp_const _)).integrable_sq
    rw [integral_add (hi φ h.isH1Loc c₁) (hi σ h.stream_isH1Loc c₂)] at h1
    have n1 : 0 ≤ ∫ x in ellipse q 0 r, (φ.val i x - c₁) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have n2 : 0 ≤ ∫ x in ellipse q 0 r, (σ.val i x - c₂) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨h.isH1Loc, fun i => ?_⟩, ⟨h.stream_isH1Loc, fun i => ?_⟩⟩
  · obtain ⟨c₁, c₂, hb⟩ := both i
    exact key φ h.isH1Loc i ⟨c₁, fun r hr => (hb r hr).1⟩
  · obtain ⟨c₁, c₂, hb⟩ := both i
    exact key σ h.stream_isH1Loc i ⟨c₂, fun r hr => (hb r hr).2⟩

end P8

end HDHC.Plane
