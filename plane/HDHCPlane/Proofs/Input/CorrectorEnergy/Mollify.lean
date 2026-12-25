import HDHCPlane.Proofs.Input.CorrectorEnergy.Kernel
import HDHCPlane.Proofs.Cube.GoodSymmetry
import HDHCPlane.Statements.Cube.PoincareCube

/-!
# The estimate (e:pl.moll) of `l:energy`

Helper of `CorrectorEnergy.Stmt`: on a good square of side `h`, for `u = e · x + f` a solution and
`f` with the weak estimate (e:pl.weak0), `f` is close to a constant in `L²`. The square is cut into
the descendants of side `s = 3^{-j} h`; on each of them Poincaré's inequality compares `f` with the
smoothed function, and the weak estimate controls the oscillation of the smoothed function.
-/

open MeasureTheory Homogenization

namespace HDHC.Plane.P5

/-- `|e · x| ≤ |e| s` if `|x_i| ≤ s / 2`. -/
theorem abs_vecDot_le_of_abs_le (e x : Vec 2) {s : ℝ} (hs : 0 ≤ s) (hx : ∀ i, |x i| ≤ s / 2) :
    |vecDot e x| ≤ vecLen e * s := by
  have h : ∀ i, x i ^ 2 ≤ (s / 2) ^ 2 := fun i =>
    sq_le_sq' (abs_le.1 (hx i)).1 (abs_le.1 (hx i)).2
  have hx2 : vecNormSq x ≤ s ^ 2 := by
    have h0 := h 0
    have h1 := h 1
    simp only [vecNormSq, vecDot, Fin.sum_univ_two, ← sq]
    nlinarith [sq_nonneg s]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (vecLen_nonneg _) hs)
  rw [mul_pow, vecLen, Real.sq_sqrt (vecNormSq_nonneg _)]
  exact (vecDot_sq_le e x).trans (mul_le_mul_of_nonneg_left hx2 (vecNormSq_nonneg _))

/-- A subcube of the square of side `h` about the origin has its center at distance at most
`(h - s) / 2` from the origin in each direction. -/
theorem abs_center_le {z : Vec 2} {s h : ℝ} (hs : 0 < s)
    (hsub : (⟨z, s⟩ : Cube 2).toSet ⊆ (square h).toSet) (i : Fin 2) : |z i| ≤ (h - s) / 2 := by
  have h1 : Set.Ioo (z i - s / 2) (z i + s / 2) ⊆ Set.Ioo (-(h / 2)) (h / 2) := by
    intro t ht
    have hy : Function.update z i t ∈ (⟨z, s⟩ : Cube 2).toSet := by
      intro k
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self]
        exact ht
      · rw [Function.update_of_ne hk]
        exact ⟨by change z k - s / 2 < z k; linarith, by change z k < z k + s / 2; linarith⟩
    have h2 := mem_square.1 (hsub hy) i
    rw [Function.update_self, abs_lt] at h2
    exact h2
  have h3 := (Set.Ioo_subset_Ioo_iff (by linarith : z i - s / 2 < z i + s / 2)).1 h1
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2]

theorem cube_smul_subset {z : Vec 2} {s h : ℝ} (hz : ∀ i, |z i| ≤ (h - s) / 2) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (⟨t • z, s⟩ : Cube 2).toSet ⊆ (square h).toSet := by
  intro y hy
  rw [mem_square]
  intro i
  have h1 : |(t • z) i| ≤ (h - s) / 2 := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hz i)
  have h2 : (t • z) i - s / 2 < y i ∧ y i < (t • z) i + s / 2 := hy i
  have h3 := abs_le.1 h1
  rw [abs_lt]
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The smoothed function varies little: the weak estimate applied to the translates of the
kernel. -/
theorem abs_smooth_sub_le (K : Kernel) {h s A : ℝ} (hh : 0 < h) (hs : 0 < s) (hA : 0 ≤ A)
    (f : H1Function (square h).toSet) {E : Set (Vec 2)} (hE : (square h).toSet ⊆ E)
    (hweak : ∀ (ψ : H10Function E) (η : Vec 2),
      |∫ x in E, ψ.toFun x * vecDot η (f.grad x)| ≤
        A * vecLen η * (intNorm E ψ.toFun + h * intNormVec E ψ.grad))
    {z : Vec 2} (hz : ∀ i, |z i| ≤ (h - s) / 2) :
    |(∫ y in (square h).toSet, f.toFun y * K.at_ s z y) -
        ∫ y in (square h).toSet, f.toFun y * K.at_ s 0 y| ≤
      A * h * (K.M / s + h * (2 * (K.M / s ^ 2))) := by
  have hM : 0 ≤ K.M := zero_le_one.trans K.one_le
  set g : ℝ → ℝ := fun t => ∫ y in (square h).toSet, f.toFun y * K.at_ s (t • z) y with hg
  have hzlen : vecLen z ≤ h := by
    refine (Real.sqrt_le_left hh.le).2 ?_
    have h1 : ∀ i, z i ^ 2 ≤ (h / 2) ^ 2 := fun i => by
      have := abs_le.1 (hz i)
      exact sq_le_sq' (by linarith [this.1]) (by linarith [this.2])
    have h2 := h1 0
    have h3 := h1 1
    simp only [vecNormSq, vecDot, Fin.sum_univ_two, ← sq]
    nlinarith [sq_nonneg h]
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g
      (∫ y in (square h).toSet, K.at_ s (t • z) y * vecDot z (f.grad y)) t := fun t ht =>
    K.hasDerivAt_smooth hs (square h).volume_ne_top f z t (cube_smul_subset hz ht)
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∫ y in (square h).toSet, K.at_ s (t • z) y * vecDot z (f.grad y)‖ ≤
        A * h * (K.M / s + h * (2 * (K.M / s ^ 2))) := by
    intro t ht
    have hsub := cube_smul_subset hz ht
    have htest := K.isLocalTest_at hs (hsub.trans hE)
    have hext : ∫ y in E, K.at_ s (t • z) y * vecDot z (f.grad y) =
        ∫ y in (square h).toSet, K.at_ s (t • z) y * vecDot z (f.grad y) := by
      have h0 : ∀ y ∉ (square h).toSet, K.at_ s (t • z) y * vecDot z (f.grad y) = 0 := by
        intro y hy
        rw [K.at_eq_zero hs (fun h' => hy (hsub h')), zero_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => h0 y fun h' => hy (hE h'))]
    have h1 := hweak (h10OfTest htest) z
    change |∫ y in E, K.at_ s (t • z) y * vecDot z (f.grad y)| ≤
      A * vecLen z * (intNorm E (K.at_ s (t • z)) +
        h * intNormVec E (fun y i => fderiv ℝ (K.at_ s (t • z)) y (Pi.single i 1))) at h1
    rw [hext] at h1
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    have h2 := K.intNorm_at_le hs (t • z) E
    have h3 := K.intNormVec_at_le hs (t • z) E
    refine mul_le_mul (mul_le_mul_of_nonneg_left hzlen hA)
      (add_le_add h2 (mul_le_mul_of_nonneg_left h3 hh.le))
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hh.le (Real.sqrt_nonneg _)))
      (mul_nonneg hA hh.le)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := g)
    (f' := fun t => ∫ y in (square h).toSet, K.at_ s (t • z) y * vecDot z (f.grad y))
    (fun t ht => (hder t ht).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simpa [hg, Real.norm_eq_abs] using h

/-- The smoothed value at the center of a square of side `s` is close to every constant that is
close to `f` there. -/
theorem abs_smooth_sub_const_le (K : Kernel) {s c : ℝ} (hs : 0 < s) {U : Set (Vec 2)}
    (f : H1Function U) (hU : volume U ≠ ⊤) {z : Vec 2} (hsub : (⟨z, s⟩ : Cube 2).toSet ⊆ U) :
    |(∫ y in U, f.toFun y * K.at_ s z y) - c| ≤
      K.M * l2Norm (⟨z, s⟩ : Cube 2).toSet fun x => f.toFun x - c := by
  have hM : 0 ≤ K.M := zero_le_one.trans K.one_le
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU
  set q : Set (Vec 2) := (⟨z, s⟩ : Cube 2).toSet with hq
  have hqfin : volume q ≠ ⊤ := Cube.volume_ne_top _
  have : IsFiniteMeasure (volume.restrict q) := isFiniteMeasure_restrict.2 hqfin
  have hqm : MeasurableSet q := Cube.measurableSet _
  have hfq : MemLp (fun x => f.toFun x - c) 2 (volume.restrict q) :=
    (f.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)).sub (memLp_const c)
  have hcont : Continuous (K.at_ s z) := (K.contDiff_at s z).continuous
  have hbd : ∀ y, ‖K.at_ s z y‖ ≤ K.M / s ^ 2 := fun y => by
    rw [Real.norm_of_nonneg (K.at_nonneg _ _ _)]
    exact K.at_le _ _ _
  have h1 : (∫ y in U, f.toFun y * K.at_ s z y) - c =
      ∫ y in q, (f.toFun y - c) * K.at_ s z y := by
    have hk : ∫ y in U, K.at_ s z y = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => K.at_eq_zero hs fun h' => hy (hsub h')), K.integral_at hs]
    have hi1 : Integrable (fun y => f.toFun y * K.at_ s z y) (volume.restrict U) :=
      (f.memL2.integrable one_le_two).mul_bdd hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall hbd)
    have hi2 : Integrable (fun y => c * K.at_ s z y) (volume.restrict U) :=
      ((hcont.integrable_of_hasCompactSupport (K.hasCompactSupport_at hs z)).const_mul
        c).restrict
    have h0 : ∀ y ∉ q, (f.toFun y - c) * K.at_ s z y = 0 := fun y hy => by
      rw [K.at_eq_zero hs hy, mul_zero]
    calc (∫ y in U, f.toFun y * K.at_ s z y) - c
        = ∫ y in U, (f.toFun y * K.at_ s z y - c * K.at_ s z y) := by
          rw [integral_sub hi1 hi2, integral_const_mul, hk, mul_one]
      _ = ∫ y in U, (f.toFun y - c) * K.at_ s z y := by
          simp only [sub_mul]
      _ = ∫ y in q, (f.toFun y - c) * K.at_ s z y := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
            setIntegral_eq_integral_of_forall_compl_eq_zero
              (fun y hy => h0 y fun h' => hy (hsub h'))]
  have h2 : |∫ y in q, (f.toFun y - c) * K.at_ s z y| ≤
      K.M / s ^ 2 * ∫ y in q, |f.toFun y - c| := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((hfq.integrable one_le_two).abs).const_mul _)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd y) (abs_nonneg _)
  rw [h1]
  refine h2.trans ?_
  have hvol : (volume q).toReal = s ^ 2 := by
    rw [hq, Cube.volume_toSet, ENNReal.toReal_pow]
    exact congrArg (· ^ 2) (ENNReal.toReal_ofReal hs.le)
  have h3 : K.M / s ^ 2 * ∫ y in q, |f.toFun y - c| =
      K.M * volumeAverage q fun y => |f.toFun y - c| := by
    rw [volumeAverage, hvol]
    ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left (volumeAverage_abs_le_l2Norm hqfin hfq) hM

/-- Averages over the descendants: the mean square of `α F_R + β` is at most `(α F + β)²`. -/
theorem sqrt_average_affine_le (R₀ : TriadicCube 2) (n : ℕ) {α β G : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hG : 0 ≤ G) {F X : TriadicCube 2 → ℝ}
    (hF : (descendantsAverage R₀ n fun R => F R ^ 2) = G ^ 2) (hX0 : ∀ R, 0 ≤ X R)
    (hX : ∀ R ∈ descendantsAtDepth R₀ n, X R ≤ α * F R + β) :
    √(descendantsAverage R₀ n fun R => X R ^ 2) ≤ α * G + β := by
  have h1 : (descendantsAverage R₀ n fun R => X R ^ 2) ≤
      descendantsAverage R₀ n fun R => (α * F R + β) ^ 2 :=
    descendantsAverage_le_descendantsAverage R₀ n fun R hR =>
      pow_le_pow_left₀ (hX0 R) (hX R hR) 2
  refine (Real.sqrt_le_sqrt h1).trans ?_
  refine (P3.sqrt_descendantsAverage_add_sq_le R₀ n (fun R => α * F R) fun _ => β).trans ?_
  simp only [mul_pow, descendantsAverage_mul_left, hF, descendantsAverage_const]
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg hα hG), Real.sqrt_sq hβ]

theorem l2Norm_sub_smooth_le {γ CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ (Λ : ℝ) (Q : Cube 2) (a : CoeffSpace 2), IsGood γ Λ Q a →
      ∀ w : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        ∀ f : H1Function Q.toSet,
          (f.grad =ᵐ[volume.restrict Q.toSet] w.grad ∨
            (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
              fun x => matVecMul (a.field x) (w.grad x)) →
          oscNorm Q.toSet f.toFun ≤
            CP * √Λ * Q.side * pairNorm a.field Q.toSet (solPair a.field w.grad))
    (K : Kernel) (hγ0 : 0 ≤ γ) {Λ h : ℝ} {a : CoeffSpace 2} {i : ℤ} (hh : h = (3 : ℝ) ^ i)
    (j : ℕ) (e : Vec 2) (f u : H1Function (square h).toSet)
    (hu : u.toFun = fun x => vecDot e x + f.toFun x)
    (hsol : IsWeakSol a.field (square h).toSet u.grad)
    (hgood : IsGood γ Λ (square h) a)
    {E : Set (Vec 2)} (hE : (square h).toSet ⊆ E)     {A : ℝ} (hA : 0 ≤ A)
    (hweak : ∀ (ψ : H10Function E) (η : Vec 2),
      |∫ x in E, ψ.toFun x * vecDot η (f.grad x)| ≤
        A * vecLen η * (intNorm E ψ.toFun + h * intNormVec E ψ.grad)) :
    ∃ c : ℝ, l2Norm (square h).toSet (fun x => f.toFun x - c) ≤
      (1 + K.M) * (h / 3 ^ j) *
          (CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * √2 *
              energyNorm a.field (square h).toSet u.grad + vecLen e) +
        A * h * (K.M / (h / 3 ^ j) + h * (2 * (K.M / (h / 3 ^ j) ^ 2))) := by
  have hh0 : 0 < h := hh ▸ zpow_pos three_pos _
  set s : ℝ := h / 3 ^ j with hs'
  have hs : 0 < s := div_pos hh0 (pow_pos three_pos _)
  have hM : 0 ≤ K.M := zero_le_one.trans K.one_le
  have hΛ : 0 ≤ Λ := zero_le_one.trans hgood.one_le
  set R₀ := originCube 2 i with hR₀
  have hQ : P3.cubeAt 0 R₀ = square h := P3.cubeAt_originCube (square h) i hh
  set m : Vec 2 → ℝ := fun z => ∫ y in (square h).toSet, f.toFun y * K.at_ s z y with hm
  set δ : ℝ := A * h * (K.M / s + h * (2 * (K.M / s ^ 2))) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set G : ℝ := energyNorm a.field (square h).toSet u.grad with hG
  set α : ℝ := (1 + K.M) * s * (CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * √2) with hα
  have hα0 : 0 ≤ α := by positivity
  set β : ℝ := (1 + K.M) * s * vecLen e + δ with hβ
  have hβ0 : 0 ≤ β := add_nonneg (mul_nonneg (by positivity) (vecLen_nonneg _)) hδ0
  refine ⟨m 0, ?_⟩
  have htot : α * G + β = (1 + K.M) * s *
      (CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * √2 * G + vecLen e) + δ := by
    rw [hα, hβ]
    ring
  rw [← htot]
  have hQfin : volume (square h).toSet ≠ ⊤ := Cube.volume_ne_top _
  have : IsFiniteMeasure (volume.restrict (square h).toSet) := isFiniteMeasure_restrict.2 hQfin
  have hQm : MeasurableSet (square h).toSet := Cube.measurableSet _
  have hfm : MemLp (fun x => f.toFun x - m 0) 2 (volume.restrict (square h).toSet) :=
    f.memL2.sub (memLp_const _)
  -- the two quantities are averages over the descendants
  have hsplit : ∀ g : Vec 2 → ℝ, IntegrableOn g (square h).toSet →
      volumeAverage (square h).toSet g =
        descendantsAverage R₀ j fun R => volumeAverage (P3.cubeAt 0 R).toSet g := by
    intro g hg
    rw [← hQ] at hg ⊢
    exact P3.volumeAverage_eq_descendantsAverage 0 R₀ j hg
  have hsubR : ∀ R ∈ descendantsAtDepth R₀ j, (P3.cubeAt 0 R).toSet ⊆ (square h).toSet := by
    intro R hR
    rw [← hQ]
    exact P3.cubeAt_subset 0 hR
  have hside : ∀ R ∈ descendantsAtDepth R₀ j, (P3.cubeAt 0 R).side = s := by
    intro R hR
    rw [P3.cubeAt_side_desc 0 hR, hQ]
    rfl
  have hQQ : (square h).toSet ⊆ (square h).toSet := subset_rfl
  obtain ⟨hint, _, _⟩ := energy_facts a (square h) hh0 hQm hQQ u.memLp_grad
  have hFavg : (descendantsAverage R₀ j fun R =>
      energyNorm a.field (P3.cubeAt 0 R).toSet u.grad ^ 2) = G ^ 2 := by
    have h1 : ∀ R ∈ descendantsAtDepth R₀ j,
        energyNorm a.field (P3.cubeAt 0 R).toSet u.grad ^ 2 =
          volumeAverage (P3.cubeAt 0 R).toSet
            (fun x => vecDot (u.grad x) (matVecMul (symmPart (a.field x)) (u.grad x))) := by
      intro R hR
      obtain ⟨_, hnn, _⟩ := energy_facts a (square h) hh0 (P3.cubeAt 0 R).measurableSet
        (hsubR R hR) (u.memLp_grad.mono_measure (Measure.restrict_mono (hsubR R hR) le_rfl))
      exact Real.sq_sqrt (volumeAverage_nonneg hnn)
    have h2 : G ^ 2 = volumeAverage (square h).toSet
        (fun x => vecDot (u.grad x) (matVecMul (symmPart (a.field x)) (u.grad x))) := by
      obtain ⟨_, hnn, _⟩ := energy_facts a (square h) hh0 hQm hQQ u.memLp_grad
      exact Real.sq_sqrt (volumeAverage_nonneg hnn)
    rw [h2, hsplit _ hint]
    exact le_antisymm
      (descendantsAverage_le_descendantsAverage R₀ j fun R hR => (h1 R hR).le)
      (descendantsAverage_le_descendantsAverage R₀ j fun R hR => (h1 R hR).ge)
  have hXsq : l2Norm (square h).toSet (fun x => f.toFun x - m 0) =
      √(descendantsAverage R₀ j fun R =>
        l2Norm (P3.cubeAt 0 R).toSet (fun x => f.toFun x - m 0) ^ 2) := by
    rw [l2Norm, hsplit _ hfm.integrable_sq]
    simp only [l2Norm_sq]
  rw [hXsq]
  refine sqrt_average_affine_le R₀ j hα0 hβ0 (Real.sqrt_nonneg _) hFavg
    (fun R => l2Norm_nonneg _ _) fun R hR => ?_
  -- one descendant
  set q : Cube 2 := P3.cubeAt 0 R with hq
  have hqs : q.side = s := hside R hR
  have hqsub : q.toSet ⊆ (square h).toSet := hsubR R hR
  have hq' : q = ⟨q.center, s⟩ := by rw [← hqs]
  have hqsub' : (⟨q.center, s⟩ : Cube 2).toSet ⊆ (square h).toSet := hq' ▸ hqsub
  have hqfin : volume q.toSet ≠ ⊤ := Cube.volume_ne_top _
  have : IsFiniteMeasure (volume.restrict q.toSet) := isFiniteMeasure_restrict.2 hqfin
  have hqm : MeasurableSet q.toSet := Cube.measurableSet _
  have hfq : MemLp f.toFun 2 (volume.restrict q.toSet) :=
    f.memL2.mono_measure (Measure.restrict_mono hqsub le_rfl)
  have huq : MemLp u.toFun 2 (volume.restrict q.toSet) :=
    u.memL2.mono_measure (Measure.restrict_mono hqsub le_rfl)
  set cq : ℝ := volumeAverage q.toSet u.toFun - vecDot e q.center with hcq
  set bq : ℝ := l2Norm q.toSet fun x => f.toFun x - cq with hbq
  -- Poincaré
  have hgoodq : IsGood γ (Λ * ((3 : ℝ) ^ γ) ^ j) q a := by
    have hd : IsTriadicDescendant (square h) q := by
      rw [← hQ]
      exact P3.isTriadicDescendant_cubeAt 0 R₀ j R hR
    have h1 := hgood.descendant hγ0 hd
    have e1 : ((square h).side / q.side) ^ γ = ((3 : ℝ) ^ γ) ^ j := by
      rw [hqs, hs']
      change (h / (h / 3 ^ j)) ^ γ = _
      rw [div_div_cancel₀ hh0.ne', ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul three_pos.le, ← Real.rpow_mul three_pos.le, mul_comm]
    rwa [e1] at h1
  have hosc : oscNorm q.toSet u.toFun ≤
      CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * s *
        (√2 * energyNorm a.field q.toSet u.grad) := by
    set w := P3.restrictH1 u q.isOpen hqsub with hw
    have h1 := hP _ q a hgoodq w (P3.isWeakSol_mono hsol hqsub) w (Or.inl (ae_eq_refl _))
    rw [hqs] at h1
    obtain ⟨_, _, h2⟩ := energy_facts a (square h) hh0 hqm hqsub
      (u.memLp_grad.mono_measure (Measure.restrict_mono hqsub le_rfl))
    rw [← h2]
    exact h1
  have hbqle : bq ≤ oscNorm q.toSet u.toFun + vecLen e * s := by
    refine l2Norm_le_add_const hqm hqfin (mul_nonneg (vecLen_nonneg _) hs.le)
      (g := fun x => u.toFun x - volumeAverage q.toSet u.toFun)
      (h := fun x => -vecDot e (x - q.center)) (huq.sub (memLp_const _)) ?_ (fun x => ?_)
      (fun x hx => ?_)
    · have h1 : MemLp (fun x => f.toFun x - cq -
          (u.toFun x - volumeAverage q.toSet u.toFun)) 2 (volume.restrict q.toSet) :=
        (hfq.sub (memLp_const _)).sub (huq.sub (memLp_const _))
      refine h1.ae_eq (Filter.Eventually.of_forall fun x => ?_)
      simp only [hu, hcq, vecDot, Fin.sum_univ_two, Pi.sub_apply]
      ring
    · simp only [hu, hcq, vecDot, Fin.sum_univ_two, Pi.sub_apply]
      ring
    · rw [abs_neg]
      refine abs_vecDot_le_of_abs_le e _ hs.le fun k => ?_
      have h1 : q.center k - q.side / 2 < x k ∧ x k < q.center k + q.side / 2 := hx k
      rw [hqs] at h1
      rw [Pi.sub_apply, abs_le]
      constructor <;> linarith [h1.1, h1.2]
  have hmz : |m q.center - cq| ≤ K.M * bq := by
    have h1 := abs_smooth_sub_const_le K (c := cq) hs f hQfin (z := q.center) hqsub'
    rwa [← hq'] at h1
  have hm0 : |m q.center - m 0| ≤ δ :=
    abs_smooth_sub_le K hh0 hs hA f hE hweak (abs_center_le hs hqsub')
  have h1 : l2Norm q.toSet (fun x => f.toFun x - m q.center) ≤ bq + K.M * bq := by
    refine l2Norm_le_add_const hqm hqfin (mul_nonneg hM (l2Norm_nonneg _ _))
      (g := fun x => f.toFun x - cq) (h := fun _ => cq - m q.center)
      (hfq.sub (memLp_const _)) (memLp_const _) (fun x => by ring) (fun _ _ => ?_)
    rw [abs_sub_comm]
    exact hmz
  have h2 : l2Norm q.toSet (fun x => f.toFun x - m 0) ≤
      l2Norm q.toSet (fun x => f.toFun x - m q.center) + δ :=
    l2Norm_le_add_const hqm hqfin hδ0 (g := fun x => f.toFun x - m q.center)
      (h := fun _ => m q.center - m 0) (hfq.sub (memLp_const _)) (memLp_const _)
      (fun x => by ring) (fun _ _ => hm0)
  have h3 : bq ≤ CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * s *
      (√2 * energyNorm a.field q.toSet u.grad) + vecLen e * s :=
    hbqle.trans (add_le_add hosc le_rfl)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + K.M)
  have e1 : α * energyNorm a.field q.toSet u.grad + β =
      (1 + K.M) * (CP * √(Λ * ((3 : ℝ) ^ γ) ^ j) * s *
        (√2 * energyNorm a.field q.toSet u.grad) + vecLen e * s) + δ := by
    rw [hα, hβ]
    ring
  rw [e1]
  linarith

end HDHC.Plane.P5
