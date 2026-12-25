import HDHCPlane.Proofs.Input.HomogenizedMatrix.Limits
import HDHCPlane.Proofs.Input.CorrectorEnergy

/-!
# The limit (e:pl.divcurl) of `l:abar`

Helper of `HomogenizedMatrix.Stmt`: the correctors of `p:input` satisfy what is used on the squares
(`Family`, by `l:energy`), and `⨍ η_T (e + ∇φ_e) · 𝐛 (e' + ∇φ'_{e'}) → (∫ η) e · b̄ e'`, by
`l:prod`.
-/

open MeasureTheory Filter
open scoped Topology

namespace HDHC.Plane.P5

/-- `φ_e` as a function of `H¹` on a bounded open convex set. -/
theorem exists_h1_potential {U : Set (Vec 2)} (hU : Homogenization.IsOpenBoundedConvexDomain U)
    (hb : Bornology.IsBounded U) {φ : Potential}
    (hφ : ∀ i, IsH1Loc Set.univ (φ.val i) (φ.grad i)) (e : Vec 2) :
    ∃ w : Homogenization.H1Function U, w.toFun = φ.valAt e ∧ w.grad = φ.gradAt e := by
  refine ⟨e 0 • (h1OfLoc hU.1 hb (hφ 0)).toLib + e 1 • (h1OfLoc hU.1 hb (hφ 1)).toLib, ?_, ?_⟩
  · funext x
    change e 0 * φ.val 0 x + e 1 * φ.val 1 x = _
    rw [Potential.valAt, Fin.sum_univ_two]
  · funext x
    change e 0 • φ.grad 0 x + e 1 • φ.grad 1 x = _
    rw [Potential.gradAt, Fin.sum_univ_two]

theorem isGood_mono {γ Λ Λ' : ℝ} {Q : Cube 2} {a : CoeffSpace 2} (h : IsGood γ Λ Q a)
    (hQ : 0 < Q.side) (hΛ : Λ ≤ Λ') : IsGood γ Λ' Q a := by
  refine ⟨h.side_eq, h.one_le.trans hΛ, fun Q' hd b => (h.bound Q' hd b).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛ ?_)
    (add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _))
  exact Real.rpow_nonneg (div_nonneg hQ.le (hd.side_pos hQ).le) _

/-- The correctors of `p:input` have, on the squares, what `l:abar` uses. -/
theorem family_of_isCorrector (c : Cutoff) {γ Λ₀ κ C₀ X X'' : ℝ} {bbar : Mat 2}
    {φ : Potential} {b : CoeffSpace 2} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hκ : 0 < κ)
    (hs : (symmPart bbar).PosDef) (h : IsCorrector κ C₀ bbar X φ b) (hX : X ≤ X'')
    (hgood : ∀ i : ℤ, X'' ≤ (3 : ℝ) ^ i → IsGood γ Λ₀ (latticeCube 0 i) b) :
    Family c b bbar φ := by
  obtain ⟨Λq, hΛq, hq⟩ := isShape_shape hs
  obtain ⟨K, hK0, hK⟩ := exists_weak_bound hs h
  obtain ⟨m, Cc, hCc, hCE⟩ := CorrectorEnergy.proof γ hγ0 hγ1
  set q : Mat 2 := shape (symmPart bbar) with hqdef
  set Λ : ℝ := max (max Λ₀ Λq) K with hΛ
  have hΛ0' : Λ₀ ≤ Λ := (le_max_left _ _).trans (le_max_left _ _)
  have hΛq' : Λq ≤ Λ := (le_max_right _ _).trans (le_max_left _ _)
  have hKΛ : K ≤ Λ := le_max_right _ _
  have hΛ1 : 1 ≤ Λ := hΛq.trans hΛq'
  have hΛp : 0 < Λ := one_pos.trans_le hΛ1
  have hX1 : 1 ≤ X'' := h.one_le.trans hX
  have hX0 : 0 < X := one_pos.trans_le h.one_le
  have hqΛ : IsShape q Λ :=
    ⟨hq.isSymm, hq.one_le, fun x => (hq.le x).trans
      (mul_le_mul_of_nonneg_right hΛq' (vecNormSq_nonneg _))⟩
  have hgoodΛ : ∀ i : ℤ, X'' ≤ (3 : ℝ) ^ i → IsGood γ Λ (latticeCube 0 i) b := fun i hi =>
    isGood_mono (hgood i hi) (zpow_pos three_pos _) hΛ0'
  have hweak : ∀ r : ℝ, X'' ≤ r → ∀ (ψ : H10Function (ellipse q 0 r)) (η e : Vec 2),
      |∫ x in ellipse q 0 r, ψ.toFun x * vecDot η (φ.gradAt e x)| ≤
        Λ * vecLen e * (X'' / r) ^ κ * r * vecLen η *
          (intNorm (ellipse q 0 r) ψ.toFun + r * intNormVec (ellipse q 0 r) ψ.grad) := by
    intro r hr ψ η e
    have hr0 : 0 < r := (one_pos.trans_le hX1).trans_le hr
    refine (hK e r (hX.trans hr) ψ η).1.trans ?_
    have hN : 0 ≤ intNorm (ellipse q 0 r) ψ.toFun + r * intNormVec (ellipse q 0 r) ψ.grad :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr0.le (Real.sqrt_nonneg _))
    have h1 : (X / r) ^ κ ≤ (X'' / r) ^ κ :=
      Real.rpow_le_rpow (div_nonneg hX0.le hr0.le)
        (div_le_div_of_nonneg_right hX hr0.le) hκ.le
    have h2 : 0 ≤ (X / r) ^ κ := Real.rpow_nonneg (div_nonneg hX0.le hr0.le) _
    have he := vecLen_nonneg e
    have hη := vecLen_nonneg η
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right hKΛ he) h1 h2 (mul_nonneg hΛp.le he))
      hr0.le) hη) hN
  have hCEφ := hCE κ Λ X'' q b φ hκ hΛ1 hX1 hqΛ h.isH1Loc h.equation
    (fun e => h.growth e) hgoodΛ hweak
  -- a square inside an ellipse of comparable area
  have hsq : ∀ T : ℝ, 0 < T → (square T).toSet ⊆ ellipse q 0 T ∧
      0 < (volume (square T).toSet).toReal ∧
      (volume (ellipse q 0 T)).toReal ≤ (3 * Λ) ^ 2 * (volume (square T).toSet).toReal := by
    intro T hT
    refine ⟨square_subset_ellipse hqΛ hT, ?_, ?_⟩
    · rw [volume_square hT.le]
      positivity
    · rw [volume_square hT.le, ← mul_pow]
      exact volume_ellipse_le hqΛ hΛ1 hT
  refine ⟨h.isH1Loc, h.equation, fun e => ⟨3 * Λ * (Cc * Λ ^ m * vecLen e), ?_⟩, fun e => ?_,
    fun e η₀ => ?_, fun e η₀ => ?_⟩
  · filter_upwards [tendsto_three_pow.eventually_ge_atTop X''] with k hk
    set T : ℝ := 3 ^ k with hT
    have hT0 : 0 < T := pow_pos three_pos _
    obtain ⟨h1, h2, h3⟩ := hsq T hT0
    obtain ⟨hdom, hbd⟩ := ellipse_isDomain hqΛ T
    have h4 : ellipse q 0 T ⊆ (square (3 * Λ * T)).toSet := by
      refine ellipse_subset_square hqΛ hΛp.le hT0.le ?_
      have := mul_pos hΛp hT0
      linarith
    have h5 := energyNorm_le_of_subset b (square (3 * Λ * T)) (by
        change 0 < 3 * Λ * T
        positivity) hdom.1.measurableSet h4
      (memLp_potential hdom hbd h.isH1Loc e).2 h1 h2 (by positivity : (0 : ℝ) ≤ 3 * Λ) h3
    exact h5.trans (mul_le_mul_of_nonneg_left ((hCEφ e).1 T hk) (by positivity))
  · have h0 := ((hCEφ e).2.comp tendsto_three_pow).const_mul (3 * Λ)
    rw [mul_zero] at h0
    refine squeeze_zero (fun k => mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (fun k => ?_) h0
    change ((3 : ℝ) ^ k)⁻¹ * _ ≤ 3 * Λ * (((3 : ℝ) ^ k)⁻¹ * _)
    set T : ℝ := 3 ^ k with hT
    have hT0 : 0 < T := pow_pos three_pos _
    obtain ⟨h1, h2, h3⟩ := hsq T hT0
    obtain ⟨hdom, hbd⟩ := ellipse_isDomain hqΛ T
    have : IsFiniteMeasure (volume.restrict (ellipse q 0 T)) :=
      isFiniteMeasure_restrict.2 hbd.measure_lt_top.ne
    have hφE := (memLp_potential hdom hbd h.isH1Loc e).1
    set av : ℝ := volumeAverage (ellipse q 0 T) (φ.valAt e) with hav
    have h4 := l2Norm_le_of_subset (f := fun x => φ.valAt e x - av)
      (hφE.sub (memLp_const av)) h1 hbd.measure_lt_top.ne h2
      (by positivity : (0 : ℝ) ≤ 3 * Λ) h3
    have h5 := oscNorm_le_l2Norm_sub (square T).volume_ne_top
      (hφE.mono_measure (Measure.restrict_mono h1 le_rfl)) av
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h5.trans h4) (inv_nonneg.2 hT0.le)
  · exact tendsto_of_weak c hq hκ hX0 (mul_nonneg hK0 (vecLen_nonneg e)) (vecLen_nonneg η₀)
      fun r hr ψ => (hK e r hr ψ η₀).1
  · exact tendsto_of_weak c hq hκ hX0 (mul_nonneg hK0 (vecLen_nonneg e)) (vecLen_nonneg η₀)
      fun r hr ψ => (hK e r hr ψ η₀).2

/-- `l:prod` for the term with the derivative of the cutoff: the arithmetic. -/
theorem prod_arith {θ N α T A B β W S : ℝ} (hθ0 : 0 ≤ θ) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hT : 0 < T) (hA : A = N * α * T) (hB0 : 0 ≤ B) (hB : B ≤ T * β) (hβ : 0 ≤ β)
    (hW : 0 ≤ W) (hS : S ≤ W * (A + A ^ (1 - θ) * B ^ θ)) :
    T⁻¹ * S ≤ W * (N * α + (N * α) ^ (1 - θ) * β ^ θ) := by
  have hNα : 0 ≤ N * α := mul_nonneg hN hα
  have h1 : A ^ (1 - θ) * B ^ θ ≤ T * ((N * α) ^ (1 - θ) * β ^ θ) := by
    have h2 : B ^ θ ≤ T ^ θ * β ^ θ := by
      rw [← Real.mul_rpow hT.le hβ]
      exact Real.rpow_le_rpow hB0 hB hθ0
    have h3 : A ^ (1 - θ) = (N * α) ^ (1 - θ) * T ^ (1 - θ) := by
      rw [hA, Real.mul_rpow hNα hT.le]
    have h4 : T ^ (1 - θ) * T ^ θ = T := by
      rw [← Real.rpow_add hT, sub_add_cancel, Real.rpow_one]
    refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hA ▸ mul_nonneg hNα hT.le) _)).trans
      (le_of_eq ?_)
    rw [h3]
    linear_combination (N * α) ^ (1 - θ) * β ^ θ * h4
  rw [inv_mul_le_iff₀ hT]
  refine hS.trans ?_
  have h5 : A + A ^ (1 - θ) * B ^ θ ≤ T * (N * α + (N * α) ^ (1 - θ) * β ^ θ) := by
    rw [mul_add]
    exact add_le_add (le_of_eq (by rw [hA]; ring)) h1
  exact (mul_le_mul_of_nonneg_left h5 hW).trans (le_of_eq (by ring))

/-- The term with `∇φ_e` tends to zero. -/
theorem tendsto_cutoff_grad (c : Cutoff) {γ Λ CP : ℝ} (hγ1 : γ < 1) (hCP : 0 ≤ CP)
    (hP : ∀ (Λ : ℝ) (Q : Cube 2) (a a' : CoeffSpace 2), IsGood γ Λ Q a →
      a' = a ∨ a' = transposeCoeff a →
      ∀ w w' f : H1Function Q.toSet, IsWeakSol a.field Q.toSet w.grad →
        IsWeakSol a'.field Q.toSet w'.grad →
        (f.grad =ᵐ[volume.restrict Q.toSet] w'.grad ∨
          (fun x => matVecMul rot (f.grad x)) =ᵐ[volume.restrict Q.toSet]
            fun x => matVecMul (a'.field x) (w'.grad x)) →
        ∀ (p : Vec 2) (c₀ N L : ℝ) (η : Vec 2 → ℝ), (∀ x ∈ Q.toSet, |η x| ≤ N) →
          (∀ x ∈ Q.toSet, ∀ y ∈ Q.toSet, |η x - η y| ≤ L * vecLen (x - y)) →
          ∀ b : BlockVec 2,
            let v : Vec 2 → ℝ := fun x => f.toFun x + vecDot p x + c₀
            let A : ℝ := N * l2Norm Q.toSet v
            let B : ℝ := √Λ * Q.side *
              (N * (pairNorm a'.field Q.toSet (solPair a'.field w'.grad) + vecLen p) +
                L * l2Norm Q.toSet v)
            |volumeAverage Q.toSet
                fun x => η x * v x * blockVecDot b (solPair a.field w.grad x)| ≤
              CP * √Λ * pairLen b * pairNorm a.field Q.toSet (solPair a.field w.grad) *
                (A + A ^ (1 - 1 / (2 - γ)) * B ^ (1 / (2 - γ))))
    {a₁ b : CoeffSpace 2} {abar₁ bbar : Mat 2} {φ₁ φ₂ : Potential} (h₁ : Family c a₁ abar₁ φ₁)
    (h₂ : Family c b bbar φ₂) (hrel : a₁ = b ∨ a₁ = transposeCoeff b)
    (hgood : ∀ᶠ k : ℕ in atTop, IsGood γ Λ (square (3 ^ k)) b) (e e' : Vec 2) :
    Tendsto (fun k : ℕ => volumeAverage (square (3 ^ k)).toSet fun x =>
      c.at_ (3 ^ k) x * vecDot (φ₁.gradAt e x) (matVecMul (b.field x) (e' + φ₂.gradAt e' x)))
      atTop (𝓝 0) := by
  obtain ⟨B₁, hB₁⟩ := h₁.bounded e
  obtain ⟨B₂, hB₂⟩ := h₂.bounded e'
  have hN : 0 ≤ c.N := zero_le_one.trans c.one_le_N
  set θ : ℝ := 1 / (2 - γ) with hθ
  have h2γ : 0 < 2 - γ := by linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one h2γ]
    linarith
  set α : ℕ → ℝ := fun k =>
    ((3 : ℝ) ^ k)⁻¹ * oscNorm (square (3 ^ k)).toSet (φ₁.valAt e) with hα
  have hα0 : Tendsto α atTop (𝓝 0) := h₁.sublinear e
  set β : ℝ := √Λ * (c.N * (√2 * B₁ + vecLen e) + c.N) with hβ
  set W : ℝ := CP * √Λ * (√2 * B₂) with hW
  have hlim : Tendsto (fun k => 2 * (W * (c.N * α k + (c.N * α k) ^ (1 - θ) * β ^ θ)))
      atTop (𝓝 0) := by
    have h1 := hα0.const_mul c.N
    rw [mul_zero] at h1
    have h2 := h1.rpow_const (p := 1 - θ) (Or.inr (by linarith))
    rw [Real.zero_rpow (by linarith : 1 - θ ≠ 0)] at h2
    have h3 := ((h1.add (h2.mul_const (β ^ θ))).const_mul W).const_mul 2
    simpa using h3
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hB₁, hB₂, hgood, hα0.eventually_le_const zero_lt_one]
    with k hk1 hk2 hkg hkα
  have hαk : α k = ((3 : ℝ) ^ k)⁻¹ * oscNorm (square (3 ^ k)).toSet (φ₁.valAt e) := rfl
  set T : ℝ := 3 ^ k with hT
  have hT0 : 0 < T := pow_pos three_pos _
  have hdom := square_isDomain hT0
  have hbd : Bornology.IsBounded (square T).toSet := Cube.isBounded _
  have hfin : volume (square T).toSet ≠ ⊤ := Cube.volume_ne_top _
  have : IsFiniteMeasure (volume.restrict (square T).toSet) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨u1, hu1, hdu1⟩ := exists_affineAdd hdom hbd h₁.isH1Loc e
  obtain ⟨u2, hu2, hdu2⟩ := exists_affineAdd hdom hbd h₂.isH1Loc e'
  obtain ⟨w, hw, hdw⟩ := exists_h1_potential hdom hbd h₁.isH1Loc e
  set c₀ : ℝ := volumeAverage (square T).toSet (φ₁.valAt e) with hc₀
  have hφm := (memLp_potential hdom hbd h₁.isH1Loc e).1
  obtain ⟨v, hv, hdv⟩ : ∃ v : Homogenization.H1Function (square T).toSet,
      v.toFun = (fun x => w.toFun x - c₀) ∧ v.grad = w.grad := by
    refine ⟨w + Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain hdom
      (contDiff_const (c := -c₀)), ?_, ?_⟩
    · funext x
      exact (sub_eq_add_neg _ _).symm
    · funext x
      change w.grad x + (fun i => (fderiv ℝ (fun _ : Vec 2 => -c₀) x)
        (Homogenization.basisVec i)) = w.grad x
      rw [fderiv_fun_const]
      exact add_zero _
  set J : Vec 2 → Vec 2 := fun x => matVecMul (b.field x) (e' + φ₂.gradAt e' x) with hJ
  have hgm := (memLp_potential hdom hbd h₂.isH1Loc e').2
  have hJm : MemLp J 2 (volume.restrict (square T).toSet) :=
    (P3.energy_of_subset_cube b (square T) hT0 (Cube.measurableSet _) subset_rfl hgm).1
  have hdiv : ∀ ψ : Vec 2 → ℝ, IsLocalTest (square T).toSet ψ →
      ∫ x in (square T).toSet, vecDot (J x) (grad ψ x) = 0 := fun ψ hψ =>
    P3.isWeakSol_mono (h₂.sol e') (Set.subset_univ (square T).toSet) ψ hψ
  have hc₀m : MemLp (fun x => w.toFun x - c₀) 2 (volume.restrict (square T).toSet) := by
    rw [hw]
    exact hφm.sub (memLp_const c₀)
  have hparts := integral_cutoff_grad_eq c hT0 w hJm hdiv hc₀m v hv hdv
  rw [hdw, hw] at hparts
  -- the two terms
  have hZ1 : pairNorm a₁.field (square T).toSet (solPair a₁.field u1.grad) ≤ √2 * B₁ := by
    rw [hdu1, (energy_facts a₁ (square T) hT0 (Cube.measurableSet _) subset_rfl
      (memLp_potential hdom hbd h₁.isH1Loc e).2).2.2]
    exact mul_le_mul_of_nonneg_left hk1 (Real.sqrt_nonneg _)
  have hZ2 : pairNorm b.field (square T).toSet (solPair b.field u2.grad) ≤ √2 * B₂ := by
    rw [hdu2, (energy_facts b (square T) hT0 (Cube.measurableSet _) subset_rfl hgm).2.2]
    exact mul_le_mul_of_nonneg_left hk2 (Real.sqrt_nonneg _)
  have hB₁0 : 0 ≤ √2 * B₁ := (Real.sqrt_nonneg _).trans hZ1
  have hB₂0 : 0 ≤ √2 * B₂ := (Real.sqrt_nonneg _).trans hZ2
  have hW0 : 0 ≤ W := by
    rw [hW]
    exact mul_nonneg (mul_nonneg hCP (Real.sqrt_nonneg _)) hB₂0
  have he := vecLen_nonneg e
  have hβ0 : 0 ≤ β := by
    rw [hβ]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (mul_nonneg hN (add_nonneg hB₁0 he)) hN)
  have hterm : ∀ i : Fin 2,
      |T⁻¹ * volumeAverage (square T).toSet (fun x =>
        fderiv ℝ c.η (T⁻¹ • x) (Pi.single i 1) * (φ₁.valAt e x - c₀) * J x i)| ≤
      W * (c.N * α k + (c.N * α k) ^ (1 - θ) * β ^ θ) := by
    intro i
    have h := hP Λ (square T) b a₁ hkg hrel u2 u1 u1
      (hdu2 ▸ P3.isWeakSol_mono (h₂.sol e') (Set.subset_univ _))
      (hdu1 ▸ P3.isWeakSol_mono (h₁.sol e) (Set.subset_univ _))
      (Or.inl (ae_eq_refl _)) (-e) (-c₀) c.N (c.N / T)
      (fun x => fderiv ℝ c.η (T⁻¹ • x) (Pi.single i 1)) (fun x _ => c.deriv_le i _)
      (fun x _ y _ => by
        refine (c.deriv_lip i _ _).trans ?_
        have h1 : ‖x - y‖ ≤ vecLen (x - y) := by
          rw [pi_norm_le_iff_of_nonneg (vecLen_nonneg _)]
          intro j
          rw [Real.norm_eq_abs, vecLen]
          refine Real.abs_le_sqrt ?_
          rw [sq]
          exact Finset.single_le_sum (f := fun k => (x - y) k * (x - y) k)
            (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
        rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hT0.le, div_eq_mul_inv,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hT0.le)) hN)
      (0, Pi.single i 1)
    have ev : ∀ x, u1.toFun x + vecDot (-e) x + -c₀ = φ₁.valAt e x - c₀ := by
      intro x
      rw [hu1]
      simp only [vecDot, Fin.sum_univ_two, Pi.neg_apply]
      ring
    have eb : ∀ x, blockVecDot (0, Pi.single i 1) (solPair b.field u2.grad x) = J x i := by
      intro x
      rw [hdu2]
      fin_cases i <;> simp [blockVecDot, solPair, vecDot, hJ]
    have eL : pairLen ((0, Pi.single i 1) : BlockVec 2) = 1 := by
      fin_cases i <;> simp [pairLen, vecNormSq, vecDot]
    have ep : vecLen (-e) = vecLen e := by
      simp [vecLen, vecNormSq, vecDot]
    simp only [ev, eb, eL, ep, mul_one] at h
    have eosc : l2Norm (square T).toSet (fun x => φ₁.valAt e x - c₀) = α k * T := by
      rw [hαk, mul_comm T⁻¹, inv_mul_cancel_right₀ hT0.ne']
      rfl
    rw [eosc] at h
    have hα00 : 0 ≤ α k := by
      rw [hαk]
      exact mul_nonneg (inv_nonneg.2 hT0.le) (Real.sqrt_nonneg _)
    set Z1 : ℝ := pairNorm a₁.field (square T).toSet (solPair a₁.field u1.grad) with hZ1d
    set Z2 : ℝ := pairNorm b.field (square T).toSet (solPair b.field u2.grad) with hZ2d
    have hZ10 : 0 ≤ Z1 := Real.sqrt_nonneg _
    have eB : √Λ * (square T).side * (c.N * (Z1 + vecLen e) + c.N / T * (α k * T)) =
        T * (√Λ * (c.N * (Z1 + vecLen e) + c.N * α k)) := by
      change √Λ * T * _ = _
      field_simp
    rw [eB] at h
    have hBle : T * (√Λ * (c.N * (Z1 + vecLen e) + c.N * α k)) ≤ T * β := by
      refine mul_le_mul_of_nonneg_left ?_ hT0.le
      rw [hβ]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.sqrt_nonneg _)
      · exact mul_le_mul_of_nonneg_left (add_le_add hZ1 le_rfl) hN
      · exact mul_le_of_le_one_right hN hkα
    have h' := h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hZ2 (mul_nonneg hCP (Real.sqrt_nonneg _)))
      (add_nonneg (mul_nonneg hN (mul_nonneg hα00 hT0.le))
        (mul_nonneg (Real.rpow_nonneg (mul_nonneg hN (mul_nonneg hα00 hT0.le)) _)
          (Real.rpow_nonneg (mul_nonneg hT0.le (mul_nonneg (Real.sqrt_nonneg _)
            (add_nonneg (mul_nonneg hN (add_nonneg hZ10 he)) (mul_nonneg hN hα00)))) _))))
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hT0.le)]
    exact prod_arith hθ0 hN hα00 hT0 (mul_assoc c.N (α k) T).symm (mul_nonneg hT0.le
      (mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg (mul_nonneg hN (add_nonneg hZ10 he)) (mul_nonneg hN hα00)))) hBle hβ0 hW0 h'
  have htot : (volumeAverage (square T).toSet fun x =>
        c.at_ T x * vecDot (φ₁.gradAt e x) (J x)) =
      -∑ i : Fin 2, T⁻¹ * volumeAverage (square T).toSet (fun x =>
        fderiv ℝ c.η (T⁻¹ • x) (Pi.single i 1) * (φ₁.valAt e x - c₀) * J x i) := by
    have h1 : ∀ i : Fin 2, (∫ x in (square T).toSet,
          fderiv ℝ (c.at_ T) x (Pi.single i 1) * (φ₁.valAt e x - c₀) * J x i) =
        T⁻¹ * ∫ x in (square T).toSet,
          fderiv ℝ c.η (T⁻¹ • x) (Pi.single i 1) * (φ₁.valAt e x - c₀) * J x i := by
      intro i
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [c.fderiv_at]
      ring
    unfold volumeAverage
    rw [hparts]
    simp only [h1, Fin.sum_univ_two]
    ring
  change ‖volumeAverage (square T).toSet fun x =>
    c.at_ T x * vecDot (φ₁.gradAt e x) (J x)‖ ≤ _
  rw [htot, norm_neg, Real.norm_eq_abs, Fin.sum_univ_two, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))

end HDHC.Plane.P5
