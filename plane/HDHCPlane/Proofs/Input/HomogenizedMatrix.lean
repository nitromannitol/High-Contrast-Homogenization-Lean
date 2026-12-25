import HDHCPlane.Proofs.Cube.DualCube
import HDHCPlane.Proofs.Input.HomogenizedMatrix.DivCurl
import HDHCPlane.Statements.Input.HomogenizedMatrix

/-!
# Lemma `l:abar`, proof

Target `HDHC.Plane.HomogenizedMatrix.Stmt`, node S13. The limit (e:pl.divcurl), taken for `𝐛 = 𝐚ᵀ`
in two ways, gives `ā* = āᵀ`. For `𝐛 = 𝐚` it bounds the energy on the squares, and `l:dualcube` on
the `2 √Π`-good squares then gives `|e|² + |ā e|² ≤ C √Π e · s̄ e`.
-/

open MeasureTheory Filter
open scoped Topology

namespace HDHC.Plane

namespace P5

/-- (e:pl.divcurl): the limit of `⨍ η_T (e + ∇φ_e) · 𝐛 (e' + ∇φ'_{e'})`. -/
theorem tendsto_divcurl (c : Cutoff) {γ Λ CP : ℝ} (hγ1 : γ < 1) (hCP : 0 ≤ CP)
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
      c.at_ (3 ^ k) x * vecDot (e + φ₁.gradAt e x) (matVecMul (b.field x) (e' + φ₂.gradAt e' x)))
      atTop (𝓝 (c.mass * vecDot e (matVecMul bbar e'))) := by
  have h1 := h₂.flux_tendsto e' e
  have h2 := tendsto_cutoff_grad c hγ1 hCP hP h₁ h₂ hrel hgood e e'
  have h3 := (h1.add h2).const_add (c.mass * vecDot e (matVecMul bbar e'))
  rw [add_zero, add_zero] at h3
  refine h3.congr fun k => ?_
  set T : ℝ := 3 ^ k with hT
  have hT0 : 0 < T := pow_pos three_pos _
  have hdom := square_isDomain hT0
  have hbd : Bornology.IsBounded (square T).toSet := Cube.isBounded _
  have : IsFiniteMeasure (volume.restrict (square T).toSet) :=
    isFiniteMeasure_restrict.2 (Cube.volume_ne_top _)
  have hg1 := (memLp_potential hdom hbd h₁.isH1Loc e).2
  have hg2 := (memLp_potential hdom hbd h₂.isH1Loc e').2
  have hJ := (P3.energy_of_subset_cube b (square T) hT0 (Cube.measurableSet _) subset_rfl hg2).1
  have hgrad : MemLp (φ₁.gradAt e) 2 (volume.restrict (square T).toSet) := by
    refine (hg1.sub (memLp_const e)).ae_eq (Eventually.of_forall fun x => ?_)
    simp
  set J : Vec 2 → Vec 2 := fun x => matVecMul (b.field x) (e' + φ₂.gradAt e' x) with hJd
  have hdot : ∀ (F : Vec 2 → Vec 2), MemLp F 2 (volume.restrict (square T).toSet) →
      Integrable (fun x => c.at_ T x * vecDot e (F x)) (volume.restrict (square T).toSet) := by
    intro F hF
    have h := P2.integrable_vecDot_of_memLp (memLp_const e) hF
    exact h.bdd_mul (c := 1) (c.contDiff_at T).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ c.at_ T x from c.nonneg _)]
        exact c.le_one _)
  have i1 := hdot (fun x => J x - matVecMul bbar e') (hJ.sub (memLp_const _))
  have i2 : Integrable (fun x => c.at_ T x * vecDot (φ₁.gradAt e x) (J x))
      (volume.restrict (square T).toSet) :=
    (P2.integrable_vecDot_of_memLp hgrad hJ).bdd_mul (c := 1)
      (c.contDiff_at T).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ c.at_ T x from c.nonneg _)]
        exact c.le_one _)
  have i0 : Integrable (fun x => c.at_ T x * vecDot e (matVecMul bbar e'))
      (volume.restrict (square T).toSet) :=
    ((c.contDiff_at T).continuous.integrable_of_hasCompactSupport
      (c.hasCompactSupport_at hT0)).restrict.mul_const _
  have e1 : (fun x => c.at_ T x * vecDot (e + φ₁.gradAt e x) (J x)) = fun x =>
      c.at_ T x * vecDot e (matVecMul bbar e') +
        (c.at_ T x * vecDot e (J x - matVecMul bbar e') +
          c.at_ T x * vecDot (φ₁.gradAt e x) (J x)) := by
    funext x
    simp only [vecDot, _root_.Pi.add_apply, _root_.Pi.sub_apply, Fin.sum_univ_two]
    ring
  have e0 : volumeAverage (square T).toSet (fun x => c.at_ T x * vecDot e (matVecMul bbar e')) =
      c.mass * vecDot e (matVecMul bbar e') := by
    rw [← c.volumeAverage_at hT0]
    unfold volumeAverage
    rw [integral_mul_const, mul_assoc]
  have i12 : Integrable (fun x => c.at_ T x * vecDot e (J x - matVecMul bbar e') +
      c.at_ T x * vecDot (φ₁.gradAt e x) (J x)) (volume.restrict (square T).toSet) := i1.add i2
  rw [e1, ← e0]
  unfold volumeAverage
  rw [integral_add i0 i12, integral_add i1 i2]
  ring

end P5

theorem HomogenizedMatrix.proof : HomogenizedMatrix.Stmt := by
  intro γ hγ0 hγ1
  obtain ⟨CP, hCP1, hP⟩ := ProductCube.proof γ hγ0 hγ1
  obtain ⟨CD, hCD1, hD⟩ := DualCube.proof γ hγ0 hγ1
  obtain ⟨c⟩ := P5.nonempty_cutoff
  have hN : 0 ≤ c.N := zero_le_one.trans c.one_le_N
  have hCP : 0 ≤ CP := zero_le_one.trans hCP1
  set C₁ : ℝ := 81 * 18 * 2 * CD ^ 2 * (1 + 2 * c.N) ^ 2 with hC₁
  refine ⟨max 1 C₁, le_max_left _ _, ?_⟩
  intro κ C₀ Pi hκ hPi a abar abar' X X' φ φ' hs hs' hI hI' hgood
  set X'' : ℝ := max X X' with hX''
  set Λ₀ : ℝ := 2 * √Pi with hΛ₀
  have hgood'' : ∀ i : ℤ, X'' ≤ (3 : ℝ) ^ i → IsGood γ Λ₀ (latticeCube 0 i) a := fun i hi =>
    hgood i ((le_max_left _ _).trans hi)
  have F : P5.Family c a abar φ :=
    P5.family_of_isCorrector c hγ0 hγ1 hκ hs hI (le_max_left _ _) hgood''
  have F' : P5.Family c (transposeCoeff a) abar' φ' :=
    P5.family_of_isCorrector c hγ0 hγ1 hκ hs' hI' (le_max_right _ _)
      fun i hi => (hgood'' i hi).transpose
  have hsq : ∀ᶠ k : ℕ in atTop, IsGood γ Λ₀ (P5.square (3 ^ k)) a := by
    filter_upwards [P5.tendsto_three_pow.eventually_ge_atTop X''] with k hk
    have h := hgood'' k (by rwa [zpow_natCast])
    rwa [P5.latticeCube_zero, zpow_natCast] at h
  have hsq' : ∀ᶠ k : ℕ in atTop, IsGood γ Λ₀ (P5.square (3 ^ k)) (transposeCoeff a) :=
    hsq.mono fun k hk => hk.transpose
  have hmass := c.ninth_le_mass
  have hmass1 := c.mass_le_one
  have hmass0 : 0 < c.mass := lt_of_lt_of_le (by norm_num) hmass
  -- `ā* = āᵀ`
  have htr : ∀ e e' : Vec 2,
      vecDot e (matVecMul abar' e') = vecDot e' (matVecMul abar e) := by
    intro e e'
    have h1 := P5.tendsto_divcurl c hγ1 hCP hP F F' (Or.inr
      (transposeCoeff_transposeCoeff a).symm) hsq' e e'
    have h2 := P5.tendsto_divcurl c hγ1 hCP hP F' F (Or.inr rfl) hsq e' e
    have h3 : Tendsto (fun k : ℕ => volumeAverage (P5.square (3 ^ k)).toSet fun x =>
        c.at_ (3 ^ k) x * vecDot (e + φ.gradAt e x)
          (matVecMul ((transposeCoeff a).field x) (e' + φ'.gradAt e' x)))
        atTop (𝓝 (c.mass * vecDot e' (matVecMul abar e))) := by
      refine h2.congr fun k => volumeAverage_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (transposeCoeff_field a)] with x hx
      rw [hx, P5.vecDot_matVecMul_transpose (a.field x).transpose, Matrix.transpose_transpose]
      congr 1
      simp only [vecDot, Fin.sum_univ_two]
      ring
    exact mul_left_cancel₀ hmass0.ne' (tendsto_nhds_unique h1 h3)
  have habar' : abar' = abar.transpose := by
    ext i j
    have h := htr (_root_.Pi.single i 1) (_root_.Pi.single j 1)
    have e : ∀ (M : Mat 2) (i j : Fin 2),
        vecDot (_root_.Pi.single i 1) (matVecMul M (_root_.Pi.single j 1)) = M i j := by
      intro M i j
      rw [vecDot_eq_dotProduct, matVecMul_eq_mulVec, Matrix.mulVec_single_one,
        single_one_dotProduct]
      rfl
    rw [e, e] at h
    exact h
  -- the bound `|e|² + |ā e|² ≤ C √Π e · ā e`
  have hkey : ∀ e : Vec 2, vecNormSq e + vecNormSq (matVecMul abar e) ≤
      C₁ * √Pi * vecDot e (matVecMul abar e) := by
    intro e
    set bb : BlockVec 2 := (e, matVecMul abar e) with hbb
    set E : ℝ := vecDot e (matVecMul abar e) with hE
    set S : ℝ := vecNormSq e + vecNormSq (matVecMul abar e) with hS
    have hS0 : 0 ≤ S := add_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)
    have hE0 : 0 ≤ E := by
      have h : E = vecDot e (matVecMul (symmPart abar) e) := by
        simp only [hE, symmPart, vecDot, matVecMul, Fin.sum_univ_two]
        ring
      rw [h]
      have h1 := hs.posSemidef.dotProduct_mulVec_nonneg e
      rw [star_trivial] at h1
      exact h1
    -- the two limits
    set L : ℕ → ℝ := fun k => volumeAverage (P5.square (3 ^ k)).toSet fun x =>
      c.at_ (3 ^ k) x * blockVecDot bb (solPair a.field (fun y => e + φ.gradAt e y) x) with hL
    set D : ℕ → ℝ := fun k => volumeAverage (P5.square (3 ^ k)).toSet fun x =>
      c.at_ (3 ^ k) x * vecDot (e + φ.gradAt e x) (matVecMul (a.field x) (e + φ.gradAt e x))
      with hDd
    have hDlim : Tendsto D atTop (𝓝 (c.mass * E)) :=
      P5.tendsto_divcurl c hγ1 hCP hP F F (Or.inl rfl) hsq e e
    have hfacts : ∀ T : ℝ, 0 < T →
        MemLp (fun x => e + φ.gradAt e x) 2 (volume.restrict (P5.square T).toSet) ∧
        MemLp (fun x => matVecMul (a.field x) (e + φ.gradAt e x)) 2
          (volume.restrict (P5.square T).toSet) := by
      intro T hT0
      have hg := (P5.memLp_potential (P5.square_isDomain hT0) (Cube.isBounded _) F.isH1Loc e).2
      exact ⟨hg, (P3.energy_of_subset_cube a (P5.square T) hT0 (Cube.measurableSet _)
        subset_rfl hg).1⟩
    have hcut : ∀ (T : ℝ) (f : Vec 2 → ℝ), Integrable f (volume.restrict (P5.square T).toSet) →
        Integrable (fun x => c.at_ T x * f x) (volume.restrict (P5.square T).toSet) := by
      intro T f hf
      exact hf.bdd_mul (c := 1) (c.contDiff_at T).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (show 0 ≤ c.at_ T x from c.nonneg _)]
          exact c.le_one _)
    have hLlim : Tendsto L atTop (𝓝 (c.mass * S)) := by
      have h1 := F.grad_tendsto e e
      have h2 := F.flux_tendsto e (matVecMul abar e)
      have h3 := (h1.add h2).const_add (c.mass * S)
      rw [add_zero, add_zero] at h3
      refine h3.congr fun k => ?_
      set T : ℝ := 3 ^ k with hT
      have hT0 : 0 < T := pow_pos three_pos _
      have : IsFiniteMeasure (volume.restrict (P5.square T).toSet) :=
        isFiniteMeasure_restrict.2 (Cube.volume_ne_top _)
      obtain ⟨hg, hj⟩ := hfacts T hT0
      have hgrad : MemLp (φ.gradAt e) 2 (volume.restrict (P5.square T).toSet) := by
        refine (hg.sub (memLp_const e)).ae_eq (Eventually.of_forall fun x => ?_)
        simp
      have i1 := hcut T _ (P2.integrable_vecDot_of_memLp (memLp_const e) hgrad)
      have i2 := hcut T (fun x => vecDot (matVecMul abar e)
          (matVecMul (a.field x) (e + φ.gradAt e x) - matVecMul abar e))
        (P2.integrable_vecDot_of_memLp (memLp_const _) (hj.sub (memLp_const _)))
      have i0 : Integrable (fun x => c.at_ T x * S) (volume.restrict (P5.square T).toSet) :=
        ((c.contDiff_at T).continuous.integrable_of_hasCompactSupport
          (c.hasCompactSupport_at hT0)).restrict.mul_const _
      have e1 : (fun x => c.at_ T x *
            blockVecDot bb (solPair a.field (fun y => e + φ.gradAt e y) x)) = fun x =>
          c.at_ T x * S + (c.at_ T x * vecDot e (φ.gradAt e x) +
            c.at_ T x * vecDot (matVecMul abar e)
              (matVecMul (a.field x) (e + φ.gradAt e x) - matVecMul abar e)) := by
        funext x
        simp only [hbb, hS, blockVecDot, solPair, vecNormSq, vecDot, _root_.Pi.add_apply,
          _root_.Pi.sub_apply, Fin.sum_univ_two]
        ring
      have e0 : volumeAverage (P5.square T).toSet (fun x => c.at_ T x * S) = c.mass * S := by
        rw [← c.volumeAverage_at hT0]
        unfold volumeAverage
        rw [integral_mul_const, mul_assoc]
      have i12 : Integrable (fun x => c.at_ T x * vecDot e (φ.gradAt e x) +
          c.at_ T x * vecDot (matVecMul abar e)
            (matVecMul (a.field x) (e + φ.gradAt e x) - matVecMul abar e))
          (volume.restrict (P5.square T).toSet) := i1.add i2
      change _ = volumeAverage (P5.square T).toSet fun x => c.at_ T x *
        blockVecDot bb (solPair a.field (fun y => e + φ.gradAt e y) x)
      rw [e1, ← e0]
      unfold volumeAverage
      rw [integral_add i0 i12, integral_add i1 i2]
      ring
    -- duality on the squares, with the energy of the larger square
    set M : ℝ := CD * √Λ₀ * √S * (1 + 2 * c.N) with hM
    have hM0 : 0 ≤ M := by
      have : 0 ≤ CD := zero_le_one.trans hCD1
      positivity
    have hbound : ∀ᶠ k : ℕ in atTop, |L k| ≤ M * √(18 * D (k + 1)) := by
      filter_upwards [hsq] with k hk
      set T : ℝ := 3 ^ k with hT
      have hT0 : 0 < T := pow_pos three_pos _
      have hT3 : (3 : ℝ) ^ (k + 1) = 3 * T := by
        rw [pow_succ, mul_comm]
      have hdom := P5.square_isDomain hT0
      have hbd : Bornology.IsBounded (P5.square T).toSet := Cube.isBounded _
      obtain ⟨u, hu, hdu⟩ := P5.exists_affineAdd hdom hbd F.isH1Loc e
      set ψ : H1Function (P5.square T).toSet := H1Function.ofLib
        (Homogenization.H1Function.ofContDiffOnIsOpenBoundedConvexDomain hdom
          ((c.contDiff_at T).of_le (by simp))) with hψ
      have h := hD Λ₀ (P5.square T) a hk u (hdu ▸ P3.isWeakSol_mono (F.sol e)
        (Set.subset_univ _)) ψ bb
      have hψf : ψ.toFun = c.at_ T := rfl
      rw [hψf, hdu, c.volumeAverage_at hT0] at h
      change |L k| ≤ CD * √Λ₀ * pairLen bb *
        (|c.mass| + T * l2NormVec (P5.square T).toSet ψ.grad) *
        pairNorm a.field (P5.square T).toSet (solPair a.field fun y => e + φ.gradAt e y) at h
      have hlen : pairLen bb = √S := rfl
      have hgradψ : T * l2NormVec (P5.square T).toSet ψ.grad ≤ 2 * c.N := by
        have h1 : l2NormVec (P5.square T).toSet ψ.grad ≤ 2 * c.N / T := by
          refine (Real.sqrt_le_left (by positivity)).2 ?_
          have h2 : ∀ x, vecNormSq (ψ.grad x) ≤ 2 * (c.N / T) ^ 2 := fun x =>
            c.vecNormSq_grad_at_le T x
          have h3 : ∫ x in (P5.square T).toSet, vecNormSq (ψ.grad x) ≤
              ∫ _ in (P5.square T).toSet, 2 * (c.N / T) ^ 2 :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => vecNormSq_nonneg _)
              (integrableOn_const (Cube.volume_ne_top _)) (Eventually.of_forall h2)
          rw [setIntegral_const, measureReal_def, P5.volume_square hT0.le, smul_eq_mul] at h3
          rw [volumeAverage, P5.volume_square hT0.le, inv_mul_le_iff₀ (by positivity)]
          refine h3.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          have e4 : (2 * c.N / T) ^ 2 = 4 * (c.N / T) ^ 2 := by ring
          rw [e4]
          linarith [sq_nonneg (c.N / T)]
        refine (mul_le_mul_of_nonneg_left h1 hT0.le).trans (le_of_eq ?_)
        rw [mul_div_cancel₀ _ hT0.ne']
      -- the energy
      have h3T : 0 < 3 * T := by positivity
      obtain ⟨hg3, _⟩ := hfacts (3 * T) h3T
      have hsub : (P5.square T).toSet ⊆ (P5.square (3 * T)).toSet :=
        P5.square_mono (by linarith)
      set G : Vec 2 → Vec 2 := fun y => e + φ.gradAt e y with hG
      set W : Vec 2 → ℝ := fun x => vecDot (G x) (matVecMul (symmPart (a.field x)) (G x))
        with hW
      have hsymm : ∀ x, vecDot (G x) (matVecMul (a.field x) (G x)) = W x := fun x => by
        simp only [hW, symmPart, vecDot, matVecMul, Fin.sum_univ_two]
        ring
      have hD3 : D (k + 1) = volumeAverage (P5.square (3 * T)).toSet
          fun x => c.at_ (3 * T) x * W x := by
        simp only [hDd, hT3]
        exact congrArg _ (funext fun x => congrArg _ (hsymm x))
      obtain ⟨hWi, hWnn, _⟩ := P5.energy_facts a (P5.square (3 * T)) h3T
        (Cube.measurableSet _) subset_rfl hg3
      have hener : energyNorm a.field (P5.square T).toSet G ^ 2 ≤ 9 * D (k + 1) := by
        have hWnnT : ∀ᵐ x ∂volume.restrict (P5.square T).toSet, 0 ≤ W x :=
          ae_restrict_of_ae_restrict_of_subset hsub hWnn
        rw [show energyNorm a.field (P5.square T).toSet G ^ 2 =
          volumeAverage (P5.square T).toSet W from
          Real.sq_sqrt (P5.volumeAverage_nonneg hWnnT), hD3]
        have h1 : ∫ x in (P5.square T).toSet, W x ≤
            ∫ x in (P5.square (3 * T)).toSet, c.at_ (3 * T) x * W x := by
          have h2 : ∫ x in (P5.square T).toSet, W x =
              ∫ x in (P5.square T).toSet, c.at_ (3 * T) x * W x := by
            refine setIntegral_congr_fun (Cube.measurableSet _) fun x hx => ?_
            have h3 : c.at_ (3 * T) x = 1 := by
              refine c.eq_one _ ?_
              rw [pi_norm_le_iff_of_nonneg (by norm_num)]
              intro i
              have h4 := P5.mem_square.1 hx i
              rw [_root_.Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
                abs_of_pos h3T, inv_mul_le_iff₀ h3T]
              linarith
            change W x = c.at_ (3 * T) x * W x
            rw [h3, one_mul]
          rw [h2]
          refine setIntegral_mono_set (hcut _ _ hWi) ?_ hsub.eventuallyLE
          filter_upwards [hWnn] with x hx
          exact mul_nonneg (c.nonneg _) hx
        have e9 : 9 * volumeAverage (P5.square (3 * T)).toSet (fun x => c.at_ (3 * T) x * W x) =
            (T ^ 2)⁻¹ * ∫ x in (P5.square (3 * T)).toSet, c.at_ (3 * T) x * W x := by
          rw [volumeAverage, P5.volume_square h3T.le, mul_pow, mul_inv]
          ring
        rw [e9, volumeAverage, P5.volume_square hT0.le]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hZ : pairNorm a.field (P5.square T).toSet (solPair a.field G) ≤ √(18 * D (k + 1)) := by
        rw [(P5.energy_facts a (P5.square T) hT0 (Cube.measurableSet _) subset_rfl
          (hfacts T hT0).1).2.2, ← Real.sqrt_sq (P5.energyNorm_nonneg a.field
            (P5.square T).toSet G), ← Real.sqrt_mul zero_le_two]
        refine Real.sqrt_le_sqrt ?_
        linarith
      rw [hlen, abs_of_pos hmass0] at h
      refine h.trans (mul_le_mul ?_ hZ (Real.sqrt_nonneg _) hM0)
      rw [hM]
      refine mul_le_mul_of_nonneg_left (add_le_add hmass1 hgradψ) ?_
      have : 0 ≤ CD := zero_le_one.trans hCD1
      positivity
    have hlim : c.mass * S ≤ M * √(18 * (c.mass * E)) := by
      have h1 : Tendsto (fun k => |L k|) atTop (𝓝 |c.mass * S|) := hLlim.abs
      have h2 : Tendsto (fun k => M * √(18 * D (k + 1))) atTop (𝓝 (M * √(18 * (c.mass * E)))) :=
        (((hDlim.comp (tendsto_add_atTop_nat 1)).const_mul 18).sqrt).const_mul M
      have h3 := le_of_tendsto_of_tendsto h1 h2 hbound
      exact (le_abs_self _).trans h3
    -- conclusion
    have hfin : S / 9 ≤ M * √(18 * E) := by
      have h1 : 1 / 9 * S ≤ c.mass * S := mul_le_mul_of_nonneg_right hmass hS0
      have h2 : √(18 * (c.mass * E)) ≤ √(18 * E) := by
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact mul_le_of_le_one_left hE0 hmass1
      have h3 := mul_le_mul_of_nonneg_left h2 hM0
      linarith
    have hsq2 : S ^ 2 ≤ 81 * (CD ^ 2 * Λ₀ * S * (1 + 2 * c.N) ^ 2) * (18 * E) := by
      have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ S / 9) hfin 2
      have e5 : (M * √(18 * E)) ^ 2 = CD ^ 2 * Λ₀ * S * (1 + 2 * c.N) ^ 2 * (18 * E) := by
        have hΛ00 : 0 ≤ Λ₀ := by positivity
        rw [hM, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hΛ00, Real.sq_sqrt hS0,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 18 * E)]
      rw [e5] at h1
      linarith
    have hrhs : 0 ≤ C₁ * √Pi * E := by
      have : 0 ≤ C₁ := by positivity
      positivity
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact hrhs
    refine le_of_mul_le_mul_right ?_ h0
    rw [← sq]
    refine hsq2.trans (le_of_eq ?_)
    rw [hC₁, hΛ₀]
    ring
  -- the two bounds
  have hsqrt : 0 < √Pi := Real.sqrt_pos.2 (one_pos.trans_le hPi)
  have hC : 0 < max 1 C₁ := lt_max_of_lt_left one_pos
  have hkey' : ∀ e : Vec 2, vecNormSq e + vecNormSq (matVecMul abar e) ≤
      max 1 C₁ * √Pi * vecDot e (matVecMul abar e) := by
    intro e
    have h0 : 0 ≤ vecDot e (matVecMul abar e) := by
      have h : vecDot e (matVecMul abar e) = vecDot e (matVecMul (symmPart abar) e) := by
        simp only [symmPart, vecDot, matVecMul, Fin.sum_univ_two]
        ring
      rw [h]
      have h1 := hs.posSemidef.dotProduct_mulVec_nonneg e
      rw [star_trivial] at h1
      exact h1
    exact (hkey e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hsqrt.le) h0)
  refine ⟨habar', fun x => ?_, ?_⟩
  · have e1 : vecDot x (matVecMul (symmPart abar) x) = vecDot x (matVecMul abar x) := by
      simp only [symmPart, vecDot, matVecMul, Fin.sum_univ_two]
      ring
    rw [e1, ← mul_inv, inv_mul_le_iff₀ (mul_pos hC hsqrt)]
    exact (le_add_of_nonneg_right (vecNormSq_nonneg _)).trans (hkey' x)
  · have hK : 0 ≤ max 1 C₁ * √Pi := (mul_pos hC hsqrt).le
    have h : ∀ x : Vec 2, √(vecNormSq (matVecMul abar x)) ≤
        max 1 C₁ * √Pi * √(vecNormSq x) := by
      intro x
      set n : ℝ := √(vecNormSq x) with hn
      set m : ℝ := √(vecNormSq (matVecMul abar x)) with hm
      have hn0 : 0 ≤ n := Real.sqrt_nonneg _
      have hm0 : 0 ≤ m := Real.sqrt_nonneg _
      have h1 : vecNormSq (matVecMul abar x) = m ^ 2 :=
        (Real.sq_sqrt (vecNormSq_nonneg _)).symm
      have h2 : vecDot x (matVecMul abar x) ≤ n * m :=
        (le_abs_self _).trans (P5.abs_vecDot_le_sqrt _ _)
      have h3 : m ^ 2 ≤ max 1 C₁ * √Pi * (n * m) := by
        rw [← h1]
        exact (le_add_of_nonneg_left (vecNormSq_nonneg _)).trans
          ((hkey' x).trans (mul_le_mul_of_nonneg_left h2 hK))
      rcases hm0.eq_or_lt with h0 | h0
      · rw [← h0]
        exact mul_nonneg hK hn0
      refine le_of_mul_le_mul_right ?_ h0
      rw [← sq, mul_assoc (max 1 C₁ * √Pi)]
      exact h3
    unfold opNorm
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
    have h4 := h v.ofLp
    have e2 : ∀ w : Vec 2, √(vecNormSq w) = ‖WithLp.toLp 2 w‖ := fun w => by
      rw [← norm_toLp_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [e2, e2] at h4
    exact h4

end HDHC.Plane
