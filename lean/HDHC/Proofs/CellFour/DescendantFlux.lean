module

public import HDHC.Proofs.CellFour.ContactRefinement
public import HDHC.Proofs.CellFour.DescendantFlux.Density
public import HDHC.Proofs.CellFour.DescendantFlux.Taylor
public import HDHC.Proofs.CellFour.DescendantTest.Refinement
public import HDHC.Statements.CellFour.DescendantFlux

/-!
# (3.12): the flux of a nonlinear test through a cutoff

Target `HDHC.DescendantFlux.Stmt`, from `ContactRefinement.Stmt`. In the unit cell the flux
is the limit of the tests `(χ - χ(0)) W` at the meshes `3^{-k}`, less a part that the energy
controls. A Taylor step leaves the current of `χ - χ(0)` against the potential of `W`, and Lemma 3.1
bounds it.
-/

@[expose] public section

open MeasureTheory Filter Topology HDHC.PatchTestsAux

namespace HDHC.CellB.DescendantFlux

open DescendantTest

/-- One mesh: the current of `(χ - χ(0)) W(z)` against `z`. -/
theorem mesh_bound {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
      HasDescendantBound γ ρ H (unitCell 0) a → ∀ k : ℕ, 1 ≤ k → ∀ Λ : CellMap d k,
        IsCellRobinMap a.field 0 Λ → ∀ (m : ℕ) (z : Terminal d k → Volt m) (W : Volt m → Volt m)
          (Φ : Volt m → ℝ) (χ : Vec d → ℝ) (L C₁ K N : ℝ), 0 ≤ L → 0 < C₁ → 0 < K → 0 < N →
            (∀ b, HasGradientAt Φ (W b) b) → (∀ b b', ‖W b - W b'‖ ≤ L * ‖b - b'‖) →
            (∀ b, ‖W (areaMean z + b)‖ ≤ C₁ * (N + ‖b‖)) → ContDiff ℝ (⊤ : ℕ∞) χ →
            (∀ x ∈ closedCell d, ‖iteratedFDeriv ℝ 1 χ x‖ ≤ K) →
            (∀ x ∈ closedCell d, ‖iteratedFDeriv ℝ 2 χ x‖ ≤ K) →
              |pairing Λ (fun x => (χ x.point - χ 0) • W (z x)) z| ≤ K * L * energy Λ z +
                K * C₁ * (c * H ^ c * ((√(ρ * energy Λ z) + N) * √(ρ * energy Λ z))) := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨c, hc, hP⟩ := PatchTests.proof d hd γ h0 h1 (2 * d) (by linarith) 1
  refine ⟨c, hc, ?_⟩
  intro ρ H hρ hH a ha k hk Λ hΛ m z W Φ χ L C₁ K N hL hC hK hN hΦ hWL hWg hχ hχ1 hχ2
  have hnet := (robin_isNetwork RobinNetwork.proof CellContacts.proof a 0 hΛ).1
  set q := areaMean z with hq
  set v : Terminal d k → Volt m := fun x => z x - q with hv
  have hE : energy (ρ • Λ) v = ρ * energy Λ z := by
    rw [energy_smul, hv, energy_sub_const hnet]
  have hE0 : 0 ≤ ρ * energy Λ z := mul_nonneg (by linarith) (hnet.energy_nonneg z)
  have hmean : areaMean v = 0 := by
    rw [hv, areaMean_sub, ← hq, areaMean_const (by omega), sub_self]
  set e := √(ρ * energy Λ z) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hη : ∀ x : Terminal d k, |χ x.point - χ 0| ≤ K := fun x =>
    abs_sub_zero_le hK.le hχ (fun y hy => by rw [← norm_iteratedFDeriv_one]; exact hχ1 y hy)
      x.point_mem
  have hT := abs_pairing_smul_sub_le hnet hΦ hWL hη z
  have hlip : ∀ (_ : Unit) (s t : Volt m), |C₁⁻¹ * Φ (q + s) - C₁⁻¹ * Φ (q + t)| ≤
      ((e + N) + ‖s‖ + ‖t‖) * ‖s - t‖ := by
    intro _ s t
    have hg : ∀ b, HasGradientAt (fun b => C₁⁻¹ * Φ (q + b)) (C₁⁻¹ • W (q + b)) b := fun b => by
      have h2 := (hΦ (q + b)).hasFDerivAt.comp b ((hasFDerivAt_id b).const_add q)
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      exact h2.const_mul C₁⁻¹
    refine (NonlinearTestAux.abs_sub_le_of_gradient_growth hg zero_le_one (M := e + N)
      (fun b => ?_) s t).trans_eq (by rw [one_mul])
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hC.le), inv_mul_le_iff₀ hC, one_mul]
    exact (hWg b).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  have h := hP ρ H hρ hH 0 a ha k 0 hk (Nat.zero_le _) Λ hΛ Unit _ _
    (isPatchFamily hd hK hχ hχ1 hχ2) m v (e + N) (fun _ b => C₁⁻¹ * Φ (q + b)) hmean
    (by linarith) (by
      rw [hE, ← Real.sq_sqrt hE0]
      exact pow_le_pow_left₀ he0 (by linarith) 2) hlip
  have hm : mesh 0 ^ (-((1 + γ) / 2)) = 1 := by simp [mesh]
  have hpos : ∀ x : Terminal d k, (unitCell (0 : Fin d → ℤ)).position x = x.point := fun x => by
    rw [NonlinearTestAux.position_eq]
    funext i
    simp [intVec]
  have hpair : pairing Λ (fun x : Terminal d k => K⁻¹ * (χ x.point - χ 0))
      (fun x => C₁⁻¹ * Φ (z x)) =
        (K * C₁)⁻¹ * pairing Λ (fun x : Terminal d k => χ x.point - χ 0) (fun x => Φ (z x)) := by
    simp only [pairing, Finset.mul_sum, RCLike.inner_apply, conj_trivial, mul_inv]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp only [Finset.univ_unique, Finset.sum_singleton, hpos, hv, add_sub_cancel] at h
  rw [hpair, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hK hC)), inv_mul_le_iff₀ (mul_pos hK hC),
    hm, mul_one] at h
  have hE' : energy (ρ • Λ) (fun x => z x - q) = ρ * energy Λ z := hE
  rw [hE', ← he] at h
  have h3 := abs_sub_abs_le_abs_sub (pairing Λ (fun x => (χ x.point - χ 0) • W (z x)) z)
    (pairing Λ (fun x : Terminal d k => χ x.point - χ 0) fun x => Φ (z x))
  linarith

/-- The unit cell with a bound `ρ ≥ 1` and positive constants `B`, `C₁`, `K`. -/
theorem unitCell_bound_of_pos (hCR : ContactRefinement.Stmt) {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
      HasDescendantBound γ ρ H (unitCell 0) a →
        ∀ (m : ℕ) (u : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet),
          (∀ i, IsWeakSolution a.field (u i)) →
          ∀ (W : Volt m → Volt m) (Φ : Volt m → ℝ) (χ : Vec d → ℝ) (L B C₁ K : ℝ), 0 ≤ L → 0 < B →
            0 < C₁ → 0 < K → ContDiff ℝ (⊤ : ℕ∞) W → (∀ b, HasGradientAt Φ (W b) b) →
            (∀ b b', ‖W b - W b'‖ ≤ L * ‖b - b'‖) →
            (∀ b, ‖W b‖ ≤ B +
              C₁ * ‖b - voltAverage (unitCell (0 : Fin d → ℤ)).toBox.toSet u‖) →
            ContDiff ℝ (⊤ : ℕ∞) χ → (∀ x ∈ closedCell d, ‖iteratedFDeriv ℝ 1 χ x‖ ≤ K) →
            (∀ x ∈ closedCell d, ‖iteratedFDeriv ℝ 2 χ x‖ ≤ K) →
              |∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet,
                fluxDensity a.field (fun _ => W) χ u x| ≤
                c * K * (L * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u + H ^ c *
                  √(ρ * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u) * (B + C₁ *
                    √(ρ * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc, hN⟩ := mesh_bound hd h0 h1
  obtain ⟨c', hc', hM⟩ := norm_traceMean_sub_le hd h0 h1
  have hcc : 1 ≤ c * c' := one_le_mul_of_one_le_of_one_le hc hc'
  refine ⟨3 * c * c', by linarith, ?_⟩
  intro ρ H hρ hH a ha m
  have hR := exists_refinement (m := m) hCR a
  have hM := hM ρ H hρ hH a ha m
  have hcl := openCell_subset (d := d)
  set O := (unitCell (0 : Fin d → ℤ)).toBox with hO
  intro u hu W Φ χ L B C₁ K hL hB hC hK hW hΦ hWL hWg hχ hχ1 hχ2
  obtain ⟨g, Λ, z, hg, hΛ, hz, hlimW, hlimE⟩ := hR u hu
  set S := gradEnergy O.toSet a.field u with hS'
  set p := voltAverage O.toSet u with hp
  set q : Volt m := traceMean g
  have hM := hM u g hu hg
  have hS : 0 ≤ S := gradEnergy_nonneg a u
  have hχ1' : ∀ x ∈ closedCell d, ‖fderiv ℝ χ x‖ ≤ K := fun x hx => by
    rw [← norm_iteratedFDeriv_one]; exact hχ1 x hx
  have hχ0 : ∀ x ∈ closedCell d, |χ x - χ 0| ≤ K := fun x hx => abs_sub_zero_le hK.le hχ hχ1' hx
  -- the growth of the test
  have hgrow : ∀ i, HasLinearGrowth (closedCell d) (K * L) (K * (B + C₁ + C₁ * ‖p‖))
      fun x b => ((χ x - χ 0) • W b) i := by
    intro i
    have hc1 : ∀ w : Volt m, |w i| ≤ ‖w‖ := fun w => PiLp.norm_apply_le w i
    have hsm : IsSmoothMap fun (x : Vec d) (b : Volt m) => ((χ x - χ 0) • W b) i :=
      ContDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
        (((hχ.comp contDiff_fst).sub contDiff_const).smul (hW.comp contDiff_snd))
    refine hasLinearGrowth hsm (by positivity) (by positivity) (fun x hx b b' => ?_)
      fun x hx y hy b => ?_
    · rw [← PiLp.sub_apply, ← smul_sub]
      refine (hc1 _).trans ?_
      rw [norm_smul, mul_assoc]
      exact mul_le_mul (hχ0 x hx) (hWL b b') (norm_nonneg _) hK.le
    · rw [← PiLp.sub_apply, ← sub_smul, sub_sub_sub_cancel_right]
      refine (hc1 _).trans ?_
      rw [norm_smul]
      have e1 : B + C₁ * ‖b - p‖ ≤ (B + C₁ + C₁ * ‖p‖) * (1 + ‖b‖) := by
        have h2 := mul_le_mul_of_nonneg_left (norm_sub_le b p) hC.le
        have h3 : 0 ≤ (B + C₁ * ‖p‖) * ‖b‖ := by positivity
        nlinarith
      calc ‖χ x - χ y‖ * ‖W b‖
          ≤ (K * ‖x - y‖) * ((B + C₁ + C₁ * ‖p‖) * (1 + ‖b‖)) :=
            mul_le_mul (abs_sub_le hχ hχ1' hx hy) ((hWg b).trans e1) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
  have hlim := hlimW (fun x b => (χ x - χ 0) • W b) _ _ (((hχ.comp contDiff_fst).sub
    contDiff_const).smul (hW.comp contDiff_snd)) hgrow
  -- the limit of the meshes
  set N := B / C₁ + ‖q - p‖ with hNdef
  have hN0 : 0 < N := by positivity
  have hC1N : C₁ * N = B + C₁ * ‖q - p‖ := by rw [hNdef]; field_simp
  have hsq : Tendsto (fun k => √(ρ * energy (Λ k) (z k))) atTop (𝓝 √(ρ * S)) :=
    (hlimE.const_mul ρ).sqrt
  have hfin : |∫ x in O.toSet, testDensity a.field (fun x b => (χ x - χ 0) • W b) u x| ≤
      K * L * S + K * C₁ * (c * H ^ c * ((√(ρ * S) + N) * √(ρ * S))) := by
    refine le_of_tendsto_of_tendsto hlim.abs ((hlimE.const_mul _).add
      (((((hsq.add_const N).mul hsq)).const_mul _).const_mul _)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine hN ρ H hρ hH a ha k hk (Λ k) (hΛ k) m (z k) W Φ χ L C₁ K N hL hC hK hN0 hΦ hWL
      (fun b => ?_) hχ hχ1 hχ2
    rw [hz]
    refine (hWg _).trans ?_
    have h2 : ‖q + b - p‖ ≤ ‖q - p‖ + ‖b‖ := by
      rw [add_sub_right_comm]; exact norm_add_le _ _
    rw [mul_add, hC1N]
    linarith [mul_le_mul_of_nonneg_left h2 hC.le]
  -- the two parts of the density
  have i1 := integrable_testDensity a hW hL hWL u
  have i1' : Integrable (fun x => (χ x - χ 0) * testDensity a.field (fun _ => W) u x)
      (volume.restrict O.toSet) := by
    refine i1.bdd_mul (c := K) (hχ.continuous.sub continuous_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem O.measurableSet_toSet] with x hx using hχ0 x (hcl hx)
  have i2 := integrable_fluxDensity a hW.continuous hWL hχ (fun x hx => hχ1' x (hcl hx)) u
  have hsplit : ∫ x in O.toSet, testDensity a.field (fun x b => (χ x - χ 0) • W b) u x =
      (∫ x in O.toSet, (χ x - χ 0) * testDensity a.field (fun _ => W) u x) +
        ∫ x in O.toSet, fluxDensity a.field (fun _ => W) χ u x := by
    rw [← integral_add i1' i2]
    exact integral_congr_ae (Eventually.of_forall fun x => testDensity_cutoff a.field hW hχ u x)
  have hpart : |∫ x in O.toSet, (χ x - χ 0) * testDensity a.field (fun _ => W) u x| ≤
      K * L * S := by
    have e1 : K * L * S = ∫ x in O.toSet, K * L *
        ∑ i, vecDot ((u i).grad x) (matVecMul (a.field x) ((u i).grad x)) :=
      (integral_const_mul _ _).symm
    rw [e1, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((integrable_finsetSum _ fun i _ => integrable_energy a (u i)).const_mul _) ?_
    obtain ⟨-, lam, Lam, hell⟩ := C6.isEllipticOn_coeff a O
    filter_upwards [hell, ae_restrict_mem O.measurableSet_toSet] with x hx hxO
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (hχ0 x (hcl hxO)) (abs_testDensity_le hW hΦ hL hWL u fun ξ =>
      (mul_nonneg hx.1.le (vecNormSq_nonneg ξ)).trans (hx.2.2.1 ξ)) (norm_nonneg _) hK.le
  have hJ : |∫ x in O.toSet, fluxDensity a.field (fun _ => W) χ u x| ≤
      2 * (K * L * S) + K * C₁ * (c * H ^ c * ((√(ρ * S) + N) * √(ρ * S))) := by
    rw [hsplit] at hfin
    rw [abs_le] at hfin hpart ⊢
    constructor <;> linarith [hfin.1, hfin.2, hpart.1, hpart.2]
  refine hJ.trans ?_
  -- the constants
  set e := √(ρ * S)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := by linarith
  have hHc : 0 ≤ H ^ c := Real.rpow_nonneg (by linarith) _
  have hcH : 1 ≤ c' * H := one_le_mul_of_one_le_of_one_le hc' hH
  have h2 : C₁ * (e + N) ≤ 3 * (c' * H) * (B + C₁ * e) := by
    have h4 := mul_le_mul_of_nonneg_left hM hC.le
    have h5 : 0 ≤ C₁ * e := mul_nonneg hC.le he
    nlinarith [mul_le_mul_of_nonneg_right hcH h5, mul_le_mul_of_nonneg_right hcH hB.le]
  have h6 : H ^ c * H ≤ H ^ (3 * c * c') := by
    rw [← Real.rpow_add_one (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hH
      (by nlinarith [mul_le_mul_of_nonneg_left hc' hc0])
  have h7 : K * C₁ * (c * H ^ c * ((e + N) * e)) ≤
      3 * c * c' * K * (H ^ (3 * c * c') * e * (B + C₁ * e)) := by
    calc K * C₁ * (c * H ^ c * ((e + N) * e)) = K * c * H ^ c * e * (C₁ * (e + N)) := by ring
      _ ≤ K * c * H ^ c * e * (3 * (c' * H) * (B + C₁ * e)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 3 * c * c' * K * ((H ^ c * H) * e * (B + C₁ * e)) := by ring
      _ ≤ 3 * c * c' * K * (H ^ (3 * c * c') * e * (B + C₁ * e)) := by gcongr
  have h8 : 0 ≤ K * L * S := by positivity
  rw [mul_add]
  refine add_le_add ?_ h7
  nlinarith [mul_le_mul_of_nonneg_right hcc h8]

theorem fluxDensity_pull {d m : ℕ} {U V : Set (Vec d)} {c : Vec d} {r : ℝ} (hr : 0 < r)
    (hV : V = (fun x => c + r • x) ⁻¹' U) (a : CoeffSpace d) (u : Fin m → H1Function U)
    (W : Volt m → Volt m) (χ : Vec d → ℝ) :
    ∫ x in V, fluxDensity (dilateCoeff c r hr a).field (fun _ b => W (r • b))
        (fun y => χ (c + r • y)) (fun i => pull hr hV (u i)) x =
      r * ((r ^ d)⁻¹ * ∫ x in U, fluxDensity a.field (fun _ => W) χ u x) := by
  rw [← setIntegral_affine hr hV, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (dilateCoeff_field c r hr a)] with x hx
  simp only [fluxDensity, hx, pull_grad, valueOf_pull, fderiv_affine, Finset.mul_sum, vecDot,
    _root_.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem iteratedFDeriv_affine {d : ℕ} {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (c : Vec d)
    {r : ℝ} (hr : 0 < r) (k : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ k (fun y => χ (c + r • y)) x‖ =
      r ^ k * ‖iteratedFDeriv ℝ k χ (c + r • x)‖ := by
  have h : ContDiff ℝ k fun y => χ (c + y) :=
    (hχ.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast le_top)
  rw [congrFun (iteratedFDeriv_comp_const_smul r h) x, iteratedFDeriv_comp_add_left, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr.le k)]

end HDHC.CellB.DescendantFlux

namespace HDHC

open CellB.DescendantTest CellB.DescendantFlux in
/-- (3.12), from the refinement of the contacts. -/
theorem DescendantFlux.proof_of (hCR : ContactRefinement.Stmt) : DescendantFlux.Stmt := by
  intro d hd γ h0 h1
  obtain ⟨c, hc, h⟩ := CellB.DescendantFlux.unitCell_bound_of_pos hCR hd h0 h1
  refine ⟨c, hc, ?_⟩
  intro ρ H hρ hH a ha D hD m u hu W Φ χ L B C₁ K hL hB hC hW hΦ hWL hWg hχ hχK
  have hs : 0 < D.side := hD.side_pos one_pos
  have hV := toSet_eq_preimage hs
  obtain ⟨hρ', ha'⟩ := descendantBound h0 hρ ha hD hs
  have hcube := cubeSize_eq (γ := γ) (ρ := ρ) hs a u
  have hav : D.side • voltAverage (unitCell (0 : Fin d → ℤ)).toBox.toSet
      (fun i => pull hs hV (u i)) = voltAverage D.toSet u := voltAverage_pull hs hV u
  have hK0 : 0 ≤ K := le_trans (by positivity)
    (hχK _ (affine_mem_closedSet hs zero_mem_closedCell))
  set s := D.side
  have key := fun (t : ℝ) (ht : 0 < t) =>
    h (ρ * s ^ (-γ)) H hρ' hH _ ha' m _ (fun i => isWeakSolution_pull hs hV a (hu i))
      (fun b => W (s • b)) (fun b => s⁻¹ * Φ (s • b)) (fun y => χ (D.center + s • y))
      (s * L) (B + t) (s * C₁ + t) (s * K + t) (by positivity) (by positivity) (by positivity)
      (by positivity) (hW.comp (contDiff_id.const_smul s))
      (fun b => by
        have h2 := (hΦ (s • b)).hasFDerivAt.comp b ((hasFDerivAt_id b).const_smul s)
        rw [hasGradientAt_iff_hasFDerivAt]
        refine (h2.const_mul s⁻¹).congr_fderiv ?_
        ext w
        simp [hs.ne'])
      (fun b b' => (hWL _ _).trans_eq (by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]; ring))
      (fun b => (hWg _).trans (by
        rw [← hav, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]
        nlinarith [mul_nonneg ht.le (norm_nonneg
          (b - voltAverage (unitCell (0 : Fin d → ℤ)).toBox.toSet fun i => pull hs hV (u i)))]))
      (hχ.comp (contDiff_const.add (contDiff_id.const_smul s)))
      (fun x hx => by
        have h2 := hχK _ (affine_mem_closedSet hs hx)
        rw [iteratedFDeriv_affine hχ _ hs, pow_one]
        have h3 := mul_nonneg hs.le (norm_nonneg (iteratedFDeriv ℝ 2 χ (D.center + s • x)))
        nlinarith [mul_le_mul_of_nonneg_left h2 hs.le, mul_nonneg hs.le h3])
      (fun x hx => by
        have h2 := hχK _ (affine_mem_closedSet hs hx)
        rw [iteratedFDeriv_affine hχ _ hs]
        have h3 := mul_nonneg hs.le (norm_nonneg (iteratedFDeriv ℝ 1 χ (D.center + s • x)))
        nlinarith [mul_le_mul_of_nonneg_left h2 hs.le])
  rw [hcube]
  change |∫ x in D.toBox.toSet, fluxDensity a.field (fun _ => W) χ u x| ≤
    c * K * (s * L * gradEnergy D.toBox.toSet a.field u + _)
  generalize √(ρ * s ^ (-γ) * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet
    (dilateCoeff D.center s hs a).field fun i => pull hs hV (u i)) = e at key ⊢
  -- the limit of the positive constants
  set J' := ∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet, fluxDensity
    (dilateCoeff D.center s hs a).field (fun _ b => W (s • b)) (fun y => χ (D.center + s • y))
      (fun i => pull hs hV (u i)) x with hJ'
  set E' := gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet
    (dilateCoeff D.center s hs a).field fun i => pull hs hV (u i) with hE'
  have hlim : |J'| ≤ c * (s * K) * (s * L * E' + H ^ c * e * (B + s * C₁ * e)) := by
    have hcont : Continuous fun t : ℝ => c * (s * K + t) *
        (s * L * E' + H ^ c * e * (B + t + (s * C₁ + t) * e)) := by fun_prop
    have h2 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [add_zero] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using key t ht
  rw [hJ', fluxDensity_pull hs hV a u W χ, hE', gradEnergy_pull hs hV a u, abs_mul, abs_mul,
    abs_of_pos hs, abs_of_pos (inv_pos.2 (pow_pos hs d))] at hlim
  have hp : s ^ d = s * s ^ (d - 1) := (mul_pow_sub_one (by omega) s).symm
  have hp' : 0 < s ^ (d - 1) := pow_pos hs _
  refine le_of_mul_le_mul_left ?_ (mul_pos hs (inv_pos.2 (pow_pos hs d)))
  rw [mul_assoc]
  refine hlim.trans_eq ?_
  rw [hp]
  field_simp
  simp only [s]
  ring

theorem DescendantFlux.proof : DescendantFlux.Stmt := DescendantFlux.proof_of ContactRefinement.proof

end HDHC
