module

public import HDHC.Proofs.CellFour.ContactRefinement
public import HDHC.Proofs.CellFour.DescendantTest.Refinement
public import HDHC.Statements.CellFour.DescendantTest

/-!
# (3.11): a nonlinear test on a descendant

Target `HDHC.DescendantTest.Stmt`, from `ContactRefinement.Stmt`. The unit cell comes first:
there the test is a limit of the tests `NonlinearTest.Stmt` at the meshes `3^{-k}`. A descendant is
the image of the unit cell under a dilation.
-/

@[expose] public section

open MeasureTheory Filter Topology HDHC.PatchTestsAux

namespace HDHC.CellB.DescendantTest

/-- The unit cell with a bound `ρ ≥ 1` and a positive constant `C₁`. -/
theorem unitCell_bound_of_pos (hCR : ContactRefinement.Stmt) {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
      HasDescendantBound γ ρ H (unitCell 0) a →
        ∀ (m : ℕ) (u : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet),
          (∀ i, IsWeakSolution a.field (u i)) →
          ∀ (W : Vec d → Volt m → Volt m) (L B C₁ : ℝ), 0 ≤ L → 0 ≤ B → 0 < C₁ →
            IsSmoothMap W → IsVoltageGradientOn (closedCell d) W →
            (∀ x ∈ closedCell d, ∀ b b', ‖W x b - W x b'‖ ≤ L * ‖b - b'‖) →
            (∀ x ∈ closedCell d, ∀ y ∈ closedCell d, ∀ b, ‖W x b - W y b‖ ≤ eucDist x y *
              (B + C₁ * ‖b - voltAverage (unitCell (0 : Fin d → ℤ)).toBox.toSet u‖)) →
              |∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet, testDensity a.field W u x| ≤
                L * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u + c * H ^ c *
                  √(ρ * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u) *
                  (B + C₁ * √(ρ *
                    gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc, hN⟩ := NonlinearTest.proof d hd γ h0 h1
  obtain ⟨c', hc', hM⟩ := norm_traceMean_sub_le hd h0 h1
  refine ⟨3 * c * c', by nlinarith [mul_le_mul hc hc' zero_le_one (by linarith)], ?_⟩
  intro ρ H hρ hH a ha m
  have hR := exists_refinement (m := m) hCR a
  have hM := hM ρ H hρ hH a ha m
  set O := (unitCell (0 : Fin d → ℤ)).toBox with hO
  intro u hu W L B C₁ hL hB hC hW hWg hWv hWs
  obtain ⟨g, Λ, z, hg, hΛ, hz, hlimW, hlimE⟩ := hR u hu
  set S := gradEnergy O.toSet a.field u
  set p := voltAverage O.toSet u with hp
  set q : Volt m := traceMean g
  have hM := hM u g hu hg
  have hρ0 : 0 < ρ := by linarith
  have hS : 0 ≤ S := gradEnergy_nonneg a u
  -- the growth of `W`
  have hgrow : ∀ i, HasLinearGrowth (closedCell d) L (√d * (B + C₁ + C₁ * ‖p‖))
      fun x b => W x b i := by
    intro i
    have hc1 : ∀ w : Volt m, |w i| ≤ ‖w‖ := fun w => PiLp.norm_apply_le w i
    have hsm : IsSmoothMap fun x b => W x b i :=
      ContDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff hW
    refine hasLinearGrowth hsm hL (by positivity)
      (fun x hx b b' => (hc1 _).trans (hWv x hx b b')) fun x hx y hy b => ?_
    refine ((hc1 _).trans (hWs x hx y hy b)).trans ?_
    have e1 : B + C₁ * ‖b - p‖ ≤ (B + C₁ + C₁ * ‖p‖) * (1 + ‖b‖) := by
      have h2 := mul_le_mul_of_nonneg_left (norm_sub_le b p) hC.le
      have h3 : 0 ≤ (B + C₁ * ‖p‖) * ‖b‖ := by positivity
      nlinarith
    calc eucDist x y * (B + C₁ * ‖b - p‖)
        ≤ (√d * ‖x - y‖) * ((B + C₁ + C₁ * ‖p‖) * (1 + ‖b‖)) :=
          mul_le_mul (eucDist_le x y) e1 (by positivity) (by positivity)
      _ = _ := by ring
  have hlim := hlimW W L _ hW hgrow
  -- one mesh
  set N := B / C₁ + ‖q - p‖ with hNdef
  have hN0 : 0 ≤ N := by positivity
  obtain ⟨Φ, hΦ⟩ := hWg
  have mesh_bound : ∀ k, 1 ≤ k → |pairing (Λ k) (fun x => W x.point (z k x)) (z k)| ≤
      L * energy (Λ k) (z k) + c * H ^ c * C₁ * (√(ρ * energy (Λ k) (z k)) + N) *
        √(ρ * energy (Λ k) (z k)) := by
    intro k hk
    have hnet := (robin_isNetwork RobinNetwork.proof CellContacts.proof a 0 (hΛ k)).1
    set v : Terminal d k → Volt m := fun x => z k x - q with hv
    have hE : energy (ρ • Λ k) v = ρ * energy (Λ k) (z k) := by
      rw [energy_smul, hv, energy_sub_const hnet]
    have hmean : areaMean v = 0 := by
      rw [hv, areaMean_sub, hz, areaMean_const (by omega), sub_self]
    have hT : IsTestFunction C₁ L (√(energy (ρ • Λ k) v) + N) fun x b => W x (q + b) := by
      refine ⟨⟨fun x b => Φ x (q + b), fun x hx b => ?_⟩, fun x hx b b' => ?_,
        fun x hx y hy b => ?_⟩
      · rw [hasGradientAt_iff_hasFDerivAt]
        exact (hΦ x hx (q + b)).hasFDerivAt.comp b ((hasFDerivAt_id b).const_add q)
      · simpa using hWv x hx (q + b) (q + b')
      · refine (hWs x hx y hy _).trans ?_
        have h2 : ‖q + b - p‖ ≤ ‖q - p‖ + ‖b‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
        have h3 : C₁ * N = B + C₁ * ‖q - p‖ := by rw [hNdef]; field_simp
        have h4 := mul_nonneg hC.le (Real.sqrt_nonneg (energy (ρ • Λ k) v))
        have h5 : B + C₁ * ‖q + b - p‖ ≤ C₁ * (√(energy (ρ • Λ k) v) + N + ‖b‖) := by
          nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
        calc eucDist x y * (B + C₁ * ‖q + b - p‖) ≤ eucDist x y * _ :=
              mul_le_mul_of_nonneg_left h5 (eucDist_nonneg x y)
          _ = _ := by ring
    have h := hN ρ H hρ hH 0 a ha k hk (Λ k) (hΛ k) m v _ L C₁ _ hmean
      (le_add_of_nonneg_right hN0) hL hC.le hT
    have e : pairing (ρ • Λ k) (fun x => W x.point (q + v x)) v =
        ρ * pairing (Λ k) (fun x => W x.point (z k x)) (z k) := by
      simp only [hv, add_sub_cancel]
      rw [pairing_smul, pairing_sub_const_right hnet]
    rw [e, hE, abs_mul, abs_of_pos hρ0] at h
    refine le_of_mul_le_mul_left (h.trans_eq ?_) hρ0
    ring
  -- the limit
  have hsq : Tendsto (fun k => √(ρ * energy (Λ k) (z k))) atTop (𝓝 √(ρ * S)) :=
    (hlimE.const_mul ρ).sqrt
  have hfin : |∫ x in O.toSet, testDensity a.field W u x| ≤
      L * S + c * H ^ c * C₁ * (√(ρ * S) + N) * √(ρ * S) := by
    refine le_of_tendsto_of_tendsto hlim.abs
      ((hlimE.const_mul L).add (((hsq.add_const N).const_mul _).mul hsq)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk using mesh_bound k hk
  refine hfin.trans (add_le_add le_rfl ?_)
  -- the constants
  set e := √(ρ * S)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := by linarith
  have hHc : 0 ≤ H ^ c := Real.rpow_nonneg (by linarith) _
  have hcH : 1 ≤ c' * H := one_le_mul_of_one_le_of_one_le hc' hH
  have h2 : C₁ * (e + N) ≤ 3 * (c' * H) * (B + C₁ * e) := by
    have h3 : C₁ * N = B + C₁ * ‖q - p‖ := by rw [hNdef]; field_simp
    have h4 := mul_le_mul_of_nonneg_left hM hC.le
    have h5 : 0 ≤ C₁ * e := mul_nonneg hC.le he
    nlinarith [mul_le_mul_of_nonneg_right hcH h5, mul_le_mul_of_nonneg_right hcH hB]
  have h6 : H ^ c * H ≤ H ^ (3 * c * c') := by
    rw [← Real.rpow_add_one (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hH
      (by nlinarith [mul_le_mul_of_nonneg_left hc' hc0])
  calc c * H ^ c * C₁ * (e + N) * e = c * H ^ c * e * (C₁ * (e + N)) := by ring
    _ ≤ c * H ^ c * e * (3 * (c' * H) * (B + C₁ * e)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 3 * c * c' * (H ^ c * H) * e * (B + C₁ * e) := by ring
    _ ≤ 3 * c * c' * H ^ (3 * c * c') * e * (B + C₁ * e) := by gcongr

/-- The unit cell: `C₁ = 0` is the limit of `C₁ > 0`. -/
theorem unitCell_bound (hCR : ContactRefinement.Stmt) {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H → ∀ a : CoeffSpace d,
      HasDescendantBound γ ρ H (unitCell 0) a →
        ∀ (m : ℕ) (u : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet),
          (∀ i, IsWeakSolution a.field (u i)) →
          ∀ (W : Vec d → Volt m → Volt m) (L B C₁ : ℝ), 0 ≤ L → 0 ≤ B → 0 ≤ C₁ →
            IsSmoothMap W → IsVoltageGradientOn (closedCell d) W →
            (∀ x ∈ closedCell d, ∀ b b', ‖W x b - W x b'‖ ≤ L * ‖b - b'‖) →
            (∀ x ∈ closedCell d, ∀ y ∈ closedCell d, ∀ b, ‖W x b - W y b‖ ≤ eucDist x y *
              (B + C₁ * ‖b - voltAverage (unitCell (0 : Fin d → ℤ)).toBox.toSet u‖)) →
              |∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet, testDensity a.field W u x| ≤
                L * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u + c * H ^ c *
                  √(ρ * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u) *
                  (B + C₁ * √(ρ *
                    gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u)) := by
  obtain ⟨c, hc, h⟩ := unitCell_bound_of_pos hCR hd h0 h1
  refine ⟨c, hc, ?_⟩
  intro ρ H hρ hH a ha m u hu W L B C₁ hL hB hC hW hWg hWv hWs
  set S := gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field u
  have hcont : Continuous fun t : ℝ =>
      L * S + c * H ^ c * √(ρ * S) * (B + (C₁ + t) * √(ρ * S)) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  refine h ρ H hρ hH a ha m u hu W L B (C₁ + t) hL hB (by linarith) hW hWg hWv
    fun x hx y hy b => (hWs x hx y hy b).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (eucDist_nonneg x y)
  nlinarith [mul_nonneg ht'.le (norm_nonneg
    (b - voltAverage (unitCell (0 : Fin d → ℤ)).toBox.toSet u))]

end HDHC.CellB.DescendantTest

namespace HDHC

open CellB.DescendantTest in
/-- (3.11), from the refinement of the contacts. -/
theorem DescendantTest.proof_of (hCR : ContactRefinement.Stmt) : DescendantTest.Stmt := by
  intro d hd γ h0 h1
  obtain ⟨c, hc, h⟩ := unitCell_bound hCR hd h0 h1
  refine ⟨c, hc, ?_⟩
  intro ρ H hρ hH a ha D hD m u hu W L B C₁ hL hB hC hW hWg hWv hWs
  have hs : 0 < D.side := hD.side_pos one_pos
  have hV := toSet_eq_preimage hs
  obtain ⟨hρ', ha'⟩ := descendantBound h0 hρ ha hD hs
  set s := D.side
  obtain ⟨Φ, hΦ⟩ := hWg
  have hav : s • voltAverage (unitCell (0 : Fin d → ℤ)).toBox.toSet (fun i => pull hs hV (u i)) =
      voltAverage D.toSet u := voltAverage_pull hs hV u
  have key := h (ρ * s ^ (-γ)) H hρ' hH _ ha' m _ (fun i => isWeakSolution_pull hs hV a (hu i))
    (fun y b => W (D.center + s • y) (s • b)) (s * L) (s * B) (s ^ 2 * C₁) (by positivity)
    (by positivity) (by positivity)
    (hW.comp ((contDiff_const.add (contDiff_fst.const_smul s)).prodMk (contDiff_snd.const_smul s)))
    ⟨fun y b => s⁻¹ * Φ (D.center + s • y) (s • b), fun y hy b => by
      have h2 := (hΦ _ (affine_mem_closedSet hs hy) (s • b)).hasFDerivAt.comp b
        ((hasFDerivAt_id b).const_smul s)
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (h2.const_mul s⁻¹).congr_fderiv ?_
      ext w
      simp [hs.ne']
      rfl⟩
    (fun y hy b b' => (hWv _ (affine_mem_closedSet hs hy) _ _).trans_eq (by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]; ring))
    (fun x hx y hy b => (hWs _ (affine_mem_closedSet hs hx) _ (affine_mem_closedSet hs hy)
      _).trans_eq (by
        rw [eucDist_affine hs, ← hav, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le]; ring))
  rw [cubeSize_eq hs a u]
  rw [testDensity_pull hs hV a u W, abs_mul, abs_mul, abs_of_pos hs,
    abs_of_pos (inv_pos.2 (pow_pos hs d))] at key
  change |∫ x in D.toBox.toSet, testDensity a.field W u x| ≤
    L * gradEnergy D.toBox.toSet a.field u + _
  generalize √(ρ * s ^ (-γ) * gradEnergy (unitCell (0 : Fin d → ℤ)).toBox.toSet
    (dilateCoeff D.center s hs a).field fun i => pull hs hV (u i)) = e at key ⊢
  rw [gradEnergy_pull hs hV a u] at key
  have hp : s ^ d = s * s ^ (d - 1) := (mul_pow_sub_one (by omega) s).symm
  have hp' : 0 < s ^ (d - 1) := pow_pos hs _
  refine le_of_mul_le_mul_left ?_ (mul_pos hs (inv_pos.2 (pow_pos hs d)))
  rw [mul_assoc]
  refine key.trans_eq ?_
  rw [hp]
  field_simp
  simp only [s]
  ring

theorem DescendantTest.proof : DescendantTest.Stmt := DescendantTest.proof_of ContactRefinement.proof

end HDHC
