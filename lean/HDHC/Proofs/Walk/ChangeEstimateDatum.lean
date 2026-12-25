module

public import HDHC.Proofs.Walk.ChangeEstimate.Flux
public import HDHC.Proofs.Walk.ObservationDifference
public import HDHC.Statements.Walk.ChangeEstimateDatum

/-!
# `ChangeEstimateDatum.Stmt`: the change estimate for a common bounded datum

Hypotheses (statements of other packets): `GlobalNetwork.Stmt`, `AdjointSolution.Stmt` (the
equations for `u_i` and `w`), `AdjointObservation.Stmt` (the moments of `w`) and
`AreaOscillation.Stmt` (through (6.8) and (6.9)).
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace Change

variable {d n : ℕ}

/-- The massive equation for `u = R_t f₀` over the cells, and the boundedness of `u`. -/
theorem datum_facts (hG : GlobalNetwork.Stmt) (hS : AdjointSolution.Stmt) (hd : 1 ≤ d) {k : ℕ}
    {U κ₀ c₁ t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
    {m f₀ : Contact d n → ℝ} (ht : 1 ≤ t) (f : IsNetworkField U c₁ κ₀ A H)
    (s : IsSpeedMass c₁ k A H m) (hf₀ : f₀.support.Finite) :
    let u := (fieldWalk κ₀ A m t).resolvent f₀
    (∀ x, glueSum (fun z => A z *ᵥ cellVolt u z) x + t⁻¹ * m x * u x = t⁻¹ * m x * f₀ x) ∧
      ∃ M, ∀ x, |u x| ≤ M := by
  intro u
  have hA : ∀ z, IsNetwork (A z) := fun z => (f.regular z).isNetwork
  have G := hG d n hd A hA
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
  have hW := (G.2.2.2.2.2.2 U c₁ κ₀ t H m f ht0 s.area_le).1
  have hm : ∀ x, m x ≠ 0 := fun x =>
    ((contactArea_pos d n).trans_le (s.area_le x)).ne'
  have hg : (Function.support fun x => m x * f₀ x).Finite :=
    hf₀.subset (Function.support_mul_subset_right _ _)
  have h := hS (Fin d → ℤ) (Contact d n) _ hW _ hg
  have e : (fun y => m y * f₀ y / (fieldWalk κ₀ A m t).mass y) = f₀ := by
    funext y
    exact mul_div_cancel_left₀ _ (hm y)
  rw [e] at h
  obtain ⟨h1, ⟨b, hb⟩, -⟩ := h
  have hb' : ∀ x, |t * u x| ≤ b := hb
  refine ⟨fun x => ?_, b / t, fun x => ?_⟩
  · have h2 : (globalNet A).op (fun y => t * u y) x + 1 / t * m x * (t * u x) = m x * f₀ x :=
      h1 x
    have h3 : (globalNet A).op (fun y => t * u y) x =
        t * glueSum (fun z => A z *ᵥ cellVolt u z) x := by
      rw [G.2.2.1]
      have h4 : ∀ z, A z *ᵥ cellVolt (fun y => t * u y) z = t • (A z *ᵥ cellVolt u z) := by
        intro z
        rw [← mulVec_smul]; rfl
      simp only [h4, glueSum, Pi.smul_apply, smul_eq_mul]
      rw [← tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    rw [h3] at h2
    have ht' : t ≠ 0 := ht0.ne'
    field_simp at h2 ⊢
    linear_combination h2
  · rw [le_div_iff₀ ht0]
    have h5 := hb' x
    rwa [abs_mul, abs_of_pos ht0, mul_comm] at h5

end Change

open Change in
theorem ChangeEstimateDatum.proof_of (hG : GlobalNetwork.Stmt) (hS : AdjointSolution.Stmt)
    (hM : AdjointObservation.Stmt) (hA : AreaOscillation.Stmt) : ChangeEstimateDatum.Stmt := by
  intro d k₂ c₁ hd hc₁
  obtain ⟨CF, k, hCF, hk, hF⟩ := flux_terms hA d k₂ c₁ hd hc₁
  set C := CF + 2 * c₁ with hC
  refine ⟨C, k, by linarith, ?_⟩
  intro n U κ₀ A₁ A₂ H₁ H₂ m₁ m₂ f₁ f₂ s₁ s₂ O hO hgrow t f₀ B a c ht hf₀ hB hsupp h₁ h₂ s hW
    hsb u₁ u₂
  have hU1 := f₁.one_le_U
  have hU : 0 ≤ U := zero_le_one.trans hU1
  have hsU : 1 ≤ √U := Real.one_le_sqrt.2 hU1
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hμ : 0 ≤ t⁻¹ := inv_nonneg.2 ht0
  have hA₁ : ∀ z, IsNetwork (A₁ z) := fun z => (f₁.regular z).isNetwork
  have hA₂ : ∀ z, IsNetwork (A₂ z) := fun z => (f₂.regular z).isNetwork
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (s₁.area_le x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (s₂.area_le x)
  have ha : ∀ z ∉ B, a z = 0 := fun z hz => (hsupp z hz).1
  have hc : ∀ z ∉ B, c z = 0 := fun z hz => (hsupp z hz).2
  -- the two resolvents and the adjoint solution
  obtain ⟨he₁, M₁, hb₁⟩ := datum_facts hG hS hd ht f₁ s₁ hf₀
  obtain ⟨he₂, M₂, hb₂⟩ := datum_facts hG hS hd ht f₂ s₂ hf₀
  have he₁' : ∀ x, glueSum (fun z => A₁ z *ᵥ cellVolt u₁ z) x + t⁻¹ * m₁ x * u₁ x =
      t⁻¹ * m₁ x * f₀ x := he₁
  have he₂' : ∀ x, glueSum (fun z => A₂ z *ᵥ cellVolt u₂ z) x + t⁻¹ * m₂ x * u₂ x =
      t⁻¹ * m₂ x * f₀ x := he₂
  have glu₁ : IsLinGrowth u₁ := .of_bounded (M := M₁) hb₁
  have glu₂ : IsLinGrowth u₂ := .of_bounded (M := M₂) hb₂
  have glTu : IsLinGrowth (transfer O u₂) :=
    .of_bounded (M := M₂) (abs_transfer_le hd O hb₂)
  have glf : IsLinGrowth f₀ := by
    have hsum : Summable fun x => |f₀ x| :=
      summable_of_hasFiniteSupport (hf₀.subset fun x hx h => hx (by simp only [h, abs_zero]))
    exact .of_bounded (M := ∑' x, |f₀ x|) fun x =>
      hsum.le_tsum x fun _ _ => abs_nonneg _
  set o := Observation.flux a c with ho
  set w := o.adjoint κ₀ U t A₁ m₁ with hw'
  have hsrc : (glueSum (fluxSource U A₁ a c)).support.Finite :=
    support_glueSum_finite hB fun z hz => fluxSource_eq_zero (ha z hz) (hc z hz)
  obtain ⟨hw, hwe⟩ := adjoint_facts hG hS hM hd ht f₁ s₁ hsrc
  have hwdef : (fun x => t * (fieldWalk κ₀ (fun z => (A₁ z)ᵀ) m₁ t).resolvent
      (fun y => glueSum (fluxSource U A₁ a c) y / m₁ y) x) = w := rfl
  rw [hwdef] at hw hwe
  have hTw : IsRapid m₂ (transfer O w) := isRapid_transfer hd s₁.area_le s₂.area_le
    (fun z hz => (hO z hz).2) hgrow hw
  obtain ⟨sC, sS₂, e⟩ := change_identity hA₁ hA₂ f₁.rate_le f₂.rate_le s₁.area_le s₂.area_le
    (μ := t⁻¹) (O := O) (f := f₀) hw hTw hwe he₁' he₂' glu₁ glu₂ glTu glf
  -- the term with the datum
  have s5 := hw.summable_mul p₁ glf
  have s6 := hTw.summable_mul p₂ glf
  set M := fun z => faceSum z fun x => f₀ x * (m₁ x * w x - m₂ x * transfer O w x) with hMd
  have hM' : ∀ z, M z = faceSum z (fun x => m₁ x * f₀ x * w x) -
      faceSum z fun x => m₂ x * f₀ x * transfer O w x := fun z => by
    simp only [hMd, faceSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have sM : Summable M :=
    ((summable_prod_face s5).1.sub (summable_prod_face s6).1).congr fun z => (hM' z).symm
  have eM : (∑' x, m₂ x * f₀ x * transfer O w x) - ∑' x, m₁ x * f₀ x * w x = -∑' z, M z := by
    rw [tsum_congr hM', (summable_prod_face s5).1.tsum_sub (summable_prod_face s6).1,
      (summable_prod_face s5).2, (summable_prod_face s6).2, neg_sub]
  obtain ⟨sS₁, hval⟩ := flux_difference hd (R := t⁻¹ * ∑' z, transferMass O m₁ m₂ z u₂ w +
    t⁻¹ * ((∑' x, m₂ x * f₀ x * transfer O w x) - ∑' x, m₁ x * f₀ x * w x)) hB ha hc sC
    (by rw [e]; ring)
  set S₁ := fun z => transferCell O A₁ A₂ z u₂ fun x => w x - vecDot (a z) (x.point - intVec z)
    with hS₁
  set S₂ := fun z => transferMass O m₁ m₂ z u₂ w with hS₂
  set K := faceCurrent c (fun x => u₂ x - transfer O u₂ x) with hKd
  obtain ⟨sK, eK⟩ := tsum_flatCurrent c hB hc (fun x => u₂ x - transfer O u₂ x)
  rw [eM, eK, ← hKd] at hval
  set T := fun z => |S₁ z| + t⁻¹ * |S₂ z| + (√U)⁻¹ * |K z| + t⁻¹ * |M z| with hT'
  have sT : Summable T :=
    ((sS₁.abs.add (sS₂.abs.mul_left _)).add (sK.abs.mul_left _)).add (sM.abs.mul_left _)
  have hdiff : |Observation.fluxValue U A₂ a c u₂ - Observation.fluxValue U A₁ a c u₁| ≤
      ∑' z, T z := by
    have hrw : Observation.fluxValue U A₂ a c u₂ - Observation.fluxValue U A₁ a c u₁ =
        ∑' z, (S₁ z + t⁻¹ * S₂ z + (√U)⁻¹ * K z + -(t⁻¹ * M z)) := by
      have s7 := sS₁.add (sS₂.mul_left t⁻¹)
      have s8 := s7.add (sK.mul_left (√U)⁻¹)
      rw [hval, s8.tsum_add (sM.mul_left t⁻¹).neg, s7.tsum_add (sK.mul_left (√U)⁻¹),
        sS₁.tsum_add (sS₂.mul_left t⁻¹), tsum_neg, tsum_mul_left, tsum_mul_left, tsum_mul_left]
      ring
    rw [hrw, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded sT.hasSum fun z => ?_
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg hμ]
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg U))]
    · rw [abs_neg, abs_mul, abs_of_nonneg hμ]
  -- the bound at one cell
  set cost := fun z => o.cost κ₀ U t A₁ m₁ z with hcost
  set loc := fun z => cellE A₂ z u₂ + t⁻¹ * s z ^ 2 +
    t⁻¹ * faceSum z (fun x => m₂ x * (u₂ x ^ 2 + f₀ x ^ 2)) with hloc
  set G := fun z => ∑ z' ∈ latticeBox k z, cost z' with hGd
  set E := fun z => ∑ z' ∈ latticeBox k z, loc z' with hEd
  set g := fun z => h₁ z * h₂ z with hg
  have cost0 : ∀ z, 0 ≤ cost z := fun z => cost_nonneg hA₁ p₁ hU ht0 o z
  have e0 : ∀ z, 0 ≤ cellE A₂ z u₂ := fun z => (hA₂ z).energy_nonneg _
  have m0 : ∀ z, 0 ≤ t⁻¹ * faceSum z fun x => m₂ x * u₂ x ^ 2 := fun z =>
    mul_nonneg hμ (faceSum_mul_sq_nonneg p₂ u₂ z)
  have hsq : ∀ z, 0 ≤ t⁻¹ * s z ^ 2 := fun z => mul_nonneg hμ (sq_nonneg _)
  have hmass : ∀ z, t⁻¹ * faceSum z (fun x => m₂ x * u₂ x ^ 2) ≤
      t⁻¹ * faceSum z fun x => m₂ x * (u₂ x ^ 2 + f₀ x ^ 2) := fun z =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (p₂ _)) hμ
  have loc0 : ∀ z, 0 ≤ loc z := fun z =>
    add_nonneg (add_nonneg (e0 z) (hsq z)) ((m0 z).trans (hmass z))
  have hz : ∀ z : Fin d → ℤ, z ∈ latticeBox k z := fun z => Interp.self_mem_latticeBox k z
  have h11 : ∀ z, 1 ≤ h₁ z := fun z => (f₁.one_le_H z).trans ((hW z).1 z (hz z))
  have h21 : ∀ z, 1 ≤ h₂ z := fun z => (f₂.one_le_H z).trans ((hW z).2 z (hz z))
  have g1 : ∀ z, 1 ≤ g z := fun z => one_le_mul_of_one_le_of_one_le (h11 z) (h21 z)
  have g0 : ∀ z, 0 ≤ g z := fun z => zero_le_one.trans (g1 z)
  have W₁ : ∀ z, WeightBound H₁ k z (g z) := fun z z' hz' =>
    ((hW z).1 z' hz').trans (le_mul_of_one_le_right (zero_le_one.trans (h11 z)) (h21 z))
  have W₂ : ∀ z, WeightBound H₂ k z (g z) := fun z z' hz' =>
    ((hW z).2 z' hz').trans (le_mul_of_one_le_left (zero_le_one.trans (h21 z)) (h11 z))
  have G0 : ∀ z, 0 ≤ G z := fun z => Finset.sum_nonneg fun _ _ => cost0 _
  have E0 : ∀ z, 0 ≤ E z := fun z => Finset.sum_nonneg fun _ _ => loc0 _
  have hpow : ∀ z, h₁ z ^ C * h₂ z ^ C = g z ^ C := fun z =>
    (Real.mul_rpow (zero_le_one.trans (h11 z)) (zero_le_one.trans (h21 z))).symm
  have hK0 : 0 ≤ C * √U := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hnb : ∀ z, z ∉ latticeNbhd k O → z ∉ latticeNbhd 1 O := by
    intro z h ⟨z', hz', h1⟩
    refine h ⟨z', hz', fun i => (h1 i).trans ?_⟩
    exact_mod_cast (show 1 ≤ k by omega)
  have hcell := fun z => hF n U κ₀ A₁ A₂ H₁ H₂ m₁ m₂ f₁ f₂ s₁ s₂ O hO t a c u₂ u₂ z (g z) ht
    (W₁ z) (W₂ z)
  -- the mass of `𝒯w - w` at one cell
  have hface : ∀ z, |M z| ≤ 2 * (c₁ * g z ^ c₁) * s z *
      √(∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₁ x * w x ^ 2) := by
    intro z
    have hkz : ∀ H : (Fin d → ℤ) → ℝ, WeightBound H k z (g z) → WeightBound H k₂ z (g z) :=
      fun H h z' hz' => h z' (Interp.latticeBox_mono (by omega) z hz')
    have hN1 : 1 ≤ c₁ * g z ^ c₁ :=
      one_le_mul_of_one_le_of_one_le hc₁ (Real.one_le_rpow (g1 z) (by linarith))
    have hs : ∀ q : FacePlace d n, |f₀ (z, q)| ≤ s z := fun q => hsb z (z, q) (hz z)
    have hs0 : 0 ≤ s z :=
      (abs_nonneg _).trans (hs ⟨⟨0, hd⟩, fun _ => ⟨0, pow_pos (by norm_num) n⟩⟩)
    exact abs_face_cutoff_le hd (O := O) (ma := m₁) (mb := m₂) (φ := w) (f := f₀) (z := z)
      s₁.area_le p₂ (fun h q => (hO z h).2 q) hN1 (s₁.mass_le z (g z) (hkz H₁ (W₁ z)))
      (s₂.mass_le z (g z) (hkz H₂ (W₂ z))) hs0 hs
  refine ofReal_le_tsum_set (T := T) (R := fun z => h₁ z ^ C * h₂ z ^ C * √(G z * E z))
    (S := latticeNbhd k O) hK0 (fun z => add_nonneg (add_nonneg (add_nonneg (abs_nonneg _)
      (mul_nonneg hμ (abs_nonneg _)))
      (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (abs_nonneg _)))
      (mul_nonneg hμ (abs_nonneg _))) sT hdiff (fun z => ?_) fun z hz' => ?_
  · rw [hpow]
    have h2k : latticeBox 2 z ⊆ latticeBox k z := Interp.latticeBox_mono (by omega) z
    set X := √U * √(G z * E z) with hX
    have hX0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hGE : √(G z * E z) = √(G z) * √(E z) := Real.sqrt_mul (G0 z) _
    -- the three terms of the flux observation
    have b1 : |S₁ z| + t⁻¹ * |S₂ z| + (√U)⁻¹ * |K z| ≤ CF * g z ^ CF * X := by
      have h : |S₁ z| + t⁻¹ * |S₂ z| + (√U)⁻¹ * |K z| ≤ CF * g z ^ CF * √U *
          √((∑ z' ∈ latticeBox k z, cost z') * ∑ z' ∈ latticeBox k z,
            (cellE A₂ z' u₂ + t⁻¹ * faceSum z' fun x => m₂ x * u₂ x ^ 2)) := (hcell z).1
      have h1 : ∑ z' ∈ latticeBox k z,
          (cellE A₂ z' u₂ + t⁻¹ * faceSum z' fun x => m₂ x * u₂ x ^ 2) ≤ E z :=
        Finset.sum_le_sum fun z' _ =>
          add_le_add (le_add_of_nonneg_right (hsq z')) (hmass z')
      refine h.trans ?_
      rw [hX, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1 (G0 z)))
        (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (g0 z) _)) (Real.sqrt_nonneg _))
    -- the term with the datum
    have b2 : t⁻¹ * |M z| ≤ 2 * c₁ * g z ^ c₁ * X := by
      set a₁ := ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₁ x * w x ^ 2 with ha₁
      have hs0 : 0 ≤ s z := (abs_nonneg _).trans
        (hsb z (z, ⟨⟨0, hd⟩, fun _ => ⟨0, pow_pos (by norm_num) n⟩⟩) (hz z))
      have q1 : t⁻¹ * a₁ ≤ G z := by
        rw [ha₁, Finset.mul_sum]
        exact (Finset.sum_le_sum fun z' _ =>
          (parts_le_cost hA₁ p₁ hU ht0 o z').2.1).trans
          (Finset.sum_le_sum_of_subset_of_nonneg h2k fun _ _ _ => cost0 _)
      have q2 : t⁻¹ * s z ^ 2 ≤ E z := by
        refine le_trans ?_ (Finset.single_le_sum (f := loc) (fun i _ => loc0 i) (hz z))
        exact (le_add_of_nonneg_left (e0 z)).trans
          (le_add_of_nonneg_right ((m0 z).trans (hmass z)))
      have h3 := inv_mul_sqrt_mul_sqrt_le ht0 q2 q1
      rw [Real.sqrt_sq hs0] at h3
      have h4 : √(E z) * √(G z) ≤ X := by
        rw [hX, hGE, mul_comm (√(E z))]
        exact le_mul_of_one_le_left (by positivity) hsU
      have hN0 : 0 ≤ 2 * (c₁ * g z ^ c₁) :=
        mul_nonneg zero_le_two (mul_nonneg (by linarith) (Real.rpow_nonneg (g0 z) _))
      refine (mul_le_mul_of_nonneg_left (hface z) hμ).trans ?_
      calc t⁻¹ * (2 * (c₁ * g z ^ c₁) * s z * √a₁)
          = 2 * (c₁ * g z ^ c₁) * (t⁻¹ * (s z * √a₁)) := by ring
        _ ≤ 2 * (c₁ * g z ^ c₁) * X := mul_le_mul_of_nonneg_left (h3.trans h4) hN0
        _ = 2 * c₁ * g z ^ c₁ * X := by ring
    have hmono : ∀ b b' : ℝ, 0 ≤ b → b' ≤ C → b * g z ^ b' ≤ b * g z ^ C := fun b b' hb h =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (g1 z) h) hb
    have m1 := hmono CF CF (by linarith) (by linarith)
    have m2 := hmono (2 * c₁) c₁ (by linarith) (by linarith)
    calc T z ≤ CF * g z ^ C * X + 2 * c₁ * g z ^ C * X :=
          add_le_add (b1.trans (mul_le_mul_of_nonneg_right m1 hX0))
            (b2.trans (mul_le_mul_of_nonneg_right m2 hX0))
      _ = C * √U * (g z ^ C * √(G z * E z)) := by rw [hX, hC]; ring
  · have hz1 := hnb z hz'
    obtain ⟨z1, z2, z3⟩ := (hcell z).2 hz1
    have z1' : S₁ z = 0 := z1
    have z2' : S₂ z = 0 := z2
    have z3' : K z = 0 := z3
    have z4 : M z = 0 := by
      have hzO : z ∉ O := fun h => hz1 ⟨z, h, fun i => by simp⟩
      refine Finset.sum_eq_zero fun q _ => ?_
      have h0 : cellCutoff O (Contact.point ((z, q) : Contact d n)) = 0 :=
        Interp.cellCutoff_eq_zero (Transfer.face_point z q) hz1
      change f₀ (z, q) * (m₁ (z, q) * w (z, q) - m₂ (z, q) * transfer O w (z, q)) = 0
      rw [Transfer.transfer_apply_of_eq_zero h0, (hO z hzO).2 q, sub_self, mul_zero]
    simp only [hT', z1', z2', z3', z4, abs_zero, mul_zero, add_zero]

end HDHC
