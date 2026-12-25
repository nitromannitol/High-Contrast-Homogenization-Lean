module

public import HDHC.Proofs.Walk.ChangeEstimate.Flux
public import HDHC.Proofs.Walk.ObservationDifference
public import HDHC.Statements.Walk.ChangeEstimate

/-!
# `ChangeEstimate.Stmt`: the change estimate

Hypotheses (statements of other packets): `GlobalNetwork.Stmt`, `AdjointSolution.Stmt`,
`AdjointObservation.Stmt`, `AffineResolvent.Stmt` (all through the identity (6.10)) and
`AreaOscillation.Stmt` (through (6.8) and (6.9)).
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

open Change in
theorem ChangeEstimate.proof_of (hG : GlobalNetwork.Stmt) (hS : AdjointSolution.Stmt)
    (hM : AdjointObservation.Stmt) (hR : AffineResolvent.Stmt) (hA : AreaOscillation.Stmt) :
    ChangeEstimate.Stmt := by
  intro d k₂ c₁ hd hc₁
  obtain ⟨CF, kF, hCF, hkF, hF⟩ := flux_terms hA d k₂ c₁ hd hc₁
  obtain ⟨cT, kT, hcT, hT⟩ := TransferBounds.proof_of hA d k₂ c₁ hd hc₁
  set C := CF + cT + 4 * c₁ with hC
  set k := max kF kT with hk
  refine ⟨C, k, by linarith, ?_⟩
  intro n U κ₀ A₁ A₂ H₁ H₂ m₁ m₂ f₁ f₂ s₁ s₂ O hO hgrow t p B o ht hB hsupp h₁ h₂ hW
  have hOD := ObservationDifference.proof_of hG hS hM hR d n k₂ U κ₀ c₁ t A₁ A₂ H₁ H₂ m₁ m₂ hd ht
    f₁ f₂ s₁ s₂ O hO hgrow p B hB
  have hU1 := f₁.one_le_U
  have hU : 0 ≤ U := zero_le_one.trans hU1
  have hsU : 1 ≤ √U := Real.one_le_sqrt.2 hU1
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hA₁ : ∀ z, IsNetwork (A₁ z) := fun z => (f₁.regular z).isNetwork
  have hA₂ : ∀ z, IsNetwork (A₂ z) := fun z => (f₂.regular z).isNetwork
  have p₁ : ∀ x, 0 ≤ m₁ x := fun x => (contactArea_pos d n).le.trans (s₁.area_le x)
  have p₂ : ∀ x, 0 ≤ m₂ x := fun x => (contactArea_pos d n).le.trans (s₂.area_le x)
  set u₂ := affineVolt κ₀ t A₂ m₂ p with hu₂
  set φ₂ := affineCorr κ₀ t A₂ m₂ p with hφ₂
  set w := o.adjoint κ₀ U t A₁ m₁ with hw
  set cost := fun z => o.cost κ₀ U t A₁ m₁ z with hcost
  set loc := fun z => localEnergy κ₀ t A₂ m₂ p z with hloc
  set G := fun z => ∑ z' ∈ latticeBox k z, cost z' with hGd
  set E := fun z => ∑ z' ∈ latticeBox k z, loc z' with hEd
  set g := fun z => h₁ z * h₂ z with hg
  have cost0 : ∀ z, 0 ≤ cost z := fun z => cost_nonneg hA₁ p₁ hU ht0 o z
  have e0 : ∀ z, 0 ≤ cellE A₂ z u₂ := fun z => (hA₂ z).energy_nonneg _
  have m0 : ∀ z, 0 ≤ t⁻¹ * faceSum z fun x => m₂ x * φ₂ x ^ 2 := fun z =>
    mul_nonneg (inv_nonneg.2 ht0) (faceSum_mul_sq_nonneg p₂ φ₂ z)
  have hle : ∀ z, loc z = cellE A₂ z u₂ + t⁻¹ * faceSum z fun x => m₂ x * φ₂ x ^ 2 :=
    fun _ => rfl
  have loc0 : ∀ z, 0 ≤ loc z := fun z => add_nonneg (e0 z) (m0 z)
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
  have hR : ∀ z, h₁ z ^ C * h₂ z ^ C = g z ^ C := fun z =>
    (Real.mul_rpow (zero_le_one.trans (h11 z)) (zero_le_one.trans (h21 z))).symm
  have hK : 0 ≤ C * √U := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hnb : ∀ z, z ∉ latticeNbhd k O → z ∉ latticeNbhd 1 O := by
    intro z h ⟨z', hz', h1⟩
    refine h ⟨z', hz', fun i => (h1 i).trans ?_⟩
    exact_mod_cast (show 1 ≤ k by omega)
  cases o with
  | flux a c =>
    have hD := hOD.1 a c hsupp
    set S₁ := fun z => transferCell O A₁ A₂ z u₂ fun x => w x - vecDot (a z) (x.point - intVec z)
      with hS₁
    set S₂ := fun z => transferMass O m₁ m₂ z φ₂ w with hS₂
    set K := faceCurrent c (fun x => u₂ x - transfer O u₂ x) with hKd
    obtain ⟨sS₁, sS₂, heq⟩ :
        Summable S₁ ∧ Summable S₂ ∧
          (Observation.flux a c).value U A₂ m₂ u₂ φ₂ - (Observation.flux a c).value U A₁ m₁
              (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p) =
            ∑' z, S₁ z + t⁻¹ * ∑' z, S₂ z +
              (√U)⁻¹ * ∑' z, flatCurrent (c z) ⬝ᵥ cellVolt (fun x => u₂ x - transfer O u₂ x) z :=
      hD
    obtain ⟨sK, eK⟩ := tsum_flatCurrent c hB (fun z hz => (hsupp z hz).2)
      (fun x => u₂ x - transfer O u₂ x)
    rw [eK, ← hKd] at heq
    set T := fun z => |S₁ z| + t⁻¹ * |S₂ z| + (√U)⁻¹ * |K z| with hT'
    have sT : Summable T := (sS₁.abs.add (sS₂.abs.mul_left _)).add (sK.abs.mul_left _)
    have hdiff : |(Observation.flux a c).value U A₂ m₂ u₂ φ₂ - (Observation.flux a c).value U A₁ m₁
        (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p)| ≤ ∑' z, T z := by
      rw [heq, ← tsum_mul_left, ← tsum_mul_left, ← sS₁.tsum_add (sS₂.mul_left _),
        ← (sS₁.add (sS₂.mul_left _)).tsum_add (sK.mul_left _), ← Real.norm_eq_abs]
      refine tsum_of_norm_bounded sT.hasSum fun z => ?_
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [abs_mul, abs_of_nonneg (inv_nonneg.2 ht0)]
      · rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg U))]
    have hcell := fun z => hF n U κ₀ A₁ A₂ H₁ H₂ m₁ m₂ f₁ f₂ s₁ s₂ O hO t a c u₂ φ₂ z (g z) ht
      (fun z' hz' => W₁ z z' (Interp.latticeBox_mono (le_max_left _ _) z hz'))
      (fun z' hz' => W₂ z z' (Interp.latticeBox_mono (le_max_left _ _) z hz'))
    refine ofReal_le_tsum_set (T := T) (R := fun z => h₁ z ^ C * h₂ z ^ C * √(G z * E z))
      (S := latticeNbhd k O) hK (fun z => add_nonneg (add_nonneg (abs_nonneg _)
      (mul_nonneg (inv_nonneg.2 ht0) (abs_nonneg _)))
      (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (abs_nonneg _))) sT hdiff (fun z => ?_)
      fun z hz => ?_
    · refine (hcell z).1.trans ?_
      change _ ≤ C * √U * (h₁ z ^ C * h₂ z ^ C * √(G z * E z))
      have hsub : latticeBox kF z ⊆ latticeBox k z := Interp.latticeBox_mono (le_max_left _ _) z
      have h1 : √((∑ z' ∈ latticeBox kF z, cost z') * ∑ z' ∈ latticeBox kF z, loc z') ≤
          √(G z * E z) :=
        Real.sqrt_le_sqrt (mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => cost0 _) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => loc0 _)
          (Finset.sum_nonneg fun _ _ => loc0 _) (G0 z))
      have h2 : CF * g z ^ CF ≤ C * g z ^ C :=
        mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le (g1 z) (by linarith))
          (Real.rpow_nonneg (g0 z) _) (by linarith)
      rw [hR]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg U)) h1
        (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (g0 z) _))
          (Real.sqrt_nonneg _))).trans_eq ?_
      ring
    · obtain ⟨z1, z2, z3⟩ := (hcell z).2 (hnb z hz)
      have z1' : S₁ z = 0 := z1
      have z2' : S₂ z = 0 := z2
      have z3' : K z = 0 := z3
      simp only [hT', z1', z2', z3', abs_zero, mul_zero, add_zero]
  | mass r =>
    have hD := hOD.2 r hsupp
    set S₁ := fun z => transferCell O A₁ A₂ z u₂ w with hS₁
    set S₂ := fun z => transferMass O m₁ m₂ z φ₂ w with hS₂
    set M := fun z => r z * faceSum z fun x => 1 * (m₂ x * φ₂ x - m₁ x * transfer O φ₂ x) with hMd
    obtain ⟨sS₁, sS₂, heq⟩ :
        Summable S₁ ∧ Summable S₂ ∧
          (Observation.mass r).value U A₂ m₂ u₂ φ₂ - (Observation.mass r).value U A₁ m₁
              (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p) =
            ∑' z, S₁ z + t⁻¹ * ∑' z, S₂ z +
              ((∑' z, r z * faceSum z fun x => m₂ x * φ₂ x) -
                ∑' z, r z * faceSum z fun x => m₁ x * transfer O φ₂ x) := hD
    have sr : ∀ h : Contact d n → ℝ, Summable fun z => r z * faceSum z h := fun h =>
      (summable_of_zero_off hB fun z hz => by rw [hsupp z hz, zero_mul]).1
    have sM : Summable M := sr _
    have eM : (∑' z, r z * faceSum z fun x => m₂ x * φ₂ x) -
        (∑' z, r z * faceSum z fun x => m₁ x * transfer O φ₂ x) = ∑' z, M z := by
      rw [← (sr _).tsum_sub (sr _)]
      refine tsum_congr fun z => ?_
      simp only [hMd, faceSum, one_mul, Finset.sum_sub_distrib, mul_sub]
    rw [eM] at heq
    set T := fun z => |S₁ z| + t⁻¹ * |S₂ z| + |M z| with hT'
    have sT : Summable T := (sS₁.abs.add (sS₂.abs.mul_left _)).add sM.abs
    have hdiff : |(Observation.mass r).value U A₂ m₂ u₂ φ₂ - (Observation.mass r).value U A₁ m₁
        (affineVolt κ₀ t A₁ m₁ p) (affineCorr κ₀ t A₁ m₁ p)| ≤ ∑' z, T z := by
      rw [heq, ← tsum_mul_left, ← sS₁.tsum_add (sS₂.mul_left _),
        ← (sS₁.add (sS₂.mul_left _)).tsum_add sM, ← Real.norm_eq_abs]
      refine tsum_of_norm_bounded sT.hasSum fun z => ?_
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        le_rfl)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 ht0)]
    refine ofReal_le_tsum_set (T := T) (R := fun z => h₁ z ^ C * h₂ z ^ C * √(G z * E z))
      (S := latticeNbhd k O) hK (fun z => add_nonneg (add_nonneg (abs_nonneg _)
      (mul_nonneg (inv_nonneg.2 ht0) (abs_nonneg _))) (abs_nonneg _)) sT hdiff (fun z => ?_)
      fun z hz => ?_
    · rw [hR]
      have h2k : latticeBox 2 z ⊆ latticeBox k z := Interp.latticeBox_mono (by omega) z
      have hkz : ∀ H : (Fin d → ℤ) → ℝ, WeightBound H k z (g z) → WeightBound H k₂ z (g z) :=
        fun H h z' hz' => h z' (Interp.latticeBox_mono (by omega) z hz')
      set X := √U * √(G z * E z) with hX
      have hX0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hGE : √(G z * E z) = √(G z) * √(E z) := Real.sqrt_mul (G0 z) _
      have hEG : √(E z) * √(G z) ≤ X := by
        rw [hX, hGE, mul_comm (√(E z))]
        exact le_mul_of_one_le_left (by positivity) hsU
      set a₂ := ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₂ x * φ₂ x ^ 2 with ha₂
      set a₁ := ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => m₁ x * w x ^ 2 with ha₁
      have q2 : t⁻¹ * a₂ ≤ E z := by
        rw [ha₂, Finset.mul_sum]
        refine (Finset.sum_le_sum fun z' _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg h2k fun _ _ _ => loc0 _)
        rw [hle]
        exact le_add_of_nonneg_left (e0 z')
      have q1 : t⁻¹ * a₁ ≤ G z := by
        rw [ha₁, Finset.mul_sum]
        exact (Finset.sum_le_sum fun z' _ =>
          (parts_le_cost hA₁ p₁ hU ht0 (Observation.mass r) z').2.1).trans
          (Finset.sum_le_sum_of_subset_of_nonneg h2k fun _ _ _ => cost0 _)
      set N := c₁ * g z ^ c₁ with hN
      have hN1 : 1 ≤ N :=
        one_le_mul_of_one_le_of_one_le hc₁ (Real.one_le_rpow (g1 z) (by linarith))
      have hN₁ := s₁.mass_le z (g z) (hkz H₁ (W₁ z))
      have hN₂ := s₂.mass_le z (g z) (hkz H₂ (W₂ z))
      -- the cell term
      have b1 : |S₁ z| ≤ cT * g z ^ cT * X := by
        have h := ((hT n U κ₀ A₁ A₂ H₁ H₂ m₁ m₂ f₁ f₂ s₁ s₂ O hO u₂ w z).1 (g z)
          (fun z' hz' => W₁ z z' (Interp.latticeBox_mono (le_max_right _ _) z hz'))
          (fun z' hz' => W₂ z z' (Interp.latticeBox_mono (le_max_right _ _) z hz'))).1
        refine h.trans (mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (by linarith) (Real.rpow_nonneg (g0 z) _)))
        have s2 : ∑ z' ∈ latticeBox 2 z, cellE A₂ z' u₂ ≤ E z :=
          (Finset.sum_le_sum fun z' _ => by rw [hle]; exact le_add_of_nonneg_right (m0 z')).trans
            (Finset.sum_le_sum_of_subset_of_nonneg h2k fun _ _ _ => loc0 _)
        have s1 : ∑ z' ∈ latticeBox 2 z, cellE A₁ z' w ≤ G z := by
          refine (Finset.sum_le_sum fun z' _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg h2k fun _ _ _ => cost0 _)
          have h0 := (parts_le_cost (κ₀ := κ₀) (U := U) (t := t) (m := m₁) hA₁ p₁ hU ht0
            (Observation.mass r) z').1
          have e : cellFlatVolt (Observation.slope (Observation.mass r) z') =
              (0 : Terminal d n → ℝ) := by
            funext b; simp [Observation.slope, cellFlatVolt, vecDot]
          rw [e, sub_zero] at h0
          exact h0
        rw [hX, ← Real.sqrt_mul hU]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_assoc, mul_comm (G z)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul s2 s1
          (Finset.sum_nonneg fun z' _ => (hA₁ z').energy_nonneg _) (E0 z)) hU
      -- the mass term
      have b2 : t⁻¹ * |S₂ z| ≤ 2 * c₁ * g z ^ c₁ * X := by
        have h := Transfer.abs_transferMass_le hd (O := O) s₁.area_le s₂.area_le
          (fun h => (hO z h).2) hN1 hN₁ hN₂ φ₂ w
        rw [← ha₂, ← ha₁] at h
        have h3 := inv_mul_sqrt_mul_sqrt_le ht0 q2 q1
        refine (mul_le_mul_of_nonneg_left h (inv_nonneg.2 ht0)).trans ?_
        calc t⁻¹ * (2 * N * √a₂ * √a₁) = 2 * N * (t⁻¹ * (√a₂ * √a₁)) := by ring
          _ ≤ 2 * N * X := mul_le_mul_of_nonneg_left (h3.trans hEG) (by linarith)
          _ = 2 * c₁ * g z ^ c₁ * X := by rw [hN]; ring
      -- the term with the data
      have b3 : |M z| ≤ 2 * c₁ * g z ^ c₁ * X := by
        have h := abs_face_cutoff_le hd (O := O) (ma := m₂) (mb := m₁) (φ := φ₂)
          (f := fun _ => 1) (z := z) s₂.area_le p₁ (fun h q => ((hO z h).2 q).symm) hN1 hN₂ hN₁
          zero_le_one (fun _ => by simp)
        rw [← ha₂, mul_one] at h
        have hdc : t * r z ^ 2 ≤ G z :=
          (parts_le_cost (κ₀ := κ₀) (A := A₁) (m := m₁) hA₁ p₁ hU ht0 (Observation.mass r) z).2.2
            |>.trans (Finset.single_le_sum (f := cost) (fun i _ => cost0 i) (hz z))
        have h4 : |r z| * √a₂ ≤ √(G z) * √(E z) := by
          have htp : 0 < t := zero_lt_one.trans_le ht
          have e : |r z| * √a₂ = √(t * r z ^ 2) * √(t⁻¹ * a₂) := by
            have ha0 : 0 ≤ a₂ :=
              Finset.sum_nonneg fun _ _ => faceSum_mul_sq_nonneg p₂ _ _
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _),
              ← Real.sqrt_mul (mul_nonneg ht0 (sq_nonneg _))]
            congr 1
            field_simp
          rw [e]
          exact mul_le_mul (Real.sqrt_le_sqrt hdc) (Real.sqrt_le_sqrt q2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
        have h5 : √(G z) * √(E z) ≤ X := by rw [mul_comm]; exact hEG
        rw [hMd]
        dsimp only
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
        calc |r z| * (2 * N * √a₂) = 2 * N * (|r z| * √a₂) := by ring
          _ ≤ 2 * N * X := mul_le_mul_of_nonneg_left (h4.trans h5) (by linarith)
          _ = 2 * c₁ * g z ^ c₁ * X := by rw [hN]; ring
      have hmono : ∀ b b' : ℝ, 0 ≤ b → b' ≤ C → b * g z ^ b' ≤ b * g z ^ C := fun b b' hb h =>
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (g1 z) h) hb
      have m1 := hmono cT cT (by linarith) (by linarith)
      have m2 := hmono (2 * c₁) c₁ (by linarith) (by linarith)
      have hsum : cT * g z ^ C + 2 * c₁ * g z ^ C + 2 * c₁ * g z ^ C ≤ C * g z ^ C := by
        rw [← add_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (g0 z) _)
      calc T z ≤ cT * g z ^ C * X + 2 * c₁ * g z ^ C * X + 2 * c₁ * g z ^ C * X :=
            add_le_add (add_le_add (b1.trans (mul_le_mul_of_nonneg_right m1 hX0))
              (b2.trans (mul_le_mul_of_nonneg_right m2 hX0)))
              (b3.trans (mul_le_mul_of_nonneg_right m2 hX0))
        _ = (cT * g z ^ C + 2 * c₁ * g z ^ C + 2 * c₁ * g z ^ C) * X := by ring
        _ ≤ C * g z ^ C * X := mul_le_mul_of_nonneg_right hsum hX0
        _ = C * √U * (g z ^ C * √(G z * E z)) := by rw [hX]; ring
    · have hz1 := hnb z hz
      have z1 : S₁ z = 0 := Transfer.transferCell_eq_zero hz1 (fun h => (hO z h).1) _ _
      have z2 : S₂ z = 0 := Transfer.transferMass_eq_zero hz1 (fun h => (hO z h).2) _ _
      have z3 : M z = 0 := by
        have hzO : z ∉ O := fun h => hz1 ⟨z, h, fun i => by simp⟩
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => ?_)
        have h0 : cellCutoff O (Contact.point ((z, q) : Contact d n)) = 0 :=
          Interp.cellCutoff_eq_zero (Transfer.face_point z q) hz1
        change 1 * (m₂ (z, q) * φ₂ (z, q) - m₁ (z, q) * transfer O φ₂ (z, q)) = 0
        rw [Transfer.transfer_apply_of_eq_zero h0, (hO z hzO).2 q]
        ring
      simp only [hT', z1, z2, z3, abs_zero, mul_zero, add_zero]

end HDHC
