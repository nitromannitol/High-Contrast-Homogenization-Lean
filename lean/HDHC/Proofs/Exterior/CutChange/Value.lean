module

public import HDHC.Proofs.Exterior.CutChange.Cost

/-!
# The change of the observation across the cut, one sample

Helper for `CutChange.Stmt`, third display of Lemma E45. The observation is `t⁻¹ Σ m w f₀`, so its
change is made of the changes of the masses near the datum and of `ψ = T w - w'`.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

/-- Cauchy-Schwarz for a sum whose terms are bounded by products of roots. -/
theorem ofReal_sq_tsum_le {ι : Type*} {T f g : ι → ℝ} (hT : Summable T) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (h : ∀ i, |T i| ≤ √(f i) * √(g i)) :
    ENNReal.ofReal ((∑' i, T i) ^ 2) ≤
      (∑' i, ENNReal.ofReal (f i)) * ∑' i, ENNReal.ofReal (g i) := by
  have h1 : ENNReal.ofReal |∑' i, T i| ≤
      ∑' i, ENNReal.ofReal √(f i) * ENNReal.ofReal √(g i) := by
    have h2 : |∑' i, T i| ≤ ∑' i, |T i| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hT.norm
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hT.abs]
    exact ENNReal.tsum_le_tsum fun i => by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (h i)
  have sq : ∀ {x : ℝ}, 0 ≤ x → ENNReal.ofReal √x ^ 2 = ENNReal.ofReal x := fun hx => by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
  refine (pow_le_pow_left₀ zero_le h1 2).trans ((W8.tsum_mul_sq_le' _ _).trans_eq ?_)
  rw [tsum_congr fun i => sq (hf i), tsum_congr fun i => sq (hg i)]

variable {d n : ℕ} {C : ℝ} {ρ : ℕ}

namespace Frame

variable (F : Frame d n C ρ)

/-- `F₀`. -/
noncomputable def val : ℝ := Observation.fluxValue F.U F.A F.a F.c F.u

/-- `F'`. -/
noncomputable def val' : ℝ := Observation.fluxValue F.U F.A' F.a F.c F.u'

/-- The pairing form of an observation. -/
theorem fluxValue_eq_mass {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) {κ : ℝ}
    (hr : ∀ z a, A z a a ≤ κ * contactArea d n) {m u w : Contact d n → ℝ}
    (hm : ∀ x, contactArea d n ≤ m x) (hu : ∃ M, ∀ x, |u x| ≤ M) (hw : Change.IsRapid m w)
    (eu : ∀ x, glueSum (fun z => A z *ᵥ cellVolt u z) x + F.t⁻¹ * m x * u x =
      F.t⁻¹ * m x * F.f₀ x)
    (ew : ∀ x, glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) x + F.t⁻¹ * m x * w x =
      glueSum (Change.fluxSource F.U A F.a F.c) x) :
    Observation.fluxValue F.U A F.a F.c u = F.t⁻¹ * ∑' x, m x * w x * F.f₀ x := by
  obtain ⟨M, hM⟩ := hu
  have lu : Change.IsLinGrowth u := .of_bounded hM
  have m0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  have hF0 : ∀ z ∉ F.hBs.toFinset, Change.fluxSource (n := n) F.U A F.a F.c z = 0 := by
    intro z hz
    have h := F.ac_zero z (by simpa using hz)
    exact Change.fluxSource_eq_zero h.1 h.2
  have h1 : Observation.fluxValue F.U A F.a F.c u =
      ∑' x, glueSum (Change.fluxSource F.U A F.a F.c) x * u x := by
    have h : ∀ z, (A z *ᵥ cellVolt u z) ⬝ᵥ cellFlatVolt (F.a z) +
        (√F.U)⁻¹ * (flatCurrent (F.c z) ⬝ᵥ cellVolt u z) =
        Change.fluxSource F.U A F.a F.c z ⬝ᵥ cellVolt u z := fun z => by
      rw [Change.fluxSource, add_dotProduct, smul_dotProduct, smul_eq_mul, mulVec_transpose,
        ← dotProduct_mulVec, dotProduct_comm]
    change ∑' z, _ = _
    rw [tsum_congr h, AdjointObservation.tsum_dotProduct_eq hF0,
      (AdjointObservation.hasSum_glueSum_mul hF0 u).tsum_eq]
  obtain ⟨-, s2, s3, e2, e3⟩ := tsum_pair hA hr hm lu hw
  have s4 : Summable fun x => m x * w x * u x :=
    (hw.summable_mul m0 lu).congr fun x => by ring
  have a1 : ∑' x, glueSum (Change.fluxSource F.U A F.a F.c) x * u x =
      (∑' x, u x * glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) x) +
        F.t⁻¹ * ∑' x, m x * w x * u x := by
    rw [← tsum_mul_left, ← s3.tsum_add (s4.mul_left _)]
    exact tsum_congr fun x => by rw [← ew x]; ring
  have a2 : F.t⁻¹ * ∑' x, m x * w x * F.f₀ x =
      (∑' x, w x * glueSum (fun z => A z *ᵥ cellVolt u z) x) +
        F.t⁻¹ * ∑' x, m x * w x * u x := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← s2.tsum_add (s4.mul_left _)]
    refine tsum_congr fun x => ?_
    have h := congrArg (fun y => w x * y) (eu x)
    linear_combination -h
  rw [h1, a1, a2, e3, e2]

theorem val_eq (hd : 1 ≤ d) : F.val = F.t⁻¹ * ∑' x, F.m x * F.w x * F.f₀ x := by
  obtain ⟨-, eu, hu⟩ := F.facts_u hd
  obtain ⟨rw', ew, -⟩ := F.facts_w hd
  exact F.fluxValue_eq_mass F.isNet F.net.rate_le F.speed.area_le hu rw' eu ew

theorem val'_eq (hd : 1 ≤ d) : F.val' = F.t⁻¹ * ∑' x, F.m' x * F.w' x * F.f₀ x := by
  obtain ⟨-, eu, hu⟩ := F.facts_u' hd
  obtain ⟨rw', ew, -⟩ := F.facts_w' hd
  exact F.fluxValue_eq_mass F.isNet' F.net'.rate_le F.speed'.area_le hu rw' eu ew

/-- The square of the change of the observation. -/
theorem sq_val_sub_le (hd : 1 ≤ d) {K p : ℝ} (h3 : F.AdjointBound K) (hp : 2 * K ≤ p)
    (hp' : 2 * C ≤ p) :
    ENNReal.ofReal ((F.val - F.val') ^ 2) ≤
      ENNReal.ofReal (8 * C ^ 2 + 2 * (((2 * ρ + 1) ^ d : ℕ) * K ^ 2) * C) *
        (∑' z, ENNReal.ofReal (F.h z ^ C * F.e z)) * F.costSum p := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  have hμ := F.inv_t_nonneg
  set V : ℝ := (((2 * ρ + 1) ^ d : ℕ) : ℝ) with hV
  have hV0 : 0 ≤ V := Nat.cast_nonneg _
  set p1 : Contact d n → ℝ := fun x => F.f₀ x * (F.m x * F.w x - F.m' x * transfer F.O F.w x)
    with hp1
  set p2 : Contact d n → ℝ := fun x => F.m' x * F.psi x * F.f₀ x with hp2
  have fin : ∀ q : Contact d n → ℝ, (∀ x, F.f₀ x = 0 → q x = 0) → Summable q := fun q hq =>
    summable_of_hasFiniteSupport (F.hf₀.subset fun x hx h => hx (hq x h))
  have s1 : Summable p1 := fin _ fun x h => by simp only [hp1, h, zero_mul]
  have s2 : Summable p2 := fin _ fun x h => by simp only [hp2, h, mul_zero]
  have sa : Summable fun x => F.m x * F.w x * F.f₀ x := fin _ fun x h => by simp only [h, mul_zero]
  have sb : Summable fun x => F.m' x * F.w' x * F.f₀ x :=
    fin _ fun x h => by simp only [h, mul_zero]
  set I : (Fin d → ℤ) → ℝ := fun z => F.t⁻¹ * faceSum z p1 with hI
  set J : (Fin d → ℤ) → ℝ := fun z => F.t⁻¹ * faceSum z p2 with hJ
  have sI : Summable I := (Change.summable_prod_face s1).1.mul_left _
  have sJ : Summable J := (Change.summable_prod_face s2).1.mul_left _
  have hsplit : F.val - F.val' = (∑' z, I z) + ∑' z, J z := by
    rw [hI, hJ, tsum_mul_left, tsum_mul_left, (Change.summable_prod_face s1).2,
      (Change.summable_prod_face s2).2, ← mul_add, F.val_eq hd, F.val'_eq hd, ← mul_sub,
      ← s1.tsum_add s2, ← sa.tsum_sub sb]
    congr 1
    exact tsum_congr fun x => by simp only [hp1, hp2, psi]; ring
  set D : (Fin d → ℤ) → ℝ := fun z => ∑ z' ∈ latticeBox ρ z, F.dz z' with hD
  have D0 : ∀ z, 0 ≤ D z := fun z => Finset.sum_nonneg fun _ _ => F.dz_nonneg _
  set g : (Fin d → ℤ) → ℝ := F.M.indicator fun z => (2 * C * F.h z ^ C) ^ 2 * D z with hg
  have g0 : ∀ z, 0 ≤ g z := fun z =>
    Set.indicator_nonneg (fun z _ => mul_nonneg (sq_nonneg _) (D0 z)) z
  have hh : ∀ z, 0 ≤ F.h z ^ C := fun z => Real.rpow_nonneg (F.hC_pos z).le _
  have bI : ∀ z, |I z| ≤ √(F.e z) * √(g z) := by
    intro z
    by_cases hz : z ∈ F.M
    swap
    · have h0 : faceSum z p1 = 0 := Finset.sum_eq_zero fun q _ => by
        simp only [hp1]
        rw [F.m_eq z (F.off_M z hz).1 q, F.transfer_face hz, sub_self, mul_zero]
      simp only [hI, h0, mul_zero, abs_zero]
      positivity
    have h1 : 1 ≤ C * F.h z ^ C := one_le_mul_of_one_le_of_one_le F.one_le_C
      (Real.one_le_rpow (F.one_le_h z) hC0)
    have h2 := Change.abs_face_cutoff_le hd (O := F.O) (ma := F.m) (mb := F.m') (φ := F.w)
      (f := F.f₀) (z := z) F.speed.area_le F.m'_nonneg
      (fun hz' q => (F.m_eq z hz' q).symm) h1 (F.faceSum_m_le z) (F.faceSum_m'_le z)
      (F.s_nonneg z) (F.abs_f₀ z)
    set N2 := ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => F.m x * F.w x ^ 2 with hN2
    have hN : F.t⁻¹ * N2 ≤ D z := by
      rw [hN2, Finset.mul_sum]
      exact (Finset.sum_le_sum fun z' _ => (F.parts_le_dz z').2.1).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Interp.latticeBox_mono F.h2ρ z)
          fun _ _ _ => F.dz_nonneg _)
    have e6 : F.t⁻¹ * (2 * (C * F.h z ^ C) * F.s z * √N2) =
        2 * C * F.h z ^ C * √((F.t⁻¹ * F.s z ^ 2) * (F.t⁻¹ * N2)) := by
      have e7 : (F.t⁻¹ * F.s z ^ 2) * (F.t⁻¹ * N2) = (F.t⁻¹ * F.s z) ^ 2 * N2 := by ring
      rw [e7, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hμ (F.s_nonneg z))]
      ring
    have h3' : |I z| ≤ 2 * C * F.h z ^ C * √(F.e z * D z) := by
      simp only [hI]
      rw [abs_mul, abs_of_nonneg hμ]
      refine (mul_le_mul_of_nonneg_left h2 hμ).trans ?_
      rw [e6]
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
        (mul_nonneg (mul_nonneg zero_le_two hC0) (hh z))
      refine mul_le_mul (F.parts_le_e z).2.1 hN (mul_nonneg hμ ?_) (F.e_nonneg z)
      exact Finset.sum_nonneg fun _ _ => F.mass_nonneg _ _
    refine h3'.trans_eq ?_
    rw [hg, Set.indicator_of_mem hz, Real.sqrt_mul (F.e_nonneg z), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hC0) (hh z))]
    ring
  have bJ : ∀ z, |J z| ≤ √(F.beta F.psi z) * √(C * F.h z ^ C * F.e z) := by
    intro z
    have h1 : |faceSum z p2| ≤ √(faceSum z fun x => F.m' x * F.psi x ^ 2) *
        √(faceSum z fun x => F.m' x * F.f₀ x ^ 2) := by
      have h2 : (faceSum z p2) ^ 2 ≤ (faceSum z fun x => F.m' x * F.psi x ^ 2) *
          faceSum z fun x => F.m' x * F.f₀ x ^ 2 := by
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
          (fun q _ => mul_nonneg (F.m'_nonneg _) (sq_nonneg _))
          (fun q _ => mul_nonneg (F.m'_nonneg _) (sq_nonneg _)) fun q _ => le_of_eq ?_
        simp only [hp2]; ring
      rw [← Real.sqrt_mul (F.mass'_nonneg _ _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h2
    have e1 : F.t⁻¹ * (√(faceSum z fun x => F.m' x * F.psi x ^ 2) *
          √(faceSum z fun x => F.m' x * F.f₀ x ^ 2)) =
        √(F.t⁻¹ * faceSum z fun x => F.m' x * F.psi x ^ 2) *
          √(F.t⁻¹ * faceSum z fun x => F.m' x * F.f₀ x ^ 2) := by
      rw [Real.sqrt_mul hμ, Real.sqrt_mul hμ, mul_mul_mul_comm, Real.mul_self_sqrt hμ]
    simp only [hJ]
    rw [abs_mul, abs_of_nonneg hμ]
    refine (mul_le_mul_of_nonneg_left h1 hμ).trans ?_
    rw [e1]
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
    · exact le_add_of_nonneg_left (F.cellE'_nonneg _ _)
    · refine (mul_le_mul_of_nonneg_left (F.datum_mass_le z) hμ).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (F.parts_le_e z).2.1 (mul_nonneg hC0 (hh z))
  have cI := ofReal_sq_tsum_le sI F.e_nonneg g0 bI
  have cJ := ofReal_sq_tsum_le sJ (F.beta_nonneg F.psi)
    (fun z => mul_nonneg (mul_nonneg hC0 (hh z)) (F.e_nonneg z)) bJ
  set E := ∑' z, ENNReal.ofReal (F.h z ^ C * F.e z) with hE
  have h1E : ∑' z, ENNReal.ofReal (F.e z) ≤ E :=
    ENNReal.tsum_le_tsum fun z => ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (F.e_nonneg z) (Real.one_le_rpow (F.one_le_h z) hC0))
  have hgS : ∑' z, ENNReal.ofReal (g z) ≤ ENNReal.ofReal (4 * C ^ 2) * F.costSum p := by
    refine F.tsum_indicator_le (p := p) (by positivity) _ fun z => ?_
    have h1 : (F.h z ^ C) ^ 2 ≤ F.h z ^ p := by
      rw [← Real.rpow_mul_natCast (F.hC_pos z).le]
      exact Real.rpow_le_rpow_of_exponent_le (F.one_le_h z) (by push_cast; linarith)
    have h2 : D z ≤ F.gamD z := F.sum_dz_le_gamD z
    calc (2 * C * F.h z ^ C) ^ 2 * D z = 4 * C ^ 2 * ((F.h z ^ C) ^ 2 * D z) := by ring
      _ ≤ 4 * C ^ 2 * (F.h z ^ p * F.gamD z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (D0 z)
          (Real.rpow_nonneg (F.hC_pos z).le _)) (by positivity)
  have hbS : ∑' z, ENNReal.ofReal (F.beta F.psi z) ≤
      ENNReal.ofReal (V * K ^ 2) * F.costSum p := by
    have sbp : Summable (F.beta F.psi) := by obtain ⟨_, sbp, _⟩ := h3; exact sbp
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => F.beta_nonneg _ z) sbp]
    exact F.ofReal_tsum_beta_psi_le' h3 hp
  have heS : ∑' z, ENNReal.ofReal (C * F.h z ^ C * F.e z) = ENNReal.ofReal C * E := by
    rw [hE, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => by rw [← ENNReal.ofReal_mul hC0, mul_assoc]
  have h2 : ENNReal.ofReal ((F.val - F.val') ^ 2) ≤
      2 * ENNReal.ofReal ((∑' z, I z) ^ 2) + 2 * ENNReal.ofReal ((∑' z, J z) ^ 2) := by
    rw [hsplit, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ((∑' z, I z) - ∑' z, J z)]
  refine h2.trans ?_
  have h4 : ENNReal.ofReal ((∑' z, I z) ^ 2) ≤
      E * (ENNReal.ofReal (4 * C ^ 2) * F.costSum p) := cI.trans (mul_le_mul' h1E hgS)
  have h5 : ENNReal.ofReal ((∑' z, J z) ^ 2) ≤
      (ENNReal.ofReal (V * K ^ 2) * F.costSum p) * (ENNReal.ofReal C * E) :=
    cJ.trans (mul_le_mul' hbS heS.le)
  refine (add_le_add (mul_le_mul_right h4 2) (mul_le_mul_right h5 2)).trans_eq ?_
  have e8 : ENNReal.ofReal (8 * C ^ 2 + 2 * (V * K ^ 2) * C) =
      2 * ENNReal.ofReal (4 * C ^ 2) + 2 * (ENNReal.ofReal (V * K ^ 2) * ENNReal.ofReal C) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hV0 (sq_nonneg K)), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [e8]
  ring

end Frame

end HDHC.ExtG
