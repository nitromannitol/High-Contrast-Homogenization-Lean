module

public import HDHC.Proofs.Exterior.CutChange.Basic
public import HDHC.Proofs.Exterior.CutTransfer.Field

/-!
# The change of the energies across the cut, one sample

Helper for `CutChange.Stmt`, second display of Lemma E45. The difference `χ = T u - u'` of the
transferred resolvent and the new one solves the massive equation of the new chain with a source
made of the transfer defects. Testing with `χ` gives its energy, and the energies after the cut are
compared with those before it.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

variable {d n : ℕ} {C : ℝ} {ρ : ℕ}

theorem cellE_sub_le {A : (Fin d → ℤ) → CellMap d n} {z : Fin d → ℤ} (hA : IsNetwork (A z))
    (v w : Contact d n → ℝ) :
    cellE A z (fun x => v x - w x) ≤ 2 * cellE A z v + 2 * cellE A z w := by
  have e : cellVolt (fun x => v x - w x) z = cellVolt v z + -cellVolt w z := by
    funext b
    simp only [cellVolt, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
  have h := Change.energy_add_le hA (cellVolt v z) (-cellVolt w z)
  have h2 : energy (A z) (-cellVolt w z) = energy (A z) (cellVolt w z) := by
    simp only [energy, pairing_eq_dotProduct, mulVec_neg, neg_dotProduct_neg]
  rw [cellE, cellE, cellE, e]
  rwa [h2] at h

theorem faceSum_sub_sq_le {m : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x) (v w : Contact d n → ℝ)
    (z : Fin d → ℤ) :
    faceSum z (fun x => m x * (v x - w x) ^ 2) ≤
      2 * faceSum z (fun x => m x * v x ^ 2) + 2 * faceSum z (fun x => m x * w x ^ 2) := by
  simp only [faceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  nlinarith [mul_nonneg (hm (z, q)) (sq_nonneg (v (z, q) + w (z, q)))]

namespace Frame

variable (F : Frame d n C ρ)

/-- `T u - u'`. -/
noncomputable def chi : Contact d n → ℝ := fun x => transfer F.O F.u x - F.u' x

/-- `√U` times the energies near `z`. -/
noncomputable def gam (z : Fin d → ℤ) : ℝ := √F.U * ∑ z' ∈ latticeBox ρ z, F.e z'

theorem gam_nonneg (z : Fin d → ℤ) : 0 ≤ F.gam z :=
  mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => F.e_nonneg _)

theorem sum_e_le_gam (z : Fin d → ℤ) : ∑ z' ∈ latticeBox ρ z, F.e z' ≤ F.gam z :=
  le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => F.e_nonneg _) F.one_le_sqrt_U

theorem e_le_sum (z : Fin d → ℤ) : F.e z ≤ ∑ z' ∈ latticeBox ρ z, F.e z' :=
  Finset.single_le_sum (f := F.e) (fun _ _ => F.e_nonneg _) (Interp.self_mem_latticeBox ρ z)

theorem e_le_gam (z : Fin d → ℤ) : F.e z ≤ F.gam z := (F.e_le_sum z).trans (F.sum_e_le_gam z)

theorem one_le_hC (z : Fin d → ℤ) : 1 ≤ F.h z ^ C :=
  Real.one_le_rpow (F.one_le_h z) (zero_le_one.trans F.one_le_C)

/-- The energy of `χ` on the cells near `z`. -/
theorem sum_cellE_le_beta (b : Contact d n → ℝ) (z : Fin d → ℤ) :
    ∑ z' ∈ latticeBox ρ z, cellE F.A' z' b ≤ ∑ z' ∈ latticeBox ρ z, F.beta b z' :=
  Finset.sum_le_sum fun _ _ =>
    le_add_of_nonneg_right (mul_nonneg F.inv_t_nonneg (F.mass'_nonneg b _))

theorem sum_mass_le_beta (b : Contact d n → ℝ) (z : Fin d → ℤ) :
    F.t⁻¹ * ∑ z' ∈ latticeBox ρ z, faceSum z' (fun x => F.m' x * b x ^ 2) ≤
      ∑ z' ∈ latticeBox ρ z, F.beta b z' := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (F.cellE'_nonneg b _)

theorem sum_cellE_le_e (z : Fin d → ℤ) :
    ∑ z' ∈ latticeBox ρ z, cellE F.A z' F.u ≤ ∑ z' ∈ latticeBox ρ z, F.e z' :=
  Finset.sum_le_sum fun z' _ => (F.parts_le_e z').1

theorem sum_mass_le_e (z : Fin d → ℤ) :
    F.t⁻¹ * ∑ z' ∈ latticeBox ρ z, faceSum z' (fun x => F.m x * F.u x ^ 2) ≤
      ∑ z' ∈ latticeBox ρ z, F.e z' := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun z' _ => (F.parts_le_e z').2.2

/-- The properties of `χ`: it has all moments, is bounded, and the transfer of it too. -/
theorem facts_chi (hd : 1 ≤ d) : Change.IsRapid F.m' F.chi ∧
    Change.IsRapid F.m (transfer F.O F.chi) ∧ Change.IsLinGrowth F.chi := by
  obtain ⟨ru, _, M, hM⟩ := F.facts_u hd
  obtain ⟨ru', _, M', hM'⟩ := F.facts_u' hd
  have rTu : Change.IsRapid F.m' (transfer F.O F.u) :=
    Change.isRapid_transfer hd F.speed.area_le F.speed'.area_le
      (fun z hz q => (F.m_eq z hz q).symm) (Or.inr F.grow') ru
  have r : Change.IsRapid F.m' F.chi := rapid_sub F.m'_nonneg rTu ru'
  refine ⟨r, Change.isRapid_transfer hd F.speed'.area_le F.speed.area_le F.m_eq (Or.inr F.grow) r,
    (Change.IsLinGrowth.of_bounded (Change.abs_transfer_le hd F.O hM)).sub
      (Change.IsLinGrowth.of_bounded hM')⟩

/-- The source of the equation of `χ`, tested with `χ`: the energy is a sum of transfer defects. -/
theorem energy_identity (hd : 1 ≤ d) :
    let T : (Fin d → ℤ) → ℝ := fun z => transferCell F.O F.A' F.A z F.u F.chi +
      F.t⁻¹ * transferMass F.O F.m' F.m z F.u F.chi -
      F.t⁻¹ * faceSum z (fun x => F.f₀ x * (F.m' x * F.chi x - F.m x * transfer F.O F.chi x))
    Summable (F.beta F.chi) ∧ Summable T ∧ ∑' z, F.beta F.chi z = ∑' z, T z := by
  intro T
  obtain ⟨_, he, M, hM⟩ := F.facts_u hd
  obtain ⟨_, he', M', hM'⟩ := F.facts_u' hd
  obtain ⟨r, rT, lg⟩ := F.facts_chi hd
  have lf : Change.IsLinGrowth F.f₀ := by
    have hsum : Summable fun x => |F.f₀ x| :=
      summable_of_hasFiniteSupport (F.hf₀.subset fun x hx h => hx (by simp only [h, abs_zero]))
    exact .of_bounded (M := ∑' x, |F.f₀ x|) fun x => hsum.le_tsum x fun _ _ => abs_nonneg _
  obtain ⟨sb, eb⟩ := F.tsum_beta lg r
  set g : Contact d n → ℝ := fun x =>
    glueSum (fun z => (F.A' z)ᵀ *ᵥ cellVolt F.chi z) x + F.t⁻¹ * F.m' x * F.chi x with hg
  have r₁ : ∀ z a, F.A' z a a ≤ max F.κ₁ F.κ₂ * contactArea d n := fun z a =>
    (F.net'.rate_le z a).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (contactArea_pos d n).le)
  have r₂ : ∀ z a, F.A z a a ≤ max F.κ₁ F.κ₂ * contactArea d n := fun z a =>
    (F.net.rate_le z a).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (contactArea_pos d n).le)
  obtain ⟨sC, sM, e⟩ := Change.change_identity F.isNet' F.isNet r₁ r₂
    F.speed'.area_le F.speed.area_le (μ := F.t⁻¹) (O := F.O) (u₁ := F.u') (u₂ := F.u)
    (f := F.f₀) (w := F.chi) (g := g) r rT (fun x => rfl) he' he
    (.of_bounded hM') (.of_bounded hM)
    (.of_bounded (Change.abs_transfer_le hd F.O hM)) lf
  have s5 := r.summable_mul F.m'_nonneg lf
  have s6 := rT.summable_mul F.m_nonneg lf
  set D := fun z => faceSum z (fun x =>
    F.f₀ x * (F.m' x * F.chi x - F.m x * transfer F.O F.chi x)) with hD
  have hD' : ∀ z, D z = faceSum z (fun x => F.m' x * F.f₀ x * F.chi x) -
      faceSum z fun x => F.m x * F.f₀ x * transfer F.O F.chi x := fun z => by
    simp only [hD, faceSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have sD : Summable D :=
    ((Change.summable_prod_face s5).1.sub (Change.summable_prod_face s6).1).congr
      fun z => (hD' z).symm
  have eD : ∑' z, D z = (∑' x, F.m' x * F.f₀ x * F.chi x) -
      ∑' x, F.m x * F.f₀ x * transfer F.O F.chi x := by
    rw [tsum_congr hD', (Change.summable_prod_face s5).1.tsum_sub
      (Change.summable_prod_face s6).1, (Change.summable_prod_face s5).2,
      (Change.summable_prod_face s6).2]
  have sT : Summable T := (sC.add (sM.mul_left _)).sub (sD.mul_left _)
  refine ⟨sb, sT, ?_⟩
  have e1 : ∑' x, g x * (transfer F.O F.u x - F.u' x) = ∑' z, F.beta F.chi z := by
    rw [eb]
    exact tsum_congr fun x => mul_comm _ _
  have e2 : ∑' z, T z = (∑' z, transferCell F.O F.A' F.A z F.u F.chi) +
      F.t⁻¹ * (∑' z, transferMass F.O F.m' F.m z F.u F.chi) - F.t⁻¹ * ∑' z, D z := by
    rw [(sC.add (sM.mul_left _)).tsum_sub (sD.mul_left _), sC.tsum_add (sM.mul_left _),
      tsum_mul_left, tsum_mul_left]
  rw [← e1, e, e2, eD]
  ring

/-- The bound of one term of the energy of `χ`. -/
theorem energy_term_le (hd : 1 ≤ d) (z : Fin d → ℤ) :
    |transferCell F.O F.A' F.A z F.u F.chi +
        F.t⁻¹ * transferMass F.O F.m' F.m z F.u F.chi -
        F.t⁻¹ * faceSum z (fun x =>
          F.f₀ x * (F.m' x * F.chi x - F.m x * transfer F.O F.chi x))| ≤
      √(F.M.indicator (fun z => (4 * C * F.h z ^ C) ^ 2 * F.gam z) z *
        ∑ z' ∈ latticeBox ρ z, F.beta F.chi z') := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  have hμ := F.inv_t_nonneg
  have hh : 0 ≤ F.h z ^ C := zero_le_one.trans (F.one_le_hC z)
  have hK : 0 ≤ C * F.h z ^ C := mul_nonneg hC0 hh
  obtain ⟨hA, -, -, hm, -, hoff⟩ := F.cut F.u F.chi z
  by_cases hz : z ∈ F.M
  swap
  · have h3 : faceSum z (fun x =>
        F.f₀ x * (F.m' x * F.chi x - F.m x * transfer F.O F.chi x)) = 0 :=
      Finset.sum_eq_zero fun q _ => by
        dsimp only
        rw [F.m_eq z (F.off_M z hz).1 q, F.transfer_face hz, sub_self, mul_zero]
    rw [(hoff hz).1, (hoff hz).2.2, h3, mul_zero, add_zero, sub_zero, abs_zero]
    exact Real.sqrt_nonneg _
  rw [Set.indicator_of_mem hz]
  set α := ∑ z' ∈ latticeBox ρ z, F.beta F.chi z' with hα
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun _ _ => F.beta_nonneg _ _
  have hγ0 := F.gam_nonneg z
  set R := √(F.gam z * α) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have e : √((4 * C * F.h z ^ C) ^ 2 * F.gam z * α) = 4 * (C * F.h z ^ C) * R := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by
      rw [mul_assoc]; exact mul_nonneg (by norm_num) hK)]
    ring
  rw [e]
  -- the cell term
  have t1 : |transferCell F.O F.A' F.A z F.u F.chi| ≤ C * F.h z ^ C * R := by
    refine hA.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have hU0 : 0 ≤ F.U := zero_le_one.trans F.one_le_U
    have e4 : F.U ^ (1 / 4 : ℝ) = √(√F.U) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hU0]; norm_num
    rw [e4, ← Real.sqrt_mul (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (F.sum_cellE_le_e z) (Real.sqrt_nonneg _))
      (F.sum_cellE_le_beta _ z) (Finset.sum_nonneg fun _ _ => F.cellE'_nonneg _ _) hγ0
  -- the mass term
  have t2 : |F.t⁻¹ * transferMass F.O F.m' F.m z F.u F.chi| ≤ C * F.h z ^ C * R := by
    rw [abs_mul, abs_of_nonneg hμ]
    refine (mul_le_mul_of_nonneg_left hm hμ).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK
    set N := ∑ z' ∈ latticeBox ρ z, faceSum z' fun i => F.m i * F.u i ^ 2 with hN
    set N' := ∑ z' ∈ latticeBox ρ z, faceSum z' fun i => F.m' i * F.chi i ^ 2 with hN'
    have e5 : F.t⁻¹ * √(N * N') = √((F.t⁻¹ * N) * (F.t⁻¹ * N')) := by
      rw [mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hμ]
    rw [e5]
    exact Real.sqrt_le_sqrt (mul_le_mul ((F.sum_mass_le_e z).trans (F.sum_e_le_gam z))
      (F.sum_mass_le_beta _ z)
      (mul_nonneg hμ (Finset.sum_nonneg fun _ _ => F.mass'_nonneg _ _)) hγ0)
  -- the term with the datum
  have t3 : |F.t⁻¹ * faceSum z (fun x =>
      F.f₀ x * (F.m' x * F.chi x - F.m x * transfer F.O F.chi x))| ≤
      2 * (C * F.h z ^ C) * R := by
    rw [abs_mul, abs_of_nonneg hμ]
    have h1 : 1 ≤ C * F.h z ^ C := one_le_mul_of_one_le_of_one_le F.one_le_C (F.one_le_hC z)
    have h2 := Change.abs_face_cutoff_le hd (O := F.O) (ma := F.m') (mb := F.m) (φ := F.chi)
      (f := F.f₀) (z := z) F.speed'.area_le F.m_nonneg (fun hz' q => F.m_eq z hz' q) h1
      (F.faceSum_m'_le z) (F.faceSum_m_le z) (F.s_nonneg z) (F.abs_f₀ z)
    refine (mul_le_mul_of_nonneg_left h2 hμ).trans ?_
    set N2 := ∑ z' ∈ latticeBox 2 z, faceSum z' fun x => F.m' x * F.chi x ^ 2 with hN2
    have e6 : F.t⁻¹ * (2 * (C * F.h z ^ C) * F.s z * √N2) =
        2 * (C * F.h z ^ C) * √((F.t⁻¹ * F.s z ^ 2) * (F.t⁻¹ * N2)) := by
      have e7 : (F.t⁻¹ * F.s z ^ 2) * (F.t⁻¹ * N2) = (F.t⁻¹ * F.s z) ^ 2 * N2 := by ring
      rw [e7, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hμ (F.s_nonneg z))]
      ring
    rw [e6]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two hK)
    refine Real.sqrt_le_sqrt (mul_le_mul ((F.parts_le_e z).2.1.trans (F.e_le_gam z)) ?_
      (mul_nonneg hμ (Finset.sum_nonneg fun _ _ => F.mass'_nonneg _ _)) hγ0)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hμ) (F.sum_mass_le_beta _ z)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Interp.latticeBox_mono F.h2ρ z)
      fun _ _ _ => F.mass'_nonneg _ _
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans_eq ?_
  ring

/-- The energies after the cut against those before it, at one cell. -/
theorem excess_energy_le (z : Fin d → ℤ) : F.e' z - 2 * F.e z ≤
    2 * F.beta F.chi z + F.M.indicator (fun z => 6 * C * F.h z ^ C * F.gam z) z := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  have hμ := F.inv_t_nonneg
  have eu : F.u' = fun x => transfer F.O F.u x - F.chi x := by
    funext x; simp only [chi]; ring
  have ee : F.e' z = cellE F.A' z F.u' + F.t⁻¹ * F.s z ^ 2 +
      F.t⁻¹ * faceSum z (fun x => F.m' x * F.u' x ^ 2) +
      F.t⁻¹ * faceSum z (fun x => F.m' x * F.f₀ x ^ 2) := by
    have h : faceSum z (fun x => F.m' x * (F.u' x ^ 2 + F.f₀ x ^ 2)) =
        faceSum z (fun x => F.m' x * F.u' x ^ 2) + faceSum z fun x => F.m' x * F.f₀ x ^ 2 := by
      simp only [faceSum, mul_add, Finset.sum_add_distrib]
    rw [e', datumEnergy, h]; ring
  have h1 : F.t⁻¹ * faceSum z (fun x => F.m' x * F.chi x ^ 2) + cellE F.A' z F.chi =
      F.beta F.chi z := by rw [beta, add_comm]
  by_cases hz : z ∈ F.M
  · rw [Set.indicator_of_mem hz]
    obtain ⟨-, -, hT, -, hTm, -⟩ := F.cut F.u F.chi z
    have hK : 0 ≤ C * F.h z ^ C := mul_nonneg hC0 (zero_le_one.trans (F.one_le_hC z))
    have h1C : 1 ≤ C * F.h z ^ C := one_le_mul_of_one_le_of_one_le F.one_le_C (F.one_le_hC z)
    have a1 : cellE F.A' z (transfer F.O F.u) ≤ C * F.h z ^ C * F.gam z := by
      refine hT.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (F.sum_cellE_le_e z) (Real.sqrt_nonneg _)) hK
    have a2 : F.t⁻¹ * faceSum z (fun x => F.m' x * transfer F.O F.u x ^ 2) ≤
        C * F.h z ^ C * F.gam z := by
      refine (mul_le_mul_of_nonneg_left hTm hμ).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((F.sum_mass_le_e z).trans (F.sum_e_le_gam z)) hK
    have a3 : F.t⁻¹ * faceSum z (fun x => F.m' x * F.f₀ x ^ 2) ≤ C * F.h z ^ C * F.gam z := by
      refine (mul_le_mul_of_nonneg_left (F.datum_mass_le z) hμ).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((F.parts_le_e z).2.1.trans (F.e_le_gam z)) hK
    have a4 : F.t⁻¹ * F.s z ^ 2 ≤ C * F.h z ^ C * F.gam z :=
      ((F.parts_le_e z).2.1.trans (F.e_le_gam z)).trans
        (le_mul_of_one_le_left (F.gam_nonneg z) h1C)
    have b2 := mul_le_mul_of_nonneg_left
      (faceSum_sub_sq_le F.m'_nonneg (transfer F.O F.u) F.chi z) hμ
    have b3 : faceSum z (fun x => F.m' x * (transfer F.O F.u x - F.chi x) ^ 2) =
        faceSum z fun x => F.m' x * F.u' x ^ 2 := by
      rw [eu]
    have b1 : cellE F.A' z F.u' ≤
        2 * cellE F.A' z (transfer F.O F.u) + 2 * cellE F.A' z F.chi := by
      rw [eu]; exact cellE_sub_le (F.isNet' z) _ _
    rw [b3] at b2
    have e0 := F.e_nonneg z
    have e6 : 6 * C * F.h z ^ C * F.gam z = 6 * (C * F.h z ^ C * F.gam z) := by ring
    rw [ee, e6]
    linarith
  · rw [Set.indicator_of_notMem hz, add_zero]
    obtain ⟨hO, -, hA⟩ := F.off_M z hz
    have eA : ∀ v, cellE F.A' z v = cellE F.A z v := fun v => by rw [cellE, cellE, hA]
    have em : ∀ v : Contact d n → ℝ, faceSum z (fun x => F.m' x * v x ^ 2) =
        faceSum z fun x => F.m x * v x ^ 2 := fun v =>
      Finset.sum_congr rfl fun q _ => by
        dsimp only
        rw [F.m_eq z hO q]
    have eT : cellVolt F.u' z = cellVolt (fun x => F.u x - F.chi x) z := by
      funext b
      have h2 : transfer F.O F.u (glue z b) = F.u (glue z b) :=
        congrFun (cellVolt_transfer_far (F.off_M z hz).2.1 F.u) b
      simp only [cellVolt, chi, h2]
      ring
    have eT2 : faceSum z (fun x => F.m x * F.u' x ^ 2) =
        faceSum z fun x => F.m x * (F.u x - F.chi x) ^ 2 :=
      Finset.sum_congr rfl fun q _ => by
        have h2 := F.transfer_face hz F.u q
        simp only [chi, h2]
        ring
    have b1 : cellE F.A z F.u' ≤ 2 * cellE F.A z F.u + 2 * cellE F.A z F.chi := by
      have h2 := cellE_sub_le (F.isNet z) F.u F.chi
      rwa [cellE, ← eT] at h2
    have b2 := mul_le_mul_of_nonneg_left (faceSum_sub_sq_le F.m_nonneg F.u F.chi z) hμ
    rw [← eT2] at b2
    have e1 := F.e_eq z
    have h3 := mul_nonneg hμ (sq_nonneg (F.s z))
    have h4 := mul_nonneg hμ (F.mass_nonneg F.f₀ z)
    rw [em, eA] at h1
    rw [ee, eA, em, em]
    linarith

/-- The energy of `χ` is bounded by the sum of its prices near the gaps. -/
theorem ofReal_tsum_beta_chi_le (hd : 1 ≤ d) :
    ENNReal.ofReal (∑' z, F.beta F.chi z) ≤ ((2 * ρ + 1) ^ d : ℕ) *
      ∑' z, ENNReal.ofReal (F.M.indicator (fun z => (4 * C * F.h z ^ C) ^ 2 * F.gam z) z) := by
  obtain ⟨sb, sT, e⟩ := F.energy_identity hd
  exact le_of_overlap ρ sT e (fun z => F.beta_nonneg _ z) sb le_rfl
    (fun z => Set.indicator_nonneg (fun z _ => mul_nonneg (sq_nonneg _) (F.gam_nonneg z)) z)
    (fun z => F.energy_term_le hd z)

/-- The sum of the excesses of the energies after the cut. -/
theorem tsum_excess_energy_le (hd : 1 ≤ d) :
    ∑' z, ENNReal.ofReal (F.e' z - 2 * F.e z) ≤
      ENNReal.ofReal (((2 * ρ + 1) ^ d : ℕ) * (32 * C ^ 2) + 6 * C) *
        ∑' z, F.M.indicator (fun z => ENNReal.ofReal (F.h z ^ (2 * C) * F.gam z)) z := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  set V : ℕ := (2 * ρ + 1) ^ d with hV
  set S := ∑' z, F.M.indicator (fun z => ENNReal.ofReal (F.h z ^ (2 * C) * F.gam z)) z with hS
  have hh : ∀ z, 0 < F.h z := fun z => zero_lt_one.trans_le (F.one_le_h z)
  have h2C : ∀ z, F.h z ^ (2 * C) = F.h z ^ C * F.h z ^ C := fun z => by
    rw [two_mul, Real.rpow_add (hh z)]
  have key : ∀ (K : ℝ), 0 ≤ K → ∀ (G : (Fin d → ℤ) → ℝ),
      (∀ z, G z ≤ K * (F.h z ^ (2 * C) * F.gam z)) →
      ∑' z, ENNReal.ofReal (F.M.indicator G z) ≤ ENNReal.ofReal K * S := by
    intro K hK G hG
    rw [hS, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    by_cases hz : z ∈ F.M
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hG z)
    · rw [Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
      exact zero_le
  have hb : ENNReal.ofReal (∑' z, F.beta F.chi z) ≤ ENNReal.ofReal (V * (16 * C ^ 2)) * S := by
    refine (F.ofReal_tsum_beta_chi_le hd).trans ?_
    rw [← hV, ENNReal.ofReal_mul (Nat.cast_nonneg V), ENNReal.ofReal_natCast, mul_assoc]
    refine mul_le_mul_right (key _ (by positivity) _ fun z => le_of_eq ?_) _
    rw [h2C]; ring
  have hsb := (F.energy_identity hd).1
  have h1 : ∀ z, ENNReal.ofReal (F.e' z - 2 * F.e z) ≤
      2 * ENNReal.ofReal (F.beta F.chi z) +
        ENNReal.ofReal (F.M.indicator (fun z => 6 * C * F.h z ^ C * F.gam z) z) := fun z => by
    refine (ENNReal.ofReal_le_ofReal (F.excess_energy_le z)).trans
      (ENNReal.ofReal_add_le.trans_eq ?_)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left,
    ← ENNReal.ofReal_tsum_of_nonneg (fun z => F.beta_nonneg _ z) hsb]
  have h6 : ∑' z, ENNReal.ofReal (F.M.indicator (fun z => 6 * C * F.h z ^ C * F.gam z) z) ≤
      ENNReal.ofReal (6 * C) * S := by
    refine key _ (by positivity) _ fun z => ?_
    rw [mul_assoc (6 * C)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (F.gam_nonneg z))
      (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (F.one_le_h z) (by linarith)
  refine (add_le_add (mul_le_mul_right hb _) h6).trans_eq ?_
  rw [show (V : ℝ) * (32 * C ^ 2) + 6 * C = 2 * (V * (16 * C ^ 2)) + 6 * C by ring,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, add_mul, mul_assoc]

end Frame

end HDHC.ExtG
