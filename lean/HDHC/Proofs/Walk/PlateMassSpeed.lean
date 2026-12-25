module

public import HDHC.Statements.Walk.PlateMassSpeed
public import HDHC.Proofs.Walk.PlateVoltage

/-!
# A plate mass is a speed mass

Proof of `PlateMassSpeed.Stmt`:
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace W3

variable {d n : ℕ}

/-- The weights `ω` of the contacts of `P_z` have the sum `d`. -/
theorem faceSum_contactArea (z : Fin d → ℤ) :
    faceSum z (fun _ : Contact d n => contactArea d n) = d := by
  have h1 : ∀ i : Fin d, Fintype.card ({j : Fin d // j ≠ i} → Fin (3 ^ n)) = (3 ^ n) ^ (d - 1) := by
    intro i
    simp [Fintype.card_subtype_compl]
  rw [faceSum, Finset.sum_const, Finset.card_univ, Fintype.card_sigma,
    Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, contactArea, mesh]
  rw [smul_eq_mul]
  push_cast
  rw [inv_pow]
  field_simp

/-- Two terminals of one cell are at maximum distance at most one. -/
theorem norm_point_glue_sub_le (z : Fin d → ℤ) (a b : Terminal d n) :
    ‖(glue z a).point - (glue z b).point‖ ≤ 1 := by
  rw [glue_point, glue_point, add_sub_add_left_eq_sub]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have h1 := Terminal.point_mem a i
  have h2 := Terminal.point_mem b i
  rw [Real.norm_eq_abs, Pi.sub_apply]
  have := abs_sub (a.point i) (b.point i)
  linarith only [this, h1, h2]

/-- `Γ(h)` vanishes at contacts that are farther than one from the support of `h`. -/
theorem gamma_eq_zero_of_far {A : (Fin d → ℤ) → CellMap d n} {h : Contact d n → ℝ}
    {z : Fin d → ℤ} {r : ℝ} (hh : ∀ x : Contact d n, r ≤ ‖x.point - intVec z‖ → h x = 0)
    {x : Contact d n} (hx : r + 1 ≤ ‖x.point - intVec z‖) : (globalNet A).gamma h x = 0 := by
  have : ∀ e : (Fin d → ℤ) × Contact d n,
      ((globalNet A).rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2 = 0 := by
    intro e
    by_cases hr : (globalNet A).rate e.1 x e.2 = 0
    · simp [hr]
    obtain ⟨a, b, ha, hb⟩ := exists_glue_of_rate_ne_zero hr
    have h1 := norm_point_glue_sub_le e.1 a b
    rw [ha, hb] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub x.point e.2.point (intVec z)
    rw [hh x (by linarith only [hx]), hh e.2 (by linarith only [hx, h1, h2]), sub_self]
    simp
  simp [RateNetwork.gamma, this]

/-- Only the plates of the cells at distance at most `100 d + 1` from `x` see `x`. -/
theorem gamma_plate_eq_zero {A : (Fin d → ℤ) → CellMap d n} {h : Contact d n → ℝ}
    {z : Fin d → ℤ} (hh : IsPlate (globalNet A) z h) {x : Contact d n}
    (hz : z ∉ latticeBox (100 * d + 1) x.1) : (globalNet A).gamma h x = 0 := by
  refine gamma_eq_zero_of_far hh.zero (le_of_not_gt fun hlt => hz ?_)
  have h1 : x.1 ∈ latticeBox (100 * d + 1) z := by
    have h2 := mem_latticeBox_of_dist (z := z) (z' := x.1) (a := posTerm x) (k := 100 * d + 1)
      (r := 100 * d + 1) (by rw [glue_posTerm]; exact hlt.le) (by push_cast; linarith only)
    exact h2
  rw [mem_latticeBox] at h1 ⊢
  intro i
  have := h1 i
  omega

/-- `Γ(h_z)` depends only on the maps of the cells near the plate. -/
theorem gamma_plate_congr {A B : (Fin d → ℤ) → CellMap d n} {h : Contact d n → ℝ}
    {z : Fin d → ℤ} (hh : ∀ x : Contact d n, 100 * d ≤ ‖x.point - intVec z‖ → h x = 0)
    (hAB : ∀ z' ∈ latticeBox (100 * d + 1) z, A z' = B z') (x : Contact d n) :
    (globalNet A).gamma h x = (globalNet B).gamma h x := by
  unfold RateNetwork.gamma
  congr 1
  refine tsum_congr fun e => ?_
  by_cases hc : e.1 ∈ latticeBox (100 * d + 1) z
  · have : (globalNet A).rate e.1 x e.2 = (globalNet B).rate e.1 x e.2 := by
      simp only [globalNet, hAB _ hc]
    rw [this]
  have hfar : ∀ a : Terminal d n, h (glue e.1 a) = 0 := fun a => by
    refine hh _ (le_of_not_gt fun hlt => hc ?_)
    exact latticeBox_mono (by omega) z (mem_box_of_near hlt)
  have : ∀ C : (Fin d → ℤ) → CellMap d n,
      ((globalNet C).rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2 = 0 := by
    intro C
    by_cases hr : (globalNet C).rate e.1 x e.2 = 0
    · simp [hr]
    obtain ⟨a, b, ha, hb⟩ := exists_glue_of_rate_ne_zero hr
    rw [← ha, ← hb, hfar, hfar, sub_self]
    simp
  rw [this, this]

end W3

open W3 in
theorem PlateMassSpeed.proof : PlateMassSpeed.Stmt := by
  intro d N c₁ hd hc₁
  obtain ⟨cv, hcv, hPV⟩ := PlateVoltage.proof d c₁ hd hc₁
  set M : ℝ := (((2 * (100 * d + 1) + 1) ^ d : ℕ) : ℝ) with hM
  set C : ℝ := d + (1 + d) * c₁ + 4 * M * N * cv + c₁ + cv with hC
  have hc0 : (0 : ℝ) ≤ c₁ := zero_le_one.trans hc₁
  have hcv0 : (0 : ℝ) ≤ cv := zero_le_one.trans hcv
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1C : (1 : ℝ) ≤ C := by
    have h1 : 0 ≤ (1 + (d : ℝ)) * c₁ := mul_nonneg (by positivity) hc0
    have h2 : 0 ≤ 4 * M * N * cv := mul_nonneg (mul_nonneg (by positivity) (by positivity)) hcv0
    rw [hC]; linarith only [h1, h2, hd1, hc0, hcv0]
  refine ⟨C, h1C, fun n U κ₀ A H hA D hD => ?_⟩
  have hA' : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hAT : ∀ z, IsNetwork ((A z)ᵀ) := fun z => (hA' z).transpose
  have hω := contactArea_pos d n
  -- the plates of the list
  have hPVm : ∀ α z, ∀ w, WeightBound H (100 * d + 1) z w →
      (globalNet (D.map α z)).energySum (D.plate α z) ≤ ENNReal.ofReal (cv * w ^ cv) := by
    intro α z w hw
    obtain ⟨h, -, huniq, -, hen, -⟩ := hPV n (D.map α z) H hA.one_le_H (hD.plateMap α z) z
    rw [huniq _ (hD.plate α z)]
    exact hen w hw
  have hPVt : ∀ α z, ∀ w, WeightBound H (100 * d + 1) z w →
      (globalNet fun z' => (D.map α z z')ᵀ).energySum (D.plateT α z) ≤
        ENNReal.ofReal (cv * w ^ cv) := by
    intro α z w hw
    obtain ⟨h, -, huniq, -, hen, -⟩ := hPV n (fun z' => (D.map α z z')ᵀ) H hA.one_le_H
      (fun z' => (hD.plateMap α z z').transpose) z
    rw [huniq _ (hD.plateT α z)]
    exact hen w hw
  -- the terms of the mass
  set G : (Fin d → ℤ) → Contact d n → ℝ := fun z x => ∑ α,
    ((globalNet (D.map α z)).gamma (D.plate α z) x +
      (globalNet fun z' => (D.map α z z')ᵀ).gamma (D.plateT α z) x) with hG
  have hG0 : ∀ z x, 0 ≤ G z x := fun z x =>
    Finset.sum_nonneg fun α _ => add_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _)
  have hGbox : ∀ (x : Contact d n), ∀ z ∉ latticeBox (100 * d + 1) x.1, G z x = 0 := by
    intro x z hz
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [gamma_plate_eq_zero (hD.plate α z) hz, gamma_plate_eq_zero (hD.plateT α z) hz, add_zero]
  have hmass : ∀ x, D.mass x = contactArea d n + glueSum D.base x +
      2 * ∑ z ∈ latticeBox (100 * d + 1) x.1, G z x := by
    intro x
    rw [MassData.mass, tsum_eq_sum (hGbox x)]
  have hbase : ∀ x : Contact d n, 0 ≤ glueSum D.base x := fun x => by
    rw [glueSum_eq]; exact add_nonneg (hD.base_nonneg _ _) (hD.base_nonneg _ _)
  have harea : ∀ x, contactArea d n ≤ D.mass x := fun x => by
    have h1 := hbase x
    have h2 : 0 ≤ ∑ z ∈ latticeBox (100 * d + 1) x.1, G z x :=
      Finset.sum_nonneg fun z _ => hG0 z x
    rw [hmass]; linarith only [h1, h2]
  -- (M1)
  have hmassle : ∀ (z : Fin d → ℤ) (h : ℝ), WeightBound H (210 * d) z h →
      faceSum z D.mass ≤ C * h ^ C := by
    intro z h hw
    have hwz : ∀ z', z' ∈ latticeBox (210 * d) z → H z' ≤ h := hw
    have hh1 : 1 ≤ h := (hA.one_le_H z).trans (hwz z (by
      rw [mem_latticeBox]; intro i; omega))
    have hh0 : 0 ≤ h := zero_le_one.trans hh1
    -- the local terms
    have hbs : ∀ z' ∈ latticeBox (210 * d) z, ∑ a, D.base z' a ≤ c₁ * h ^ c₁ := by
      intro z' hz'
      refine (hD.base_sum_le z').trans (mul_le_mul_of_nonneg_left ?_ hc0)
      exact Real.rpow_le_rpow (zero_le_one.trans (hA.one_le_H z')) (hwz z' hz') hc0
    have hT2 : faceSum z (glueSum D.base) ≤ (1 + d) * (c₁ * h ^ c₁) := by
      have h1 : faceSum z (glueSum D.base) =
          ∑ s : FacePlace d n, D.base z ⟨s.1, true, s.2⟩ +
            ∑ s : FacePlace d n, D.base (z + Pi.single s.1 1) ⟨s.1, false, s.2⟩ := by
        rw [faceSum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => glueSum_eq _ _
      have h2 : ∑ s : FacePlace d n, D.base z ⟨s.1, true, s.2⟩ ≤ ∑ a, D.base z a := by
        refine Finset.sum_le_sum_of_injOn
          (fun s : FacePlace d n => (⟨s.1, true, s.2⟩ : Terminal d n)) ?_
          (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => hD.base_nonneg _ _)
        rintro ⟨i, s⟩ _ ⟨j, t⟩ _ hst
        simp only [Terminal.mk.injEq, true_and] at hst
        obtain ⟨rfl, hst⟩ := hst
        rw [eq_of_heq hst]
      have h3 : ∑ s : FacePlace d n, D.base (z + Pi.single s.1 1) ⟨s.1, false, s.2⟩ ≤
          ∑ i : Fin d, ∑ a, D.base (z + Pi.single i 1) a := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_le_sum fun i _ => ?_
        refine Finset.sum_le_sum_of_injOn (fun s => (⟨i, false, s⟩ : Terminal d n)) ?_
          (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => hD.base_nonneg _ _)
        intro s _ t _ hst
        simp only [Terminal.mk.injEq, true_and] at hst
        exact eq_of_heq hst
      have h4 : ∑ i : Fin d, ∑ a, D.base (z + Pi.single i 1) a ≤ d * (c₁ * h ^ c₁) := by
        have h5 : ∀ i : Fin d, ∑ a, D.base (z + Pi.single i 1) a ≤ c₁ * h ^ c₁ := by
          intro i
          refine hbs _ ?_
          rw [mem_latticeBox]
          intro j
          rw [Pi.add_apply]
          by_cases hj : j = i
          · subst hj; rw [Pi.single_eq_same]; omega
          · rw [Pi.single_eq_of_ne hj]; omega
        refine (Finset.sum_le_sum fun i _ => h5 i).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h6 := hbs z (by rw [mem_latticeBox]; intro i; omega)
      rw [h1]
      linarith only [h2, h3, h4, h6]
    -- the plates
    have hT3 : faceSum z (fun x => ∑ z' ∈ latticeBox (100 * d + 1) x.1, G z' x) ≤
        M * (N * (2 * (cv * h ^ cv))) := by
      have h1 : faceSum z (fun x => ∑ z' ∈ latticeBox (100 * d + 1) x.1, G z' x) =
          ∑ z' ∈ latticeBox (100 * d + 1) z, faceSum z (G z') := by
        simp only [faceSum]
        exact Finset.sum_comm
      have hK : 0 ≤ cv * h ^ cv := mul_nonneg hcv0 (Real.rpow_nonneg hh0 _)
      have hsum : ∀ (B : (Fin d → ℤ) → CellMap d n), (∀ y, IsNetwork (B y)) →
          ∀ g : Contact d n → ℝ, (globalNet B).energySum g ≤ ENNReal.ofReal (cv * h ^ cv) →
          faceSum z (fun x => (globalNet B).gamma g x) ≤ cv * h ^ cv := by
        intro B hB g hg
        have hinj : Function.Injective fun s : FacePlace d n => ((z, s) : Contact d n) :=
          fun _ _ h => (Prod.mk.inj h).2
        have h2 : ENNReal.ofReal (faceSum z fun x => (globalNet B).gamma g x) ≤
            ENNReal.ofReal (cv * h ^ cv) := by
          rw [faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => gamma_nonneg _ _,
            ← tsum_fintype (L := SummationFilter.unconditional _)]
          refine (ENNReal.tsum_comp_le_tsum_of_injective hinj fun x =>
            ENNReal.ofReal ((globalNet B).gamma g x)).trans ?_
          rwa [tsum_ofReal_gamma (isRegular_globalNet hB)]
        exact (ENNReal.ofReal_le_ofReal_iff hK).1 h2
      have h3 : ∀ z' ∈ latticeBox (100 * d + 1) z, faceSum z (G z') ≤ N * (2 * (cv * h ^ cv)) := by
        intro z' hz'
        have hw' : WeightBound H (100 * d + 1) z' h := by
          intro y hy
          refine hwz y ?_
          rw [mem_latticeBox] at hy hz' ⊢
          intro i
          have := hy i
          have := hz' i
          omega
        have h4 : faceSum z (G z') = ∑ α : Fin N,
            (faceSum z (fun x => (globalNet (D.map α z')).gamma (D.plate α z') x) +
              faceSum z fun x =>
                (globalNet fun y => (D.map α z' y)ᵀ).gamma (D.plateT α z') x) := by
          simp only [faceSum, hG, ← Finset.sum_add_distrib]
          exact Finset.sum_comm
        rw [h4]
        refine (Finset.sum_le_sum fun α _ => add_le_add
          (hsum _ (fun y => (hD.plateMap α z' y).isNetwork) _ (hPVm α z' h hw'))
          (hsum _ (fun y => (hD.plateMap α z' y).isNetwork.transpose) _
            (hPVt α z' h hw'))).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul]
      have hcard : ((latticeBox (100 * d + 1) z).card : ℝ) = M := by
        have : (latticeBox (100 * d + 1) z).card = (2 * (100 * d + 1) + 1) ^ d := by
          rw [latticeBox, Pi.card_Icc]
          simp only [Int.card_Icc]
          rw [Finset.prod_congr rfl (g := fun _ => 2 * (100 * d + 1) + 1) fun i _ => by omega,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [this, hM]
      rw [h1]
      refine (Finset.sum_le_sum h3).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hsplit : faceSum z D.mass = d + faceSum z (glueSum D.base) +
        2 * faceSum z (fun x => ∑ z' ∈ latticeBox (100 * d + 1) x.1, G z' x) := by
      rw [← faceSum_contactArea (n := n) z]
      simp only [faceSum, hmass, Finset.sum_add_distrib, Finset.mul_sum]
    have hp1 : h ^ c₁ ≤ h ^ C := by
      refine Real.rpow_le_rpow_of_exponent_le hh1 ?_
      have h1 : 0 ≤ (1 + (d : ℝ)) * c₁ := mul_nonneg (by positivity) hc0
      have h2 : 0 ≤ 4 * M * N * cv := mul_nonneg (mul_nonneg (by positivity) (by positivity)) hcv0
      rw [hC]; linarith only [h1, h2, hd1, hcv0]
    have hp2 : h ^ cv ≤ h ^ C := by
      refine Real.rpow_le_rpow_of_exponent_le hh1 ?_
      have h1 : 0 ≤ (1 + (d : ℝ)) * c₁ := mul_nonneg (by positivity) hc0
      have h2 : 0 ≤ 4 * M * N * cv := mul_nonneg (mul_nonneg (by positivity) (by positivity)) hcv0
      rw [hC]; linarith only [h1, h2, hd1, hc0]
    have hp0 : 1 ≤ h ^ C := Real.one_le_rpow hh1 (zero_le_one.trans h1C)
    have e1 : (d : ℝ) ≤ d * h ^ C := le_mul_of_one_le_right (by positivity) hp0
    have e2 : (1 + d) * (c₁ * h ^ c₁) ≤ (1 + d) * c₁ * h ^ C := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp1 hc0) (by positivity)
    have e3 : 2 * (M * (N * (2 * (cv * h ^ cv)))) ≤ 4 * M * N * cv * h ^ C := by
      have : 4 * M * N * cv * h ^ cv ≤ 4 * M * N * cv * h ^ C :=
        mul_le_mul_of_nonneg_left hp2
          (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hcv0)
      refine le_trans (le_of_eq (by ring)) this
    have e4 : 0 ≤ (c₁ + cv) * h ^ C :=
      mul_nonneg (add_nonneg hc0 hcv0) (zero_le_one.trans hp0)
    have e5 : C * h ^ C = d * h ^ C + (1 + d) * c₁ * h ^ C + 4 * M * N * cv * h ^ C +
        (c₁ + cv) * h ^ C := by rw [hC]; ring
    rw [hsplit, e5]
    linarith only [hT2, hT3, e1, e2, e3, e4]
  -- (M2)
  choose α hα using hD.actual
  have hplate : ∀ (B : (Fin d → ℤ) → CellMap d n), (∀ z, IsNetwork (B z)) →
      ∀ (L : (Fin d → ℤ) → (Fin d → ℤ) → CellMap d n),
      (∀ z z', IsPlateMap (c₁ * H z' ^ c₁) (L z z')) →
      (∀ z, ∀ z' ∈ latticeBox (100 * d + 1) z, B z' = L z z') →
      ∀ g : (Fin d → ℤ) → Contact d n → ℝ, (∀ z, IsPlate (globalNet (L z)) z (g z)) →
      (∀ z x, (globalNet (L z)).gamma (g z) x ≤ G z x) →
      ∃ h : (Fin d → ℤ) → Contact d n → ℝ, (∀ z, IsPlate (globalNet B) z (h z)) ∧
        ∀ x, ∑' z, ENNReal.ofReal (2 * (globalNet B).gamma (h z) x) ≤
          ENNReal.ofReal (D.mass x) := by
    intro B hB L hL hBL g hg hgG
    refine ⟨g, fun z => ?_, fun x => ?_⟩
    · obtain ⟨h, -, huniq, -, -, hloc⟩ := hPV n (L z) H hA.one_le_H (hL z) z
      rw [huniq _ (hg z)]
      exact hloc B hB (hBL z)
    have hle : ∀ z, (globalNet B).gamma (g z) x ≤ G z x := fun z => by
      rw [gamma_plate_congr (hg z).zero (hBL z) x]
      exact hgG z x
    have hzero : ∀ z ∉ latticeBox (100 * d + 1) x.1,
        ENNReal.ofReal (2 * (globalNet B).gamma (g z) x) = 0 := by
      intro z hz
      refine ENNReal.ofReal_of_nonpos ?_
      have := hle z
      rw [hGbox x z hz] at this
      linarith only [this]
    rw [tsum_eq_sum hzero, ← ENNReal.ofReal_sum_of_nonneg fun z _ =>
      mul_nonneg two_pos.le (gamma_nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum, hmass]
    have h1 := Finset.sum_le_sum (s := latticeBox (100 * d + 1) x.1) fun z _ => hle z
    have h2 := hbase x
    linarith only [h1, h2, hω]
  have hplates : ∃ h : (Fin d → ℤ) → Contact d n → ℝ, (∀ z, IsPlate (globalNet A) z (h z)) ∧
      ∀ x, ∑' z, ENNReal.ofReal (2 * (globalNet A).gamma (h z) x) ≤ ENNReal.ofReal (D.mass x) := by
    refine hplate A hA' (fun z => D.map (α z) z) (fun z z' => hD.plateMap (α z) z z')
      (fun z z' hz' => (hα z z' hz').symm) (fun z => D.plate (α z) z)
      (fun z => hD.plate (α z) z) fun z x => ?_
    refine le_trans (le_add_of_nonneg_right (gamma_nonneg _ _)) (Finset.single_le_sum
      (f := fun β => (globalNet (D.map β z)).gamma (D.plate β z) x +
        (globalNet fun z' => (D.map β z z')ᵀ).gamma (D.plateT β z) x)
      (fun β _ => add_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _)) (Finset.mem_univ (α z)))
  have hplatesT : ∃ h : (Fin d → ℤ) → Contact d n → ℝ,
      (∀ z, IsPlate (globalNet fun z => (A z)ᵀ) z (h z)) ∧
      ∀ x, ∑' z, ENNReal.ofReal (2 * (globalNet fun z => (A z)ᵀ).gamma (h z) x) ≤
        ENNReal.ofReal (D.mass x) := by
    refine hplate (fun z => (A z)ᵀ) hAT (fun z z' => (D.map (α z) z z')ᵀ)
      (fun z z' => (hD.plateMap (α z) z z').transpose)
      (fun z z' hz' => by rw [hα z z' hz']) (fun z => D.plateT (α z) z)
      (fun z => hD.plateT (α z) z) fun z x => ?_
    refine le_trans (le_add_of_nonneg_left (gamma_nonneg _ _)) (Finset.single_le_sum
      (f := fun β => (globalNet (D.map β z)).gamma (D.plate β z) x +
        (globalNet fun z' => (D.map β z z')ᵀ).gamma (D.plateT β z) x)
      (fun β _ => add_nonneg (gamma_nonneg _ _) (gamma_nonneg _ _)) (Finset.mem_univ (α z)))
  refine ⟨⟨harea, hmassle, hplates, hplatesT⟩, ⟨harea, hmassle, hplatesT, ?_⟩, fun z => ?_⟩
  · simpa only [transpose_transpose] using hplates
  · rw [← faceSum_contactArea (n := n) z]
    exact Finset.sum_le_sum fun s _ => harea _

end HDHC
