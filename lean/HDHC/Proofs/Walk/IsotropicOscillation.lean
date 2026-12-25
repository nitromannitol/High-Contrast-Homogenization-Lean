module

public import HDHC.Statements.Walk.IsotropicOscillation
public import HDHC.Statements.Walk.MassOscillation
public import HDHC.Statements.Walk.AreaOscillation
public import HDHC.Statements.Walk.LossMoments
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import HDHC.Proofs.Walk.IsotropicOscillation.Geometry
public import HDHC.Proofs.Walk.IterationLimit.Cells
public import HDHC.Proofs.Walk.IterationLimit.Constant
public import HDHC.Proofs.Walk.ConstantMono
public import HDHC.Proofs.Walk.AreaOscillation
public import HDHC.Proofs.Walk.LossMoments
public import HDHC.Proofs.Walk.MassOscillation
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.PlateVoltage

/-!
# The isotropic oscillation bound: proof

Target `IsotropicOscillation.Stmt`: In one sample the oscillation in the mass norm on `P_z` is
bounded by (5.6), and the difference of the area means of the cells `0` and `z` by (5.6)-area along
a lattice path; then the weights are removed by (6.16).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

namespace W9

variable {d n N : ℕ}

/-- The bound in one sample. -/
private theorem osc_sample (hd : 1 ≤ d) {U c₁ κ₀ cm ca c₀ : ℝ} {k k₀ : ℕ}
    {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ} {D : MassData d n N}
    (hc₁ : 1 ≤ c₁) (hcm : 1 ≤ cm) (hca : 1 ≤ ca) (hc₀ : c₀ ≤ c₁)
    (hF : IsNetworkField U c₁ κ₀ A H) (hsm : IsSpeedMass c₀ k₀ A H D.mass)
    (v F : Contact d n → ℝ)
    (hmass : ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (0 : ℕ)) →
      B.Nonempty → B ⊆ Finset.Icc lo hi →
      let Bp := Finset.Icc (fun i => lo i - k) fun i => hi i + k
      ∀ h : ℝ, (∀ z ∈ Bp, H z ≤ h) → ∀ u F : Contact d n → ℝ,
        (∀ x, x.1 ∈ Bp → (globalNet A).op u x = D.mass x * F x) →
        ∑ z ∈ B, faceSum z (fun x => D.mass x * (u x - boxMean B u) ^ 2) ≤
          cm * h ^ cm * (U * ∑ z ∈ Bp, cellE A z u +
            ∑ z ∈ Bp, faceSum z fun x => D.mass x * F x ^ 2))
    (harea : ∀ (lo hi : Fin d → ℤ) (B : Finset (Fin d → ℤ)), (∀ i, hi i - lo i ≤ (1 : ℕ)) →
      B.Nonempty → B ⊆ Finset.Icc lo hi → ∀ h : ℝ, (∀ z ∈ Finset.Icc lo hi, H z ≤ h) →
      ∀ (v : Contact d n → ℝ) (b : ℝ),
        (b = boxMean B v ∨ ∃ z ∈ Finset.Icc lo hi, b = areaMean (cellVolt v z)) →
        ∑ z ∈ Finset.Icc lo hi, areaNormSq (fun a => cellVolt v z a - b) ≤
          ca * h ^ ca * U * ∑ z ∈ Finset.Icc lo hi, cellE A z v)
    (hop : ∀ x, (globalNet A).op v x = D.mass x * F x)
    {z : Fin d → ℤ} {L : ℕ} {p : ℕ → Fin d → ℤ} (hp0 : p 0 = 0) (hpL : p L = z)
    (hp : ∀ i < L, ∃ j, p (i + 1) = p i + Pi.single j 1 ∨ p i = p (i + 1) + Pi.single j 1)
    {h₀ : ℝ} {hw : ℕ → ℝ} (h₀box : ∀ y ∈ latticeBox (max k k₀) z, H y ≤ h₀)
    (hh : ∀ i < L, h₀ ≤ hw i ∧ H (p i) ≤ hw i ∧ H (p (i + 1)) ≤ hw i) :
    faceSum z (fun x => D.mass x * (v x - areaMean (cellVolt v 0)) ^ 2) ≤
      (2 * cm + 4 * c₁ * ca) *
        ((∑ y ∈ latticeBox k z, U * (h₀ ^ (cm + ca + c₁) * cellE A y v)) +
          (∑ y ∈ latticeBox k z,
            h₀ ^ (cm + ca + c₁) * faceSum y fun x => D.mass x * F x ^ 2) +
          U * (h₀ ^ (cm + ca + c₁) * cellE A z v) +
          L * ∑ i ∈ Finset.range L, U * (hw i ^ (cm + ca + c₁) * cellE A (p i) v +
            hw i ^ (cm + ca + c₁) * cellE A (p (i + 1)) v)) := by
  have hU : 0 ≤ U := zero_le_one.trans hF.one_le_U
  have hnet : ∀ y, IsNetwork (A y) := fun y => (hF.regular y).isNetwork
  have he : ∀ y, 0 ≤ cellE A y v := fun y => cellE_nonneg (hnet y) v
  have hm0 : ∀ x, 0 ≤ D.mass x := fun x => (contactArea_pos d n).le.trans (hsm.area_le x)
  have hg : ∀ y, 0 ≤ faceSum y fun x => D.mass x * F x ^ 2 := fun y =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hm0 _) (sq_nonneg _)
  set a := cm + ca + c₁ with ha
  have hzbox : z ∈ latticeBox (max k k₀) z := by
    rw [W3.mem_latticeBox]
    intro i
    omega
  have h01 : 1 ≤ h₀ := (hF.one_le_H z).trans (h₀box z hzbox)
  have h00 : 0 ≤ h₀ := zero_le_one.trans h01
  have hsub : ∀ k' ≤ max k k₀, ∀ y ∈ latticeBox k' z, H y ≤ h₀ := by
    intro k' hk' y hy
    refine h₀box y ?_
    rw [W3.mem_latticeBox] at hy ⊢
    intro i
    have := hy i
    omega
  set bz := areaMean (cellVolt v z) with hbz
  set b₀ := areaMean (cellVolt v 0) with hb₀
  set bm := boxMean {z} v with hbm
  set X := U * ∑ y ∈ latticeBox k z, cellE A y v +
    ∑ y ∈ latticeBox k z, faceSum y fun x => D.mass x * F x ^ 2 with hX
  have hX0 : 0 ≤ X :=
    add_nonneg (mul_nonneg hU (Finset.sum_nonneg fun y _ => he y))
      (Finset.sum_nonneg fun y _ => hg y)
  -- (5.6) on `P_z`
  have h1 : faceSum z (fun x => D.mass x * (v x - bm) ^ 2) ≤ cm * h₀ ^ cm * X := by
    have h := hmass z z {z} (fun i => by simp) (Finset.singleton_nonempty z)
      (by simp) h₀ (hsub k (le_max_left _ _)) v F fun x _ => hop x
    simp only [Finset.sum_singleton] at h
    simp only [hX, latticeBox]
    exact h
  -- the mean over `P_z` against the area mean of `∂C_z`
  have h2 : (bm - bz) ^ 2 ≤ ca * h₀ ^ ca * (U * cellE A z v) := by
    have h := harea z z {z} (fun i => by simp) (Finset.singleton_nonempty z) (by simp) h₀
      (fun y hy => by
        rw [Finset.Icc_self, Finset.mem_singleton] at hy
        exact hy ▸ h₀box z hzbox) v bz (Or.inr ⟨z, by simp, rfl⟩)
    simp only [Finset.Icc_self, Finset.sum_singleton] at h
    refine (sq_boxMean_sub_le hd v z bz).trans (h.trans_eq (by ring))
  -- the path
  have h3 : ∀ i < L,
      (areaMean (cellVolt v (p (i + 1))) - areaMean (cellVolt v (p i))) ^ 2 ≤
        ca * hw i ^ ca * (U * (cellE A (p i) v + cellE A (p (i + 1)) v)) := by
    intro i hi
    obtain ⟨j, hj⟩ := hp i hi
    obtain ⟨hhi, hwa, hwb⟩ := hh i hi
    set w := p i
    set w' := p (i + 1)
    have hww : w ≠ w' := by
      intro heq
      have h1 : (Pi.single j 1 : Fin d → ℤ) = 0 := by
        rcases hj with h | h <;> · rw [heq] at h; simp at h
      simpa using congrFun h1 j
    have hwm : w ∈ Finset.Icc (w ⊓ w') (w ⊔ w') :=
      Finset.mem_Icc.2 ⟨inf_le_left, le_sup_left⟩
    have hwm' : w' ∈ Finset.Icc (w ⊓ w') (w ⊔ w') :=
      Finset.mem_Icc.2 ⟨inf_le_right, le_sup_right⟩
    have h := harea (w ⊓ w') (w ⊔ w') {w} (edgeBox_side hj) (Finset.singleton_nonempty w)
      (Finset.singleton_subset_iff.2 hwm) (hw i)
      (fun y hy => by
        rcases eq_or_eq_of_mem_edgeBox hj hy with rfl | rfl
        exacts [hwa, hwb])
      v (areaMean (cellVolt v w)) (Or.inr ⟨w, hwm, rfl⟩)
    have hsum : ∑ y ∈ Finset.Icc (w ⊓ w') (w ⊔ w'), cellE A y v ≤
        cellE A w v + cellE A w' v := by
      rw [← Finset.sum_pair hww (f := fun y => cellE A y v)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => he y
      simpa using eq_or_eq_of_mem_edgeBox hj hy
    have h4 : (areaMean (cellVolt v w') - areaMean (cellVolt v w)) ^ 2 ≤
        areaNormSq fun t => cellVolt v w' t - areaMean (cellVolt v w) := by
      have h5 := sq_areaMean_le hd fun t => cellVolt v w' t - areaMean (cellVolt v w)
      rwa [areaMean_sub, areaMean_const hd] at h5
    have h5 := Finset.single_le_sum
      (f := fun y => areaNormSq fun t => cellVolt v y t - areaMean (cellVolt v w))
      (fun y _ => areaNormSq_nonneg _) hwm'
    have h6 : 0 ≤ ca * hw i ^ ca * U :=
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (h00.trans hhi) _)) hU
    refine (h4.trans (h5.trans (h.trans (mul_le_mul_of_nonneg_left hsum h6)))).trans_eq ?_
    ring
  have h4 : (bz - b₀) ^ 2 ≤ L * ∑ i ∈ Finset.range L,
      ca * hw i ^ ca * (U * (cellE A (p i) v + cellE A (p (i + 1)) v)) := by
    have h5 := Finset.sum_range_sub (fun i => areaMean (cellVolt v (p i))) L
    rw [hpL, hp0] at h5
    rw [hbz, hb₀, ← h5]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Finset.card_range]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i hi => h3 i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
  -- the mass of `P_z`
  have h5 : faceSum z D.mass ≤ c₁ * h₀ ^ c₁ := by
    have hw : WeightBound H k₀ z h₀ := hsub k₀ (le_max_right _ _)
    have h6 := hsm.mass_le z h₀ hw
    refine h6.trans ?_
    rcases le_or_gt c₀ 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg h00 _)).trans
        (mul_nonneg (by linarith) (Real.rpow_nonneg h00 _))
    · exact mul_le_mul hc₀ (Real.rpow_le_rpow_of_exponent_le h01 hc₀)
        (Real.rpow_nonneg h00 _) (by linarith)
  have h6 : faceSum z (fun x => D.mass x * (v x - b₀) ^ 2) ≤
      2 * faceSum z (fun x => D.mass x * (v x - bm) ^ 2) +
        faceSum z D.mass * (4 * (bm - bz) ^ 2 + 4 * (bz - b₀) ^ 2) := by
    simp only [faceSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have h7 : (v (z, t) - b₀) ^ 2 ≤
        2 * (v (z, t) - bm) ^ 2 + (4 * (bm - bz) ^ 2 + 4 * (bz - b₀) ^ 2) := by
      nlinarith [sq_nonneg (v (z, t) - bm - (bm - b₀)), sq_nonneg (bm - bz - (bz - b₀))]
    refine (mul_le_mul_of_nonneg_left h7 (hm0 _)).trans_eq ?_
    ring
  -- the powers of the weights
  set Q := ∑ i ∈ Finset.range L, U * (hw i ^ a * cellE A (p i) v +
    hw i ^ a * cellE A (p (i + 1)) v) with hQ
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i hi => by
    have := Real.rpow_nonneg (h00.trans (hh i (Finset.mem_range.1 hi)).1) a
    exact mul_nonneg hU (add_nonneg (mul_nonneg this (he _)) (mul_nonneg this (he _)))
  have hpow : ∀ t : ℝ, 1 ≤ t → h₀ ≤ t → h₀ ^ c₁ * t ^ ca ≤ t ^ a := by
    intro t ht hle
    have ht0 : 0 < t := by linarith
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h00 hle (by linarith))
      (Real.rpow_nonneg ht0.le _)).trans ?_
    rw [← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  have h7 : h₀ ^ cm ≤ h₀ ^ a := Real.rpow_le_rpow_of_exponent_le h01 (by linarith)
  have hm1 : 0 ≤ faceSum z D.mass := Finset.sum_nonneg fun _ _ => hm0 _
  have hz0 : 0 ≤ U * cellE A z v := mul_nonneg hU (he z)
  have h8 : faceSum z D.mass * (bm - bz) ^ 2 ≤ c₁ * ca * (h₀ ^ a * (U * cellE A z v)) := by
    refine (mul_le_mul h5 h2 (sq_nonneg _)
      (mul_nonneg (by linarith) (Real.rpow_nonneg h00 _))).trans ?_
    have h9 := mul_le_mul_of_nonneg_right (hpow h₀ h01 le_rfl)
      (mul_nonneg (mul_nonneg (by linarith : 0 ≤ c₁) (by linarith : 0 ≤ ca)) hz0)
    linear_combination h9
  have h9 : faceSum z D.mass * (bz - b₀) ^ 2 ≤ c₁ * ca * (L * Q) := by
    refine (mul_le_mul_of_nonneg_left h4 hm1).trans ?_
    rw [mul_left_comm, mul_left_comm (c₁ * ca)]
    refine mul_le_mul_of_nonneg_left ?_ hL
    rw [hQ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hhi, -, -⟩ := hh i (Finset.mem_range.1 hi)
    have hi1 : 1 ≤ hw i := h01.trans hhi
    have hs : 0 ≤ U * (cellE A (p i) v + cellE A (p (i + 1)) v) :=
      mul_nonneg hU (add_nonneg (he _) (he _))
    have hn : 0 ≤ ca * hw i ^ ca * (U * (cellE A (p i) v + cellE A (p (i + 1)) v)) :=
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hs
    refine (mul_le_mul_of_nonneg_right h5 hn).trans ?_
    have h10 := mul_le_mul_of_nonneg_right (hpow (hw i) hi1 hhi)
      (mul_nonneg (mul_nonneg (by linarith : 0 ≤ c₁) (by linarith : 0 ≤ ca)) hs)
    linear_combination h10
  have h10 : cm * h₀ ^ cm * X ≤ cm * (h₀ ^ a * X) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 hX0) (by linarith)
  have h11 : (∑ y ∈ latticeBox k z, U * (h₀ ^ a * cellE A y v)) +
      (∑ y ∈ latticeBox k z, h₀ ^ a * faceSum y fun x => D.mass x * F x ^ 2) = h₀ ^ a * X := by
    rw [hX, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) rfl
  rw [h11]
  have ha0 : 0 ≤ h₀ ^ a := Real.rpow_nonneg h00 _
  have hT1 : 0 ≤ h₀ ^ a * X := mul_nonneg ha0 hX0
  have hT2 : 0 ≤ h₀ ^ a * (U * cellE A z v) := mul_nonneg ha0 hz0
  have hT3 : 0 ≤ (L : ℝ) * Q := mul_nonneg hL hQ0
  have hcc : 0 ≤ c₁ * ca := mul_nonneg (by linarith) (by linarith)
  have hcm0 : 0 ≤ cm := by linarith
  nlinarith [mul_nonneg hcm0 hT2, mul_nonneg hcm0 hT3, mul_nonneg hcc hT1,
    mul_nonneg hcc hT2, mul_nonneg hcc hT3]

end W9

open W9 in
theorem IsotropicOscillation.proof_of (hmass : MassOscillation.Stmt)
    (harea : AreaOscillation.Stmt) (hloss : LossMoments.Stmt) : IsotropicOscillation.Stmt := by
  intro d s b δ q hd hb hδ hq
  set c₁ : ℝ := max s.c 1 with hc₁d
  have hc₁ : 1 ≤ c₁ := le_max_right _ _
  have hc₀ : s.c ≤ c₁ := le_max_left _ _
  obtain ⟨k, hmass⟩ := hmass d hd
  obtain ⟨cm, hcm, hmass⟩ := hmass 0 s.N c₁ hc₁
  obtain ⟨ca, hca, harea⟩ := harea d 1 c₁ hd hc₁
  set K₀ := max k s.k with hK₀
  set nA : ℕ := (2 * K₀ + 1) ^ d + 2 with hnA
  set b' : ℝ := max b nA with hb'
  set a : ℝ := cm + ca + c₁ with had
  obtain ⟨cl, ql, hloss⟩ := hloss d s a b' 2 (q + 1) δ hd (by rw [had]; linarith)
    (hb.trans (le_max_left _ _)) one_lt_two (by linarith) hδ
  set C : ℝ := 2 * cm + 4 * c₁ * ca with hC
  set nk : ℕ := (2 * k + 1) ^ d with hnk
  set Cn : ℝ := 2 * nk + 1 + 2 * d ^ 2 with hCn
  refine ⟨cl + 2 * C * Cn, ?_⟩
  intro n S _ _ E K U hK hU hE hadm T M v F hUT hvm hFm hv hF hop hM z _
  have hT : 1 ≤ T := hU.trans hUT
  have hKT : 2 ≤ 2 * K * T := by nlinarith
  have hC0 : 0 ≤ C := by
    have : 0 ≤ c₁ * ca := mul_nonneg (by linarith) (by linarith)
    rw [hC]; linarith
  have hCn0 : 0 ≤ Cn := by positivity
  obtain ⟨L, p, hp0, hpL, hLd, hp⟩ := exists_path z
  have hzne : ∀ y : Fin d → ℤ, y ∈ latticeBox K₀ y := fun y => by
    rw [W3.mem_latticeBox]
    intro i
    omega
  set B := latticeBox K₀ z with hB
  set Bi : ℕ → Finset (Fin d → ℤ) := fun i => B ∪ {p i, p (i + 1)} with hBi
  have hBne : B.Nonempty := ⟨z, hzne z⟩
  have hBine : ∀ i, (Bi i).Nonempty := fun i => hBne.mono Finset.subset_union_left
  have hcardbox : ∀ (j : ℕ) (w : Fin d → ℤ), (latticeBox j w).card = (2 * j + 1) ^ d := by
    intro j w
    rw [latticeBox, Pi.card_Icc]
    have : ∀ i : Fin d, (Finset.Icc (w i - (j : ℤ)) (w i + j)).card = 2 * j + 1 := by
      intro i
      rw [Int.card_Icc]
      omega
    simp [this]
  have hcard : ∀ A : Finset (Fin d → ℤ), A.card ≤ nA → (A.card : ℝ) ≤ (2 * K * T) ^ b' := by
    intro A hA
    have h1 : (A.card : ℝ) ≤ b' := le_trans (by exact_mod_cast hA) (le_max_right _ _)
    exact h1.trans (le_rpow_self_of_two_le hKT
      (le_trans zero_le_one (hb.trans (le_max_left _ _))))
  have hBcard : B.card ≤ nA := by
    rw [hB, hcardbox, hnA]
    omega
  have hBicard : ∀ i, (Bi i).card ≤ nA := by
    intro i
    refine (Finset.card_union_le _ _).trans ?_
    rw [hB, hcardbox, hnA]
    exact Nat.add_le_add_left Finset.card_le_two _
  -- the random variables
  set Y : Finset (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun A x =>
    A.sup fun y => ENNReal.ofReal (E.weights x y) ^ a with hY
  set e : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun w x =>
    ENNReal.ofReal (cellE (E.field x) w (v x)) with he
  set g : (Fin d → ℤ) → Sample d S → ℝ≥0∞ := fun w x =>
    ENNReal.ofReal (faceSum w fun y => E.mass x y * F x y ^ 2) with hg
  have hYm : ∀ A, Measurable (Y A) := fun A => by
    have h1 : ∀ y ∈ A, Measurable fun x : Sample d S => ENNReal.ofReal (E.weights x y) ^ a :=
      fun y _ => ((hE.measurable_weight.comp (measurable_pi_apply y)).ennreal_ofReal).pow_const a
    simp only [hY, Finset.sup_eq_iSup]
    exact Measurable.biSup _ A.countable_toSet h1
  have hem : ∀ w, Measurable (e w) := fun w => (measurable_cellE hE hvm w).ennreal_ofReal
  have hgm : ∀ w, Measurable (g w) := fun w => (measurable_faceMass hE hFm w).ennreal_ofReal
  set t : ℝ≥0∞ := ENNReal.ofReal (T ^ (-(q + 1))) with ht
  set lf := lossFactor K T cl δ with hlf
  set DD := E.meanEnergy v with hDD
  set FF := E.meanSq F with hFF
  have hbb : ENNReal.ofReal ((2 * K * T) ^ b) * M ≤ ENNReal.ofReal ((2 * K * T) ^ b') * M :=
    mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))) _
  have heY : ∀ A : Finset (Fin d → ℤ), A.card ≤ nA → ∀ w,
      ∫⁻ x, Y A x * e w x ∂E.law ≤ lf * (DD + t * M) := by
    intro A hA w
    have hnorm : lqNorm 2 (e w) E.law ≤ ENNReal.ofReal ((2 * K * T) ^ b') * M := by
      have h1 : lqNorm 2 (e w) E.law = lqNorm 2 (e 0) E.law := by
        simp only [lqNorm, he]
        rw [lintegral_cellE_comp hE hvm hv w (g := fun r => ENNReal.ofReal r ^ (2 : ℝ))
          (by fun_prop)]
      rw [h1]
      exact le_self_add.trans (hM.trans hbb)
    have h := ((hloss n S E K U hK hU hE T A hT (hcard A hA)).2.2 (e w) M (hem w) hnorm).1
    have h2 : ∫⁻ x, e w x ∂E.law = DD :=
      lintegral_cellE_comp hE hvm hv w ENNReal.measurable_ofReal
    rwa [h2] at h
  have hgY : ∀ A : Finset (Fin d → ℤ), A.card ≤ nA → ∀ w,
      ∫⁻ x, Y A x * g w x ∂E.law ≤ lf * (FF + t * M) := by
    intro A hA w
    have hnorm : lqNorm 2 (g w) E.law ≤ ENNReal.ofReal ((2 * K * T) ^ b') * M := by
      have h1 : lqNorm 2 (g w) E.law = lqNorm 2 (g 0) E.law := by
        simp only [lqNorm, hg]
        rw [lintegral_faceMass_comp hE hFm hF w (g := fun r => ENNReal.ofReal r ^ (2 : ℝ))
          (by fun_prop)]
      rw [h1]
      exact le_add_self.trans (hM.trans hbb)
    have h := ((hloss n S E K U hK hU hE T A hT (hcard A hA)).2.2 (g w) M (hgm w) hnorm).1
    have h2 : ∫⁻ x, g w x ∂E.law = FF :=
      lintegral_faceMass_comp hE hFm hF w ENNReal.measurable_ofReal
    rwa [h2] at h
  -- the bound in one sample
  set R : Sample d S → ℝ≥0∞ := fun x =>
    (∑ w ∈ latticeBox k z, ENNReal.ofReal U * (Y B x * e w x)) +
      (∑ w ∈ latticeBox k z, Y B x * g w x) + ENNReal.ofReal U * (Y B x * e z x) +
      (L : ℝ≥0∞) * ∑ i ∈ Finset.range L,
        ENNReal.ofReal U * (Y (Bi i) x * e (p i) x + Y (Bi i) x * e (p (i + 1)) x) with hR
  have hae : ∀ᵐ x ∂E.law, ENNReal.ofReal (faceSum z fun y =>
      E.mass x y * (v x y - areaMean (cellVolt (v x) 0)) ^ 2) ≤ ENNReal.ofReal C * R x := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass, hadm, hop] with x hxF hxm ⟨D, hD, hmD⟩ hxop
    have hF₁ : IsNetworkField U c₁ E.rateBound (E.field x) (E.weights x) :=
      hxF.mono_const hc₀
    have hD₁ := hD.mono_const hxF hc₀
    rw [hmD] at hxm hxop
    set H := E.weights x with hH
    set hs : Finset (Fin d → ℤ) → ℝ := fun A =>
      if h : A.Nonempty then A.sup' h H else 1 with hhs
    have hsle : ∀ A, ∀ y ∈ A, H y ≤ hs A := fun A y hy => by
      have hne : A.Nonempty := ⟨y, hy⟩
      simp only [hhs, dite_eq_left hne]
      exact Finset.le_sup' H hy
    have hsY : ∀ A : Finset (Fin d → ℤ), A.Nonempty → ENNReal.ofReal (hs A ^ a) ≤ Y A x := by
      intro A hA
      obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup' hA H
      have h1 : hs A = H y := by simp only [hhs, dite_eq_left hA, hmax]
      have h2 : 0 ≤ H y := zero_le_one.trans (hxF.one_le_H y)
      rw [h1, ← ENNReal.ofReal_rpow_of_nonneg h2 (by rw [had]; linarith)]
      exact Finset.le_sup (f := fun y => ENNReal.ofReal (E.weights x y) ^ a) hy
    have hs1 : ∀ A : Finset (Fin d → ℤ), A.Nonempty → 1 ≤ hs A := fun A ⟨y, hy⟩ =>
      (hxF.one_le_H y).trans (hsle A y hy)
    have hsmono : ∀ i, hs B ≤ hs (Bi i) := fun i => by
      simp only [hhs, dite_eq_left hBne, dite_eq_left (hBine i)]
      exact Finset.sup'_mono H Finset.subset_union_left hBne
    have key := osc_sample (D := D) hd hc₁ hcm hca hc₀ hF₁ hxm (v x) (F x)
      (hmass n U E.rateBound (E.field x) H hF₁ D hD₁) (harea n U E.rateBound (E.field x) H hF₁)
      hxop hp0 hpL hp (h₀ := hs B) (hw := fun i => hs (Bi i)) (hsle B)
      (fun i _ => ⟨hsmono i, hsle _ _ (by simp [hBi]), hsle _ _ (by simp [hBi])⟩)
    rw [← hmD] at key
    refine (ENNReal.ofReal_le_ofReal key).trans ?_
    rw [ENNReal.ofReal_mul hC0]
    refine mul_le_mul_right ?_ _
    have hU0 : 0 ≤ U := by linarith
    have hce : ∀ w, 0 ≤ cellE (E.field x) w (v x) := fun w =>
      cellE_nonneg (hxF.regular w).isNetwork _
    have hfg : ∀ w, 0 ≤ faceSum w fun y => E.mass x y * F x y ^ 2 := fun w =>
      Finset.sum_nonneg fun c _ => mul_nonneg (by
        rw [hmD]; exact (contactArea_pos d n).le.trans (hxm.area_le _)) (sq_nonneg _)
    have hpa : ∀ A : Finset (Fin d → ℤ), A.Nonempty → 0 ≤ hs A ^ a := fun A hA =>
      Real.rpow_nonneg (zero_le_one.trans (hs1 A hA)) _
    have hmul : ∀ A : Finset (Fin d → ℤ), A.Nonempty → ∀ r : ℝ,
        ENNReal.ofReal (hs A ^ a * r) ≤ Y A x * ENNReal.ofReal r := fun A hA r => by
      rw [ENNReal.ofReal_mul (hpa A hA)]
      exact mul_le_mul_left (hsY A hA) _
    have n1 : ∀ w ∈ latticeBox k z, 0 ≤ U * (hs B ^ a * cellE (E.field x) w (v x)) :=
      fun w _ => mul_nonneg hU0 (mul_nonneg (hpa B hBne) (hce w))
    have n2 : ∀ w ∈ latticeBox k z,
        0 ≤ hs B ^ a * faceSum w fun y => E.mass x y * F x y ^ 2 :=
      fun w _ => mul_nonneg (hpa B hBne) (hfg w)
    have n3 := mul_nonneg hU0 (mul_nonneg (hpa B hBne) (hce z))
    have n4 : ∀ i ∈ Finset.range L,
        0 ≤ U * (hs (Bi i) ^ a * cellE (E.field x) (p i) (v x) +
          hs (Bi i) ^ a * cellE (E.field x) (p (i + 1)) (v x)) := fun i _ =>
      mul_nonneg hU0 (add_nonneg (mul_nonneg (hpa _ (hBine i)) (hce _))
        (mul_nonneg (hpa _ (hBine i)) (hce _)))
    have m1 := Finset.sum_nonneg n1
    have m2 := Finset.sum_nonneg n2
    have m4 := Finset.sum_nonneg n4
    rw [ENNReal.ofReal_add (add_nonneg (add_nonneg m1 m2) n3)
        (mul_nonneg (Nat.cast_nonneg _) m4), ENNReal.ofReal_add (add_nonneg m1 m2) n3,
      ENNReal.ofReal_add m1 m2, ENNReal.ofReal_sum_of_nonneg n1,
      ENNReal.ofReal_sum_of_nonneg n2, ENNReal.ofReal_mul (Nat.cast_nonneg L),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg n4]
    refine add_le_add (add_le_add (add_le_add (Finset.sum_le_sum fun w _ => ?_)
      (Finset.sum_le_sum fun w _ => ?_)) ?_) (mul_le_mul_right
        (Finset.sum_le_sum fun i _ => ?_) _)
    · rw [ENNReal.ofReal_mul hU0]
      exact mul_le_mul_right (hmul B hBne _) _
    · exact hmul B hBne _
    · rw [ENNReal.ofReal_mul hU0]
      exact mul_le_mul_right (hmul B hBne _) _
    · rw [ENNReal.ofReal_mul hU0, ENNReal.ofReal_add (mul_nonneg (hpa _ (hBine i)) (hce _))
        (mul_nonneg (hpa _ (hBine i)) (hce _))]
      exact mul_le_mul_right (add_le_add (hmul _ (hBine i) _) (hmul _ (hBine i) _)) _
  -- integration
  set W : ℝ≥0∞ := ENNReal.ofReal U with hW
  set X := lf * (DD + t * M) with hX
  have m1 : ∀ w, Measurable fun x => Y B x * e w x := fun w => (hYm B).mul (hem w)
  have m2 : ∀ w, Measurable fun x => Y B x * g w x := fun w => (hYm B).mul (hgm w)
  have m3 : ∀ i, Measurable fun x => Y (Bi i) x * e (p i) x + Y (Bi i) x * e (p (i + 1)) x :=
    fun i => ((hYm _).mul (hem _)).add ((hYm _).mul (hem _))
  have t1 : Measurable fun x => ∑ w ∈ latticeBox k z, W * (Y B x * e w x) :=
    Finset.measurable_sum _ fun w _ => (m1 w).const_mul _
  have t2 : Measurable fun x => ∑ w ∈ latticeBox k z, Y B x * g w x :=
    Finset.measurable_sum _ fun w _ => m2 w
  have t3 : Measurable fun x => W * (Y B x * e z x) := (m1 z).const_mul _
  have t4 : Measurable fun x => ∑ i ∈ Finset.range L,
      W * (Y (Bi i) x * e (p i) x + Y (Bi i) x * e (p (i + 1)) x) :=
    Finset.measurable_sum _ fun i _ => (m3 i).const_mul _
  have hRm : Measurable R := ((t1.add t2).add t3).add (t4.const_mul _)
  have hint : ∫⁻ x, R x ∂E.law ≤
      (nk : ℝ≥0∞) * (W * X) + (nk : ℝ≥0∞) * (lf * (FF + t * M)) + W * X +
        (L : ℝ≥0∞) * ((L : ℝ≥0∞) * (W * (X + X))) := by
    simp only [hR]
    rw [lintegral_add_left (by exact (t1.add t2).add t3),
      lintegral_add_left (by exact t1.add t2), lintegral_add_left t1,
      lintegral_const_mul _ t4, lintegral_finsetSum _ (fun w _ => (m1 w).const_mul _),
      lintegral_finsetSum _ (fun w _ => m2 w), lintegral_const_mul _ (m1 z),
      lintegral_finsetSum _ (fun i _ => (m3 i).const_mul _)]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (mul_le_mul_right ?_ _)
    · refine (Finset.sum_le_card_nsmul _ _ (W * X) fun w _ => ?_).trans_eq
        (by rw [hcardbox, nsmul_eq_mul])
      rw [lintegral_const_mul _ (m1 w)]
      exact mul_le_mul_right (heY B hBcard w) _
    · exact (Finset.sum_le_card_nsmul _ _ _ fun w _ => hgY B hBcard w).trans_eq
        (by rw [hcardbox, nsmul_eq_mul])
    · exact mul_le_mul_right (heY B hBcard z) _
    · refine (Finset.sum_le_card_nsmul _ _ (W * (X + X)) fun i _ => ?_).trans_eq
        (by rw [Finset.card_range, nsmul_eq_mul])
      rw [lintegral_const_mul _ (m3 i), lintegral_add_left (by exact (hYm _).mul (hem _))]
      exact mul_le_mul_right (add_le_add (heY _ (hBicard i) _) (heY _ (hBicard i) _)) _
  refine (lintegral_mono_ae hae).trans ?_
  rw [lintegral_const_mul _ hRm]
  refine (mul_le_mul_right hint _).trans ?_
  set w : ℝ≥0∞ := ENNReal.ofReal ((1 + latticeSize z) ^ 2) with hw
  have hw1 : 1 ≤ w := by
    rw [hw, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by
      have : (0 : ℝ) ≤ latticeSize z := Nat.cast_nonneg _
      linarith))
  have hW1 : 1 ≤ W := by
    rw [hW, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hU
  set Z : ℝ≥0∞ := w * W * DD + FF + w * (W * t) * M with hZ
  have hnkC : (nk : ℝ≥0∞) ≤ ENNReal.ofReal Cn := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (0 : ℝ) ≤ nk := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    rw [hCn]; linarith
  have hcoef : (nk : ℝ≥0∞) + 1 + 2 * (L : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal Cn * w := by
    have h1 : (L : ℝ) ≤ d * (1 + latticeSize z) := by
      have : (L : ℝ) ≤ d * latticeSize z := by exact_mod_cast hLd
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      nlinarith
    have h2 : (1 : ℝ) ≤ (1 + latticeSize z) ^ 2 := one_le_pow₀ (by
      have : (0 : ℝ) ≤ latticeSize z := Nat.cast_nonneg _
      linarith)
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg L) h1 2
    have h4 : (nk : ℝ) + 1 + 2 * (L : ℝ) ^ 2 ≤ Cn * (1 + latticeSize z) ^ 2 := by
      have h5 : (0 : ℝ) ≤ nk := Nat.cast_nonneg _
      have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * nk + 1)
      rw [mul_pow] at h3
      rw [hCn]
      linear_combination h6 + 2 * h3 + h5
    have h5 := ENNReal.ofReal_le_ofReal h4
    rwa [ENNReal.ofReal_mul hCn0, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at h5
  have hsum : (nk : ℝ≥0∞) * (W * X) + (nk : ℝ≥0∞) * (lf * (FF + t * M)) + W * X +
      (L : ℝ≥0∞) * ((L : ℝ≥0∞) * (W * (X + X))) ≤ ENNReal.ofReal Cn * (lf * (2 * Z)) := by
    have h1 : (nk : ℝ≥0∞) * (W * X) + (nk : ℝ≥0∞) * (lf * (FF + t * M)) + W * X +
        (L : ℝ≥0∞) * ((L : ℝ≥0∞) * (W * (X + X))) =
        lf * (((nk : ℝ≥0∞) + 1 + 2 * (L : ℝ≥0∞) ^ 2) * (W * (DD + t * M)) +
          (nk : ℝ≥0∞) * (FF + t * M)) := by
      rw [hX]; ring
    rw [h1, mul_left_comm (ENNReal.ofReal Cn)]
    refine mul_le_mul_right ?_ _
    refine (add_le_add (mul_le_mul_left hcoef _) (mul_le_mul_left hnkC _)).trans ?_
    rw [mul_assoc, ← mul_add]
    refine mul_le_mul_right ?_ _
    have h2 : t * M ≤ w * (W * t) * M := by
      refine mul_le_mul_left ?_ M
      calc t = 1 * (1 * t) := by rw [one_mul, one_mul]
        _ ≤ w * (W * t) := mul_le_mul' hw1 (mul_le_mul_left hW1 _)
    calc w * (W * (DD + t * M)) + (FF + t * M)
        = w * W * DD + FF + (w * (W * t) * M + t * M) := by ring
      _ ≤ w * W * DD + FF + (w * (W * t) * M + w * (W * t) * M) := by gcongr
      _ ≤ 2 * Z := by
          rw [hZ, two_mul]
          calc w * W * DD + FF + (w * (W * t) * M + w * (W * t) * M)
              = w * W * DD + FF + w * (W * t) * M + w * (W * t) * M := by ring
            _ ≤ _ := add_le_add le_rfl le_add_self
  refine (mul_le_mul_right hsum _).trans ?_
  have h1 : ENNReal.ofReal C * (ENNReal.ofReal Cn * (lf * (2 * Z))) =
      ENNReal.ofReal (2 * C * Cn) * lf * Z := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    ring
  rw [h1]
  refine mul_le_mul' (ofReal_mul_lossFactor_le hK (by linarith) (by positivity)) ?_
  have h2 : ENNReal.ofReal ((1 + latticeSize z) ^ 2 * U) = w * W := by
    rw [ENNReal.ofReal_mul (by positivity)]
  have h3 : ENNReal.ofReal ((1 + latticeSize z) ^ 2 * T ^ (-q)) =
      w * ENNReal.ofReal (T ^ (-q)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
  rw [h2, h3, hZ]
  refine add_le_add le_rfl (mul_le_mul_left (mul_le_mul_right ?_ _) _)
  rw [hW, ht, ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hT0 : 0 < T := by linarith
  calc U * T ^ (-(q + 1)) ≤ T * T ^ (-(q + 1)) :=
        mul_le_mul_of_nonneg_right hUT (Real.rpow_nonneg hT0.le _)
    _ = T ^ (-q) := by
        nth_rewrite 1 [← Real.rpow_one T]
        rw [← Real.rpow_add hT0]
        ring_nf

/-- (6.18)-osc. -/
theorem IsotropicOscillation.proof : IsotropicOscillation.Stmt :=
  IsotropicOscillation.proof_of
    (MassOscillation.proof_of GlobalNetwork.proof PlateVoltage.proof)
    AreaOscillation.proof LossMoments.proof

end HDHC
