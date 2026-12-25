module

public import HDHC.Proofs.Exterior.PlatePrice.Rough
public import HDHC.Proofs.Exterior.PlatePrice.LoadBound
public import HDHC.Proofs.Three.GridHitting.Price
public import HDHC.Proofs.Compact.RadiusCovering.Cost

/-!
# The trial pair of the price of the plates

For the lemma on the price of the plates: the energy of the equilibrium function is at most the
price of `(ξ + y₀, face (K ∇ξ) + h₀)`, where `ξ` is the cutoff of the box and `(y₀, h₀)` a
correction that is supported strictly between the plates.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.ExtE

variable {n : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S} {q : ThinConst}

/-- The face fluxes of the grid are close to the current at the center of the cell. -/
theorem abs_flux_sub_center_le {g : Vec 4 → ℝ} (hg : ContDiff ℝ ∞ g) {B κ : ℝ} (hB : 0 ≤ B)
    (hκ : 0 ≤ κ) (K : Mat 4) (hK : ∀ i j, |K i j| ≤ κ)
    (h2 : ∀ a b u : Vec 4, |GridHit.dir a (GridHit.dir b g) u| ≤ B * ‖a‖ * ‖b‖)
    (h3 : ∀ a b c u : Vec 4,
      |GridHit.dir a (GridHit.dir b (GridHit.dir c g)) u| ≤ B * ‖a‖ * ‖b‖ * ‖c‖)
    (z : Fin 4 → ℤ) (i : Fin 4) :
    |GridHit.flux K (fun w => g (intVec w)) z i - (K *ᵥ GridHit.vgrad g (intVec z)) i| ≤
        12 * κ * B ∧
      |GridHit.flux K (fun w => g (intVec w)) (z - Pi.single i 1) i -
        (K *ᵥ GridHit.vgrad g (intVec z)) i| ≤ 12 * κ * B := by
  have hn : ∀ j : Fin 4, ‖(Pi.single j 1 : Vec 4)‖ = 1 := fun j => by
    rw [Pi.norm_single, norm_one]
  have hvar : ∀ u v : Vec 4, ‖v‖ ≤ 1 / 2 →
      |(K *ᵥ GridHit.vgrad g (u + v)) i - (K *ᵥ GridHit.vgrad g u) i| ≤ 2 * κ * B := by
    intro u v hv
    have h1 : ∀ j, |GridHit.dir (Pi.single j 1) g (u + v) - GridHit.dir (Pi.single j 1) g u| ≤
        B * ‖v‖ := by
      intro j
      have hder : ∀ x, ‖fderiv ℝ (GridHit.dir (Pi.single j 1) g) x‖ ≤ B := by
        intro x
        refine ContinuousLinearMap.opNorm_le_bound _ hB fun a => ?_
        rw [Real.norm_eq_abs]
        refine (h2 a (Pi.single j 1) x).trans_eq ?_
        rw [hn, mul_one]
      have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := GridHit.dir (Pi.single j 1) g)
        (fun x _ => (GridHit.contDiff_dir hg _).differentiable (by simp) x) (fun x _ => hder x)
        (Set.mem_univ u) (Set.mem_univ (u + v))
      rwa [add_sub_cancel_left, Real.norm_eq_abs] at h
    change |∑ j, K i j * GridHit.dir (Pi.single j 1) g (u + v) -
      ∑ j, K i j * GridHit.dir (Pi.single j 1) g u| ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin 4 => κ * (B * (1 / 2))) fun j _ => ?_).trans_eq ?_
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul (hK i j) ((h1 j).trans (mul_le_mul_of_nonneg_left hv hB))
        (abs_nonneg _) hκ
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have hflux := GridHit.abs_flux_sub_le hg hB K hK h3
  have hhalf : ‖(1 / 2 : ℝ) • (Pi.single i 1 : Vec 4)‖ ≤ 1 / 2 := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hκB : 0 ≤ κ * B := mul_nonneg hκ hB
  have h4 : ((4 : ℕ) : ℝ) * (κ * (2 * B)) = 8 * (κ * B) := by push_cast; ring
  constructor
  · refine (abs_sub_le _ ((K *ᵥ GridHit.vgrad g (intVec z + (1 / 2 : ℝ) • Pi.single i 1)) i)
      _).trans ?_
    exact (add_le_add ((hflux z i).trans_eq h4) (hvar _ _ hhalf)).trans (by linarith)
  · have h := (hflux (z - Pi.single i 1) i).trans_eq h4
    have e : intVec (z - Pi.single i 1) + (1 / 2 : ℝ) • Pi.single i 1 =
        intVec z + -((1 / 2 : ℝ) • Pi.single i 1) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [intVec]
        ring
      · simp [intVec, hj]
    rw [e] at h
    refine (abs_sub_le _ ((K *ᵥ GridHit.vgrad g (intVec z + -((1 / 2 : ℝ) • Pi.single i 1))) i)
      _).trans ?_
    exact (add_le_add h (hvar _ _ (by rw [norm_neg]; exact hhalf))).trans (by linarith)

/-- The price of the trial pair `(ξ + y₀, face (K ∇ξ) + h₀)` for the equilibrium function, `ξ` the
values of a smooth `g`. -/
theorem energy_le_trial (c₁ : ℝ) : ∃ cu : ℝ, 1 ≤ cu ∧
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] (D : ThinData n S) (x : Sample 4 S) (H : (Fin 4 → ℤ) → ℝ),
    1 ≤ D.F.U → (∀ z, 1 ≤ H z) → (∀ z, IsRegularCellMap D.F.U c₁ (H z) (D.F.field x z)) →
    (∀ z, IsRegularCellMap D.F.U c₁ (H z) (D.env.field x z)) →
    ∀ (g : Vec 4 → ℝ), ContDiff ℝ ∞ g → ∀ (B κ : ℝ), 0 ≤ B → 0 ≤ κ →
    (∀ a b u : Vec 4, |GridHit.dir a (GridHit.dir b g) u| ≤ B * ‖a‖ * ‖b‖) →
    (∀ a b c u : Vec 4,
      |GridHit.dir a (GridHit.dir b (GridHit.dir c g)) u| ≤ B * ‖a‖ * ‖b‖ * ‖c‖) →
    ∀ (K : Mat 4), Kᵀ = -K → (∀ i j, |K i j| ≤ κ) →
    ∀ (y0 : Contact 4 n → ℝ) (h0 : (Fin 4 → ℤ) → Terminal 4 n → ℝ), (∀ z, IsZeroTotal (h0 z)) →
    (∀ w, glueSum h0 w = 0) → ∀ (y : Vec 4) (hfin : (D.box 2 y).Finite),
    (∀ z ∈ latticeNbhd 1 (D.box 1 y), cellVolt y0 z = 0 ∧ ∀ a : Terminal 4 n,
      g (intVec z + a.point) = 1) →
    (∀ z ∉ D.box 2 y, cellVolt y0 z = 0 ∧ ∀ a : Terminal 4 n, g (intVec z + a.point) = 0) →
    ∀ 𝔥, IsEquilibrium (D.env.field x) (D.box 1 y) (D.box 2 y) 𝔥 →
      (globalNet fun z => (D.env.field x z)ᵀ).energySum 𝔥 ≤
        4 * ∑ z ∈ hfin.toFinset, loadPrice D.F x
            (fun u => (GridHit.vgrad g u, K *ᵥ GridHit.vgrad g u)) y0 h0 z +
          ENNReal.ofReal (4 * cu * (B ^ 2 + 8 * (12 * κ * B) ^ 2)) *
            ∑ z ∈ hfin.toFinset, ENNReal.ofReal (H z) ^ cu := by
  obtain ⟨cu, hcu, hprice⟩ := GridHit.price_trial 4 (by norm_num) c₁
  refine ⟨cu, hcu, ?_⟩
  intro n S _ D x H hU hH hF hreg g hg B κ hB hκ h2 h3 K hK hKij y0 h0 hz0 hg0 y hfin h1 h0'
    𝔥 h
  set ξ : Contact 4 n → ℝ := fun w => g w.point + y0 w with hξ
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ z (v w : Terminal 4 n → ℝ),
      price (D.env.field x z) v (σ • w) = unitPrice D.F.U (D.F.field x z) v w := by
    rcases env_field (D := D) x with h' | h'
    · exact ⟨(√D.F.U)⁻¹, fun z v w => by rw [h', unitPrice]⟩
    · refine ⟨-(√D.F.U)⁻¹, fun z v w => ?_⟩
      rw [h']
      beta_reduce
      rw [price_transpose, unitPrice, neg_smul, neg_neg]
  set J : (Fin 4 → ℤ) → Terminal 4 n → ℝ :=
    fun z => σ • (GridHit.curr0 K (fun w => g (intVec w)) z + h0 z) with hJ
  have hcv : ∀ z, cellVolt ξ z = fun a => g (intVec z + a.point) + cellVolt y0 z a := by
    intro z
    funext a
    change g (glue z a).point + y0 (glue z a) = g (intVec z + a.point) + y0 (glue z a)
    rw [glue_point]
  have hone : ∀ w ∈ contactsOf n (latticeNbhd 1 (D.box 1 y)), ξ w = 1 := by
    rintro w ⟨z, hz, a, rfl⟩
    have := congrFun (hcv z) a
    change ξ (glue z a) = _ at this
    rw [this, (h1 z hz).1, (h1 z hz).2 a, Pi.zero_apply, add_zero]
  have hzero : ∀ w ∉ innerContacts n (D.box 2 y), ξ w = 0 := by
    intro w hw
    simp only [innerContacts, Set.mem_ofPred_eq, not_forall] at hw
    obtain ⟨z, a, rfl, hz⟩ := hw
    have := congrFun (hcv z) a
    change ξ (glue z a) = _ at this
    rw [this, (h0' z hz).1, (h0' z hz).2 a, Pi.zero_apply, add_zero]
  have h12 : contactsOf n (latticeNbhd 1 (D.box 1 y)) ⊆ innerContacts n (D.box 2 y) := by
    intro w hw
    by_contra hc
    exact zero_ne_one ((hzero w hc).symm.trans (hone w hw))
  have hJ0 : ∀ z, IsZeroTotal (J z) := by
    intro z
    have hc := GridHit.isZeroTotal_curr0 (n := n) K hK (fun w => g (intVec w)) z
    have hh := hz0 z
    unfold IsZeroTotal at hc hh ⊢
    simp only [hJ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hc, hh, add_zero, mul_zero]
  have hJglue : ∀ w, glueSum J w = 0 := by
    intro w
    set f : Bool → (Fin 4 → ℤ) → Terminal 4 n → ℝ :=
      fun b => cond b (GridHit.curr0 K (fun w => g (intVec w))) h0 with hf
    have e : J = σ • ∑ b, f b := by
      funext z a
      simp [hJ, hf, mul_add]
    rw [e, CompactK2.glueSum_smul_sum, Fintype.sum_bool]
    simp only [hf, Bool.cond_true, Bool.cond_false, GridHit.glueSum_curr0, hg0, add_zero, mul_zero]
  have hb := ExtF.IsEquilibrium.energy_le_price (by norm_num) (fun z => (hreg z).isNetwork)
    (fun z => (hreg z).isIrreducible) hfin h12 h ξ J hone hzero (fun z _ => hJ0 z)
    (fun w _ => hJglue w)
  set b : Vec 4 → BlockVec 4 := fun u => (GridHit.vgrad g u, K *ᵥ GridHit.vgrad g u) with hbdef
  set P : (Fin 4 → ℤ) → ℝ := fun z => unitPrice D.F.U (D.F.field x z)
    (cellFlatVolt (b (intVec z)).1 + cellVolt y0 z) (flatCurrent (b (intVec z)).2 + h0 z) with hP
  set E : (Fin 4 → ℤ) → ℝ := fun z => cu * H z ^ cu * (B ^ 2 + 8 * (12 * κ * B) ^ 2) with hE
  have hterm : ∀ z, price (D.env.field x z) (cellVolt ξ z) (J z) ≤ 2 * P z + 2 * E z := by
    intro z
    have hflux := fun i => abs_flux_sub_center_le hg hB hκ K hKij h2 h3 z i
    have := hprice n D.F.U (H z) hU (hH z) _ (hF z) g hg B (12 * κ * B) hB h2 K hK z
      (fun i => (hflux i).1) (fun i => (hflux i).2) (cellVolt y0 z) (h0 z) (hz0 z)
    have e : (2 : ℝ) * ((4 : ℕ) : ℝ) = 8 := by norm_num
    rw [e] at this
    rw [hJ]
    beta_reduce
    rw [hσ, hcv]
    exact this
  rw [ExtF.IsEquilibrium.energySum_eq (fun z => (hreg z).isNetwork) hfin h]
  rw [sum_subtype_eq hfin (fun z => cellE (D.env.field x) z 𝔥),
    sum_subtype_eq hfin (fun z => price (D.env.field x z) (cellVolt ξ z) (J z))] at hb
  rw [sum_subtype_eq hfin (fun z => cellE (D.env.field x) z 𝔥)]
  have hsum : ∑ z ∈ hfin.toFinset, cellE (D.env.field x) z 𝔥 ≤
      ∑ z ∈ hfin.toFinset, (4 * P z + 4 * E z) := by
    refine hb.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => by linarith [hterm z]
  refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
  have hH0 : ∀ z, 0 ≤ H z := fun z => zero_le_one.trans (hH z)
  have hcu0 : 0 ≤ cu := zero_le_one.trans hcu
  set δ : ℝ := B ^ 2 + 8 * (12 * κ * B) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hstep : ∀ z, ENNReal.ofReal (4 * P z + 4 * E z) ≤
      4 * loadPrice D.F x b y0 h0 z +
        ENNReal.ofReal (4 * cu * δ) * ENNReal.ofReal (H z) ^ cu := by
    intro z
    refine ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      rfl
    · rw [ENNReal.ofReal_rpow_of_nonneg (hH0 z) hcu0, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [hE]
      ring
  refine (Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
    (fun _ _ => ENNReal.ofReal_add_le) _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun z _ => hstep z

end HDHC.ExtE
