module

public import HDHC.Statements.Exterior.ExitNorm
public import HDHC.Proofs.Exterior.ExitGain
public import HDHC.Proofs.Exterior.ChargeBound
public import HDHC.Proofs.Exterior.ExitNorm.Steps

/-!
# The exit laws in the norm of the charge

The map `T` from the exit data to the values on the support of the charge has a small norm after
finitely many mean conditions, by `ExitGain` applied a fixed number of times and `ChargeBound`. The
rank bound then gives the sum over all exits, with a bound that does not depend on their number.
-/

public section

open Matrix Module

namespace HDHC

theorem ExitNorm.proof : ExitNorm.Stmt := by
  intro γ c₁ k₂ hγ hγ1 hc₁
  have hc0 : (0 : ℝ) ≤ c₁ := zero_le_one.trans hc₁
  obtain ⟨CE, ρE, hCE, hgain⟩ := ExitGain.proof γ c₁ k₂ hγ hγ1 hc₁
  obtain ⟨CC, ρC, hCC, hcharge⟩ := ChargeBound.proof c₁ k₂ hc₁
  obtain ⟨K, hK, htot⟩ := ExtF.Exits.total_charge_le
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 26 ≤ (J : ℝ) * (1 - γ) := by
    refine ⟨⌈26 / (1 - γ)⌉₊, ?_⟩
    have := Nat.le_ceil (26 / (1 - γ))
    rwa [div_le_iff₀ (by linarith)] at this
  set a : ℕ := ⌈c₁⌉₊ with ha
  set e : ℕ := ⌈CE⌉₊ with he
  set f : ℕ := ⌈CC⌉₊ with hf
  set K1 : ℝ := CC * CE ^ J * (809 ^ 4 * c₁) with hK1
  have hK10 : 0 ≤ K1 := by positivity
  set q : ℕ := f + e * J + a + 4 with hq
  set C0 : ℝ := 6561 * (2 * c₁ * K ^ 2 + 1) + 344 * (K1 + 1) with hC0
  set Nc : ℕ := ⌈C0⌉₊ + (q + a + 12) with hNc
  refine ⟨((2 * Nc : ℕ) : ℝ), ρC + (J * ρE + ρC) + 404 + k₂ + 3, Nat.cast_nonneg _, ?_⟩
  intro n R κ₀ A H m hn hN hS B₁ B₂ B hB hcard h1 h2 α Mm hMm h μ hH hμ hμ1 hμR 𝔥 heq p hp
  set ρ : ℕ := ρC + (J * ρE + ρC) + 404 + k₂ + 3 with hρ
  rw [Real.rpow_natCast]
  have hR := hN.one_le_U
  rcases B.eq_empty_or_nonempty with hBe | hBne
  · have : IsEmpty ↥(contactsOf n B \ innerContacts n B) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨z, hz, _⟩ := x.2.1
      rw [hBe] at hz
      exact hz
    rw [tsum_empty]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rw [pow_mul]
    positivity
  have h1h : 1 ≤ h := by
    obtain ⟨z, hz⟩ := hBne
    exact (hN.one_le_H z).trans (hH z (ExtF.subset_nbhd _ _ hz))
  set t : ℝ := R * h with ht
  have hRt : R ≤ t := le_mul_of_one_le_right (zero_le_one.trans hR) h1h
  have hht : h ≤ t := le_mul_of_one_le_left (zero_le_one.trans h1h) hR
  have ht1 : 1 ≤ t := hR.trans hRt
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hHB : ∀ z ∈ B, H z ≤ h := fun z hz => hH z (ExtF.subset_nbhd _ _ hz)
  -- the sets of cells
  set B₃ : Set (Fin 4 → ℤ) := latticeNbhd ρC B₂ with hB₃
  set D : ℕ → Set (Fin 4 → ℤ) := fun j => (latticeNbhd ρE)^[j] B₃ with hDdef
  have hDs : ∀ j, D (j + 1) = latticeNbhd ρE (D j) := fun j =>
    Function.iterate_succ_apply' _ _ _
  have hD : ∀ j, D j ⊆ latticeNbhd (j * ρE + ρC) B₂ := by
    intro j
    induction j with
    | zero => rw [zero_mul, zero_add]; exact subset_rfl
    | succ j ih =>
      rw [hDs]
      refine (ExtF.nbhd_mono le_rfl ih).trans ((ExtF.nbhd_nbhd _ _ _).trans
        (ExtF.nbhd_mono (le_of_eq (by ring)) subset_rfl))
  have hDmono : ∀ i j, i ≤ j → D i ⊆ D j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih =>
      rw [hDs]
      exact ih.trans (ExtF.subset_nbhd _ _)
  set B₅ : Set (Fin 4 → ℤ) := D J with hB₅
  have hroom : latticeNbhd (404 + k₂) B₅ ⊆ B := by
    refine (ExtF.nbhd_mono le_rfl (hD J)).trans ((ExtF.nbhd_nbhd _ _ _).trans
      ((ExtF.nbhd_mono (b := ρ) (by omega) subset_rfl).trans h2))
  have hB5B : B₅ ⊆ B := (ExtF.subset_nbhd _ _).trans hroom
  have hB5fin : B₅.Finite := hB.subset hB5B
  have hB35 : B₃ ⊆ B₅ := hDmono 0 J (Nat.zero_le _)
  have hB3B : B₃ ⊆ B := hB35.trans hB5B
  have hB2B : B₂ ⊆ B := (ExtF.subset_nbhd ρ _).trans h2
  have hB2fin : B₂.Finite := hB.subset hB2B
  have h3B : latticeNbhd 3 B₁ ⊆ B₂ := (ExtF.nbhd_mono (by omega) subset_rfl).trans h1
  have hC1 : latticeNbhd ρC B₁ ⊆ B₂ := (ExtF.nbhd_mono (by omega) subset_rfl).trans h1
  have inner_mono : ∀ S S' : Set (Fin 4 → ℤ), S ⊆ S' → innerContacts n S ⊆ innerContacts n S' :=
    fun S S' hSS x hx z b hzb => hSS (hx z b hzb)
  -- the exits and the map from the exit data
  set Ex : Set (Contact 4 n) := contactsOf n B \ innerContacts n B with hEx
  have hcont := ExtF.Exits.contacts_finite_card (n := n) hB
  have hExfin : Ex.Finite := hcont.1.subset Set.sdiff_subset
  have : Fintype Ex := hExfin.fintype
  classical
  have hA : ∀ z, IsNetwork (A z) := fun z => (hN.regular z).isNetwork
  obtain ⟨T, hTsingle, hTsolve, hTle⟩ : ∃ T : (Ex → ℝ) →ₗ[ℝ] (Contact 4 n → ℝ),
      (∀ i, T (Pi.single i 1) = fun x => p x i.1) ∧
      (∀ φ, SolvesOn A m μ (T φ) (innerContacts n B)) ∧
      ∀ φ, (∀ i, |φ i| ≤ 1) → ∀ x, |T φ x| ≤ 1 :=
    ExtF.Exits.exit_map hA hS.area_le hμ hB hp
  -- the norm of the charge
  set Sp : Set (Contact 4 n) := contactsOf n B₂ \ innerContacts n B₂ with hSp
  have hSpfin : Sp.Finite :=
    (ExtF.Exits.contacts_finite_card (n := n) hB2fin).1.subset Set.sdiff_subset
  set S : Finset (Contact 4 n) := hSpfin.toFinset with hSdef
  set ν : Contact 4 n → ℝ := outerCharge A 𝔥 with hν
  have hν0 : ∀ x, 0 ≤ ν x := fun x => le_max_left _ _
  have hi : ∀ z, IsIrreducible (A z) := fun z => (hN.regular z).isIrreducible
  have h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂ := by
    rintro x ⟨z, hz, b, hb⟩ z' b' hb'
    refine h3B (ExtF.nbhd_mono (by norm_num) subset_rfl (ExtF.nbhd_nbhd 2 1 B₁
      ⟨z, hz, ?_⟩))
    have hx : ‖x.point - intVec z‖ ≤ (1 : ℕ) := by
      subst hb
      exact (WalkW5.norm_glue_point_sub_le z b).trans (by norm_num)
    exact fun i => (ExtF.Exits.cell_near hb' hx i).trans (by norm_num)
  have hzero : ∀ x ∉ S, ν x = 0 := fun x hx =>
    ExtF.IsEquilibrium.outerCharge_eq_zero (by norm_num) hA hi hB2fin h12 heq x
      fun h => hx (hSpfin.mem_toFinset.2 h)
  set cm : ℝ := ∑' z : B₂, cellE A z.1 𝔥 with hcm
  have hsum : ∑ x ∈ S, ν x = cm :=
    (hasSum_sum_of_ne_finset_zero hzero).unique
      (ExtF.IsEquilibrium.hasSum_outerCharge (by norm_num) hA hi hB2fin h12 heq)
  set V : (Contact 4 n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S :=
    (WithLp.linearEquiv 2 ℝ (S → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun x : S => √(ν x.1) • LinearMap.proj x.1) with hV
  have hVn : ∀ w, ‖V w‖ = √(∑' x, ν x * w x ^ 2) := by
    intro w
    rw [EuclideanSpace.norm_eq, tsum_eq_sum (s := S) fun x hx => by rw [hzero x hx, zero_mul],
      ← Finset.sum_coe_sort S]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    have : (V w) x = √(ν x.1) * w x.1 := rfl
    rw [this, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hν0 _)]
  -- the two bounds of the norm
  set P : ℝ := (K1 + 1) * t ^ q with hP
  set Q : ℝ := (2 * c₁ * K ^ 2 + 1) * t ^ (a + 4) with hQ
  have hP0 : 0 ≤ P := mul_nonneg (by linarith) (pow_nonneg ht0 _)
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) (one_le_pow₀ ht1)
  have hha : h ^ c₁ ≤ t ^ a := by
    refine (Real.rpow_le_rpow_of_exponent_le h1h (Nat.le_ceil c₁)).trans ?_
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans h1h) hht _
  have hR4 : R ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (zero_le_one.trans hR) hRt _
  have hcmQ : cm ≤ Q := by
    have h0 := htot n R c₁ κ₀ h A H hN hc0 B₁ B₂ hB2fin h3B (fun z hz => hHB z (hB2B hz)) 𝔥 heq
    have hb2 : (B₂.ncard : ℝ) ≤ t ^ 4 :=
      (by exact_mod_cast Set.ncard_le_ncard hB2B hB : (B₂.ncard : ℝ) ≤ B.ncard).trans
        (hcard.trans hR4)
    have hh0 : 0 ≤ h ^ c₁ := Real.rpow_nonneg (zero_le_one.trans h1h) _
    calc cm ≤ 2 * B₂.ncard * (c₁ * h ^ c₁ * K ^ 2) := h0
      _ ≤ 2 * t ^ 4 * (c₁ * t ^ a * K ^ 2) := by gcongr
      _ = (2 * c₁ * K ^ 2) * t ^ (a + 4) := by rw [pow_add]; ring
      _ ≤ Q := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0 _)
  have hVT : ∀ φ : Ex → ℝ, (∀ i, |φ i| ≤ 1) → ‖(V ∘ₗ T) φ‖ ≤ Q := by
    intro φ hφ
    rw [LinearMap.comp_apply, hVn, Real.sqrt_le_left (zero_le_one.trans hQ1)]
    refine le_trans ?_ (hcmQ.trans (le_self_pow₀ hQ1 two_ne_zero))
    rw [tsum_eq_sum (s := S) fun x hx => by rw [hzero x hx, zero_mul], ← hsum]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_of_le_one_right (hν0 x) ((sq_le_one_iff_abs_le_one _).2 (hTle φ hφ x))
  -- the mean conditions
  set F : (k : ℕ) → (Ex → ℝ) →ₗ[ℝ]
      (B₅ × {s : InnerNode 4 1 n // s.depth = k} → ℝ) := fun k =>
    LinearMap.pi fun y => (LinearMap.proj y.2.1 ∘ₗ (Mm y.1.1).mulVecLin ∘ₗ
      LinearMap.funLeft ℝ ℝ (glue y.1.1) ∘ₗ T) with hF
  have : Fintype B₅ := hB5fin.fintype
  have hnodes : ∀ k, Fintype.card {s : InnerNode 4 1 n // s.depth = k} ≤ 81 ^ k := by
    intro k
    have hlt : ∀ (s : {s : InnerNode 4 1 n // s.depth = k}) (i : Fin 4),
        (s.1.idx i : ℕ) < 3 ^ k := by
      intro s i
      refine (s.1.idx i).isLt.trans_le (le_of_eq ?_)
      rw [one_mul]
      exact congrArg _ s.2
    refine (Fintype.card_le_of_injective (β := Fin 4 → Fin (3 ^ k))
      (fun s i => ⟨s.1.idx i, hlt s i⟩) ?_).trans (le_of_eq ?_)
    · rintro ⟨⟨g, x⟩, hs⟩ ⟨⟨g', x'⟩, hs'⟩ hxx
      have hg : g = g' := by
        apply Fin.ext
        simp only [InnerNode.depth] at hs hs'
        omega
      subst hg
      have : x = x' := by
        funext i
        exact Fin.ext (Fin.mk.inj_iff.1 (congrFun hxx i))
      subst this
      rfl
    · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul]
      norm_num
  have hcodim : ∀ k, finrank ℝ ((Ex → ℝ) ⧸ LinearMap.ker (F k)) ≤ B.ncard * 81 ^ k := by
    intro k
    rw [(F k).quotKerEquivRange.finrank_eq]
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod]
    refine Nat.mul_le_mul ?_ (hnodes k)
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hB5B hB
  choose Bm hBr hBk hBs using fun j : ℕ =>
    (RankBound.proof Ex).2 (LinearMap.ker (F (j + 1))) (B.ncard * 81 ^ (j + 1)) (hcodim (j + 1))
  -- the decay after the mean conditions
  have key : ∀ k, 1 ≤ k → k ≤ n → ∀ χ ∈ LinearMap.ker (F k), (∀ i, |χ i| ≤ 1) →
      ‖(V ∘ₗ T) χ‖ ≤ P * (1 / 3 ^ 13) ^ k := by
    intro k hk1 hkn χ hχ hχ1
    set w : Contact 4 n → ℝ := T χ with hw
    have hw1 : ∀ x, |w x| ≤ 1 := hTle χ hχ1
    have hws : SolvesOn A m μ w (innerContacts n B) := hTsolve χ
    have hsub : ∀ S' : Set (Fin 4 → ℤ), S' ⊆ B → SolvesOn A m μ w (innerContacts n S') :=
      fun S' hS' x hx => hws x (inner_mono _ _ hS' hx)
    have mean : ∀ z ∈ B₅, ∀ s : InnerNode 4 1 n, s.depth = k →
        (Mm z *ᵥ cellVolt w z) s = 0 := fun z hz s hs =>
      congrFun (LinearMap.mem_ker.1 hχ) (⟨z, hz⟩, ⟨s, hs⟩)
    have hE : ∀ S' : Set (Fin 4 → ℤ), 0 ≤ regionEnergy A m μ w S' := fun S' =>
      tsum_nonneg fun z => add_nonneg ((hA _).energy_nonneg _)
        (mul_nonneg hμ.le (Finset.sum_nonneg fun b _ =>
          mul_nonneg (ExtF.charge_mass_nonneg hS.area_le _) (sq_nonneg _)))
    have step : ∀ j < J, regionEnergy A m μ w (D j) ≤
        CE * t ^ CE * (3 : ℝ) ^ (-((k : ℝ) * (1 - γ))) * regionEnergy A m μ w (D (j + 1)) := by
      intro j hj
      have hsubj : D (j + 1) ⊆ B₅ := hDmono _ _ hj
      have hsubB := hsubj.trans hB5B
      exact hgain n R κ₀ A H m hN hS (D j) (D (j + 1)) (hB.subset hsubB)
        (hDs j ▸ subset_rfl) α Mm (fun z hz => hMm z (hsubB hz)) h μ
        (fun z hz => hHB z (hsubB hz)) hμ hμ1 w (hsub _ hsubB) k hk1 hkn
        (fun z hz s hs => mean z (hsubj hz) s hs)
    have hcb := hcharge n R κ₀ A H m hN hS B₁ B₂ B₃ (hB.subset hB3B) hC1 subset_rfl h μ
      (fun z hz => hHB z (hB3B hz)) hμ hμ1 hμR 𝔥 heq w (hsub _ hB3B)
    have h58 : regionEnergy A m μ w B₅ ≤ t ^ 4 * (809 ^ 4 * (c₁ * t ^ a)) := by
      have hh0 : 0 ≤ h ^ c₁ := Real.rpow_nonneg (zero_le_one.trans h1h) _
      have hb5 : (B₅.ncard : ℝ) ≤ t ^ 4 :=
        (by exact_mod_cast Set.ncard_le_ncard hB5B hB : (B₅.ncard : ℝ) ≤ B.ncard).trans
          (hcard.trans hR4)
      refine (ExtF.Exits.region_le hN hS hc0 (zero_le_one.trans h1h) hB5fin hroom hHB hμ hμ1
        hw1 hws).trans (by gcongr)
    have total : ∑' x, ν x * w x ^ 2 ≤ K1 * t ^ q * ((1 / 3 ^ 13) ^ k) ^ 2 :=
      ExtF.Exits.decay_bound (E := fun j => regionEnergy A m μ w (D j)) ht1 hCC hCE hJ
        (fun j => hE _) step hcb h58
    have hx0 : (0 : ℝ) ≤ (1 / 3 ^ 13) ^ k := by positivity
    rw [LinearMap.comp_apply, ← hw, hVn, Real.sqrt_le_left (mul_nonneg hP0 hx0), mul_pow]
    refine total.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have h7 : (1 : ℝ) ≤ t ^ q := one_le_pow₀ ht1
    have h8 : K1 ≤ (K1 + 1) ^ 2 := by nlinarith
    calc K1 * t ^ q ≤ (K1 + 1) ^ 2 * (t ^ q) ^ 2 :=
          mul_le_mul h8 (le_self_pow₀ h7 two_ne_zero) (by positivity) (sq_nonneg _)
      _ = P ^ 2 := by rw [hP]; ring
  -- the sum over the exits
  have hNB : 1 ≤ B.ncard := (Set.ncard_pos hB).2 hBne
  have main := ExtF.Exits.rank_telescope (V ∘ₗ T) (n := n) (N := B.ncard) hn hNB Bm hP0
    hVT (fun j _ => hBr j) (fun j _ => hBs j) (fun j hj φ hφ => by
      have hpos : (0 : ℝ) < 1 + (B.ncard * 81 ^ (j + 1) : ℕ) := by positivity
      set r : ℝ := 1 + (B.ncard * 81 ^ (j + 1) : ℕ) with hr
      have hψ : ∀ i, |(φ - Bm j φ) i| ≤ r := fun i => by
        rw [Pi.sub_apply]
        exact (abs_sub _ _).trans (add_le_add (hφ i) (hBs j φ hφ i))
      have h9 := key (j + 1) (by omega) (by omega) (r⁻¹ • (φ - Bm j φ))
        (Submodule.smul_mem _ _ (hBk j φ)) (fun i => by
          rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hpos),
            inv_mul_le_iff₀ hpos, mul_one]
          exact hψ i)
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 hpos).le,
        inv_mul_le_iff₀ hpos] at h9
      rwa [mul_assoc]) (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard Set.sdiff_subset hcont.1).trans hcont.2)
  have goal_eq : ∑' i : Ex, √(∑' x, ν x * p x i ^ 2) = ∑ i, ‖(V ∘ₗ T) (Pi.single i 1)‖ := by
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.comp_apply, hTsingle, hVn]
  rw [goal_eq]
  refine ExtF.Exits.final_bound (c := c₁ * K ^ 2) ht1 (Nat.cast_nonneg _) (hcard.trans hR4)
    (by positivity) hK10 (by rw [hQ, mul_assoc]) hP main ?_ (by omega)
  have h15 : C0 ≤ (Nc : ℝ) := by
    refine (Nat.le_ceil C0).trans ?_
    exact_mod_cast (by omega : ⌈C0⌉₊ ≤ Nc)
  rwa [hC0, mul_assoc 2] at h15

end HDHC
