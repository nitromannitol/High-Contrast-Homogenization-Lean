module

public import HDHC.Statements.Exterior.CollarDecay
public import HDHC.Defs.Network.CellFacts
public import HDHC.Proofs.CellFour.CellNetworks
public import HDHC.Proofs.Exterior.CollarDecay.Step
public import HDHC.Proofs.Exterior.EquilibriumCharge
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field

/-!
# Proof of `CollarDecay.Stmt`

The equilibrium function of `𝖠ᵀ` for the plates `𝖡₄`, `𝖡₅` gives a polynomial bound for the energy
in `𝖡₄`, and twenty steps with cutoffs between boxes of the collar give the factor `U⁻⁹`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC

namespace ExtF.CollarDecay

theorem tsum_set {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ) :
    ∑' x : s, f x.1 = ∑ x ∈ hs.toFinset, f x := by
  have := hs.fintype
  rw [tsum_fintype, ← Finset.sum_subtype hs.toFinset (fun x => hs.mem_toFinset) f]

variable {n b N k : ℕ} {S : Type} [MeasurableSpace S] {D : ThinData n S}

/-- There is a cell in every large box. -/
theorem nonempty_box (he : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0)
    (hU : 1 ≤ D.F.U) {j : ℝ} (hj : 1 ≤ j) (y : Vec 4) : (D.box j y).Nonempty := by
  refine ⟨fun i => round (y i), ?_⟩
  have h : ∀ i, |vecDot (D.e i) (intVec (fun i => round (y i)) - y)| ≤ 1 := fun i => by
    have h1 := abs_frame_le_two_mul he i (v := intVec (fun i => round (y i)) - y) (r := 1 / 2)
      (by norm_num) fun k => by
        rw [Pi.sub_apply, intVec, abs_sub_comm]
        exact abs_sub_round _
    linarith only [h1]
  have h2 : ∀ a : ℝ, 0 ≤ a → 1 ≤ 4 * j * D.F.U ^ a := fun a ha => by
    have h3 := Real.one_le_rpow hU ha
    nlinarith only [h3, hj]
  exact ⟨(h 0).trans (h2 _ (by norm_num)), fun i _ => (h i).trans (h2 _ (by norm_num))⟩

/-- The bound on one sample, with constants for (4.4) and for (4.2) on the box. -/
theorem collar_bound {y : Vec 4} {L : (Fin 4 → ℤ) → RefinedMap 4 n b N} {m w : Contact 4 n → ℝ}
    {τ : ℝ} {wh : (Fin 4 → ℤ) → InnerNode 4 b N → ℝ} (H : IsCollar D y k L m τ w wh)
    {A : (Fin 4 → ℤ) → CellMap 4 n} (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z))
    (helim : ∀ z, CellA.Elimination.elim (L z) = A z) (hw : ∀ c, |w c| ≤ 1)
    {M c M₂ : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ D.box 6 y, HasNodeBound k M (L z))
    (hM₂ : 0 ≤ M₂) (hcell : ∀ z ∈ D.box 5 y, HasCellBounds D.F.U c M₂ (A z)) :
    ∑ z ∈ cells H 3, energy (L z) (cellVal w wh z) ≤
      (10 / D.F.U ^ (9 / 20 : ℝ) * M) ^ 20 * (42 ^ 4 * D.F.U ^ (9 / 4 : ℝ) * M₂) := by
  have hu : 40 ≤ D.F.U ^ (9 / 20 : ℝ) := H.large
  have he := H.frame
  have hU := H.one_le
  have h12 : contactsOf n (latticeNbhd 1 (D.box 4 y)) ⊆ innerContacts n (D.box 5 y) :=
    ExtF.ThinData.contactsOf_subset_innerContacts D he hU (by push_cast; linarith only [hu]) y
  have hfin : (D.box 5 y).Finite := finite_box H 5
  have hd : 1 ≤ 4 := by norm_num
  obtain ⟨h, -, heq, -⟩ := ExtF.exists_isEquilibrium (Ω := Unit) (A := fun _ => A) hd
    (fun _ => hA) (fun _ => hi) (fun _ _ _ => measurable_const) hfin h12
  have h01 := ExtF.IsEquilibrium.mem_unit hd hA hi hfin h12 (heq ())
  have hsum := ExtF.IsEquilibrium.hasSum_outerCharge hd hA hi hfin h12 (heq ())
  -- the capacity bound, with a Lipschitz cutoff
  obtain ⟨ξ, -, h1, h0, hlip⟩ := exists_boxCutoff D he hU (j := 17 / 4) (j' := 19 / 4)
    (by norm_num) y
  have hcap := ExtF.IsEquilibrium.energy_le_ncard hd hA hi hfin h12 (heq ())
    (fun c => ξ c.point) (b := 1) (M := M₂) (U := D.F.U) (c := c)
    (fun x hx => ?_) (fun x hx => ?_) zero_le_one (fun z _ a a' => ?_) hcell
  · have hcard := ExtF.ThinData.ncard_box_le D he hU (j := 5) (by norm_num) y
    have h4 : ∑ z ∈ cells H 4, energy (L z) (cellVal w wh z) ≤
        42 ^ 4 * D.F.U ^ (9 / 4 : ℝ) * M₂ := by
      refine (energy_le_charge H hA helim hw (heq ()) h01 hsum).trans ?_
      have h5 := mul_le_mul_of_nonneg_right hcard hM₂
      rw [show (8 * (5 : ℝ) + 2) = 42 by norm_num] at h5
      rw [one_pow, mul_one] at hcap
      linarith only [hcap, h5]
    refine (iterate H hM hbound).trans (mul_le_mul_of_nonneg_left h4 (pow_nonneg
      (mul_nonneg (div_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hU) _)) hM) _))
  · obtain ⟨z, hz, a, rfl⟩ := hx
    have h2 : z ∈ D.box (41 / 10) y := ExtF.ThinData.latticeNbhd_box_subset D he hU
      (j := 4) (ρ := 1) (by push_cast; linarith only [hu]) y hz
    exact h1 _ (ExtF.ThinData.point_mem_realBox D he hU (by linarith only [hu]) h2)
  · by_contra hne
    exact hx fun z a hza => ExtF.ThinData.mem_box_of_point D he hU (j := 19 / 4)
      (by linarith only [hu]) (hza ▸ h0 _ hne)
  · change |ξ (glue z a).point - ξ (glue z a').point| ≤ 1 * eucDist a.point a'.point
    have h2 : eucDist (glue z a).point (glue z a').point = eucDist a.point a'.point := by
      rw [glue_point, glue_point, eucDist, eucDist, add_sub_add_left_eq_sub]
    refine (hlip _ _).trans ?_
    rw [h2, one_mul]
    exact div_le_self (eucDist_nonneg _ _) (by linarith only [hu])

end ExtF.CollarDecay

open ExtF.CollarDecay in
theorem CollarDecay.proof : CollarDecay.Stmt := by
  intro q hq
  have hc4 : 1 ≤ q.c₄ := hq.one_le_c₄
  set K : ℝ := 10 ^ 20 * q.c₄ ^ 20 * |q.s.c| * 42 ^ 4 with hK
  set C : ℝ := max 100 (max K (20 * q.c₄ + |q.s.c|)) with hC
  have hC100 : 100 ≤ C := le_max_left _ _
  have hCK : K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCe : 20 * q.c₄ + |q.s.c| ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC100
  refine ⟨C, hC0, ?_⟩
  intro n S _ _ D hD hU N T hT
  have hlev := hD.level.massLevel
  have henv := hlev.environment
  have hU1 : 1 ≤ D.F.U := hlev.level.one_le
  have hU0 : 0 < D.F.U := lt_of_lt_of_le one_pos hU1
  have hbig : 40 ≤ D.F.U ^ (9 / 20 : ℝ) := by
    have h1 : (2 : ℝ) ^ (100 : ℝ) ≤ D.F.U :=
      calc (2 : ℝ) ^ (100 : ℝ) ≤ 2 ^ C := Real.rpow_le_rpow_of_exponent_le one_le_two hC100
        _ ≤ (2 * D.K) ^ C :=
          Real.rpow_le_rpow zero_le_two (by linarith only [hD.one_lt]) hC0
        _ ≤ D.F.U := hU
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h1
      (show (0 : ℝ) ≤ 9 / 20 by norm_num)
    rw [← Real.rpow_mul zero_le_two, show (100 : ℝ) * (9 / 20) = ((45 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h2
    exact le_trans (by norm_num) h2
  have ht : 0 < D.t := lt_of_lt_of_le (Real.rpow_pos_of_pos hU0 _) hD.le_time
  filter_upwards [hT, henv.isNetworkField, henv.isSpeedMass] with x hx hnf hsm
  intro y h hh L w wh hw _ hcollar hnodes hterm
  have H : IsCollar D y (nodeDepth (√D.F.U)) L (D.m x) D.t⁻¹ w wh :=
    { frame := hD.orthonormal
      one_le := hU1
      large := hbig
      isNetwork := fun z => isNetwork_cellNet (hx z) D.side hU0.le
      time_nonneg := inv_nonneg.2 ht.le
      mass_nonneg := fun c => (contactArea_pos 4 n).le.trans (hsm.area_le c)
      collar := hcollar
      nodes := hnodes
      terminals := hterm }
  have hwt : ∀ z, 1 ≤ D.V.weight (x z) := hnf.one_le_H
  have hh1 : 1 ≤ h := by
    obtain ⟨z, hz⟩ := nonempty_box hD.orthonormal hU1 (j := 6) (by norm_num) y
    exact (hwt z).trans (hh z hz)
  have hh0 : 0 < h := lt_of_lt_of_le one_pos hh1
  set A : (Fin 4 → ℤ) → CellMap 4 n := fun z => cellMapOf D.side ((√D.F.U)⁻¹ • D.F.net (x z))
    with hAdef
  have hreg : ∀ z, IsRegularCellMap D.F.U q.s.c (D.V.weight (x z)) (A z) := fun z => by
    have h1 : IsRegularCellMap D.F.U q.s.c (D.V.weight (x z)) ((√D.F.U)⁻¹ • D.F.net (x z)) :=
      hnf.regular z
    rw [hAdef]
    dsimp only [cellMapOf]
    split
    · exact h1.transpose
    · exact h1
  have hbound : ∀ z ∈ D.box 6 y,
      HasNodeBound (nodeDepth (√D.F.U)) (q.c₄ * h ^ q.c₄) (L z) := fun z hz =>
    HasNodeBound.mono (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans (hwt z)) (hh z hz) (zero_le_one.trans hc4))
      (zero_le_one.trans hc4)) (isNetwork_cellNet (hx z) D.side hU0.le)
      (hasNodeBound_cellNet (hx z) D.side hU0.le)
  have hcell : ∀ z ∈ D.box 5 y, HasCellBounds D.F.U q.s.c (|q.s.c| * h ^ |q.s.c|) (A z) := by
    intro z hz
    have hz6 : z ∈ D.box 6 y := ExtF.ThinData.box_mono D hU0.le (by norm_num) y hz
    refine (hreg z).bounds.mono (hreg z).isNetwork hU0.le le_rfl ?_
    refine mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg (zero_le_one.trans (hwt z)) _)
      (abs_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le (hwt z) (le_abs_self _)).trans
      (Real.rpow_le_rpow (zero_le_one.trans (hwt z)) (hh z hz6) (abs_nonneg _))
  have hmain := collar_bound H (A := A) (fun z => (hreg z).isNetwork)
    (fun z => (hreg z).isIrreducible) (fun z => elim_cellNet (hx z) D.side rfl hU0) hw
    (mul_nonneg (zero_le_one.trans hc4) (Real.rpow_nonneg hh0.le _)) hbound
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hh0.le _)) hcell
  change ∑' z : D.box 3 y, energy (L z.1) (cellVal w wh z.1) ≤ C * h ^ C * D.F.U ^ (-(27 / 4) : ℝ)
  rw [tsum_set (finite_box H 3) fun z => energy (L z) (cellVal w wh z)]
  refine hmain.trans ?_
  have hu : (D.F.U ^ (9 / 20 : ℝ)) ^ 20 = D.F.U ^ (9 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hU0.le]
    norm_num
  have hp : (h ^ q.c₄) ^ 20 = h ^ (20 * q.c₄) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le, mul_comm]
    norm_num
  have hpow : D.F.U ^ (-(27 / 4) : ℝ) = D.F.U ^ (9 / 4 : ℝ) / D.F.U ^ (9 : ℝ) := by
    rw [← Real.rpow_sub hU0]
    norm_num
  have heq : (10 / D.F.U ^ (9 / 20 : ℝ) * (q.c₄ * h ^ q.c₄)) ^ 20 *
      (42 ^ 4 * D.F.U ^ (9 / 4 : ℝ) * (|q.s.c| * h ^ |q.s.c|)) =
      K * h ^ (20 * q.c₄ + |q.s.c|) * D.F.U ^ (-(27 / 4) : ℝ) := by
    rw [mul_pow, div_pow, mul_pow, hu, hp, Real.rpow_add hh0, hpow, hK]
    ring
  rw [heq]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU0.le _)
  exact mul_le_mul hCK (Real.rpow_le_rpow_of_exponent_le hh1 hCe) (Real.rpow_nonneg hh0.le _) hC0

end HDHC
