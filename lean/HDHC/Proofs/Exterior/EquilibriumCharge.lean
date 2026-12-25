module

public import HDHC.Defs.Exterior.ThinBox
public import HDHC.Defs.Walk.Companion
public import HDHC.Proofs.Walk.EquilibriumFunction
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.PlateVoltage.Positions
public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Network.PriceValues

/-!
# The equilibrium function of a plate and its charge

For two sets of cells `N₁(B₁) ⊆ B₂` the equilibrium function of `𝖠ᵀ` exists, is measurable in the
network and is unique. It lies between `0` and `1`, the charge of `𝖠ᵀ 𝔥` is nonnegative on the inner
plate and nonpositive on the outer one, the total outer charge is the energy of `𝔥`, and the energy
is at most twice the price of any admissible pair of a voltage and a current.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF

variable {d n : ℕ}

/-- The equilibrium function of a measurable family of networks. -/
theorem exists_isEquilibrium {Ω : Type} [MeasurableSpace Ω]
    {A : Ω → (Fin d → ℤ) → CellMap d n} {B₁ B₂ : Set (Fin d → ℤ)} (hd : 1 ≤ d)
    (hA : ∀ ω z, IsNetwork (A ω z)) (hi : ∀ ω z, IsIrreducible (A ω z))
    (hm : ∀ z a b, Measurable fun ω => A ω z a b) (hfin : B₂.Finite)
    (h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂) :
    ∃ h : Ω → Contact d n → ℝ, (∀ x, Measurable fun ω => h ω x) ∧
      (∀ ω, IsEquilibrium (A ω) B₁ B₂ (h ω)) ∧ ∀ ω g, IsEquilibrium (A ω) B₁ B₂ g → g = h ω := by
  have := W3.infinite_contact (n := n) hd
  have hD₀ : (innerContacts (d := d) n B₂).Finite := by
    refine (hfin.biUnion fun z _ => Set.finite_range (glue (n := n) z)).subset fun x hx => ?_
    have hx' : glue x.1 (W3.posTerm x) = x := W3.glue_posTerm x
    exact Set.mem_biUnion (hx _ _ hx') ⟨_, hx'⟩
  have hrate : ∀ (c : Fin d → ℤ) (x y : Contact d n),
      Measurable fun ω => (globalNet fun z => (A ω z)ᵀ).rate c x y := by
    intro c x y
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    by_cases hc : glue c a = x ∧ glue c b = y ∧ a ≠ b
    · simp only [ite_eq_left hc]
      exact ((hm c b a).neg).real_toNNReal
    · simp only [ite_eq_right hc]
      exact measurable_const
  obtain ⟨h, hmeas, hh⟩ := EquilibriumFunction.proof (Fin d → ℤ) (Contact d n) Ω
    (fun ω => globalNet fun z => (A ω z)ᵀ)
    (fun ω => W3.isRegular_globalNet fun z => (hA ω z).transpose)
    (fun ω v hv => W3.globalNet_const_of_energy hd (fun z => (hA ω z).transpose)
      (fun z => (hi ω z).transpose) v hv)
    hrate _ _ h12 hD₀
  refine ⟨h, hmeas, fun ω => ?_, fun ω g hg => ?_⟩
  · obtain ⟨⟨h1, h0, hop⟩, -, -⟩ := hh ω
    exact ⟨h1, h0, fun x hx hx' => hop x ⟨hx, hx'⟩⟩
  · exact (hh ω).2.1 g hg.one hg.zero fun x hx => hg.harmonic x hx.1 hx.2

namespace IsEquilibrium

variable {A : (Fin d → ℤ) → CellMap d n} {B₁ B₂ : Set (Fin d → ℤ)} {𝔥 : Contact d n → ℝ}

/-- A cell outside `B₂` sees the value zero at all its terminals. -/
private theorem cellVolt_eq_zero (h : IsEquilibrium A B₁ B₂ 𝔥) {z : Fin d → ℤ} (hz : z ∉ B₂) :
    cellVolt 𝔥 z = 0 := by
  funext a
  exact h.zero _ fun hx => hz (hx z a rfl)

theorem cellE_eq_zero (_hd : 1 ≤ d) (_hA : ∀ z, IsNetwork (A z))
    (_hi : ∀ z, IsIrreducible (A z)) (_hfin : B₂.Finite)
    (_h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) : ∀ z ∉ B₂, cellE A z 𝔥 = 0 := by
  intro z hz
  rw [cellE, cellVolt_eq_zero h hz]
  simp [energy, pairing_eq_dotProduct]

theorem mem_unit (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z))
    (hfin : B₂.Finite) (h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) (x : Contact d n) : 0 ≤ 𝔥 x ∧ 𝔥 x ≤ 1 := by
  have := W3.infinite_contact (n := n) hd
  have hD₀ : (innerContacts (d := d) n B₂).Finite := by
    refine (hfin.biUnion fun z _ => Set.finite_range (glue (n := n) z)).subset fun x hx => ?_
    have hx' : glue x.1 (W3.posTerm x) = x := W3.glue_posTerm x
    exact Set.mem_biUnion (hx _ _ hx') ⟨_, hx'⟩
  obtain ⟨g, -, hg⟩ := EquilibriumFunction.proof (Fin d → ℤ) (Contact d n) Unit
    (fun _ => globalNet fun z => (A z)ᵀ)
    (fun _ => W3.isRegular_globalNet fun z => (hA z).transpose)
    (fun _ v hv => W3.globalNet_const_of_energy hd (fun z => (hA z).transpose)
      (fun z => (hi z).transpose) v hv)
    (fun _ _ _ => measurable_const) _ _ h12 hD₀
  have he : 𝔥 = g () := (hg ()).2.1 𝔥 h.one h.zero fun x hx => h.harmonic x hx.1 hx.2
  rw [he]
  exact ⟨((hg ()).2.2 x).1, ((hg ()).2.2 x).2.1⟩

theorem op_nonneg (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z))
    (hfin : B₂.Finite) (h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) :
    ∀ x ∈ contactsOf n (latticeNbhd 1 B₁), 0 ≤ (globalNet fun z => (A z)ᵀ).op 𝔥 x := by
  intro x hx
  refine tsum_nonneg fun e => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [h.one x hx]
  exact sub_nonneg.2 (mem_unit hd hA hi hfin h12 h e.2).2

theorem op_nonpos (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z)) (hi : ∀ z, IsIrreducible (A z))
    (hfin : B₂.Finite) (h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) :
    ∀ x ∉ innerContacts n B₂, (globalNet fun z => (A z)ᵀ).op 𝔥 x ≤ 0 := by
  intro x hx
  refine tsum_nonpos fun e => mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) ?_
  rw [h.zero x hx, zero_sub, neg_nonpos]
  exact (mem_unit hd hA hi hfin h12 h e.2).1

theorem outerCharge_eq_zero (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z))
    (hi : ∀ z, IsIrreducible (A z)) (hfin : B₂.Finite)
    (h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) :
    ∀ x ∉ contactsOf n B₂ \ innerContacts n B₂, outerCharge A 𝔥 x = 0 := by
  intro x hx
  refine max_eq_left (neg_nonpos.2 ?_)
  by_cases hin : x ∈ innerContacts n B₂
  · by_cases h1 : x ∈ contactsOf n (latticeNbhd 1 B₁)
    · exact op_nonneg hd hA hi hfin h12 h x h1
    · exact (h.harmonic x hin h1).ge
  · have hx' : x ∉ contactsOf n B₂ := fun hc => hx ⟨hc, hin⟩
    rw [W3.op_globalNet (fun z => (hA z).transpose)]
    refine le_of_eq (Eq.symm ?_)
    refine (tsum_congr fun z => Finset.sum_eq_zero fun a _ => ?_).trans tsum_zero
    split
    · rename_i hz
      dsimp only
      rw [cellVolt_eq_zero h (fun hzB => hx' ⟨z, hzB, a, hz⟩), mulVec_zero, Pi.zero_apply]
    · rfl

/-- The finite sets of the computations: the cells of `B₂`, the terminals of these cells, the inner
terminals, and all cells that have one of these terminals. The energy of `𝔥` is the sum of the
charge over the inner terminals, and the total charge vanishes. -/
private theorem charge_sums (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z))
    (hfin : B₂.Finite) (_h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) :
    ∃ (F I : Finset (Contact d n)) (B : Finset (Fin d → ℤ)),
      I ⊆ F ∧ (∀ x, x ∈ I ↔ x ∈ innerContacts n B₂) ∧
      (∀ x, x ∈ F ↔ x ∈ contactsOf n B₂) ∧ hfin.toFinset ⊆ B ∧
      (∀ z a, glue z a ∈ F → z ∈ B) ∧
      ∑ x ∈ I, (globalNet fun z => (A z)ᵀ).op 𝔥 x = ∑ z ∈ hfin.toFinset, cellE A z 𝔥 ∧
      ∑ x ∈ F, (globalNet fun z => (A z)ᵀ).op 𝔥 x = 0 := by
  classical
  set F : Finset (Contact d n) :=
    hfin.toFinset.biUnion fun z => Finset.univ.image (glue (n := n) z) with hF
  set I : Finset (Contact d n) := F.filter (· ∈ innerContacts n B₂) with hI
  set B : Finset (Fin d → ℤ) := F.biUnion fun x => {x.1, W3.nextCell x} with hB
  have hmemF : ∀ x, x ∈ F ↔ x ∈ contactsOf n B₂ := by
    intro x
    simp only [hF, Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_image,
      Finset.mem_univ, true_and]
    rfl
  have hmemI : ∀ x, x ∈ I ↔ x ∈ innerContacts n B₂ := by
    intro x
    rw [hI, Finset.mem_filter, hmemF]
    refine ⟨fun hx => hx.2, fun hx => ⟨?_, hx⟩⟩
    exact ⟨x.1, hx _ _ (W3.glue_posTerm x), _, W3.glue_posTerm x⟩
  have hBF : ∀ z a, glue z a ∈ F → z ∈ B := by
    intro z a hz
    refine Finset.mem_biUnion.2 ⟨_, hz, ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (W3.glue_eq_iff z a (glue z a)).1 rfl with ⟨h', -⟩ | ⟨h', -⟩
    · exact Or.inl h'
    · exact Or.inr h'
  have hBB : hfin.toFinset ⊆ B := by
    intro z hz
    let a : Terminal d n := ⟨⟨0, hd⟩, true, fun _ => ⟨0, by positivity⟩⟩
    refine hBF z a (Finset.mem_biUnion.2 ⟨z, hz, ?_⟩)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hIF : I ⊆ F := by
    rw [hI]
    exact Finset.filter_subset _ _
  set f : (Fin d → ℤ) → Terminal d n → ℝ := fun z => (A z)ᵀ *ᵥ cellVolt 𝔥 z with hf
  have hop : ∀ x, (globalNet fun z => (A z)ᵀ).op 𝔥 x = glueSum f x := fun x =>
    W3.op_globalNet (fun z => (hA z).transpose) 𝔥 x
  have hfz : ∀ z ∉ hfin.toFinset, f z = 0 := fun z hz => by
    simp only [hf, cellVolt_eq_zero h (fun h' => hz (hfin.mem_toFinset.2 h')), mulVec_zero]
  refine ⟨F, I, B, hIF, hmemI, hmemF, hBB, hBF, ?_, ?_⟩
  · have h𝔥 : ∀ x ∉ F, 𝔥 x = 0 := fun x hx =>
      h.zero x fun h' => hx (hIF ((hmemI x).2 h'))
    have h1 : ∑ x ∈ I, (globalNet fun z => (A z)ᵀ).op 𝔥 x =
        ∑ x ∈ F, 𝔥 x * glueSum f x := by
      rw [← Finset.sum_subset hIF (fun x _ hx => by
        rw [h.zero x (fun h' => hx ((hmemI x).2 h')), zero_mul])]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← hop x]
      by_cases h1 : x ∈ contactsOf n (latticeNbhd 1 B₁)
      · rw [h.one x h1, one_mul]
      · rw [h.harmonic x ((hmemI x).1 hx) h1, mul_zero]
    rw [h1, W3.sum_mul_glueSum h𝔥 hBF f, ← Finset.sum_subset hBB (fun z _ hz => by
      simp only [hfz z hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero])]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [cellE, ← energy_transpose (A z), energy, pairing_eq_dotProduct]
    rfl
  · have hη : ∀ x ∉ F, (if x ∈ F then (1 : ℝ) else 0) = 0 := fun x hx => ite_eq_right hx
    have h1 : ∑ x ∈ F, (globalNet fun z => (A z)ᵀ).op 𝔥 x =
        ∑ x ∈ F, (if x ∈ F then (1 : ℝ) else 0) * glueSum f x :=
      Finset.sum_congr rfl fun x hx => by rw [ite_eq_left hx, one_mul, hop]
    rw [h1, W3.sum_mul_glueSum hη hBF f]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : z ∈ hfin.toFinset
    · have h2 : ∀ a, glue z a ∈ F := fun a =>
        Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
      simp only [h2, ite_true, one_mul, hf, mulVec, dotProduct, transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.sum_mul, (hA z).row_sum, zero_mul]
    · simp only [hfz z hz, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

/-- A sum over the cells of `B₂` is a finite sum. -/
private theorem tsum_cells (hfin : B₂.Finite) (g : (Fin d → ℤ) → ℝ) :
    ∑' z : B₂, g z.1 = ∑ z ∈ hfin.toFinset, g z := by
  classical
  rw [tsum_subtype B₂ g, tsum_eq_sum (s := hfin.toFinset) fun z hz =>
    Set.indicator_of_notMem (fun h => hz (hfin.mem_toFinset.2 h)) _]
  exact Finset.sum_congr rfl fun z hz => Set.indicator_of_mem (hfin.mem_toFinset.1 hz) _

theorem hasSum_outerCharge (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z))
    (hi : ∀ z, IsIrreducible (A z)) (hfin : B₂.Finite)
    (h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) :
    HasSum (outerCharge A 𝔥) (∑' z : B₂, cellE A z.1 𝔥) := by
  classical
  obtain ⟨F, I, B, hIF, hmemI, hmemF, -, -, hE, h0⟩ := charge_sums hd hA hfin h12 h
  have hsum : ∑' z : B₂, cellE A z.1 𝔥 = ∑ x ∈ F, outerCharge A 𝔥 x := by
    have h1 : ∑ x ∈ F, outerCharge A 𝔥 x =
        ∑ x ∈ F \ I, -(globalNet fun z => (A z)ᵀ).op 𝔥 x := by
      rw [← Finset.sum_subset (Finset.sdiff_subset (s := F) (t := I)) fun x hx hx' => ?_]
      · refine Finset.sum_congr rfl fun x hx => max_eq_right (neg_nonneg.2 ?_)
        exact op_nonpos hd hA hi hfin h12 h x
          fun h' => (Finset.mem_sdiff.1 hx).2 ((hmemI x).2 h')
      · have hxI : x ∈ I := by
          by_contra hc
          exact hx' (Finset.mem_sdiff.2 ⟨hx, hc⟩)
        exact outerCharge_eq_zero hd hA hi hfin h12 h x fun hc => hc.2 ((hmemI x).1 hxI)
    have h2 := Finset.sum_sdiff (f := fun x => (globalNet fun z => (A z)ᵀ).op 𝔥 x) hIF
    rw [h0, hE] at h2
    rw [tsum_cells hfin fun z => cellE A z 𝔥, h1, Finset.sum_neg_distrib]
    linarith only [h2]
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun x hx => ?_
  exact outerCharge_eq_zero hd hA hi hfin h12 h x fun hc => hx ((hmemF x).2 hc.1)

/-- The capacity bound: the energy of `𝔥` is at most twice the price of any voltage `ξ` with the
boundary values of `𝔥` and any currents `J` whose sum vanishes at the inner terminals. -/
theorem energy_le_price (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z))
    (hi : ∀ z, IsIrreducible (A z)) (hfin : B₂.Finite)
    (h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) (ξ : Contact d n → ℝ)
    (J : (Fin d → ℤ) → Terminal d n → ℝ)
    (h1 : ∀ x ∈ contactsOf n (latticeNbhd 1 B₁), ξ x = 1)
    (h0 : ∀ x ∉ innerContacts n B₂, ξ x = 0) (hJ0 : ∀ z ∈ B₂, IsZeroTotal (J z))
    (hJ : ∀ x ∈ innerContacts n B₂, glueSum J x = 0) :
    ∑' z : B₂, cellE A z.1 𝔥 ≤ 2 * ∑' z : B₂, price (A z.1) (cellVolt ξ z.1) (J z.1) := by
  classical
  obtain ⟨F, I, B, hIF, hmemI, hmemF, hBB, hBF, hE, -⟩ := charge_sums hd hA hfin h12 h
  rw [tsum_cells hfin fun z => cellE A z 𝔥,
    tsum_cells hfin fun z => price (A z) (cellVolt ξ z) (J z)]
  set f : (Fin d → ℤ) → Terminal d n → ℝ := fun z => (A z)ᵀ *ᵥ cellVolt 𝔥 z with hf
  have hop : ∀ x, (globalNet fun z => (A z)ᵀ).op 𝔥 x = glueSum f x := fun x =>
    W3.op_globalNet (fun z => (hA z).transpose) 𝔥 x
  have hξF : ∀ x ∉ F, ξ x = 0 := fun x hx => h0 x fun h' => hx (hIF ((hmemI x).2 h'))
  have h𝔥F : ∀ x ∉ F, 𝔥 x = 0 := fun x hx => h.zero x fun h' => hx (hIF ((hmemI x).2 h'))
  have hcells : ∀ (η : Contact d n → ℝ), (∀ x ∉ innerContacts n B₂, η x = 0) →
      ∀ g : (Fin d → ℤ) → Terminal d n → ℝ,
        ∑ z ∈ B, ∑ a, η (glue z a) * g z a =
          ∑ z ∈ hfin.toFinset, ∑ a, η (glue z a) * g z a := by
    intro η hη g
    refine (Finset.sum_subset hBB fun z _ hz => Finset.sum_eq_zero fun a _ => ?_).symm
    rw [hη _ fun h' => hz (hfin.mem_toFinset.2 (h' z a rfl)), zero_mul]
  have hξE : ∑ z ∈ hfin.toFinset, cellVolt ξ z ⬝ᵥ f z = ∑ z ∈ hfin.toFinset, cellE A z 𝔥 := by
    have h2 : ∑ x ∈ F, ξ x * glueSum f x = ∑ x ∈ I, (globalNet fun z => (A z)ᵀ).op 𝔥 x := by
      rw [← Finset.sum_subset hIF (fun x _ hx => by
        rw [h0 x (fun h' => hx ((hmemI x).2 h')), zero_mul])]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← hop x]
      by_cases hx1 : x ∈ contactsOf n (latticeNbhd 1 B₁)
      · rw [h1 x hx1, one_mul]
      · rw [h.harmonic x ((hmemI x).1 hx) hx1, mul_zero]
    rw [← hE, ← h2, W3.sum_mul_glueSum hξF hBF f, hcells ξ h0 f]
    rfl
  have h𝔥J : ∑ z ∈ hfin.toFinset, J z ⬝ᵥ cellVolt 𝔥 z = 0 := by
    have h2 : ∑ x ∈ F, 𝔥 x * glueSum J x = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ innerContacts n B₂
      · rw [hJ x hx, mul_zero]
      · rw [h.zero x hx, zero_mul]
    rw [W3.sum_mul_glueSum h𝔥F hBF J, hcells 𝔥 h.zero J] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun z _ => dotProduct_comm _ _
  set P : (Fin d → ℤ) → ℝ := fun z => price (A z) (cellVolt ξ z) (J z) with hP
  set E : (Fin d → ℤ) → ℝ := fun z => cellE A z 𝔥 with hEz
  have hE0 : ∀ z, 0 ≤ E z := fun z => (hA z).energy_nonneg _
  have hP0 : ∀ z ∈ hfin.toFinset, 0 ≤ P z := fun z hz =>
    PriceN2.price_nonneg (hA z) (hi z) _ (hJ0 z (hfin.mem_toFinset.1 hz))
  have hcell : ∀ z ∈ hfin.toFinset,
      pairPairing (cellVolt ξ z) (-J z) (cellVolt 𝔥 z) (f z) ≤ √(P z) * √(2 * E z) := by
    intro z hz
    have hJz : IsZeroTotal (-J z) := by
      have := hJ0 z (hfin.mem_toFinset.1 hz)
      simpa only [IsZeroTotal, Pi.neg_apply, Finset.sum_neg_distrib, neg_eq_zero] using this
    have hfzero : IsZeroTotal (f z) := by
      simp only [IsZeroTotal, hf, mulVec, dotProduct, transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.sum_mul, (hA z).row_sum, zero_mul]
    have h2 := PriceN2.sq_pairPairing_le (hA z).transpose (hi z).transpose (cellVolt ξ z)
      (cellVolt 𝔥 z) hJz hfzero
    have h3 : price (A z)ᵀ (cellVolt ξ z) (-J z) = P z := by
      rw [price_transpose, neg_neg]
    have h4 : price (A z)ᵀ (cellVolt 𝔥 z) (f z) = 2 * E z := by
      have := ((PriceValues.proof (Terminal d n) (A z)ᵀ (hA z).transpose (hi z).transpose).1
        (cellVolt 𝔥 z)).1
      rw [energy_transpose] at this
      exact this
    rw [h3, h4] at h2
    rw [← Real.sqrt_mul (hP0 z hz)]
    exact Real.le_sqrt_of_sq_le h2
  have hsum : ∑ z ∈ hfin.toFinset, E z =
      ∑ z ∈ hfin.toFinset, pairPairing (cellVolt ξ z) (-J z) (cellVolt 𝔥 z) (f z) := by
    simp only [pairPairing, neg_dotProduct, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hξE, h𝔥J, neg_zero, add_zero]
  have hbound : ∑ z ∈ hfin.toFinset, E z ≤
      √(∑ z ∈ hfin.toFinset, P z) * √(2 * ∑ z ∈ hfin.toFinset, E z) := by
    rw [Finset.mul_sum]
    refine (le_of_eq hsum).trans ((Finset.sum_le_sum hcell).trans ?_)
    have := Real.sum_sqrt_mul_sqrt_le hfin.toFinset (f := fun z => if z ∈ hfin.toFinset then P z
      else 0) (g := fun z => 2 * E z)
      (fun z => by
        split
        · rename_i hz
          exact hP0 z hz
        · exact le_rfl)
      (fun z => mul_nonneg zero_le_two (hE0 z))
    refine (le_of_eq (Finset.sum_congr rfl fun z hz => by rw [ite_eq_left hz])).trans (this.trans_eq ?_)
    rw [Finset.sum_congr rfl fun z hz => ite_eq_left hz]
  have hPs : 0 ≤ ∑ z ∈ hfin.toFinset, P z := Finset.sum_nonneg hP0
  have hEs : 0 ≤ ∑ z ∈ hfin.toFinset, E z := Finset.sum_nonneg fun z _ => hE0 z
  change ∑ z ∈ hfin.toFinset, E z ≤ 2 * ∑ z ∈ hfin.toFinset, P z
  rcases hEs.eq_or_lt with h2 | h2
  · rw [← h2]
    exact mul_nonneg zero_le_two hPs
  · have h3 := pow_le_pow_left₀ hEs hbound 2
    rw [mul_pow, Real.sq_sqrt hPs, Real.sq_sqrt (mul_nonneg zero_le_two hEs)] at h3
    refine le_of_mul_le_mul_right ?_ h2
    linarith only [h3]

/-- The capacity bound for cells with bounds: a `b`-Lipschitz voltage costs `M b²` in each cell. -/
theorem energy_le_ncard (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z))
    (hi : ∀ z, IsIrreducible (A z)) (hfin : B₂.Finite)
    (h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂)
    (h : IsEquilibrium A B₁ B₂ 𝔥) (ξ : Contact d n → ℝ)
    (h1 : ∀ x ∈ contactsOf n (latticeNbhd 1 B₁), ξ x = 1)
    (h0 : ∀ x ∉ innerContacts n B₂, ξ x = 0) {b M U c : ℝ} (hb : 0 ≤ b)
    (hξ : ∀ z ∈ B₂, HasLipBound (cellVolt ξ z) b) (hM : ∀ z ∈ B₂, HasCellBounds U c M (A z)) :
    ∑' z : B₂, cellE A z.1 𝔥 ≤ 2 * B₂.ncard * (M * b ^ 2) := by
  refine (energy_le_price hd hA hi hfin h12 h ξ (fun _ => 0) h1 h0
    (fun z _ => by simp [IsZeroTotal]) (fun x _ => by simp [glueSum])).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [tsum_cells hfin fun z => price (A z) (cellVolt ξ z) 0,
    Set.ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
  have hz' := hfin.mem_toFinset.1 hz
  exact (hM z hz').voltage _ b hb (hξ z hz')

/-- The energy of `𝔥` in the joined network of `𝖠ᵀ` is the sum over the cells of `B₂`. -/
theorem energySum_eq (hA : ∀ z, IsNetwork (A z)) (hfin : B₂.Finite)
    (h : IsEquilibrium A B₁ B₂ 𝔥) :
    (globalNet fun z => (A z)ᵀ).energySum 𝔥 = ENNReal.ofReal (∑' z : B₂, cellE A z.1 𝔥) := by
  have hz : ∀ z, (globalNet fun z => (A z)ᵀ).cellEnergy z 𝔥 = ENNReal.ofReal (cellE A z 𝔥) := by
    intro z
    rw [W3.cellEnergy_globalNet z (hA z).transpose]
    simp only [cellE, energy_transpose]
  rw [RateNetwork.energySum, tsum_cells hfin fun z => cellE A z 𝔥,
    ENNReal.ofReal_sum_of_nonneg (f := fun z => cellE A z 𝔥) fun z _ => (hA z).energy_nonneg _,
    tsum_congr hz]
  refine tsum_eq_sum fun z hz' => ?_
  rw [cellE, cellVolt_eq_zero h fun h' => hz' (hfin.mem_toFinset.2 h')]
  simp [energy, pairing_eq_dotProduct]

end IsEquilibrium

end HDHC.ExtF
