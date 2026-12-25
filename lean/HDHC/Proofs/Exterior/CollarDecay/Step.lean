module

public import HDHC.Proofs.Exterior.CollarDecay.Network
public import HDHC.Proofs.Exterior.CollarDecay.Box
public import HDHC.Proofs.Walk.PlateVoltage.Positions

/-!
# The two summations by parts over the cells

One step with a cutoff between two boxes of the collar, the twenty steps, and the bound of the
energy in the box `4` by the total charge of an equilibrium function.
-/

@[expose] public section

open MeasureTheory Matrix

namespace HDHC.ExtF.CollarDecay

variable {n b N k : ℕ} {S : Type} [MeasurableSpace S] (D : ThinData n S)

/-- The voltage on the terminals and nodes of the cell `z`. -/
def cellVal (w : Contact 4 n → ℝ) (wh : (Fin 4 → ℤ) → InnerNode 4 b N → ℝ) (z : Fin 4 → ℤ) :
    RefinedVertex 4 n b N → ℝ :=
  Sum.elim (cellVolt w z) (wh z)

/-- The data of the lemma on one sample: the networks of the cells and a voltage, zero on the low
nodes of the collar, that solves the equations in the box `6` except at those nodes. -/
structure IsCollar (y : Vec 4) (k : ℕ) (L : (Fin 4 → ℤ) → RefinedMap 4 n b N)
    (m : Contact 4 n → ℝ) (τ : ℝ) (w : Contact 4 n → ℝ)
    (wh : (Fin 4 → ℤ) → InnerNode 4 b N → ℝ) : Prop where
  frame : ∀ i j, vecDot (D.e i) (D.e j) = if i = j then 1 else 0
  one_le : 1 ≤ D.F.U
  large : 40 ≤ D.F.U ^ (9 / 20 : ℝ)
  isNetwork : ∀ z, IsNetwork (L z)
  time_nonneg : 0 ≤ τ
  mass_nonneg : ∀ c, 0 ≤ m c
  collar : ∀ z ∈ D.box 4 y, z ∉ D.box 3 y → ∀ i : InnerNode 4 b N, i.depth ≤ k → wh z i = 0
  nodes : ∀ z ∈ D.box 6 y, ∀ i : InnerNode 4 b N,
    (z ∈ D.box 4 y → z ∉ D.box 3 y → k < i.depth) → (L z *ᵥ cellVal w wh z) (Sum.inr i) = 0
  terminals : ∀ c ∈ innerContacts n (D.box 6 y),
    glueSum (fun z a => (L z *ᵥ cellVal w wh z) (Sum.inl a)) c + τ * m c * w c = 0

variable {D} {y : Vec 4} {L : (Fin 4 → ℤ) → RefinedMap 4 n b N} {m w : Contact 4 n → ℝ} {τ : ℝ}
  {wh : (Fin 4 → ℤ) → InnerNode 4 b N → ℝ} (H : IsCollar D y k L m τ w wh)
include H

theorem finite_box (j : ℝ) : (D.box j y).Finite := ExtF.ThinData.finite_box D H.frame j y

/-- The cells of `𝖡_j(y)`. -/
noncomputable def cells (j : ℝ) : Finset (Fin 4 → ℤ) := (finite_box H j).toFinset

theorem mem_cells {j : ℝ} {z : Fin 4 → ℤ} : z ∈ cells H j ↔ z ∈ D.box j y :=
  (finite_box H j).mem_toFinset

theorem box_sub {j j' : ℝ} (h : j ≤ j') : D.box j y ⊆ D.box j' y :=
  ExtF.ThinData.box_mono D (zero_le_one.trans H.one_le) h y

/-- At the terminals the equations give a sign: for a weight `η ≥ 0` that lives on the terminals
all of whose cells are in `B`. -/
theorem sum_terminal_nonpos (B : Finset (Fin 4 → ℤ)) (hB : ∀ z ∈ B, z ∈ D.box 6 y)
    (η : Contact 4 n → ℝ) (hη : ∀ c, 0 ≤ η c) (hsupp : ∀ z a, η (glue z a) ≠ 0 → z ∈ B) :
    ∑ z ∈ B, ∑ a, η (glue z a) * (w (glue z a) * (L z *ᵥ cellVal w wh z) (Sum.inl a)) ≤ 0 := by
  classical
  set F : Finset (Contact 4 n) :=
    (B.biUnion fun z => Finset.univ.image (glue z)).filter fun c => ∀ z a, glue z a = c → z ∈ B
    with hF
  have h := W3.sum_mul_glueSum (F := F) (B := B) (η := fun c => η c * w c) (fun x hx => ?_)
    (fun z a h => (Finset.mem_filter.1 h).2 z a rfl)
    (fun z a => (L z *ᵥ cellVal w wh z) (Sum.inl a))
  · simp only [mul_assoc] at h
    rw [← h]
    refine Finset.sum_nonpos fun c hc => ?_
    have h1 := H.terminals c fun z a h => hB z ((Finset.mem_filter.1 hc).2 z a h)
    rw [eq_neg_of_add_eq_zero_left h1]
    have h2 : 0 ≤ η c * (τ * m c * w c ^ 2) :=
      mul_nonneg (hη c) (mul_nonneg (mul_nonneg H.time_nonneg (H.mass_nonneg c)) (sq_nonneg _))
    linear_combination h2
  · by_contra hne
    have h0 : η x ≠ 0 := left_ne_zero_of_mul hne
    have h1 : ∀ z a, glue z a = x → z ∈ B := fun z a h => hsupp z a (by rwa [h])
    have h2 : glue x.1 (W3.posTerm x) = x := W3.glue_posTerm x
    refine hx (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨x.1, h1 _ _ h2, ?_⟩, h1⟩)
    exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, h2⟩

/-- At the nodes of the cells of the box `6` the product `ŵ L ŵ` vanishes. -/
theorem node_eq_zero {z : Fin 4 → ℤ} (hz : z ∈ D.box 6 y) (i : InnerNode 4 b N) :
    wh z i * (L z *ᵥ cellVal w wh z) (Sum.inr i) = 0 := by
  by_cases h : z ∈ D.box 4 y → z ∉ D.box 3 y → k < i.depth
  · rw [H.nodes z hz i h, mul_zero]
  · simp only [Classical.not_imp, not_lt] at h
    rw [H.collar z h.1 h.2.1 i h.2.2, zero_mul]

/-- One step: the energy in `𝖡_j` is small against that in `𝖡_{j+1/20}`. -/
theorem step {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ D.box 6 y, HasNodeBound k M (L z)) {j : ℝ}
    (hj : 3 ≤ j) (hj4 : j + 1 / 20 ≤ 4) :
    ∑ z ∈ cells H j, energy (L z) (cellVal w wh z) ≤
      10 / D.F.U ^ (9 / 20 : ℝ) * M *
        ∑ z ∈ cells H (j + 1 / 20), energy (L z) (cellVal w wh z) := by
  have hu : 40 ≤ D.F.U ^ (9 / 20 : ℝ) := H.large
  have hu0 : 0 < D.F.U ^ (9 / 20 : ℝ) := lt_of_lt_of_le (by norm_num) hu
  set lam : ℝ := 10 / D.F.U ^ (9 / 20 : ℝ) with hlam
  have hlam0 : 0 < lam := div_pos (by norm_num) hu0
  obtain ⟨ξ, h01, h1, h0, hlip⟩ := exists_boxCutoff D H.frame H.one_le
    (j := j + 1 / 80) (j' := j + 3 / 80) (by linarith only) y
  have hlip' : ∀ x x', |ξ x - ξ x'| ≤ lam * eucDist x x' := by
    intro x x'
    refine (hlip x x').trans_eq ?_
    rw [hlam]
    field_simp
    ring
  set B := cells H (j + 1 / 20) with hBdef
  have hB6 : ∀ z ∈ B, z ∈ D.box 6 y := fun z hz =>
    box_sub H (by linarith only [hj4]) ((mem_cells H).1 hz)
  have hsupp : ∀ z a, ξ (glue z a).point ≠ 0 → z ∈ B := fun z a h =>
    (mem_cells H).2 (ExtF.ThinData.mem_box_of_point D H.frame H.one_le
      (by linarith only [hu]) (h0 _ h))
  -- the product of the cutoff, the voltage and the current
  have hflux : ∑ z ∈ B, ∑ q : RefinedVertex 4 n b N,
      ξ (intVec z + q.point) * (cellVal w wh z q * (L z *ᵥ cellVal w wh z) q) ≤ 0 := by
    have h := sum_terminal_nonpos H B hB6 (fun c => ξ c.point) (fun c => (h01 _).1) hsupp
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z hz => ?_) h
    rw [Fintype.sum_sum_type]
    have h2 : ∀ i : InnerNode 4 b N, ξ (intVec z + (RefinedVertex.point (n := n) (Sum.inr i))) *
        (cellVal w wh z (Sum.inr i) * (L z *ᵥ cellVal w wh z) (Sum.inr i)) = 0 := fun i => by
      rw [show cellVal (n := n) w wh z (Sum.inr i) = wh z i from rfl,
        node_eq_zero H (hB6 z hz), mul_zero]
    rw [Finset.sum_eq_zero fun i _ => h2 i, add_zero]
    exact Finset.sum_congr rfl fun a _ => by rw [glue_point]; rfl
  -- cell by cell
  have hcell : ∀ z ∈ B, ξ (intVec z) * energy (L z) (cellVal w wh z) -
      lam * M * energy (L z) (cellVal w wh z) ≤
      ∑ q : RefinedVertex 4 n b N,
        ξ (intVec z + q.point) * (cellVal w wh z q * (L z *ᵥ cellVal w wh z) q) := by
    intro z hz
    set f := cellVal (n := n) w wh z with hf
    have hE : 0 ≤ energy (L z) f := (H.isNetwork z).energy_nonneg f
    have hsplit : ∑ q : RefinedVertex 4 n b N, ξ (intVec z + q.point) * (f q * (L z *ᵥ f) q) =
        ξ (intVec z) * energy (L z) f +
          pairing (L z) (fun q => (ξ (intVec z + q.point) - ξ (intVec z)) * f q) f := by
      rw [energy, pairing_eq_dotProduct, pairing_eq_dotProduct]
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    have hkey : |pairing (L z) (fun q => (ξ (intVec z + q.point) - ξ (intVec z)) * f q) f| ≤
        lam * M * energy (L z) f := by
      by_cases hzj : z ∈ D.box j y
      · have h2 : ∀ q : RefinedVertex 4 n b N, ξ (intVec z + q.point) - ξ (intVec z) = 0 := by
          intro q
          have hin : ∀ p : Vec 4, p ∈ closedCell 4 → ξ (intVec z + p) = 1 := fun p hp =>
            h1 _ (add_mem_realBox D H.one_le (by linarith only [hu])
              ((ExtF.ThinData.mem_box_iff D _ _ _).1 hzj) (abs_frame_cell_le D H.frame hp))
          have h3 := hin 0 (fun i => by simp)
          rw [add_zero] at h3
          rw [hin _ (vertex_point_mem q), h3, sub_self]
        simp only [h2, zero_mul]
        rw [pairing_eq_dotProduct, show (fun _ : RefinedVertex 4 n b N => (0 : ℝ)) = 0 from rfl,
          zero_dotProduct, abs_zero]
        exact mul_nonneg (mul_nonneg hlam0.le hM) hE
      have hz1 := (mem_cells H).1 hz
      have hz4 : z ∈ D.box 4 y := box_sub H hj4 hz1
      have hz3 : z ∉ D.box 3 y := fun h => hzj (box_sub H hj h)
      set ℓ : Vec 4 → ℝ := fun p => (ξ (intVec z + p) - ξ (intVec z)) / lam with hℓdef
      have hℓ : IsMultiplier ℓ := by
        constructor
        · intro p hp
          rw [hℓdef]
          dsimp only
          rw [abs_div, abs_of_pos hlam0, div_le_one hlam0]
          refine (hlip' _ _).trans (mul_le_of_le_one_right hlam0.le ?_)
          unfold eucDist
          rw [add_sub_cancel_left, Real.sqrt_le_one]
          calc vecNormSq p = ∑ i, p i * p i := rfl
            _ ≤ ∑ _i : Fin 4, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => by
              have h := abs_le.1 (hp i)
              nlinarith only [h.1, h.2]
            _ = 1 := by simp
        · intro p _ p' _
          rw [hℓdef]
          dsimp only
          rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hlam0, div_le_iff₀ hlam0,
            mul_comm]
          refine (hlip' _ _).trans_eq ?_
          unfold eucDist
          rw [add_sub_add_left_eq_sub]
      have hb := hbound z (hB6 z hz) f (fun i hi => H.collar z hz4 hz3 i hi) ℓ hℓ
      have h3 : (fun q : RefinedVertex 4 n b N => (ξ (intVec z + q.point) - ξ (intVec z)) * f q) =
          lam • fun q => ℓ q.point * f q := by
        funext q
        rw [Pi.smul_apply, smul_eq_mul, hℓdef]
        dsimp only
        field_simp
      rw [h3, pairing_eq_dotProduct, smul_dotProduct, ← pairing_eq_dotProduct, smul_eq_mul,
        abs_mul, abs_of_pos hlam0, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (abs_nonneg _)).trans hb) hlam0.le
    rw [hsplit]
    linarith only [(abs_le.1 hkey).1]
  have h2 := (Finset.sum_le_sum hcell).trans hflux
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  have h3 : ∑ z ∈ cells H j, energy (L z) (cellVal w wh z) ≤
      ∑ z ∈ B, ξ (intVec z) * energy (L z) (cellVal w wh z) := by
    have hsub : cells H j ⊆ B := fun z hz =>
      (mem_cells H).2 (box_sub H (by linarith only) ((mem_cells H).1 hz))
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun z _ _ => mul_nonneg (h01 _).1 ((H.isNetwork z).energy_nonneg _))
    have h4 : ξ (intVec z) = 1 := by
      have h := add_mem_realBox D H.one_le (j := j) (j' := j + 1 / 80)
        (by linarith only [hu]) (v := 0) ((ExtF.ThinData.mem_box_iff D _ _ _).1
          ((mem_cells H).1 hz)) (fun i => by simp [vecDot])
      rw [add_zero] at h
      exact h1 _ h
    rw [h4, one_mul]
  linarith only [h2, h3]

/-- Twenty steps lead from `𝖡₃` to `𝖡₄`. -/
theorem iterate {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ D.box 6 y, HasNodeBound k M (L z)) :
    ∑ z ∈ cells H 3, energy (L z) (cellVal w wh z) ≤
      (10 / D.F.U ^ (9 / 20 : ℝ) * M) ^ 20 *
        ∑ z ∈ cells H 4, energy (L z) (cellVal w wh z) := by
  have h : ∀ i : ℕ, i ≤ 20 → ∑ z ∈ cells H 3, energy (L z) (cellVal w wh z) ≤
      (10 / D.F.U ^ (9 / 20 : ℝ) * M) ^ i *
        ∑ z ∈ cells H (3 + i / 20), energy (L z) (cellVal w wh z) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hi' : (i : ℝ) + 1 ≤ 20 := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      refine (ih (Nat.le_of_succ_le hi)).trans ?_
      have h1 := step H hM hbound (j := 3 + i / 20) (by linarith only [h0])
        (by linarith only [hi'])
      have h2 : (3 : ℝ) + (i + 1 : ℕ) / 20 = 3 + i / 20 + 1 / 20 := by
        push_cast
        ring
      rw [h2, pow_succ, mul_assoc ((10 / D.F.U ^ (9 / 20 : ℝ) * M) ^ i)]
      refine mul_le_mul_of_nonneg_left h1 (pow_nonneg (mul_nonneg (div_nonneg (by norm_num) ?_)
        hM) _)
      exact Real.rpow_nonneg (zero_le_one.trans H.one_le) _
  have h20 := h 20 le_rfl
  rwa [show (3 : ℝ) + ((20 : ℕ) : ℝ) / 20 = 4 by norm_num] at h20

/-- The energy in `𝖡₄` is at most half the total charge of an equilibrium function of `𝖠ᵀ` for the
plates `𝖡₄`, `𝖡₅`. -/
theorem energy_le_charge {A : (Fin 4 → ℤ) → CellMap 4 n} (hA : ∀ z, IsNetwork (A z))
    (helim : ∀ z, CellA.Elimination.elim (L z) = A z) (hw : ∀ c, |w c| ≤ 1)
    {h : Contact 4 n → ℝ} (heq : IsEquilibrium A (D.box 4 y) (D.box 5 y) h)
    (h01 : ∀ c, 0 ≤ h c ∧ h c ≤ 1) {total : ℝ} (hsum : HasSum (outerCharge A h) total) :
    ∑ z ∈ cells H 4, energy (L z) (cellVal w wh z) ≤ total / 2 := by
  classical
  have hu : 40 ≤ D.F.U ^ (9 / 20 : ℝ) := H.large
  have hne : Nonempty (Terminal 4 n) := ⟨⟨0, true, fun _ => ⟨0, by positivity⟩⟩⟩
  have hone : ∀ z ∈ D.box 4 y, cellVolt h z = fun _ => 1 := fun z hz => by
    funext a
    exact heq.one _ ⟨z, ⟨z, hz, fun i => by simp⟩, a, rfl⟩
  -- the extension of the equilibrium function to the nodes
  have hext : ∀ z, ∃ g : RefinedVertex 4 n b N → ℝ, IsNodeExtension (L z)ᵀ (cellVolt h z) g ∧
      (∀ q, 0 ≤ g q ∧ g q ≤ 1) ∧ (z ∈ D.box 4 y → g = fun _ => 1) := by
    intro z
    by_cases hz : z ∈ D.box 4 y
    · refine ⟨fun _ => 1, ⟨fun a => by rw [hone z hz], fun i => ?_⟩,
        fun _ => ⟨zero_le_one, le_rfl⟩, fun _ => rfl⟩
      simpa using (H.isNetwork z).transpose.row_sum (Sum.inr i)
    · obtain ⟨g, hg, hb⟩ := CellA.Elimination.exists_extension_bounded (H.isNetwork z).transpose
        (cellVolt h z)
      exact ⟨g, hg, hb 0 1 fun a => h01 _, fun h => absurd h hz⟩
  choose g hg hg01 hg1 using hext
  set B5 := cells H 5 with hB5
  have hB56 : ∀ z ∈ B5, z ∈ D.box 6 y := fun z hz =>
    box_sub H (by norm_num) ((mem_cells H).1 hz)
  -- the current of the equilibrium function at the terminals
  set f : (Fin 4 → ℤ) → Terminal 4 n → ℝ := fun z => (A z)ᵀ *ᵥ cellVolt h z with hfdef
  have hcur : ∀ z a, ((L z)ᵀ *ᵥ g z) (Sum.inl a) = f z a := fun z a => by
    rw [CellA.Elimination.mulVec_inl_of_extension (H.isNetwork z).transpose (hg z),
      CellA.Elimination.elim_transpose (H.isNetwork z), helim]
  have hid : ∀ z ∈ B5, ∑ q, g z q * density (L z) (cellVal w wh z) q =
      ∑ a, h (glue z a) * (w (glue z a) * (L z *ᵥ cellVal w wh z) (Sum.inl a)) -
        1 / 2 * ∑ a, w (glue z a) ^ 2 * f z a := by
    intro z hz
    have h1 : ∀ q, g z q * density (L z) (cellVal w wh z) q =
        g z q * (cellVal w wh z q * (L z *ᵥ cellVal w wh z) q) -
          1 / 2 * (g z q * (L z *ᵥ fun r => cellVal w wh z r ^ 2) q) := fun q => by
      rw [mul_mulVec_eq (H.isNetwork z)]
      ring
    rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_mul_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h2 : ∀ i : InnerNode 4 b N, g z (Sum.inr i) * (cellVal (n := n) w wh z (Sum.inr i) *
        (L z *ᵥ cellVal w wh z) (Sum.inr i)) = 0 := fun i => by
      rw [show cellVal (n := n) w wh z (Sum.inr i) = wh z i from rfl,
        node_eq_zero H (hB56 z hz), mul_zero]
    have h3 : ∀ i : InnerNode 4 b N,
        ((L z)ᵀ *ᵥ g z) (Sum.inr i) * cellVal (n := n) w wh z (Sum.inr i) ^ 2 = 0 := fun i => by
      have h := (hg z).eq_zero i
      simp only [smul_eq_mul] at h
      rw [show ((L z)ᵀ *ᵥ g z) (Sum.inr i) = 0 from h, zero_mul]
    rw [Finset.sum_eq_zero fun i _ => h2 i, Finset.sum_eq_zero fun i _ => h3 i, add_zero, add_zero]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [(hg z).eq_terminal]; rfl
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hcur, mul_comm]
      rfl
  -- first sum
  have hfirst : ∑ z ∈ B5, ∑ a, h (glue z a) *
      (w (glue z a) * (L z *ᵥ cellVal w wh z) (Sum.inl a)) ≤ 0 := by
    refine sum_terminal_nonpos H B5 hB56 h (fun c => (h01 c).1) fun z a hne => ?_
    refine (mem_cells H).2 ?_
    by_contra hz
    exact hne (heq.zero _ fun hin => hz (hin z a rfl))
  -- second sum
  have hsecond : -total ≤ ∑ z ∈ B5, ∑ a, w (glue z a) ^ 2 * f z a := by
    set F : Finset (Contact 4 n) := B5.biUnion fun z => Finset.univ.image (glue z) with hF
    have hmemF : ∀ z ∈ B5, ∀ a, glue z a ∈ F := fun z hz a =>
      Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    have h56 : contactsOf n (latticeNbhd 0 (D.box 5 y)) ⊆ innerContacts n (D.box 6 y) :=
      ExtF.ThinData.contactsOf_subset_innerContacts D H.frame H.one_le
        (by push_cast; linarith only [hu]) y
    have h1 := W3.sum_mul_glueSum (F := F) (B := cells H 6)
      (η := fun c => if c ∈ F then w c ^ 2 else 0) (fun x hx => ite_eq_right hx) (fun z a hza => by
        obtain ⟨z', hz', ha⟩ := Finset.mem_biUnion.1 hza
        obtain ⟨a', -, ha'⟩ := Finset.mem_image.1 ha
        have h2 : glue z a ∈ contactsOf n (latticeNbhd 0 (D.box 5 y)) :=
          ⟨z', ⟨z', (mem_cells H).1 hz', fun i => by simp⟩, a', ha'⟩
        exact (mem_cells H).2 (h56 h2 z a rfl)) f
    have h2 : ∑ z ∈ cells H 6, ∑ a, (if glue z a ∈ F then w (glue z a) ^ 2 else 0) * f z a =
        ∑ z ∈ B5, ∑ a, w (glue z a) ^ 2 * f z a := by
      have hsub : B5 ⊆ cells H 6 := fun z hz => (mem_cells H).2 (hB56 z hz)
      refine (Finset.sum_subset hsub fun z _ hz => ?_).symm.trans
        (Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun a _ => by
          rw [ite_eq_left (hmemF z hz a)])
      have h0 : cellVolt h z = 0 := by
        funext a
        exact heq.zero _ fun hin => hz ((mem_cells H).2 (hin z a rfl))
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hfdef]
      dsimp only
      rw [h0, mulVec_zero, Pi.zero_apply, mul_zero]
    rw [← h2, ← h1]
    have h3 : ∑ c ∈ F, outerCharge A h c ≤ total :=
      sum_le_hasSum F (fun c _ => le_max_left _ _) hsum
    refine (neg_le_neg h3).trans ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [ite_eq_left hc, ← W3.op_globalNet fun z => (hA z).transpose]
    have h4 : w c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hw c)
    have h5 : -(globalNet fun z => (A z)ᵀ).op h c ≤ outerCharge A h c := le_max_right _ _
    have h6 : 0 ≤ outerCharge A h c := le_max_left _ _
    have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (w c))
    have h8 := mul_le_of_le_one_left h6 h4
    linarith only [h7, h8]
  have h45 : cells H 4 ⊆ B5 := fun z hz =>
    (mem_cells H).2 (box_sub H (by norm_num) ((mem_cells H).1 hz))
  have hmain : ∑ z ∈ cells H 4, energy (L z) (cellVal w wh z) ≤
      ∑ z ∈ B5, ∑ q, g z q * density (L z) (cellVal w wh z) q := by
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) (Finset.sum_le_sum_of_subset_of_nonneg h45
      fun z _ _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg (hg01 z q).1 (density_nonneg (H.isNetwork z) _ q))
    rw [← sum_density (H.isNetwork z), hg1 z ((mem_cells H).1 hz)]
    simp only [one_mul, le_refl]
  rw [Finset.sum_congr rfl hid, Finset.sum_sub_distrib, ← Finset.mul_sum] at hmain
  linarith only [hmain, hfirst, hsecond]

end HDHC.ExtF.CollarDecay
