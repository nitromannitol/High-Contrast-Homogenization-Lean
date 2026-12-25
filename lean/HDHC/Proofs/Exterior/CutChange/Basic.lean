module

public import HDHC.Proofs.Walk.Closing
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field
public import HDHC.Proofs.ThreeStart.AdjointFar.Paths
public import HDHC.Proofs.Walk.FluxVariance.Basic
public import HDHC.Proofs.Walk.WalkResolvent.FirstStep
public import HDHC.Defs.Exterior.ThinSetting
public import HDHC.Proofs.Walk.ChangeEstimate.Flux

/-!
# The change estimate across the cut: one sample

Helpers for `CutChange.Stmt`. The data of one sample are collected in `Frame`: the cell maps, masses
and weights before and after the cut, the datum, the observation and the transfer bounds. This file
has what the three estimates share: the equations of the two resolvents, the pairing of two
equations, and the inequality which turns a bound by roots of local energies into a bound by the sum
of the local quantities.
-/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtG

variable {d n : ℕ}

theorem speedMass_transpose {k : ℕ} {c : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m : Contact d n → ℝ} (h : IsSpeedMass c k A H m) :
    IsSpeedMass c k (fun z => (A z)ᵀ) H m where
  area_le := h.area_le
  mass_le := h.mass_le
  plates := h.plates_transpose
  plates_transpose := by
    simp only [transpose_transpose]
    exact h.plates

/-- The resolvent of a finitely supported datum has all moments, is bounded and solves the massive
equation over the cells. -/
theorem resolvent_facts (hd : 1 ≤ d) {k : ℕ} {U κ c₁ t : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} {m f₀ : Contact d n → ℝ} (ht : 1 ≤ t) (f : IsNetworkField U c₁ κ A H)
    (s : IsSpeedMass c₁ k A H m) (hf₀ : f₀.support.Finite) :
    let u := (fieldWalk κ A m t).resolvent f₀
    Change.IsRapid m u ∧
      (∀ x, glueSum (fun z => A z *ᵥ cellVolt u z) x + t⁻¹ * m x * u x = t⁻¹ * m x * f₀ x) ∧
      ∃ M, ∀ x, |u x| ≤ M := by
  intro u
  refine ⟨?_, Change.datum_facts GlobalNetwork.proof AdjointSolution.proof hd ht f s hf₀⟩
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht
  have hm : ∀ x, m x ≠ 0 := fun x =>
    ((contactArea_pos d n).trans_le (s.area_le x)).ne'
  have hg : (fun x => t⁻¹ * m x * f₀ x).support.Finite :=
    hf₀.subset (Function.support_mul_subset_right _ _)
  obtain ⟨h, -⟩ := Change.adjoint_facts GlobalNetwork.proof AdjointSolution.proof
    AdjointObservation.proof hd ht f.transpose (speedMass_transpose s) hg
  have e : (fun x => t * (fieldWalk κ (fun z => ((A z)ᵀ)ᵀ) m t).resolvent
      (fun y => t⁻¹ * m y * f₀ y / m y) x) = u := by
    funext x
    have h1 : (fun y => t⁻¹ * m y * f₀ y / m y) = fun y => t⁻¹ * f₀ y := by
      funext y
      field_simp [hm y]
    simp only [transpose_transpose]
    rw [h1]
    change t * (fieldWalk κ A m t).expect x (fun l => t⁻¹ * f₀ (WalkPath.endpoint x l)) = _
    rw [WalkW2.expect_const_mul, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
    rfl
  rwa [e] at h

theorem rapid_sub {m u v : Contact d n → ℝ} (hm : ∀ x, 0 ≤ m x) (hu : Change.IsRapid m u)
    (hv : Change.IsRapid m v) : Change.IsRapid m fun x => u x - v x := by
  intro q
  have hw : ∀ x : Contact d n, 0 ≤ m x * Change.rho x.1 ^ q := fun x =>
    mul_nonneg (hm x) (pow_nonneg (Change.rho_pos _).le _)
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hw x) (abs_nonneg _))
    (fun x => ?_) ((hu q).add (hv q))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (hw x)

/-- Two equations paired: `Σ_x w (Σ_C 𝖠_C v) = Σ_C ⟨𝖠_C v, w⟩ = Σ_x v (Σ_C 𝖠_C^T w)`. -/
theorem tsum_pair {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) {κ : ℝ}
    (hr : ∀ z a, A z a a ≤ κ * contactArea d n) {m v w : Contact d n → ℝ}
    (hm : ∀ x, contactArea d n ≤ m x) (hv : Change.IsLinGrowth v) (hw : Change.IsRapid m w) :
    Summable (fun z => (A z *ᵥ cellVolt v z) ⬝ᵥ cellVolt w z) ∧
      Summable (fun x => w x * glueSum (fun z => A z *ᵥ cellVolt v z) x) ∧
      Summable (fun x => v x * glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) x) ∧
      ∑' x, w x * glueSum (fun z => A z *ᵥ cellVolt v z) x =
        ∑' z, (A z *ᵥ cellVolt v z) ⬝ᵥ cellVolt w z ∧
      ∑' x, v x * glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) x =
        ∑' z, (A z *ᵥ cellVolt v z) ⬝ᵥ cellVolt w z := by
  obtain ⟨s1, s2⟩ := Change.summable_cellMap hA hr hm hw hv
  obtain ⟨a1, a2, a3⟩ := Change.tsum_mul_glueSum (fun z => A z *ᵥ cellVolt v z) w s1
  obtain ⟨_, b2, b3⟩ := Change.tsum_mul_glueSum (fun z => (A z)ᵀ *ᵥ cellVolt w z) v s2
  refine ⟨a1, a2, b2, a3, b3.trans (tsum_congr fun z => ?_)⟩
  rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]

/-- If `X = Σ T`, each `|T_z|` is at most the root of `G_z` times the sum of `β` over the box of
`z`, and `Σ β ≤ X`, then `X` is at most the number of cells of a box times `Σ G`. -/
theorem le_of_overlap (ρ : ℕ) {X : ℝ} {T β G : (Fin d → ℤ) → ℝ} (hT : Summable T)
    (hX : X = ∑' z, T z) (hβ : ∀ z, 0 ≤ β z) (sβ : Summable β) (hβX : ∑' z, β z ≤ X)
    (hG : ∀ z, 0 ≤ G z) (h : ∀ z, |T z| ≤ √(G z * ∑ z' ∈ latticeBox ρ z, β z')) :
    ENNReal.ofReal X ≤ ((2 * ρ + 1) ^ d : ℕ) * ∑' z, ENNReal.ofReal (G z) := by
  set V : ℕ := (2 * ρ + 1) ^ d with hV
  have hV0 : (0 : ℝ) < V := by rw [hV]; positivity
  set α := fun z => ∑ z' ∈ latticeBox ρ z, β z' with hα
  have hα0 : ∀ z, 0 ≤ α z := fun z => Finset.sum_nonneg fun _ _ => hβ _
  have hcell : ∀ z, |T z| ≤ V * G z / 2 + α z / (2 * V) := by
    intro z
    have e : G z * α z = (V * G z) * (α z / V) := by field_simp
    have h1 : √(G z * α z) ≤ (V * G z + α z / V) / 2 := by
      have ha : 0 ≤ V * G z := mul_nonneg hV0.le (hG z)
      have hb : 0 ≤ α z / V := div_nonneg (hα0 z) hV0.le
      rw [e]
      refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg (V * G z - α z / V)]
    refine (h z).trans (h1.trans_eq ?_)
    field_simp
  have hsum : ∑' z, ENNReal.ofReal (α z) ≤ (V : ℝ≥0∞) * ENNReal.ofReal X := by
    have e : ∀ z, ENNReal.ofReal (α z) = ∑ z' ∈ latticeBox ρ z, ENNReal.ofReal (β z') :=
      fun z => ENNReal.ofReal_sum_of_nonneg fun _ _ => hβ _
    simp only [e]
    refine (T4.tsum_sum_latticeBox_le ρ _).trans (mul_le_mul' (le_of_eq ?_) ?_)
    · rw [W8.card_latticeBox]
    · rw [← ENNReal.ofReal_tsum_of_nonneg hβ sβ]
      exact ENNReal.ofReal_le_ofReal hβX
  have h1 : ENNReal.ofReal X ≤ ∑' z, ENNReal.ofReal |T z| := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => abs_nonneg _) hT.abs, hX]
    exact ENNReal.ofReal_le_ofReal (hT.tsum_le_tsum (fun z => le_abs_self _) hT.abs)
  set S := ∑' z, ENNReal.ofReal (G z) with hS
  have h2 : ∑' z, ENNReal.ofReal |T z| ≤
      (V : ℝ≥0∞) * S / 2 + ENNReal.ofReal X / 2 := by
    have e : ∀ z, ENNReal.ofReal |T z| ≤
        (V : ℝ≥0∞) * ENNReal.ofReal (G z) / 2 + ENNReal.ofReal (α z) / (2 * V) := by
      intro z
      refine (ENNReal.ofReal_le_ofReal (hcell z)).trans (ENNReal.ofReal_add_le.trans_eq ?_)
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_mul hV0.le,
        ENNReal.ofReal_div_of_pos (mul_pos two_pos hV0), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    refine (ENNReal.tsum_le_tsum e).trans ?_
    rw [ENNReal.tsum_add]
    refine add_le_add (le_of_eq ?_) ?_
    · simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    · simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      refine (mul_le_mul_left hsum _).trans_eq ?_
      have hVne : (V : ℝ≥0∞) ≠ 0 := by
        have : V ≠ 0 := by rw [hV]; positivity
        exact_mod_cast this
      rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
      calc (V : ℝ≥0∞) * ENNReal.ofReal X * ((2 : ℝ≥0∞)⁻¹ * (V : ℝ≥0∞)⁻¹)
          = ((V : ℝ≥0∞) * (V : ℝ≥0∞)⁻¹) * (ENNReal.ofReal X * 2⁻¹) := by ring
        _ = ENNReal.ofReal X * 2⁻¹ := by
          rw [ENNReal.mul_inv_cancel hVne (ENNReal.natCast_ne_top V), one_mul]
  have h3 := h1.trans h2
  have h4 : ENNReal.ofReal X / 2 + ENNReal.ofReal X / 2 ≤
      (V : ℝ≥0∞) * S / 2 + ENNReal.ofReal X / 2 := by rwa [ENNReal.add_halves]
  have h5 := (ENNReal.add_le_add_iff_right
    (ENNReal.div_ne_top ENNReal.ofReal_ne_top two_ne_zero)).1 h4
  have h6 := mul_le_mul_left h5 2
  rwa [ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at h6

/-- The energies of `w - l_{C_z}` on the cells near `z`, from the costs. -/
theorem sum_cellE_shift_le {U κ c₁ g : ℝ} {A : (Fin d → ℤ) → CellMap d n}
    {H : (Fin d → ℤ) → ℝ} (f : IsNetworkField U c₁ κ A H) (hc₁ : 1 ≤ c₁) (hg : 1 ≤ g) {ρ : ℕ}
    {z : Fin d → ℤ} (hH : ∀ z' ∈ latticeBox ρ z, H z' ≤ g) (w : Contact d n → ℝ)
    (a : (Fin d → ℤ) → Vec d) (cost : (Fin d → ℤ) → ℝ) (cost0 : ∀ y, 0 ≤ cost y)
    (hcost : ∀ y, energy (A y) (cellVolt w y - cellFlatVolt (a y)) ≤ cost y)
    (hadj : ∀ y (i : Fin d) (e : Bool),
      vecNormSq (a y - a (y + Pi.single i (if e then 1 else -1))) ≤ cost y) :
    ∑ z' ∈ latticeBox ρ z, cellE A z' (fun x => w x - vecDot (a z) (x.point - intVec z)) ≤
      ((2 * ρ + 1) ^ d : ℕ) * (2 + 2 * (d : ℝ) ^ 3 * ρ ^ 2 * c₁) * g ^ c₁ *
        ∑ z' ∈ latticeBox ρ z, cost z' := by
  set D := ∑ z' ∈ latticeBox ρ z, cost z' with hD
  set N := g ^ c₁ with hN
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun z' _ => cost0 z'
  have hN1 : 1 ≤ N := Real.one_le_rpow hg (by linarith)
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hone : ∀ z' ∈ latticeBox ρ z,
      cellE A z' (fun x => w x - vecDot (a z) (x.point - intVec z)) ≤
        (2 + 2 * (d : ℝ) ^ 3 * ρ ^ 2 * c₁) * N * D := by
    intro z' hz'
    have hA := (f.regular z').isNetwork
    have e1 : cellVolt (fun x => w x - vecDot (a z) (x.point - intVec z)) z' = fun b =>
        ((cellVolt w z' - cellFlatVolt (a z') : Terminal d n → ℝ) +
          (cellFlatVolt (a z' - a z) : Terminal d n → ℝ)) b -
          vecDot (a z) (intVec z' - intVec z) := by
      funext b
      simp only [cellVolt, cellFlatVolt, glue_point, vecDot, Pi.add_apply, Pi.sub_apply,
        mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [cellE, e1, Transfer.energy_sub_const hA]
    refine (Change.energy_add_le hA _ _).trans ?_
    have h1' : cost z' ≤ D := Finset.single_le_sum (fun y _ => cost0 y) hz'
    have h2 : vecNormSq (a z' - a z) ≤ (d : ℝ) ^ 3 * (ρ : ℝ) ^ 2 * D :=
      Change.vecNormSq_sub_le_of_adjacent hz' a hD0 fun y hy i e =>
        (hadj y i e).trans (Finset.single_le_sum (fun y _ => cost0 y) hy)
    have h3 : energy (A z') (cellFlatVolt (a z' - a z) : Terminal d n → ℝ) ≤
        c₁ * N * vecNormSq (a z' - a z) := by
      have r := f.regular z'
      refine (Change.energy_le_price r.isNetwork r.isIrreducible _).trans ?_
      have h4 := r.bounds.voltage _ _ (Real.sqrt_nonneg _)
        (Change.hasLipBound_cellFlatVolt (n := n) (a z' - a z))
      rw [Real.sq_sqrt (Change.vecNormSq_nonneg' _)] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith))
        (Change.vecNormSq_nonneg' _))
      exact Real.rpow_le_rpow (zero_le_one.trans (f.one_le_H z')) (hH z' hz') (by linarith)
    have h5 : c₁ * N * vecNormSq (a z' - a z) ≤
        c₁ * N * ((d : ℝ) ^ 3 * (ρ : ℝ) ^ 2 * D) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hN0)
    have h6 : D ≤ N * D := le_mul_of_one_le_left hD0 hN1
    have h7 : (2 + 2 * (d : ℝ) ^ 3 * ρ ^ 2 * c₁) * N * D =
        2 * (N * D) + 2 * (c₁ * N * ((d : ℝ) ^ 3 * (ρ : ℝ) ^ 2 * D)) := by ring
    rw [h7]
    linarith [hcost z']
  refine (Finset.sum_le_sum hone).trans_eq ?_
  rw [Finset.sum_const, W8.card_latticeBox, nsmul_eq_mul]
  ring

/-! ## The data of one sample -/

/-- The objects of one sample before and after the cut (the second ones are primed), with the bounds
used in the estimates. `C` bounds all constants, `h z` all weights near `z`, `O` is the set of the
changed masses and `M` the set outside of which nothing changes. -/
structure Frame (d n : ℕ) (C : ℝ) (ρ : ℕ) where
  U : ℝ
  t : ℝ
  ht : 1 ≤ t
  c₁ : ℝ
  c₂ : ℝ
  hc₁ : 1 ≤ c₁
  hc₁C : c₁ ≤ C
  hc₂ : 1 ≤ c₂
  hc₂C : c₂ ≤ C
  κ₁ : ℝ
  κ₂ : ℝ
  k₁ : ℕ
  k₂ : ℕ
  hk₁ : k₁ ≤ ρ
  hk₂ : k₂ ≤ ρ
  h2ρ : 2 ≤ ρ
  A : (Fin d → ℤ) → CellMap d n
  A' : (Fin d → ℤ) → CellMap d n
  H : (Fin d → ℤ) → ℝ
  H' : (Fin d → ℤ) → ℝ
  h : (Fin d → ℤ) → ℝ
  m : Contact d n → ℝ
  m' : Contact d n → ℝ
  net : IsNetworkField U c₁ κ₁ A H
  speed : IsSpeedMass c₁ k₁ A H m
  net' : IsNetworkField U c₂ κ₂ A' H'
  speed' : IsSpeedMass c₂ k₂ A' H' m'
  one_le_h : ∀ z, 1 ≤ h z
  H_le : ∀ z, ∀ z' ∈ latticeBox ρ z, H z' ≤ h z
  H'_le : ∀ z, ∀ z' ∈ latticeBox ρ z, H' z' ≤ h z
  grow : ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m ≤ b * (1 + (latticeSize z : ℝ)) ^ q
  grow' : ∃ (q : ℕ) (b : ℝ), ∀ z, faceSum z m' ≤ b * (1 + (latticeSize z : ℝ)) ^ q
  O : Set (Fin d → ℤ)
  M : Set (Fin d → ℤ)
  m_eq : ∀ z ∉ O, ∀ q, m' (z, q) = m (z, q)
  off_M : ∀ z ∉ M, z ∉ O ∧ z ∉ latticeNbhd 1 O ∧ A' z = A z
  f₀ : Contact d n → ℝ
  hf₀ : f₀.support.Finite
  s : (Fin d → ℤ) → ℝ
  s_nonneg : ∀ z, 0 ≤ s z
  abs_f₀ : ∀ z q, |f₀ (z, q)| ≤ s z
  a : (Fin d → ℤ) → Vec d
  c : (Fin d → ℤ) → Vec d
  Bs : Set (Fin d → ℤ)
  hBs : Bs.Finite
  ac_zero : ∀ z ∉ Bs, a z = 0 ∧ c z = 0
  cut : ∀ (y b : Contact d n → ℝ) (z : Fin d → ℤ),
    |transferCell O A' A z y b| ≤ C * h z ^ C * U ^ (1 / 4 : ℝ) *
        √((∑ z' ∈ latticeBox ρ z, cellE A z' y) * ∑ z' ∈ latticeBox ρ z, cellE A' z' b) ∧
    |transferCell O (fun i => (A' i)ᵀ) (fun i => (A i)ᵀ) z y b| ≤ C * h z ^ C * U ^ (1 / 4 : ℝ) *
        √((∑ z' ∈ latticeBox ρ z, cellE A z' y) * ∑ z' ∈ latticeBox ρ z, cellE A' z' b) ∧
    cellE A' z (transfer O y) ≤ C * h z ^ C * √U * ∑ z' ∈ latticeBox ρ z, cellE A z' y ∧
    |transferMass O m' m z y b| ≤ C * h z ^ C *
        √((∑ z' ∈ latticeBox ρ z, faceSum z' fun i => m i * y i ^ 2) *
          ∑ z' ∈ latticeBox ρ z, faceSum z' fun i => m' i * b i ^ 2) ∧
    faceSum z (fun i => m' i * transfer O y i ^ 2) ≤
        C * h z ^ C * ∑ z' ∈ latticeBox ρ z, faceSum z' (fun i => m i * y i ^ 2) ∧
    (z ∉ M → transferCell O A' A z y b = 0 ∧
      transferCell O (fun i => (A' i)ᵀ) (fun i => (A i)ᵀ) z y b = 0 ∧
      transferMass O m' m z y b = 0)
  gap : ∀ (b : Contact d n → ℝ) (z : Fin d → ℤ),
    ∑ q : FacePlace d n, contactArea d n * |transfer O b (z, q) - b (z, q)| ≤
      C * h z ^ C * U ^ (1 / 4 : ℝ) * √(∑ z' ∈ latticeBox ρ z, cellE A' z' b)

namespace Frame

variable {C : ℝ} {ρ : ℕ} (F : Frame d n C ρ)

/-- `u`. -/
noncomputable def u : Contact d n → ℝ := (fieldWalk F.κ₁ F.A F.m F.t).resolvent F.f₀

/-- `u'`. -/
noncomputable def u' : Contact d n → ℝ := (fieldWalk F.κ₂ F.A' F.m' F.t).resolvent F.f₀

/-- `e_z`. -/
noncomputable def e (z : Fin d → ℤ) : ℝ := datumEnergy F.t F.A F.m F.u F.f₀ F.s z

/-- `e'_z`. -/
noncomputable def e' (z : Fin d → ℤ) : ℝ := datumEnergy F.t F.A' F.m' F.u' F.f₀ F.s z

/-- The energy of a difference `b` on one cell, with its mass. -/
noncomputable def beta (b : Contact d n → ℝ) (z : Fin d → ℤ) : ℝ :=
  cellE F.A' z b + F.t⁻¹ * faceSum z fun x => F.m' x * b x ^ 2

theorem t_pos : 0 < F.t := zero_lt_one.trans_le F.ht

theorem inv_t_nonneg : 0 ≤ F.t⁻¹ := inv_nonneg.2 F.t_pos.le

theorem one_le_C (F : Frame d n C ρ) : 1 ≤ C := F.hc₁.trans F.hc₁C

theorem one_le_U : 1 ≤ F.U := F.net.one_le_U

theorem one_le_sqrt_U : 1 ≤ √F.U := Real.one_le_sqrt.2 F.one_le_U

theorem isNet (z : Fin d → ℤ) : IsNetwork (F.A z) := (F.net.regular z).isNetwork

theorem isNet' (z : Fin d → ℤ) : IsNetwork (F.A' z) := (F.net'.regular z).isNetwork

theorem m_nonneg (x : Contact d n) : 0 ≤ F.m x :=
  (contactArea_pos d n).le.trans (F.speed.area_le x)

theorem m'_nonneg (x : Contact d n) : 0 ≤ F.m' x :=
  (contactArea_pos d n).le.trans (F.speed'.area_le x)

theorem mass_nonneg (v : Contact d n → ℝ) (z : Fin d → ℤ) :
    0 ≤ faceSum z fun x => F.m x * v x ^ 2 :=
  Change.faceSum_mul_sq_nonneg F.m_nonneg v z

theorem mass'_nonneg (v : Contact d n → ℝ) (z : Fin d → ℤ) :
    0 ≤ faceSum z fun x => F.m' x * v x ^ 2 :=
  Change.faceSum_mul_sq_nonneg F.m'_nonneg v z

theorem cellE_nonneg (v : Contact d n → ℝ) (z : Fin d → ℤ) : 0 ≤ cellE F.A z v :=
  (F.isNet z).energy_nonneg _

theorem cellE'_nonneg (v : Contact d n → ℝ) (z : Fin d → ℤ) : 0 ≤ cellE F.A' z v :=
  (F.isNet' z).energy_nonneg _

theorem beta_nonneg (b : Contact d n → ℝ) (z : Fin d → ℤ) : 0 ≤ F.beta b z :=
  add_nonneg (F.cellE'_nonneg b z) (mul_nonneg F.inv_t_nonneg (F.mass'_nonneg b z))

/-- `e_z` splits into its parts. -/
theorem e_eq (z : Fin d → ℤ) : F.e z = cellE F.A z F.u + F.t⁻¹ * F.s z ^ 2 +
    F.t⁻¹ * faceSum z (fun x => F.m x * F.u x ^ 2) +
    F.t⁻¹ * faceSum z (fun x => F.m x * F.f₀ x ^ 2) := by
  have h : faceSum z (fun x => F.m x * (F.u x ^ 2 + F.f₀ x ^ 2)) =
      faceSum z (fun x => F.m x * F.u x ^ 2) + faceSum z fun x => F.m x * F.f₀ x ^ 2 := by
    simp only [faceSum, mul_add, Finset.sum_add_distrib]
  rw [e, datumEnergy, h]; ring

theorem parts_le_e (z : Fin d → ℤ) : cellE F.A z F.u ≤ F.e z ∧
    F.t⁻¹ * F.s z ^ 2 ≤ F.e z ∧ F.t⁻¹ * faceSum z (fun x => F.m x * F.u x ^ 2) ≤ F.e z := by
  have h1 := F.cellE_nonneg F.u z
  have h2 := mul_nonneg F.inv_t_nonneg (sq_nonneg (F.s z))
  have h3 := mul_nonneg F.inv_t_nonneg (F.mass_nonneg F.u z)
  have h4 := mul_nonneg F.inv_t_nonneg (F.mass_nonneg F.f₀ z)
  rw [F.e_eq z]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem e_nonneg (z : Fin d → ℤ) : 0 ≤ F.e z := (F.cellE_nonneg F.u z).trans (F.parts_le_e z).1

/-- The mass of a cell after the cut is bounded by the weights. -/
theorem faceSum_m'_le (z : Fin d → ℤ) : faceSum z F.m' ≤ C * F.h z ^ C := by
  have h := F.speed'.mass_le z (F.h z) fun z' hz' =>
    F.H'_le z z' (Interp.latticeBox_mono F.hk₂ z hz')
  exact h.trans (mul_le_mul F.hc₂C (Real.rpow_le_rpow_of_exponent_le (F.one_le_h z) F.hc₂C)
    (Real.rpow_nonneg (zero_le_one.trans (F.one_le_h z)) _) (zero_le_one.trans F.one_le_C))

theorem faceSum_m_le (z : Fin d → ℤ) : faceSum z F.m ≤ C * F.h z ^ C := by
  have h := F.speed.mass_le z (F.h z) fun z' hz' =>
    F.H_le z z' (Interp.latticeBox_mono F.hk₁ z hz')
  exact h.trans (mul_le_mul F.hc₁C (Real.rpow_le_rpow_of_exponent_le (F.one_le_h z) F.hc₁C)
    (Real.rpow_nonneg (zero_le_one.trans (F.one_le_h z)) _) (zero_le_one.trans F.one_le_C))

/-- The mass of the datum on a cell. -/
theorem datum_mass_le (z : Fin d → ℤ) :
    faceSum z (fun x => F.m' x * F.f₀ x ^ 2) ≤ C * F.h z ^ C * F.s z ^ 2 := by
  have h1 : faceSum z (fun x => F.m' x * F.f₀ x ^ 2) ≤ F.s z ^ 2 * faceSum z F.m' := by
    rw [faceSum, faceSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [mul_comm (F.s z ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (F.m'_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (F.abs_f₀ z q) 2
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (F.faceSum_m'_le z) (sq_nonneg _)

/-- Away from `M` the transfer changes nothing on the cell. -/
theorem transfer_face {z : Fin d → ℤ} (hz : z ∉ F.M) (v : Contact d n → ℝ)
    (q : FacePlace d n) : transfer F.O v (z, q) = v (z, q) :=
  Transfer.transfer_apply_of_eq_zero
    (Interp.cellCutoff_eq_zero (Transfer.face_point z q) (F.off_M z hz).2.1) v

theorem facts_u (hd : 1 ≤ d) : Change.IsRapid F.m F.u ∧
    (∀ x, glueSum (fun z => F.A z *ᵥ cellVolt F.u z) x + F.t⁻¹ * F.m x * F.u x =
      F.t⁻¹ * F.m x * F.f₀ x) ∧ ∃ M, ∀ x, |F.u x| ≤ M :=
  resolvent_facts hd F.ht F.net F.speed F.hf₀

theorem facts_u' (hd : 1 ≤ d) : Change.IsRapid F.m' F.u' ∧
    (∀ x, glueSum (fun z => F.A' z *ᵥ cellVolt F.u' z) x + F.t⁻¹ * F.m' x * F.u' x =
      F.t⁻¹ * F.m' x * F.f₀ x) ∧ ∃ M, ∀ x, |F.u' x| ≤ M :=
  resolvent_facts hd F.ht F.net' F.speed' F.hf₀

/-- Summability of the energies of a bounded function with all moments, and their pairing. -/
theorem tsum_beta {b : Contact d n → ℝ} (hb : Change.IsLinGrowth b)
    (hr : Change.IsRapid F.m' b) :
    Summable (F.beta b) ∧
      ∑' z, F.beta b z = ∑' x, b x *
        (glueSum (fun z => (F.A' z)ᵀ *ᵥ cellVolt b z) x + F.t⁻¹ * F.m' x * b x) := by
  obtain ⟨s1, _, s3, _, e3⟩ := tsum_pair F.isNet' F.net'.rate_le F.speed'.area_le hb hr
  have s4 := hr.summable_mul F.m'_nonneg hb
  have s5 := Change.summable_prod_face s4
  have h1 : ∀ z, (F.A' z *ᵥ cellVolt b z) ⬝ᵥ cellVolt b z = cellE F.A' z b := fun z => by
    rw [cellE, energy, pairing_eq_dotProduct, dotProduct_comm]
  have h2 : ∀ z, faceSum z (fun x => F.m' x * b x * b x) =
      faceSum z fun x => F.m' x * b x ^ 2 := fun z => by
    simp only [faceSum, sq, mul_assoc]
  have a1 : Summable fun z => cellE F.A' z b := s1.congr h1
  have a2 : Summable fun z => F.t⁻¹ * faceSum z fun x => F.m' x * b x ^ 2 :=
    (s5.1.congr h2).mul_left _
  refine ⟨a1.add a2, ?_⟩
  have e4 : ∑' x, b x * (glueSum (fun z => (F.A' z)ᵀ *ᵥ cellVolt b z) x +
      F.t⁻¹ * F.m' x * b x) = (∑' x, b x * glueSum (fun z => (F.A' z)ᵀ *ᵥ cellVolt b z) x) +
      F.t⁻¹ * ∑' x, F.m' x * b x * b x := by
    rw [← tsum_mul_left, ← s3.tsum_add (s4.mul_left _)]
    exact tsum_congr fun x => by ring
  rw [e4, e3, ← s5.2, tsum_congr h1, tsum_congr h2]
  exact (a1.tsum_add a2).trans (by rw [tsum_mul_left])

/-! ## The adjoints of the observation and the difference of a transferred function -/

/-- `w`, the adjoint of the flux observation before the cut. -/
noncomputable def w : Contact d n → ℝ :=
  (Observation.flux F.a F.c).adjoint F.κ₁ F.U F.t F.A F.m

/-- `w'`. -/
noncomputable def w' : Contact d n → ℝ :=
  (Observation.flux F.a F.c).adjoint F.κ₂ F.U F.t F.A' F.m'

/-- The local cost `d_z` before the cut. -/
noncomputable def dz (z : Fin d → ℤ) : ℝ :=
  (Observation.flux F.a F.c).cost F.κ₁ F.U F.t F.A F.m z

/-- The local cost `d'_z` after the cut. -/
noncomputable def dz' (z : Fin d → ℤ) : ℝ :=
  (Observation.flux F.a F.c).cost F.κ₂ F.U F.t F.A' F.m' z

/-- `T w - w'`. -/
noncomputable def psi : Contact d n → ℝ := fun x => transfer F.O F.w x - F.w' x

/-- `√U` times the costs near `z`. -/
noncomputable def gamD (z : Fin d → ℤ) : ℝ := √F.U * ∑ z' ∈ latticeBox ρ z, F.dz z'

theorem facts_w (hd : 1 ≤ d) : Change.IsRapid F.m F.w ∧
    (∀ x, glueSum (fun z => (F.A z)ᵀ *ᵥ cellVolt F.w z) x + F.t⁻¹ * F.m x * F.w x =
      glueSum (Change.fluxSource F.U F.A F.a F.c) x) ∧ ∃ M, ∀ x, |F.w x| ≤ M := by
  have hg : (glueSum (Change.fluxSource (n := n) F.U F.A F.a F.c)).support.Finite :=
    Change.support_glueSum_finite F.hBs fun z hz =>
      Change.fluxSource_eq_zero (F.ac_zero z hz).1 (F.ac_zero z hz).2
  obtain ⟨r, e⟩ := Change.adjoint_facts GlobalNetwork.proof AdjointSolution.proof
    AdjointObservation.proof hd F.ht F.net F.speed hg
  have hq : (fun y => glueSum (Change.fluxSource F.U F.A F.a F.c) y / F.m y).support.Finite :=
    hg.subset fun y hy h => hy (by simp only [h, zero_div])
  obtain ⟨_, _, M, hM⟩ := resolvent_facts hd F.ht F.net.transpose (speedMass_transpose F.speed) hq
  refine ⟨r, e, F.t * M, fun x => ?_⟩
  change |F.t * (fieldWalk F.κ₁ (fun z => (F.A z)ᵀ) F.m F.t).resolvent
    (fun y => glueSum (Change.fluxSource F.U F.A F.a F.c) y / F.m y) x| ≤ F.t * M
  rw [abs_mul, abs_of_pos F.t_pos]
  exact mul_le_mul_of_nonneg_left (hM x) F.t_pos.le

theorem facts_w' (hd : 1 ≤ d) : Change.IsRapid F.m' F.w' ∧
    (∀ x, glueSum (fun z => (F.A' z)ᵀ *ᵥ cellVolt F.w' z) x + F.t⁻¹ * F.m' x * F.w' x =
      glueSum (Change.fluxSource F.U F.A' F.a F.c) x) ∧ ∃ M, ∀ x, |F.w' x| ≤ M := by
  have hg : (glueSum (Change.fluxSource (n := n) F.U F.A' F.a F.c)).support.Finite :=
    Change.support_glueSum_finite F.hBs fun z hz =>
      Change.fluxSource_eq_zero (F.ac_zero z hz).1 (F.ac_zero z hz).2
  obtain ⟨r, e⟩ := Change.adjoint_facts GlobalNetwork.proof AdjointSolution.proof
    AdjointObservation.proof hd F.ht F.net' F.speed' hg
  have hq : (fun y => glueSum (Change.fluxSource F.U F.A' F.a F.c) y / F.m' y).support.Finite :=
    hg.subset fun y hy h => hy (by simp only [h, zero_div])
  obtain ⟨_, _, M, hM⟩ := resolvent_facts hd F.ht F.net'.transpose (speedMass_transpose F.speed') hq
  refine ⟨r, e, F.t * M, fun x => ?_⟩
  change |F.t * (fieldWalk F.κ₂ (fun z => (F.A' z)ᵀ) F.m' F.t).resolvent
    (fun y => glueSum (Change.fluxSource F.U F.A' F.a F.c) y / F.m' y) x| ≤ F.t * M
  rw [abs_mul, abs_of_pos F.t_pos]
  exact mul_le_mul_of_nonneg_left (hM x) F.t_pos.le

/-- The difference of a transferred bounded function and a bounded function, both with all
moments, has all moments, and so has its transfer. -/
theorem facts_diff (hd : 1 ≤ d) {v v' : Contact d n → ℝ} (r : Change.IsRapid F.m v)
    (r' : Change.IsRapid F.m' v') (hv : ∃ M, ∀ x, |v x| ≤ M) (hv' : ∃ M, ∀ x, |v' x| ≤ M) :
    Change.IsRapid F.m' (fun x => transfer F.O v x - v' x) ∧
    Change.IsRapid F.m (transfer F.O fun x => transfer F.O v x - v' x) ∧
    Change.IsLinGrowth (fun x => transfer F.O v x - v' x) := by
  obtain ⟨M, hM⟩ := hv
  obtain ⟨M', hM'⟩ := hv'
  have rT : Change.IsRapid F.m' (transfer F.O v) :=
    Change.isRapid_transfer hd F.speed.area_le F.speed'.area_le
      (fun z hz q => (F.m_eq z hz q).symm) (Or.inr F.grow') r
  have rd : Change.IsRapid F.m' (fun x => transfer F.O v x - v' x) := rapid_sub F.m'_nonneg rT r'
  exact ⟨rd, Change.isRapid_transfer hd F.speed'.area_le F.speed.area_le F.m_eq (Or.inr F.grow) rd,
    (Change.IsLinGrowth.of_bounded (Change.abs_transfer_le hd F.O hM)).sub
      (Change.IsLinGrowth.of_bounded hM')⟩

theorem facts_psi (hd : 1 ≤ d) : Change.IsRapid F.m' F.psi ∧
    Change.IsRapid F.m (transfer F.O F.psi) ∧ Change.IsLinGrowth F.psi :=
  F.facts_diff hd (F.facts_w hd).1 (F.facts_w' hd).1 (F.facts_w hd).2.2 (F.facts_w' hd).2.2

/-- The parts of the local cost. -/
theorem parts_le_dz (z : Fin d → ℤ) :
    energy (F.A z) (cellVolt F.w z - cellFlatVolt (F.a z)) ≤ F.dz z ∧
    F.t⁻¹ * faceSum z (fun x => F.m x * F.w x ^ 2) ≤ F.dz z ∧
    ∀ (i : Fin d) (e : Bool),
      vecNormSq (F.a z - F.a (z + Pi.single i (if e then 1 else -1))) ≤ F.dz z ∧
      vecNormSq (F.c z - F.c (z + Pi.single i (if e then 1 else -1))) ≤ F.U * F.dz z := by
  have hU : 0 < F.U := zero_lt_one.trans_le F.one_le_U
  obtain ⟨h1, h2, h3⟩ := Change.parts_le_cost (κ₀ := F.κ₁) F.isNet F.m_nonneg hU.le F.t_pos.le
    (Observation.flux F.a F.c) z
  refine ⟨h1, h2, fun i e => ?_⟩
  set f : Fin d → Bool → ℝ := fun i e =>
    vecNormSq (F.a z - F.a (z + Pi.single i (if e then 1 else -1))) +
      F.U⁻¹ * vecNormSq (F.c z - F.c (z + Pi.single i (if e then 1 else -1))) with hf
  have f0 : ∀ i e, 0 ≤ f i e := fun _ _ =>
    add_nonneg (Change.vecNormSq_nonneg' _)
      (mul_nonneg (inv_nonneg.2 hU.le) (Change.vecNormSq_nonneg' _))
  have h4 : f i e ≤ F.dz z :=
    ((Finset.single_le_sum (fun e _ => f0 i e) (Finset.mem_univ e)).trans
      (Finset.single_le_sum (f := fun i => ∑ e, f i e)
        (fun i _ => Finset.sum_nonneg fun e _ => f0 i e) (Finset.mem_univ i))).trans h3
  have h5 := Change.vecNormSq_nonneg' (F.a z - F.a (z + Pi.single i (if e then 1 else -1)))
  have h6 := mul_nonneg (inv_nonneg.2 hU.le)
    (Change.vecNormSq_nonneg' (F.c z - F.c (z + Pi.single i (if e then 1 else -1))))
  simp only [hf] at h4
  refine ⟨by linarith, ?_⟩
  rw [← inv_mul_le_iff₀ hU]
  linarith

theorem dz_nonneg (z : Fin d → ℤ) : 0 ≤ F.dz z :=
  Change.cost_nonneg F.isNet F.m_nonneg (zero_le_one.trans F.one_le_U) F.t_pos.le _ z

theorem gamD_nonneg (z : Fin d → ℤ) : 0 ≤ F.gamD z :=
  mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => F.dz_nonneg _)

end Frame

end HDHC.ExtG
