module

public import HDHC.Proofs.CellFour.RefinedNetworks
public import HDHC.Statements.CellFour.CellNetworks
public import HDHC.Statements.CellFour.CellTranslation
public import HDHC.Statements.Cell.CellContacts
public import HDHC.Statements.Cell.RobinEnergy
public import HDHC.Defs.Cell.SanityTrace
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Proposition 4.1(i)-(ii) with the weights of the cells

The constant `2^e` of the class is the least power of two that is at least `c H^c`.
-/

@[expose] public section

open MeasureTheory

namespace HDHC

/-- The field is elliptic on every unit cell. -/
theorem isEllipticOn_unitCell {d : ℕ} (z : Fin d → ℤ) (a : CoeffSpace d) :
    IsEllipticOn (unitCell z).toBox.toSet a.field := by
  refine ⟨fun i j => ?_, ?_⟩
  · have h : AEStronglyMeasurable a.field volume := a.1.aestronglyMeasurable
    exact ((continuous_apply_apply i j).comp_aestronglyMeasurable h).restrict
  · obtain ⟨lam, Lam, -, -, h⟩ := a.2 (‖intVec z‖ + 1) (by positivity)
    refine ⟨lam, Lam, ?_⟩
    rw [ae_restrict_iff' (Box.measurableSet_toSet _)]
    filter_upwards [h] with x hx hxz
    refine hx (mem_ball_zero_iff.2 ?_)
    have h1 : ‖x - intVec z‖ ≤ 1 / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      have h2 := hxz i
      simp only [Cube.toBox, unitCell] at h2
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h2.1, h2.2]
    calc ‖x‖ = ‖intVec z + (x - intVec z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖intVec z‖ + ‖x - intVec z‖ := norm_add_le _ _
      _ < _ := by linarith

theorem energy_single {X : Type*} [Fintype X] [DecidableEq X] (Λ : Matrix X X ℝ) (x : X) :
    energy Λ (Pi.single x (1 : ℝ)) = Λ x x := by
  simp [energy, pairing_eq_dotProduct]

/-- A deterministic bound for the diagonal entries of the Robin map. -/
theorem robinMap_diag_le (hcont : CellContacts.Stmt) (henergy : RobinEnergy.Stmt) {d : ℕ}
    [NeZero d] (n : ℕ) (z : Fin d → ℤ) (a : CoeffSpace d) (Λ : CellMap d n)
    (h : IsCellRobinMap a.field z Λ) (x : Terminal d n) :
    Λ x x ≤ (mesh n)⁻¹ * contactArea d n := by
  classical
  have hσ : 0 < (mesh n)⁻¹ := inv_pos.2 (mesh_pos n)
  obtain ⟨hv, harea⟩ := hcont d (unitCell z) one_pos n _ hσ
  have hO : (unitCell z).toBox.IsNondegenerate := fun i => by
    simp only [Cube.toBox, unitCell]; linarith
  obtain ⟨u, g, hu, -⟩ := h (Pi.single x 1)
  have h1 := (henergy d _ hO a.field (isEllipticOn_unitCell z a) _ _ hv Λ h _ u g hu).2.2
  rw [energy_single] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Finset.sum_eq_single x]
  · have h2 : (unitCell z).toBox.surface.real ((unitCell z).square x) = contactArea d n := by
      rw [harea x, show (unitCell z).side = 1 from rfl, one_pow, mul_one]
    simp [Cube.contacts, h2]
  · intro y _ hy
    simp [hy]
  · simp

theorem HasNodeBound.mono {d n b N k : ℕ} {M M' : ℝ} (hM : M ≤ M') {T : RefinedMap d n b N}
    (hT : IsNetwork T) (h : HasNodeBound k M T) : HasNodeBound k M' T := fun f hf ℓ hℓ =>
  (h f hf ℓ hℓ).trans (mul_le_mul_of_nonneg_right hM (hT.energy_nonneg f))

theorem IsRefinedLevel.mono {d n b N : ℕ} {κ B B' M M' U W : ℝ} {T : RefinedMap d n b N}
    {Λ ΛW : CellMap d n} (hU : 1 ≤ U) (hB : 0 < B) (hBB : B ≤ B') (hM : M ≤ M')
    (h : IsRefinedLevel κ B M U W T Λ ΛW) : IsRefinedLevel κ B' M' U W T Λ ΛW where
  inClass := h.inClass.mono (Real.sqrt_pos.2 (by linarith)) hB hBB
  nodes := { h.nodes with bound := h.nodes.bound.mono hM h.nodes.isNetwork }
  compared := h.compared

/-- The composition of a sequence of measurable functions with a measurable index. -/
theorem measurable_apply_index {α β : Type*} {_ : MeasurableSpace α} [MeasurableSpace β]
    {f : ℕ → α → β} (hf : ∀ e, Measurable (f e)) {i : α → ℕ} (hi : Measurable i) :
    Measurable fun a => f (i a) a :=
  (measurable_from_prod_countable_right hf : Measurable fun q : ℕ × α => f q.1 q.2).comp
    (hi.prodMk measurable_id)

theorem CellNetworks_of (hnet : RefinedNetworks.Stmt) (htr : CellTranslation.Stmt)
    (hcont : CellContacts.Stmt) (henergy : RobinEnergy.Stmt) : CellNetworks.Stmt := by
  classical
  intro d hd γ hγ hγ1 a₀ b hab
  have : NeZero d := ⟨by omega⟩
  obtain ⟨κ, c, hκ, hc, hnet⟩ := hnet d hd γ hγ hγ1 a₀ b hab
  refine ⟨κ, 16 * c, hκ, by linarith, fun n R V hn hV hVR ι _ U hU H hH hH1 => ?_⟩
  obtain ⟨top, net, T, h1, h2, h3, h4, h5, h6⟩ := hnet n R V hn hV hVR ι U hU
  -- the exponent of the class
  let i : CoeffSpace d → ℕ := fun a => ⌈Real.logb 2 (c * H a ^ c)⌉₊
  have hpos : ∀ a, 1 ≤ c * H a ^ c := fun a =>
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow (hH1 a) (by linarith))
  have hi1 : ∀ a, c * H a ^ c ≤ 2 ^ i a := fun a => by
    have h := Nat.le_ceil (Real.logb 2 (c * H a ^ c))
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith [hpos a]), Real.rpow_natCast] at h
    exact h
  have hi2 : ∀ a, (2 : ℝ) ^ i a ≤ 2 * (c * H a ^ c) := fun a => by
    have h := (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (hpos a))).le
    have h' : (2 : ℝ) ^ (i a : ℝ) ≤ 2 ^ (Real.logb 2 (c * H a ^ c) + 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two h
    rw [Real.rpow_natCast, Real.rpow_add two_pos, Real.rpow_one,
      Real.rpow_logb two_pos (by norm_num) (by linarith [hpos a])] at h'
    linarith
  have hi3 : ∀ a, 8 * (2 : ℝ) ^ i a ≤ 16 * c * H a ^ (16 * c) := fun a => by
    have h := Real.rpow_le_rpow_of_exponent_le (hH1 a) (by linarith : c ≤ 16 * c)
    have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 16 * c)
    linarith [hi2 a]
  have him : Measurable[coeffSigma d (unitCell (0 : Fin d → ℤ)).toSet] i :=
    Nat.measurable_ceil.comp
      ((Real.measurable_log.div_const (Real.log 2)).comp ((hH.pow_const c).const_mul c))
  have hlev : ∀ {N : ℕ} {T : RefinedMap d n b N} {U' W : ℝ} {Λ ΛW : CellMap d n}
      (a : CoeffSpace d), 1 ≤ U' → IsRefinedLevel κ (2 ^ i a) (8 * 2 ^ i a) U' W T Λ ΛW →
        IsRefinedLevel κ (16 * c * H a ^ (16 * c)) (16 * c * H a ^ (16 * c)) U' W T Λ ΛW :=
    fun a hU' h => h.mono hU' (by positivity)
      (by have := hi3 a; have : (0 : ℝ) < 2 ^ i a := by positivity
          linarith) (hi3 a)
  have hmain : ∀ (z : Fin d → ℤ) (a : CoeffSpace d),
      HasDescendantBound γ (√R) (H (translateCoeff z a)) (unitCell z) a → _ :=
    fun z a ha => h6 (H (translateCoeff z a)) (i (translateCoeff z a)) (translateCoeff z a)
      (hH1 _) (hi1 _) ((htr d z).1 _ _ _ _ ha)
  refine ⟨top, fun ν a => net ν (i a) a, fun ν a => T ν (i a) a, h1,
    fun ν => measurable_apply_index (h2 ν) him, fun ν => measurable_apply_index (h3 ν) him,
    fun h => funext fun a => congrFun (h5 h _) a, ?_, fun z a => ⟨h4 z a, fun ha => ?_⟩⟩
  · -- the diagonal entries
    set r := (mesh n)⁻¹ * contactArea d n with hr
    have hr0 : 0 ≤ r := mul_nonneg (inv_nonneg.2 (mesh_pos n).le) (contactArea_pos d n).le
    set r₁ := (κ * √(R / V) + 1) * r with hr₁
    have hκ0 : 0 ≤ κ := by linarith
    have hr₁0 : 0 ≤ r₁ := by positivity
    refine ⟨r₁ + ∑ j, κ * √(V / U j) * r₁, fun z a ha ν x => ?_⟩
    obtain ⟨-, hVr, hUr⟩ := hmain z a ha
    have htop : top (translateCoeff z a) x x ≤ r :=
      robinMap_diag_le hcont henergy n z a _ (h4 z a) x
    have hVx : net none (i (translateCoeff z a)) (translateCoeff z a) x x ≤ r₁ := by
      rcases hVR.lt_or_eq with hlt | heq
      · have := ((hVr hlt).compared.energy_le (Pi.single x 1)).1
        rw [energy_single, energy_single] at this
        have h' := mul_le_mul_of_nonneg_left htop (by positivity : 0 ≤ κ * √(R / V))
        rw [hr₁]
        linarith
      · rw [h5 heq (i (translateCoeff z a))]
        have : 0 ≤ κ * √(R / V) * r := by positivity
        rw [hr₁]
        linarith
    have hsum : ∀ j, 0 ≤ κ * √(V / U j) * r₁ := fun j => by positivity
    rcases ν with _ | j
    · exact hVx.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hsum j))
    · have := ((hUr j).compared.energy_le (Pi.single x 1)).1
      rw [energy_single, energy_single] at this
      have h' := mul_le_mul_of_nonneg_left hVx (by positivity : 0 ≤ κ * √(V / U j))
      have h'' := Finset.single_le_sum (fun j _ => hsum j) (Finset.mem_univ j)
      exact (this.trans h').trans (h''.trans (le_add_of_nonneg_left hr₁0))
  · obtain ⟨hR, hVr, hUr⟩ := hmain z a ha
    refine ⟨hR.mono (Real.sqrt_pos.2 (by linarith)) (by positivity) ?_,
      fun h => hlev _ hV (hVr h), fun j => hlev _ (hU j).1 (hUr j)⟩
    have := hi3 (translateCoeff z a)
    have : (0 : ℝ) < 2 ^ i (translateCoeff z a) := by positivity
    linarith

end HDHC
