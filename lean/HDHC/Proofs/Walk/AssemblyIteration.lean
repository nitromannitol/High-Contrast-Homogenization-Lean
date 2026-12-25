module

public import HDHC.Statements.Walk.IterationNumbers
public import HDHC.Statements.Walk.EnergyIdentity
public import HDHC.Statements.Walk.SplitAverage
public import HDHC.Statements.Walk.IterationDecay
public import HDHC.Statements.Walk.AffineEnvironment

/-!
# Assembly: decay in the abstract iteration

`iterationDecay_of` proves step 1 of node (6.14)-abs from (6.14)-num, (6.15), (6.17)-abs and (5.11).
It is a test of the hypotheses `IsIterationData`: (OSC), (VAR), (EXP), (SMALL) are what the argument
uses. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace HDHC

theorem one_le_dyadicTime {T₀ : ℝ} (h : 1 ≤ T₀) (j : ℕ) : 1 ≤ dyadicTime T₀ j :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h

theorem dyadicTime_zero (T₀ : ℝ) : dyadicTime T₀ 0 = T₀ := by simp [dyadicTime]

variable {d n : ℕ} {S : Type*} [MeasurableSpace S] {E : WalkEnv d n S} {p : Vec d} {T₀ : ℝ}

theorem slopeEnergy_le_energyMax {j J : ℕ} (h : j ≤ J) :
    E.slopeEnergy p (dyadicTime T₀ j) ≤ E.energyMax p T₀ J :=
  Finset.le_sup (f := fun j => E.slopeEnergy p (dyadicTime T₀ j))
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- `2 / (d T) · V ≤ 2 (T⁻¹ V)`. -/
theorem average_factor (hd : 1 ≤ d) {T : ℝ} (hT : 1 ≤ T) (V : ℝ≥0∞) :
    ENNReal.ofReal (2 / (d * T)) * V ≤ 2 * (ENNReal.ofReal T⁻¹ * V) := by
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ V
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT0 : 0 < T := by linarith
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hT0 (by nlinarith)

/-- The step from `s_i` to `s_{i+1}`. -/
theorem iteration_step (hd : 1 ≤ d) (hT : 1 ≤ T₀) {N : ℕ} {a : ℕ → ℝ}
    {π : ℕ → ℕ → (Fin d → ℤ) → ℝ} {O Ξ : ℕ → ℕ → ℝ} {η : ℕ → ℝ}
    (hI : IsIterationData E p T₀ N a π O Ξ η)
    (hsplit : ∀ π : (Fin d → ℤ) → ℝ, IsAverageWeight π → ∀ b : Sample d S → ℝ, Measurable b →
      MemLp b 2 E.law →
      E.incrLevel p T₀ 0 ≤ E.spread p T₀ π 0 b +
        ENNReal.ofReal (2 / (d * T₀)) * E.averageVar p π T₀ ∧
      ∀ j, E.incrLevel p T₀ (j + 1) ≤ E.spread p T₀ π (j + 1) b +
        ENNReal.ofReal (2 / (d * dyadicTime T₀ (j + 1))) *
          (E.averageVar p π (dyadicTime T₀ (j + 1)) + E.averageVar p π (dyadicTime T₀ j)))
    {i : ℕ} (hi : i < N) (J : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hx : ∀ l ≤ J, E.corrLevel p T₀ l ≤
      ENNReal.ofReal (M * 2 ^ (-(a i * l))) * E.energyMax p T₀ J) {j : ℕ} (hj : j ≤ J) :
    E.incrLevel p T₀ j ≤
      ENNReal.ofReal (M * η i * 2 ^ (-(a (i + 1) * j))) * E.energyMax p T₀ J := by
  obtain ⟨b, hbm, hb2, hb⟩ := hI.osc i hi J M hM hx j hj
  obtain ⟨hO, hX, hη⟩ := hI.nonneg i hi j
  set m := E.energyMax p T₀ J with hm
  have hsp := hsplit (π i j) (hI.weight i hi j) b hbm hb2
  have hvar : E.incrLevel p T₀ j ≤ E.spread p T₀ (π i j) j b +
      4 * (ENNReal.ofReal (Ξ i j) * m) := by
    cases j with
    | zero =>
      refine hsp.1.trans (add_le_add_right ?_ _)
      have h1 := hI.var i hi 0
      rw [dyadicTime_zero] at h1
      have h2 : E.slopeEnergy p T₀ ≤ m := by
        have := slopeEnergy_le_energyMax (E := E) (p := p) (T₀ := T₀) hj
        rwa [dyadicTime_zero] at this
      calc _ ≤ 2 * (ENNReal.ofReal T₀⁻¹ * E.averageVar p (π i 0) T₀) := average_factor hd hT _
        _ ≤ 2 * (ENNReal.ofReal (Ξ i 0) * m) :=
            mul_le_mul_right (h1.trans (mul_le_mul_right h2 _)) _
        _ ≤ _ := by gcongr; norm_num
    | succ j =>
      refine (hsp.2 j).trans (add_le_add_right ?_ _)
      have h1 := hI.var i hi (j + 1)
      have h2 := hI.var_pred i hi j
      have h3 := slopeEnergy_le_energyMax (E := E) (p := p) (T₀ := T₀) hj
      have h4 := slopeEnergy_le_energyMax (E := E) (p := p) (T₀ := T₀) ((Nat.le_succ j).trans hj)
      refine (average_factor hd (one_le_dyadicTime hT _) _).trans ?_
      rw [mul_add]
      calc _ ≤ 2 * (ENNReal.ofReal (Ξ i (j + 1)) * m + ENNReal.ofReal (Ξ i (j + 1)) * m) := by
            exact mul_le_mul_right (add_le_add (h1.trans (mul_le_mul_right h3 _))
              (h2.trans (mul_le_mul_right h4 _))) _
        _ = _ := by ring
  refine hvar.trans ?_
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  calc _ ≤ ENNReal.ofReal (M * O i j) * m + 4 * (ENNReal.ofReal (Ξ i j) * m) := by gcongr
    _ = ENNReal.ofReal (M * O i j + 4 * Ξ i j) * m := by
        rw [h4, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        gcongr
        have h5 := mul_le_mul_of_nonneg_left (hI.exp i hi j) (by linarith : (0 : ℝ) ≤ M)
        nlinarith

/-- Step 1 of (6.14)-abs from the named lemmas. -/
theorem iterationDecay_of (hnum : IterationNumbers.Stmt) (hen : EnergyIdentity.Stmt)
    (hsplit : SplitAverage.Stmt) (haff : AffineEnvironment.Stmt) : IterationDecay.Stmt := by
  intro d s N a hd ha n S _ _ E K U hK hU hE p T₀ hT π O Ξ η hI
  obtain ⟨c, cq, haff⟩ := haff d s hd
  have he : ∀ j, E.slopeEnergy p (dyadicTime T₀ j) < ∞ := fun j =>
    (haff n S E K U hK hU hE p _ (one_le_dyadicTime hT j)).2.2.2.2.2.2.1
  obtain ⟨-, hD, -, hxe, hsum, hmink, -⟩ := hen d s hd n S E K U hK hU hE p T₀ hT
  have hstep := fun i (hi : i < N) J M hM => iteration_step hd hT hI
    (hsplit d s hd n S E K U hK hU hE p T₀ hT) (i := i) hi J (M := M) hM
  have hE0 : E.meanEnergy (E.volt p T₀) < ∞ := by
    refine lt_of_le_of_lt ?_ (he 0)
    rw [dyadicTime_zero]
    exact le_self_add
  have hm : ∀ J, E.energyMax p T₀ J < ∞ := fun J =>
    (Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun j _ => he j
  have hx : ∀ j, E.corrLevel p T₀ j < ∞ := fun j => (hxe j).trans_lt (he j)
  have hpos : 0 < N := ha.pos
  have hη : ∀ i < N, 0 ≤ η i := fun i hi => (hI.nonneg i hi 0).2.2
  have hV : ∀ j, E.incrLevel p T₀ j < ∞ := fun j => by
    refine (hstep 0 hpos j 1 le_rfl (fun l hl => ?_) le_rfl).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hm j))
    rw [ha.zero]
    simpa using (hxe l).trans (slopeEnergy_le_energyMax hl)
  have hDf : ∀ j, 1 ≤ j → E.meanEnergy (E.increment p T₀ j) < ∞ := fun j hj =>
    (hD j hj).trans_lt (ENNReal.div_lt_top (hx j).ne (by norm_num))
  -- the numbers
  set x : ℕ → ℝ := fun j => (E.corrLevel p T₀ j).toReal with hxd
  set V : ℕ → ℝ := fun j => (E.incrLevel p T₀ j).toReal with hVd
  set D : ℕ → ℝ := fun j => (E.meanEnergy (E.increment p T₀ j)).toReal with hDd
  set e : ℕ → ℝ := fun j => (E.slopeEnergy p (dyadicTime T₀ j)).toReal with hed
  set Nn : ℕ → ℝ := fun J => √(E.energyMax p T₀ J).toReal with hNd
  set E₀ : ℝ := (E.meanEnergy (E.volt p T₀)).toReal with hE₀
  have hN2 : ∀ J, Nn J ^ 2 = (E.energyMax p T₀ J).toReal := fun J =>
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hhalf : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)).toReal = √y.toReal := fun y => by
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  -- `η` may be changed outside the range
  set η' : ℕ → ℝ := fun i => if i < N then η i else 0 with hη'
  have hη'eq : ∀ i < N, η' i = η i := fun i hi => ite_eq_left hi
  have hconst : ∀ i ≤ N, bootConst a η' i = bootConst a η i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      simp only [bootConst, ih (by omega), hη'eq i (by omega)]
  have hsmall : IsBootSmall N a η' := by
    have := hI.small
    unfold IsBootSmall at this ⊢
    rwa [hη'eq _ (by omega), hconst _ (by omega)]
  have key := hnum N a η' x V D e Nn E₀ ha hsmall
    (fun i => by
      by_cases hi : i < N
      · rw [hη'eq i hi]; exact hη i hi
      · simp [hη', hi])
    ENNReal.toReal_nonneg
    (fun j => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg,
      Real.sqrt_nonneg _⟩)
    (fun j => by
      have h1 := hsum j
      have h2 : ∀ i ∈ Finset.range (j + 1), ENNReal.ofReal (2 ^ (-((j : ℝ) - i) / 2)) *
          E.incrLevel p T₀ i ^ (1 / 2 : ℝ) ≠ ∞ := fun i _ =>
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hV i).ne)
      have h3 := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 h2) h1
      rw [ENNReal.toReal_sum h2, hhalf] at h3
      refine h3.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
      rw [ENNReal.toReal_mul, hhalf, ENNReal.toReal_ofReal (by positivity)])
    (fun j hj => by
      have h1 := ENNReal.toReal_mono (ENNReal.div_lt_top (hx j).ne (by norm_num)).ne (hD j hj)
      simpa [ENNReal.toReal_div] using h1)
    (fun J => ⟨fun j hj => by
        rw [hN2]; exact ENNReal.toReal_mono (hm J).ne (slopeEnergy_le_energyMax hj), by
      obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup (Finset.range (J + 1)) ⟨0, by simp⟩
        fun j => E.slopeEnergy p (dyadicTime T₀ j)
      refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), ?_⟩
      rw [hN2]
      exact congrArg ENNReal.toReal hj'.symm⟩)
    (fun j => ⟨ENNReal.toReal_mono (he j).ne (hxe j), by
      have h2 : ∀ i ∈ Finset.Icc 1 j,
          E.meanEnergy (E.increment p T₀ i) ^ (1 / 2 : ℝ) ≠ ∞ := fun i hi =>
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hDf i (Finset.mem_Icc.1 hi).1).ne
      have h3 : E.meanEnergy (E.volt p T₀) ^ (1 / 2 : ℝ) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) hE0.ne
      have h4 := ENNReal.add_ne_top.2 ⟨h3, ENNReal.sum_ne_top.2 h2⟩
      have h5 : (E.meanEnergy (E.volt p T₀) ^ (1 / 2 : ℝ) +
          ∑ i ∈ Finset.Icc 1 j, E.meanEnergy (E.increment p T₀ i) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) h4
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h5, (hx j).ne⟩) (hmink j)
      rw [ENNReal.toReal_add h5 (hx j).ne, ← ENNReal.toReal_rpow, ENNReal.toReal_add h3
        (ENNReal.sum_ne_top.2 h2), ENNReal.toReal_sum h2, hhalf, Real.rpow_two] at h1
      simpa only [hhalf] using h1⟩)
    (fun i hi J M hM h j hj => by
      have hM0 : 0 ≤ M := by linarith
      have h1 := hstep i hi J M hM (fun l hl => by
        have h2 := h l hl
        rw [hN2] at h2
        rw [← ENNReal.ofReal_toReal (hx l).ne, ← ENNReal.ofReal_toReal (hm J).ne,
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h2) hj
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hm J).ne) h1
      have := hη i hi
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hN2, ← hη'eq i hi] at h3)
  refine ⟨hE0, fun J => ⟨?_, fun j hj => ?_⟩⟩
  · have h1 := (key J).2
    have h2 : Nn J ^ 2 ≤ 16 / 9 * E₀ := by
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      have h4 : (4 / 3 * √E₀) ^ 2 = 16 / 9 * E₀ := by
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ E₀ from ENNReal.toReal_nonneg)]
        norm_num
      exact h3.trans h4.le
    rw [hN2] at h2
    rw [← ENNReal.ofReal_toReal (hm J).ne, ← ENNReal.ofReal_toReal hE0.ne,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h2
  · have h1 := (key J).1 j hj
    rw [hN2] at h1
    have h2 : 0 ≤ bootTarget (a N) := by unfold bootTarget; positivity
    rw [← ENNReal.ofReal_toReal (hx j).ne, ← ENNReal.ofReal_toReal (hm J).ne,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1

end HDHC
