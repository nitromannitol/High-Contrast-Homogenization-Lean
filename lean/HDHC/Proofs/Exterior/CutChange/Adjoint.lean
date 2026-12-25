module

public import HDHC.Proofs.Exterior.CutChange.Basic
import HDHC.Proofs.Walk.GlobalNetwork.Glue

/-!
# The adjoint across the cut, one sample

Helper for `CutChange.Stmt`, second bound of part (a) of Lemma E45. The function `ψ = T w - w'` is
tested with its own equation. The affine functions of the observation are fixed by the transfer, so
every cell term is a transfer defect of `w` minus the affine function of that cell, and the current
of the observation is summed by parts and paired with `T ψ - ψ`.
-/

@[expose] public section

open Matrix

namespace HDHC.ExtG

variable {d n : ℕ} {C : ℝ} {ρ : ℕ}

/-- On its own cell the transfer of `w - l` is the transfer of `w` minus `l`, for affine `l`. -/
theorem cellVolt_transfer_shift (hd : 1 ≤ d) (O : Set (Fin d → ℤ)) (w : Contact d n → ℝ)
    (a : Vec d) (z : Fin d → ℤ) :
    cellVolt (transfer O fun x => w x - vecDot a (x.point - intVec z)) z =
      cellVolt (transfer O w) z - cellFlatVolt a := by
  have h1 : (fun x : Contact d n => vecDot a (x.point - intVec z)) =
      fun x => vecDot a x.point + -vecDot a (intVec z) := by
    funext x
    simp only [vecDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have h2 : transfer O (fun x : Contact d n => vecDot a (x.point - intVec z)) =
      fun x => vecDot a (x.point - intVec z) := by
    rw [h1, Interp.transfer_affine hd]
  rw [Interp.transfer_sub O w fun x => vecDot a (x.point - intVec z), h2]
  funext b
  simp only [cellVolt, Pi.sub_apply, cellFlatVolt, glue_point, add_sub_cancel_left]

theorem cellVolt_shift (w : Contact d n → ℝ) (a : Vec d) (z : Fin d → ℤ) :
    cellVolt (fun x => w x - vecDot a (x.point - intVec z)) z =
      cellVolt w z - cellFlatVolt a := by
  funext b
  simp only [cellVolt, Pi.sub_apply, cellFlatVolt, glue_point, add_sub_cancel_left]

namespace Frame

variable (F : Frame d n C ρ)

/-- One term of the energy of `ψ`: the transfer defects of `w` minus the affine function of the
cell, the defect of the mass, and the current of the observation summed by parts. -/
noncomputable def adjTerm (z : Fin d → ℤ) : ℝ :=
  transferCell F.O (fun i => (F.A' i)ᵀ) (fun i => (F.A i)ᵀ) z
      (fun x => F.w x - vecDot (F.a z) (x.point - intVec z)) F.psi +
    F.t⁻¹ * transferMass F.O F.m' F.m z F.w F.psi +
    (√F.U)⁻¹ * Change.faceCurrent F.c (fun x => transfer F.O F.psi x - F.psi x) z

/-- The massive equation for `v`, paired with `b` over the cells. The current of the observation
is kept on the cells. -/
theorem tsum_source {A : (Fin d → ℤ) → CellMap d n} (hA : ∀ z, IsNetwork (A z)) {κ : ℝ}
    (hr : ∀ z a, A z a a ≤ κ * contactArea d n) {m v b : Contact d n → ℝ}
    (hm : ∀ x, contactArea d n ≤ m x) (hv : Change.IsLinGrowth v) (hb : Change.IsRapid m b) :
    let P := fun z => ((A z)ᵀ *ᵥ cellVolt v z) ⬝ᵥ cellVolt b z +
      F.t⁻¹ * faceSum z (fun x => m x * v x * b x) -
      Change.fluxSource F.U A F.a F.c z ⬝ᵥ cellVolt b z
    Summable P ∧ ∑' z, P z = ∑' x, b x *
      (glueSum (fun z => (A z)ᵀ *ᵥ cellVolt v z) x + F.t⁻¹ * m x * v x -
        glueSum (Change.fluxSource F.U A F.a F.c) x) := by
  intro P
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos d n).le.trans (hm x)
  obtain ⟨s1, s2, -, e1, -⟩ := tsum_pair (A := fun z => (A z)ᵀ) (fun z => (hA z).transpose)
    (fun z a => hr z a) hm hv hb
  have s3 := hb.summable_mul hm0 hv
  have s4 := Change.summable_prod_face s3
  have h0 : ∀ z ∉ F.Bs, Change.fluxSource (n := n) F.U A F.a F.c z = 0 := fun z hz =>
    Change.fluxSource_eq_zero (F.ac_zero z hz).1 (F.ac_zero z hz).2
  obtain ⟨s5, s6, e2⟩ := Change.tsum_mul_glueSum (Change.fluxSource F.U A F.a F.c) b
    (Change.summable_of_zero_off F.hBs fun z hz => Finset.sum_eq_zero fun a _ => by
      rw [h0 z hz, Pi.zero_apply, zero_mul, abs_zero]).1
  refine ⟨(s1.add (s4.1.mul_left _)).sub s5, ?_⟩
  rw [(s1.add (s4.1.mul_left _)).tsum_sub s5, s1.tsum_add (s4.1.mul_left _), tsum_mul_left, s4.2,
    ← e1, ← e2, ← tsum_mul_left, ← s2.tsum_add (s3.mul_left _),
    ← (s2.add (s3.mul_left _)).tsum_sub s6]
  exact tsum_congr fun x => by ring

/-- The equation of `ψ`, tested with `ψ`. -/
theorem tsum_adjTerm (hd : 1 ≤ d) : Summable (F.beta F.psi) ∧ Summable F.adjTerm ∧
    ∑' z, F.beta F.psi z = ∑' z, F.adjTerm z := by
  obtain ⟨_, he, M, hM⟩ := F.facts_w hd
  obtain ⟨_, he', -⟩ := F.facts_w' hd
  obtain ⟨r, rT, lg⟩ := F.facts_psi hd
  obtain ⟨sb, eb⟩ := F.tsum_beta lg r
  obtain ⟨s1, e1⟩ := F.tsum_source F.isNet' F.net'.rate_le F.speed'.area_le
    (.of_bounded (Change.abs_transfer_le hd F.O hM)) r
  obtain ⟨s2, e2⟩ := F.tsum_source F.isNet F.net.rate_le F.speed.area_le (.of_bounded hM) rT
  obtain ⟨s3, e3⟩ := Change.tsum_flatCurrent F.c F.hBs (fun z hz => (F.ac_zero z hz).2)
    fun x => transfer F.O F.psi x - F.psi x
  have s4 : Summable fun z => flatCurrent (F.c z) ⬝ᵥ
      cellVolt (fun x => transfer F.O F.psi x - F.psi x) z :=
    (Change.summable_of_zero_off F.hBs fun z hz => by
      have h : (flatCurrent (F.c z) : Terminal d n → ℝ) = 0 := by
        funext b; simp [flatCurrent, vecDot, (F.ac_zero z hz).2]
      rw [h, zero_dotProduct]).1
  -- the terms before the summation by parts
  set Q : (Fin d → ℤ) → ℝ := fun z =>
    transferCell F.O (fun i => (F.A' i)ᵀ) (fun i => (F.A i)ᵀ) z
      (fun x => F.w x - vecDot (F.a z) (x.point - intVec z)) F.psi +
    F.t⁻¹ * transferMass F.O F.m' F.m z F.w F.psi with hQ
  have hcell : ∀ z, Q z + (√F.U)⁻¹ * (flatCurrent (F.c z) ⬝ᵥ
      cellVolt (fun x => transfer F.O F.psi x - F.psi x) z) =
      (((F.A' z)ᵀ *ᵥ cellVolt (transfer F.O F.w) z) ⬝ᵥ cellVolt F.psi z +
        F.t⁻¹ * faceSum z (fun x => F.m' x * transfer F.O F.w x * F.psi x) -
        Change.fluxSource F.U F.A' F.a F.c z ⬝ᵥ cellVolt F.psi z) -
      (((F.A z)ᵀ *ᵥ cellVolt F.w z) ⬝ᵥ cellVolt (transfer F.O F.psi) z +
        F.t⁻¹ * faceSum z (fun x => F.m x * F.w x * transfer F.O F.psi x) -
        Change.fluxSource F.U F.A F.a F.c z ⬝ᵥ cellVolt (transfer F.O F.psi) z) := by
    intro z
    have h1 : cellVolt (fun x => transfer F.O F.psi x - F.psi x) z =
        cellVolt (transfer F.O F.psi) z - cellVolt F.psi z := rfl
    simp only [hQ, transferCell, transferMass, cellVolt_transfer_shift hd, cellVolt_shift, h1,
      Change.fluxSource, mulVec_sub, sub_dotProduct, add_dotProduct, smul_dotProduct,
      dotProduct_sub, smul_eq_mul]
    ring
  have sQ : Summable Q := by
    refine ((s1.sub s2).sub (s4.mul_left (√F.U)⁻¹)).congr fun z => ?_
    rw [← hcell z, add_sub_cancel_right]
  refine ⟨sb, sQ.add (s3.mul_left _), ?_⟩
  have e4 : ∑' z, F.adjTerm z = ∑' z, (Q z + (√F.U)⁻¹ * (flatCurrent (F.c z) ⬝ᵥ
      cellVolt (fun x => transfer F.O F.psi x - F.psi x) z)) := by
    rw [sQ.tsum_add (s4.mul_left _), tsum_mul_left, e3, ← tsum_mul_left,
      ← sQ.tsum_add (s3.mul_left _)]
    rfl
  rw [e4, tsum_congr hcell, s1.tsum_sub s2, e1, e2, eb]
  have h0 : ∑' x, transfer F.O F.psi x *
      (glueSum (fun z => (F.A z)ᵀ *ᵥ cellVolt F.w z) x + F.t⁻¹ * F.m x * F.w x -
        glueSum (Change.fluxSource F.U F.A F.a F.c) x) = 0 := by
    rw [← tsum_zero (α := ℝ) (β := Contact d n)]
    exact tsum_congr fun x => by rw [he x, sub_self, mul_zero]
  rw [h0, sub_zero]
  refine tsum_congr fun x => ?_
  have h2 : glueSum (fun z => (F.A' z)ᵀ *ᵥ cellVolt F.psi z) x =
      glueSum (fun z => (F.A' z)ᵀ *ᵥ cellVolt (transfer F.O F.w) z) x -
        glueSum (fun z => (F.A' z)ᵀ *ᵥ cellVolt F.w' z) x := by
    have h3 : ∀ z, cellVolt F.psi z = cellVolt (transfer F.O F.w) z - cellVolt F.w' z :=
      fun _ => rfl
    simp only [W3.glueSum_eq, h3, mulVec_sub, Pi.sub_apply]
    ring
  rw [h2, ← he' x]
  simp only [psi]
  ring

/-- The constant of the energies of `w` minus the affine function of a cell. -/
noncomputable def shiftConst (d ρ : ℕ) (C : ℝ) : ℝ :=
  ((2 * ρ + 1) ^ d : ℕ) * (2 + 2 * (d : ℝ) ^ 3 * ρ ^ 2 * C)

theorem one_le_shiftConst (hC : 0 ≤ C) : 1 ≤ shiftConst d ρ C := by
  have h1 : (1 : ℝ) ≤ ((2 * ρ + 1) ^ d : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 0 ≤ 2 * (d : ℝ) ^ 3 * ρ ^ 2 * C := by positivity
  exact one_le_mul_of_one_le_of_one_le h1 (by linarith)

/-- The energies of `w` minus the affine function of the cell `z`, near `z`. -/
theorem sum_cellE_w_le (z : Fin d → ℤ) :
    ∑ z' ∈ latticeBox ρ z,
        cellE F.A z' (fun x => F.w x - vecDot (F.a z) (x.point - intVec z)) ≤
      shiftConst d ρ C * F.h z ^ C * ∑ z' ∈ latticeBox ρ z, F.dz z' := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  have hh := F.one_le_h z
  refine (sum_cellE_shift_le F.net F.hc₁ hh (F.H_le z) F.w F.a F.dz F.dz_nonneg
    (fun y => (F.parts_le_dz y).1) fun y i e => ((F.parts_le_dz y).2.2 i e).1).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => F.dz_nonneg _)
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hh F.hc₁C)
    (Real.rpow_nonneg (zero_le_one.trans hh) _)
    (zero_le_one.trans (one_le_shiftConst hC0))
  rw [shiftConst]
  have := F.hc₁C
  gcongr

/-- The bound of one term of the energy of `ψ`. -/
theorem abs_adjTerm_le (z : Fin d → ℤ) :
    |F.adjTerm z| ≤ C * (shiftConst d ρ C + 2) * F.h z ^ (2 * C) *
      √(F.gamD z * ∑ z' ∈ latticeBox ρ z, F.beta F.psi z') := by
  have hC0 : 0 ≤ C := zero_le_one.trans F.one_le_C
  have hμ := F.inv_t_nonneg
  have hU0 : 0 ≤ F.U := zero_le_one.trans F.one_le_U
  have hr := F.one_le_sqrt_U
  have hr0 : 0 < √F.U := zero_lt_one.trans_le hr
  have hh0 : 0 < F.h z := zero_lt_one.trans_le (F.one_le_h z)
  set N := F.h z ^ C with hN
  have hN1 : 1 ≤ N := Real.one_le_rpow (F.one_le_h z) hC0
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hK : 0 ≤ C * N := mul_nonneg hC0 hN0
  have hN2 : F.h z ^ (2 * C) = N * N := by rw [two_mul, Real.rpow_add hh0]
  set G := shiftConst d ρ C with hG
  have hG1 : 1 ≤ G := one_le_shiftConst hC0
  set D := ∑ z' ∈ latticeBox ρ z, F.dz z' with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => F.dz_nonneg _
  have hzD : F.dz z ≤ D :=
    Finset.single_le_sum (f := F.dz) (fun _ _ => F.dz_nonneg _) (Interp.self_mem_latticeBox ρ z)
  set α := ∑ z' ∈ latticeBox ρ z, F.beta F.psi z' with hα
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun _ _ => F.beta_nonneg _ _
  set E' := ∑ z' ∈ latticeBox ρ z, cellE F.A' z' F.psi with hE'
  have hE0 : 0 ≤ E' := Finset.sum_nonneg fun _ _ => F.cellE'_nonneg _ _
  have hEα : E' ≤ α := Finset.sum_le_sum fun _ _ =>
    le_add_of_nonneg_right (mul_nonneg F.inv_t_nonneg (F.mass'_nonneg _ _))
  have hgam : F.gamD z = √F.U * D := rfl
  set R := √(F.gamD z * α) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have e4 : F.U ^ (1 / 4 : ℝ) = √(√F.U) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hU0]; norm_num
  obtain ⟨-, hA, -, -, -, -⟩ :=
    F.cut (fun x => F.w x - vecDot (F.a z) (x.point - intVec z)) F.psi z
  obtain ⟨-, -, -, hm, -, -⟩ := F.cut F.w F.psi z
  -- the cell term
  have t1 : |transferCell F.O (fun i => (F.A' i)ᵀ) (fun i => (F.A i)ᵀ) z
      (fun x => F.w x - vecDot (F.a z) (x.point - intVec z)) F.psi| ≤
      C * N * (G * N) * R := by
    refine hA.trans ?_
    rw [mul_assoc, mul_assoc (C * N)]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have hGN : 1 ≤ G * N := one_le_mul_of_one_le_of_one_le hG1 hN1
    have hGN0 : 0 ≤ G * N := zero_le_one.trans hGN
    rw [e4, ← Real.sqrt_mul hr0.le]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hGN0 hR0, ?_⟩
    rw [mul_pow, hR, Real.sq_sqrt (mul_nonneg (F.gamD_nonneg z) hα0), hgam]
    have h1 := mul_le_mul (F.sum_cellE_w_le z) hEα hE0
      (mul_nonneg hGN0 hD0)
    calc √F.U * (_ * E') ≤ √F.U * (G * N * D * α) := mul_le_mul_of_nonneg_left h1 hr0.le
      _ = (G * N) * (√F.U * D * α) := by ring
      _ ≤ (G * N) ^ 2 * (√F.U * D * α) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hGN two_ne_zero)
          (mul_nonneg (mul_nonneg hr0.le hD0) hα0)
  -- the mass term
  have t2 : |F.t⁻¹ * transferMass F.O F.m' F.m z F.w F.psi| ≤ C * N * R := by
    rw [abs_mul, abs_of_nonneg hμ]
    refine (mul_le_mul_of_nonneg_left hm hμ).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hK
    set X := ∑ z' ∈ latticeBox ρ z, faceSum z' fun i => F.m i * F.w i ^ 2 with hX
    set X' := ∑ z' ∈ latticeBox ρ z, faceSum z' fun i => F.m' i * F.psi i ^ 2 with hX'
    have e5 : F.t⁻¹ * √(X * X') = √((F.t⁻¹ * X) * (F.t⁻¹ * X')) := by
      rw [mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hμ]
    have h1 : F.t⁻¹ * X ≤ F.gamD z := by
      refine le_trans ?_ (le_mul_of_one_le_left hD0 hr)
      rw [hX, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => (F.parts_le_dz y).2.1
    have h2 : F.t⁻¹ * X' ≤ α := by
      rw [hX', Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (F.cellE'_nonneg _ _)
    rw [e5]
    exact Real.sqrt_le_sqrt (mul_le_mul h1 h2
      (mul_nonneg hμ (Finset.sum_nonneg fun _ _ => F.mass'_nonneg _ _)) (F.gamD_nonneg z))
  -- the current
  have t3 : |(√F.U)⁻¹ * Change.faceCurrent F.c (fun x => transfer F.O F.psi x - F.psi x) z| ≤
      C * N * R := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hr0), inv_mul_le_iff₀ hr0]
    have h1 := Change.abs_faceCurrent_le F.c (fun x => transfer F.O F.psi x - F.psi x) z
      (M := F.U * F.dz z) fun i => by simpa using ((F.parts_le_dz z).2.2 i true).2
    refine h1.trans ?_
    rw [Real.sqrt_mul hU0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    refine (mul_le_mul_of_nonneg_left (F.gap F.psi z) (Real.sqrt_nonneg _)).trans ?_
    have h2 : √(F.dz z) * (C * F.h z ^ C * F.U ^ (1 / 4 : ℝ) * √E') =
        C * N * √(√F.U * F.dz z * E') := by
      rw [e4, Real.sqrt_mul (mul_nonneg hr0.le (F.dz_nonneg z)), Real.sqrt_mul hr0.le, hN]
      ring
    rw [h2, hR, hgam]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK
    exact mul_le_mul (mul_le_mul_of_nonneg_left hzD hr0.le) hEα hE0 (mul_nonneg hr0.le hD0)
  have h3 : C * N * R ≤ C * N * N * R :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hN1) hR0
  rw [adjTerm, hN2]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2))
    t3)).trans ?_
  have e6 : C * (G + 2) * (N * N) * R = C * N * (G * N) * R + 2 * (C * N * N * R) := by ring
  rw [e6]
  linarith

/-- Off `M` every term vanishes. -/
theorem adjTerm_eq_zero {z : Fin d → ℤ} (hz : z ∉ F.M) : F.adjTerm z = 0 := by
  have h1 := ((F.cut (fun x => F.w x - vecDot (F.a z) (x.point - intVec z)) F.psi z).2.2.2.2.2
    hz).2.1
  have h2 := ((F.cut F.w F.psi z).2.2.2.2.2 hz).2.2
  have h3 : Change.faceCurrent F.c (fun x => transfer F.O F.psi x - F.psi x) z = 0 :=
    Finset.sum_eq_zero fun q _ => by
      dsimp only
      rw [F.transfer_face hz, sub_self, mul_zero]
  rw [adjTerm, h1, h2, h3, mul_zero, mul_zero, add_zero, add_zero]

/-- The energy of `ψ = T w - w'` is a sum of terms which vanish off `M` and are bounded by the
local costs before the cut. The constant depends on `d`, `C` and `ρ` only. -/
theorem adjoint_identity (hd : 1 ≤ d) (C : ℝ) (ρ : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (n : ℕ) (F : Frame d n C ρ), ∃ T : (Fin d → ℤ) → ℝ,
      Summable (F.beta F.psi) ∧ Summable T ∧ ∑' z, F.beta F.psi z = ∑' z, T z ∧
        ∀ z, |T z| ≤ √(F.M.indicator (fun z => (K * F.h z ^ K) ^ 2 * F.gamD z) z *
          ∑ z' ∈ latticeBox ρ z, F.beta F.psi z') := by
  refine ⟨max 1 (C * (shiftConst d ρ C + 2)), le_max_left _ _, fun n F => ?_⟩
  obtain ⟨sb, sT, e⟩ := F.tsum_adjTerm hd
  refine ⟨F.adjTerm, sb, sT, e, fun z => ?_⟩
  by_cases hz : z ∈ F.M
  swap
  · rw [F.adjTerm_eq_zero hz, abs_zero]
    exact Real.sqrt_nonneg _
  have hC := F.one_le_C
  have hG := one_le_shiftConst (d := d) (ρ := ρ) (zero_le_one.trans hC)
  set K := max 1 (C * (shiftConst d ρ C + 2)) with hK
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  have h1 : C * (shiftConst d ρ C + 2) ≤ K := le_max_right _ _
  have h2 : 2 * C ≤ K := le_trans (by nlinarith only [hC, hG]) h1
  have hh := F.one_le_h z
  have hp : 0 ≤ K * F.h z ^ K :=
    mul_nonneg hK0 (Real.rpow_nonneg (zero_le_one.trans hh) _)
  rw [Set.indicator_of_mem hz, mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp]
  refine (F.abs_adjTerm_le z).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hh h2)
    (Real.rpow_nonneg (zero_le_one.trans hh) _) hK0

end Frame

end HDHC.ExtG
