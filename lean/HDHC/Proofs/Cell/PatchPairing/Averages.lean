module

public import HDHC.Proofs.Cell.PatchPairing.Cutoff
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The volume term of (3.5): triadic averages

The integral of `V ∇ψ · m` over a patch is estimated through the averages of `V ∇ψ` on the
descendants of side `3^{-l}`, `l ≥ k`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace HDHC.C6

noncomputable section

variable {d : ℕ} {z : Fin d → ℤ} {k N : ℕ} {O : Box d}

/-! ## Averages on the cubes -/

/-- The mean of `g` on the cube with index `m`. -/
def cubeAvg (z : Fin d → ℤ) (l : ℕ) (m : Fin d → Fin (3 ^ l)) (g : Vec d → ℝ) : ℝ :=
  (mesh l ^ d)⁻¹ * ∫ x in (sub z l m).toSet, g x

/-- The function that is the mean of `g` on every cube of side `3^{-l}` of `O`. -/
def stepAvg (z : Fin d → ℤ) (O : Box d) (l : ℕ) (g : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ m ∈ inside z O l, (sub z l m).toSet.indicator (fun _ => cubeAvg z l m g) x

theorem stepAvg_apply {l : ℕ} {m} (hm : m ∈ inside z O l) {x : Vec d}
    (hx : x ∈ (sub z l m).toSet) (g : Vec d → ℝ) : stepAvg z O l g x = cubeAvg z l m g := by
  unfold stepAvg
  rw [Finset.sum_eq_single_of_mem m hm fun m' _ hm' => ?_, indicator_of_mem hx]
  exact indicator_of_notMem (fun h => hm' (sub_eq_of_mem h hx)) _

theorem memLp_stepAvg (l : ℕ) (g : Vec d → ℝ) (μ : Measure (Vec d)) [IsFiniteMeasure μ] :
    MemLp (stepAvg z O l g) 2 μ :=
  memLp_finsetSum _ fun m _ => (memLp_const _).indicator (sub_measurableSet z l m)

theorem isFiniteMeasure_sub (z : Fin d → ℤ) (l : ℕ) (m) :
    IsFiniteMeasure (volume.restrict (sub z l m).toSet) :=
  ⟨by simpa using (sub z l m).volume_ne_top.lt_top⟩

theorem integral_sub_const_sq {l : ℕ} {m} {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (sub z l m).toSet)) (c : ℝ) :
    ∫ x in (sub z l m).toSet, (g x - c) ^ 2 =
      (∫ x in (sub z l m).toSet, (g x - cubeAvg z l m g) ^ 2) +
        mesh l ^ d * (cubeAvg z l m g - c) ^ 2 := by
  have := isFiniteMeasure_sub z l m
  have hg1 : IntegrableOn g (sub z l m).toSet := hg.integrable one_le_two
  have hg2 : IntegrableOn (fun x => g x ^ 2) (sub z l m).toSet := hg.integrable_sq
  have hvol : mesh l ^ d ≠ 0 := pow_ne_zero _ (mesh_pos l).ne'
  have hint : ∫ x in (sub z l m).toSet, g x = mesh l ^ d * cubeAvg z l m g := by
    rw [cubeAvg, mul_inv_cancel_left₀ hvol]
  have key : ∀ t : ℝ, ∫ x in (sub z l m).toSet, (g x - t) ^ 2 =
      (∫ x in (sub z l m).toSet, g x ^ 2) - 2 * t * (mesh l ^ d * cubeAvg z l m g) +
        mesh l ^ d * t ^ 2 := by
    intro t
    have e : ∀ x, (g x - t) ^ 2 = g x ^ 2 - 2 * t * g x + t ^ 2 := fun x => by ring
    simp only [e]
    have i1 : IntegrableOn (fun x => 2 * t * g x) (sub z l m).toSet := hg1.const_mul _
    have i2 : IntegrableOn (fun x => g x ^ 2 - 2 * t * g x) (sub z l m).toSet := hg2.sub i1
    rw [integral_add i2 (integrable_const _), integral_sub hg2 i1, integral_const_mul,
      integral_const, hint, measureReal_restrict_apply_univ, volume_real_sub, smul_eq_mul]
  rw [key c, key (cubeAvg z l m g)]
  ring

/-- The mean minimizes the distance to the constants. -/
theorem integral_sub_avg_le {l : ℕ} {m} {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (sub z l m).toSet)) (c : ℝ) :
    ∫ x in (sub z l m).toSet, (g x - cubeAvg z l m g) ^ 2 ≤
      ∫ x in (sub z l m).toSet, (g x - c) ^ 2 := by
  rw [integral_sub_const_sq hg c]
  exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (mesh_pos l).le _) (sq_nonneg _))

theorem vol_mul_avg_sq_le {l : ℕ} {m} {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (sub z l m).toSet)) :
    mesh l ^ d * cubeAvg z l m g ^ 2 ≤ ∫ x in (sub z l m).toSet, g x ^ 2 := by
  have h := integral_sub_const_sq hg 0
  simp only [sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

theorem memLp_sub_of_inside {l : ℕ} {m} (hm : m ∈ inside z O l) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict O.toSet)) :
    MemLp g 2 (volume.restrict (sub z l m).toSet) :=
  hg.mono_measure (Measure.restrict_mono (mem_inside.1 hm) le_rfl)

theorem integral_stepAvg_sq_le [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {l : ℕ}
    (hl : k ≤ l) {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict O.toSet)) :
    ∫ x in O.toSet, stepAvg z O l g x ^ 2 ≤ ∫ x in O.toSet, g x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict O.toSet) := ⟨by simpa using O.volume_ne_top.lt_top⟩
  rw [setIntegral_eq_sum h hl (f := fun x => stepAvg z O l g x ^ 2)
      (memLp_stepAvg l g _).integrable_sq,
    setIntegral_eq_sum h hl (f := fun x => g x ^ 2) hg.integrable_sq]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [setIntegral_congr_fun (sub_measurableSet z l m)
    (g := fun _ => cubeAvg z l m g ^ 2) fun x hx => by simp only [stepAvg_apply hm hx],
    setIntegral_const, volume_real_sub, smul_eq_mul]
  exact vol_mul_avg_sq_le (memLp_sub_of_inside hm hg)

theorem integral_sub_stepAvg [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {l : ℕ}
    (hl : k ≤ l) {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict O.toSet)) :
    ∫ x in O.toSet, (g x - stepAvg z O l g x) ^ 2 =
      ∑ m ∈ inside z O l, ∫ x in (sub z l m).toSet, (g x - cubeAvg z l m g) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict O.toSet) := ⟨by simpa using O.volume_ne_top.lt_top⟩
  rw [setIntegral_eq_sum h hl (f := fun x => (g x - stepAvg z O l g x) ^ 2)
    (hg.sub (memLp_stepAvg l g _)).integrable_sq]
  refine Finset.sum_congr rfl fun m hm => ?_
  exact setIntegral_congr_fun (sub_measurableSet z l m)
    fun x hx => by simp only [stepAvg_apply hm hx]

/-! ## The centre of a cube and the parent of a cube -/

theorem center_mem_sub (z : Fin d → ℤ) (l : ℕ) (m) : (sub z l m).center ∈ (sub z l m).toSet := by
  intro j
  have h : 0 < (sub z l m).side := mesh_pos l
  exact ⟨by linarith, by linarith⟩

theorem generic_center (z : Fin d → ℤ) (l : ℕ) (m) : Generic z l (sub z l m).center := by
  intro j t he
  change base z j + (((m j : ℕ) : ℝ) + 1 / 2) * mesh l = base z j + t * mesh l at he
  have h1 : ((m j : ℕ) : ℝ) + 1 / 2 = t := mul_right_cancel₀ (mesh_pos l).ne' (add_left_cancel he)
  have h2 : 2 * ((m j : ℕ) : ℤ) + 1 = 2 * t := by
    have : (2 : ℝ) * ((m j : ℕ) : ℝ) + 1 = 2 * (t : ℝ) := by rw [← h1]; ring
    exact_mod_cast this
  omega

/-- A cube of side `3^{-l}` of `O` lies in a cube of side `3^{-l'}` of `O`, `k ≤ l' ≤ l`. -/
theorem exists_parent [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {l l' : ℕ}
    (hl' : k ≤ l') (hll : l' ≤ l) {m} (hm : m ∈ inside z O l) :
    ∃ m' ∈ inside z O l', (sub z l m).toSet ⊆ (sub z l' m').toSet := by
  have hc := center_mem_sub z l m
  obtain ⟨m', hm', hx⟩ := exists_mem_inside h hl' (mem_inside.1 hm hc)
    ((generic_center z l m).mono hll)
  exact ⟨m', hm', sub_subset_of_mem hll hc hx⟩

/-! ## The pairing with a flux -/

/-- A field that is constant on the cubes of side `3^{-l}` pairs with the flux through the means of
the flux on the cubes. -/
theorem abs_pairing_const_le [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {l : ℕ}
    (hl : k ≤ l) {F M : Fin d → Vec d → ℝ} {eY : Vec d → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hF : ∀ i, MemLp (F i) 2 (volume.restrict O.toSet))
    (hM : ∀ i, MemLp (M i) 2 (volume.restrict O.toSet))
    (heY : IntegrableOn eY O.toSet) (heY0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ eY x)
    (hconst : ∀ m ∈ inside z O l, ∀ i, ∃ c : ℝ, ∀ x ∈ (sub z l m).toSet, F i x = c)
    (hpair : ∀ m ∈ inside z O l, ∑ i, (∫ x in (sub z l m).toSet, M i x) ^ 2 ≤
      Q * mesh l ^ d * ∫ x in (sub z l m).toSet, eY x) :
    |∑ i, ∫ x in O.toSet, F i x * M i x| ≤
      √Q * √(∑ i, ∫ x in O.toSet, F i x ^ 2) * √(∫ x in O.toSet, eY x) := by
  have hvol : (0 : ℝ) ≤ mesh l ^ d := pow_nonneg (mesh_pos l).le _
  choose! c hc using hconst
  set A : (Fin d → Fin (3 ^ l)) → ℝ := fun m => mesh l ^ d * ∑ i, c m i ^ 2 with hA
  set B : (Fin d → Fin (3 ^ l)) → ℝ := fun m => ∫ x in (sub z l m).toSet, eY x with hB
  have hA0 : ∀ m, 0 ≤ A m := fun m => mul_nonneg hvol (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB0 : ∀ m ∈ inside z O l, 0 ≤ B m := fun m hm =>
    integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (mem_inside.1 hm) heY0)
  have h1 : ∑ i, ∫ x in O.toSet, F i x * M i x =
      ∑ m ∈ inside z O l, ∑ i, c m i * ∫ x in (sub z l m).toSet, M i x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setIntegral_eq_sum h hl (f := fun x => F i x * M i x) ((hF i).integrable_mul (hM i))]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (sub_measurableSet z l m) fun x hx => by
      simp only [hc m hm i x hx]
  have h2 : ∑ i, ∫ x in O.toSet, F i x ^ 2 = ∑ m ∈ inside z O l, A m := by
    have e : ∀ i, ∫ x in O.toSet, F i x ^ 2 = ∑ m ∈ inside z O l, mesh l ^ d * c m i ^ 2 := by
      intro i
      rw [setIntegral_eq_sum h hl (f := fun x => F i x ^ 2) (hF i).integrable_sq]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [setIntegral_congr_fun (sub_measurableSet z l m) (g := fun _ => c m i ^ 2)
        fun x hx => by simp only [hc m hm i x hx], setIntegral_const, volume_real_sub,
        smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
  have h3 : ∫ x in O.toSet, eY x = ∑ m ∈ inside z O l, B m := setIntegral_eq_sum h hl heY
  have h4 : ∀ m ∈ inside z O l, |∑ i, c m i * ∫ x in (sub z l m).toSet, M i x| ≤
      √Q * (√(A m) * √(B m)) := by
    intro m hm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (c m)
      fun i => ∫ x in (sub z l m).toSet, M i x
    refine (Real.abs_le_sqrt hcs).trans ?_
    rw [← Real.sqrt_mul (hA0 m), ← Real.sqrt_mul hQ]
    refine Real.sqrt_le_sqrt ?_
    calc (∑ i, c m i ^ 2) * ∑ i, (∫ x in (sub z l m).toSet, M i x) ^ 2
        ≤ (∑ i, c m i ^ 2) * (Q * mesh l ^ d * B m) :=
          mul_le_mul_of_nonneg_left (hpair m hm) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = Q * (A m * B m) := by rw [hA]; ring
  rw [h1, h2, h3, mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h4).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (inside z O l) (fun m => √(A m)) fun m => √(B m)
  have eA : ∑ m ∈ inside z O l, √(A m) ^ 2 = ∑ m ∈ inside z O l, A m :=
    Finset.sum_congr rfl fun m _ => Real.sq_sqrt (hA0 m)
  have eB : ∑ m ∈ inside z O l, √(B m) ^ 2 = ∑ m ∈ inside z O l, B m :=
    Finset.sum_congr rfl fun m hm => Real.sq_sqrt (hB0 m hm)
  rw [eA, eB] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun m _ => hA0 m)]
  exact Real.le_sqrt_of_sq_le hcs

theorem abs_pairing_le {μ : Measure (Vec d)} {F M : Fin d → Vec d → ℝ}
    (hF : ∀ i, MemLp (F i) 2 μ) (hM : ∀ i, MemLp (M i) 2 μ) :
    |∑ i, ∫ x, F i x * M i x ∂μ| ≤
      √(∑ i, ∫ x, F i x ^ 2 ∂μ) * √(∑ i, ∫ x, M i x ^ 2 ∂μ) := by
  have h1 : ∀ i, |∫ x, F i x * M i x ∂μ| ≤
      √(∫ x, F i x ^ 2 ∂μ) * √(∫ x, M i x ^ 2 ∂μ) := by
    intro i
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := F i) (g := M i)
      Real.HolderConjugate.two_two (by simpa using hF i) (by simpa using hM i)
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
    refine le_trans ?_ h
    refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
    exact abs_mul _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
  have hA : ∀ i, 0 ≤ ∫ x, F i x ^ 2 ∂μ := fun i => integral_nonneg fun _ => sq_nonneg _
  have hB : ∀ i, 0 ≤ ∫ x, M i x ^ 2 ∂μ := fun i => integral_nonneg fun _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => √(∫ x, F i x ^ 2 ∂μ)) fun i => √(∫ x, M i x ^ 2 ∂μ)
  simp only [Real.sq_sqrt (hA _), Real.sq_sqrt (hB _)] at hcs
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => hA i)]
  exact Real.le_sqrt_of_sq_le hcs

/-! ## The estimate -/

/-- The constant of the volume term. -/
def volumeConst (d : ℕ) (γ : ℝ) : ℝ := (1 + 4 / (1 - (1 / 3 : ℝ) ^ (1 - γ))) * √(2 * d)

theorem third_rpow_lt_one {γ : ℝ} (hγ : γ < 1) : (1 / 3 : ℝ) ^ (1 - γ) < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)

theorem volumeConst_nonneg (d : ℕ) {γ : ℝ} (hγ : γ < 1) : 0 ≤ volumeConst d γ := by
  have h := third_rpow_lt_one hγ
  exact mul_nonneg (add_nonneg zero_le_one (div_nonneg (by norm_num) (by linarith)))
    (Real.sqrt_nonneg _)

/-- The component `i` of `V ∇χ`. -/
def vgrad (V χ : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ := V x * fderiv ℝ χ x (Pi.single i 1)

theorem norm_single_one (i : Fin d) : ‖(Pi.single i 1 : Vec d)‖ = 1 := by
  rw [Pi.norm_single, norm_one]

/-- As `memLp_vgrad`, for any `κ / r`-Lipschitz `χ`: no bound of `χ` itself is used. -/
theorem memLp_vgrad_of_lip {κ : ℝ} (hκ : 0 ≤ κ) {χ : Vec d → ℝ}
    (hlip : LipschitzWith (κ / mesh k).toNNReal χ)
    {V : Vec d → ℝ} {μ : Measure (Vec d)} (hV : MemLp V 2 μ) (i : Fin d) :
    MemLp (vgrad V χ i) 2 μ := by
  have htop : MemLp (fun x => fderiv ℝ χ x (Pi.single i 1)) ⊤ μ := by
    refine memLp_top_of_bound (measurable_fderiv_apply_const ℝ χ _).aestronglyMeasurable
      (κ / mesh k) (ae_of_all _ fun x => ?_)
    refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
    rw [norm_single_one, mul_one]
    have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
    rwa [Real.coe_toNNReal _ (div_nonneg hκ (mesh_pos k).le)] at h
  exact MemLp.fun_mul (r := 2) hV htop

theorem memLp_vgrad {κ : ℝ} (hκ : 0 ≤ κ) {χ : Vec d → ℝ} (hχ : IsCutoff z κ k χ)
    {V : Vec d → ℝ} {μ : Measure (Vec d)} (hV : MemLp V 2 μ) (i : Fin d) :
    MemLp (vgrad V χ i) 2 μ :=
  memLp_vgrad_of_lip hκ hχ.lip hV i

/-- As `abs_volume_le`, with only the two properties of the cutoff that are used: it is
`κ / r`-Lipschitz and has `C^{1,1}` derivative on each cube of side `r`. -/
theorem abs_volume_le_of_pieces [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {κ : ℝ} (hκ : 0 ≤ κ) {χ : Vec d → ℝ}
    (hlip : LipschitzWith (κ / mesh k).toNNReal χ)
    (hpiece : ∀ m : Fin d → Fin (3 ^ k), ∃ φ : Vec d → ℝ,
      (∀ x ∈ (sub z k m).toSet, fderiv ℝ χ x = fderiv ℝ φ x) ∧
      (∀ x ∈ (sub z k m).toBox.closedSet, ‖fderiv ℝ φ x‖ ≤ κ / mesh k) ∧
      ∀ x ∈ (sub z k m).toBox.closedSet, ∀ y ∈ (sub z k m).toBox.closedSet,
        ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ κ / mesh k ^ 2 * ‖x - y‖)
    {V : Vec d → ℝ} (hV : MemLp V 2 (volume.restrict O.toSet)) {M : Fin d → Vec d → ℝ}
    (hM : ∀ i, MemLp (M i) 2 (volume.restrict O.toSet)) {eX eY : Vec d → ℝ} {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (heX : IntegrableOn eX O.toSet)
    (heX0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ eX x)
    (heY : IntegrableOn eY O.toSet) (heY0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ eY x)
    (hpoin : ∀ l, k ≤ l → ∀ m ∈ inside z O l,
      ∫ x in (sub z l m).toSet, (V x - cubeAvg z l m V) ^ 2 ≤
        P * mesh l ^ (2 - γ) * ∫ x in (sub z l m).toSet, eX x)
    (hpair : ∀ l, k ≤ l → ∀ m ∈ inside z O l,
      ∑ i, (∫ x in (sub z l m).toSet, M i x) ^ 2 ≤
        Q * mesh l ^ (-γ) * mesh l ^ d * ∫ x in (sub z l m).toSet, eY x) :
    |∑ i, ∫ x in O.toSet, vgrad V χ i x * M i x| ≤
      volumeConst d γ * κ * √Q * mesh k ^ (-(γ / 2)) * (mesh k)⁻¹ *
        √(P * mesh k ^ (2 - γ) * (∫ x in O.toSet, eX x) + ∫ x in O.toSet, V x ^ 2) *
        √(∫ x in O.toSet, eY x) := by
  have : IsFiniteMeasure (volume.restrict O.toSet) := ⟨by simpa using O.volume_ne_top.lt_top⟩
  set r := mesh k with hr
  have hr0 : 0 < r := mesh_pos k
  set f : Fin d → Vec d → ℝ := vgrad V χ with hf
  have hfm : ∀ i, MemLp (f i) 2 (volume.restrict O.toSet) := memLp_vgrad_of_lip hκ hlip hV
  set EX := ∫ x in O.toSet, eX x with hEX
  set EY := ∫ x in O.toSet, eY x with hEY
  set VV := ∫ x in O.toSet, V x ^ 2 with hVV
  set D := P * r ^ (2 - γ) * EX + VV with hD
  have hEX0 : 0 ≤ EX := integral_nonneg_of_ae heX0
  have hVV0 : 0 ≤ VV := integral_nonneg fun _ => sq_nonneg _
  have hD0 : 0 ≤ D :=
    add_nonneg (mul_nonneg (mul_nonneg hP (Real.rpow_nonneg hr0.le _)) hEX0) hVV0
  set A := 2 * d * (κ / r) ^ 2 * D with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) hD0
  -- the ratio of the sides
  set t : ℕ → ℝ := fun j => (1 / 3 : ℝ) ^ j with ht
  have ht0 : ∀ j, 0 < t j := fun j => by positivity
  have ht1 : ∀ j, t j ≤ 1 := fun j => pow_le_one₀ (by norm_num) (by norm_num)
  have hmesh : ∀ j, mesh (k + j) = r * t j := by
    intro j
    rw [hr, mesh_eq_pow, mesh_eq_pow, ht, pow_add, one_div]
  -- the distance to the averages
  have hdist : ∀ j, ∑ i, ∫ x in O.toSet, (f i x - stepAvg z O (k + j) (f i) x) ^ 2 ≤
      A * t j ^ (2 - γ) := by
    intro j
    set l := k + j with hl
    have hkl : k ≤ l := Nat.le_add_right _ _
    have hcube : ∀ m ∈ inside z O l, ∀ i,
        ∫ x in (sub z l m).toSet, (f i x - cubeAvg z l m (f i)) ^ 2 ≤
          2 * (κ / r) ^ 2 * t j ^ (2 - γ) *
            (P * r ^ (2 - γ) * (∫ x in (sub z l m).toSet, eX x) +
              ∫ x in (sub z l m).toSet, V x ^ 2) := by
      intro m hm i
      have hfin := isFiniteMeasure_sub z l m
      have hVm := memLp_sub_of_inside hm hV
      set VB := cubeAvg z l m V with hVB
      -- the cube of side `r` around
      obtain ⟨m0, _, hm0⟩ := exists_parent h le_rfl hkl hm
      obtain ⟨φ, hφ1, hφ2, hφ3⟩ := hpiece m0
      set xB := (sub z l m).center with hxB
      have hxBm : xB ∈ (sub z l m).toSet := center_mem_sub z l m
      set c := VB * fderiv ℝ φ xB (Pi.single i 1) with hc
      refine (integral_sub_avg_le (memLp_sub_of_inside hm (hfm i)) c).trans ?_
      have hpt : ∀ x ∈ (sub z l m).toSet, (f i x - c) ^ 2 ≤
          2 * (κ / r) ^ 2 * (V x - VB) ^ 2 + 2 * (κ / r ^ 2 * mesh l) ^ 2 * VB ^ 2 := by
        intro x hx
        have hx0 := (sub z k m0).toBox.toSet_subset_closedSet (hm0 hx)
        have hB0 := (sub z k m0).toBox.toSet_subset_closedSet (hm0 hxBm)
        set a1 := fderiv ℝ φ x (Pi.single i 1) with ha1
        set a0 := fderiv ℝ φ xB (Pi.single i 1) with ha0
        have h1 : |a1| ≤ κ / r := by
          refine ((fderiv ℝ φ x).le_opNorm _).trans ?_
          rw [norm_single_one, mul_one]
          exact hφ2 x hx0
        have h2 : |a1 - a0| ≤ κ / r ^ 2 * mesh l := by
          have e : a1 - a0 = (fderiv ℝ φ x - fderiv ℝ φ xB) (Pi.single i 1) := rfl
          rw [e, ← Real.norm_eq_abs]
          refine ((fderiv ℝ φ x - fderiv ℝ φ xB).le_opNorm _).trans ?_
          rw [norm_single_one, mul_one]
          refine (hφ3 x hx0 xB hB0).trans (mul_le_mul_of_nonneg_left ?_
            (div_nonneg hκ (sq_nonneg _)))
          refine (pi_norm_le_iff_of_nonneg (mesh_pos l).le).2 fun q => ?_
          have hxq := mem_sub_toSet.1 hx q
          have hBq := mem_sub_toSet.1 hxBm q
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hxq.1, hxq.2, hBq.1, hBq.2]
        have h3 : f i x = V x * a1 := by rw [hf, vgrad, hφ1 x (hm0 hx)]
        have e : f i x - c = (V x - VB) * a1 + VB * (a1 - a0) := by rw [h3, hc]; ring
        have h4 : ((V x - VB) * a1) ^ 2 ≤ (κ / r) ^ 2 * (V x - VB) ^ 2 := by
          rw [mul_pow, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h5 : (VB * (a1 - a0)) ^ 2 ≤ (κ / r ^ 2 * mesh l) ^ 2 * VB ^ 2 := by
          rw [mul_pow, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [e]
        nlinarith only [h4, h5, sq_nonneg ((V x - VB) * a1 - VB * (a1 - a0))]
      have hi1 : IntegrableOn (fun x => (V x - VB) ^ 2) (sub z l m).toSet :=
        (hVm.sub (memLp_const VB)).integrable_sq
      have hi2 : IntegrableOn (fun x => (f i x - c) ^ 2) (sub z l m).toSet :=
        ((memLp_sub_of_inside hm (hfm i)).sub (memLp_const c)).integrable_sq
      have hstep : ∫ x in (sub z l m).toSet, (f i x - c) ^ 2 ≤
          2 * (κ / r) ^ 2 * (∫ x in (sub z l m).toSet, (V x - VB) ^ 2) +
            2 * (κ / r ^ 2 * mesh l) ^ 2 * (mesh l ^ d * VB ^ 2) := by
        have hi3 : IntegrableOn (fun x => 2 * (κ / r) ^ 2 * (V x - VB) ^ 2) (sub z l m).toSet :=
          hi1.const_mul _
        refine (setIntegral_mono_on hi2 (hi3.add (integrable_const
          (2 * (κ / r ^ 2 * mesh l) ^ 2 * VB ^ 2))) (sub_measurableSet z l m) hpt).trans_eq ?_
        simp only [Pi.add_apply]
        rw [integral_add hi3 (integrable_const _), integral_const_mul, integral_const,
          measureReal_restrict_apply_univ, volume_real_sub, smul_eq_mul]
        ring
      have hP1 := hpoin l hkl m hm
      have hV1 := vol_mul_avg_sq_le hVm
      have hX0 : 0 ≤ ∫ x in (sub z l m).toSet, eX x :=
        integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset (mem_inside.1 hm) heX0)
      have hV0 : 0 ≤ ∫ x in (sub z l m).toSet, V x ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hpow : mesh l ^ (2 - γ) = r ^ (2 - γ) * t j ^ (2 - γ) := by
        rw [hmesh, Real.mul_rpow hr0.le (ht0 j).le]
      have hsq : (κ / r ^ 2 * mesh l) ^ 2 ≤ (κ / r) ^ 2 * t j ^ (2 - γ) := by
        have e : κ / r ^ 2 * mesh l = κ / r * t j := by rw [hmesh]; field_simp
        rw [e, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h6 := Real.rpow_le_rpow_of_exponent_ge (ht0 j) (ht1 j)
          (show 2 - γ ≤ ((2 : ℕ) : ℝ) by push_cast; linarith)
        rwa [Real.rpow_natCast] at h6
      refine hstep.trans ?_
      have h7 : 2 * (κ / r) ^ 2 * (∫ x in (sub z l m).toSet, (V x - VB) ^ 2) ≤
          2 * (κ / r) ^ 2 * (P * (r ^ (2 - γ) * t j ^ (2 - γ)) *
            ∫ x in (sub z l m).toSet, eX x) := by
        rw [← hpow]
        exact mul_le_mul_of_nonneg_left hP1 (by positivity)
      have h8 : 2 * (κ / r ^ 2 * mesh l) ^ 2 * (mesh l ^ d * VB ^ 2) ≤
          2 * ((κ / r) ^ 2 * t j ^ (2 - γ)) * ∫ x in (sub z l m).toSet, V x ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq zero_le_two) hV1
          (mul_nonneg (pow_nonneg (mesh_pos l).le _) (sq_nonneg _))
          (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (ht0 j).le _)))
      refine (add_le_add h7 h8).trans_eq ?_
      ring
    have hsum : ∀ i, ∫ x in O.toSet, (f i x - stepAvg z O l (f i) x) ^ 2 ≤
        2 * (κ / r) ^ 2 * t j ^ (2 - γ) * D := by
      intro i
      rw [integral_sub_stepAvg h hkl (hfm i)]
      refine (Finset.sum_le_sum fun m hm => hcube m hm i).trans_eq ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← setIntegral_eq_sum h hkl heX,
        ← setIntegral_eq_sum h hkl (f := fun x => V x ^ 2) hV.integrable_sq]
    refine (Finset.sum_le_sum fun i _ => hsum i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hA]
    ring
  -- the pairing
  set T : (Fin d → Vec d → ℝ) → ℝ := fun F => ∑ i, ∫ x in O.toSet, F i x * M i x with hT
  set E : ℕ → Fin d → Vec d → ℝ := fun j i => stepAvg z O (k + j) (f i) with hE
  have hEm : ∀ j i, MemLp (E j i) 2 (volume.restrict O.toSet) := fun j i => memLp_stepAvg _ _ _
  have hTsub : ∀ F G : Fin d → Vec d → ℝ, (∀ i, MemLp (F i) 2 (volume.restrict O.toSet)) →
      (∀ i, MemLp (G i) 2 (volume.restrict O.toSet)) →
      T (fun i x => F i x - G i x) = T F - T G := by
    intro F G hF hG
    simp only [hT]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have i1 : Integrable (fun x => F i x * M i x) (volume.restrict O.toSet) :=
      (hF i).integrable_mul (hM i)
    have i2 : Integrable (fun x => G i x * M i x) (volume.restrict O.toSet) :=
      (hG i).integrable_mul (hM i)
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [sub_mul])
  set S := √Q * r ^ (-(γ / 2)) * √A * √EY with hS
  have hS0 : 0 ≤ S := by
    have := Real.rpow_nonneg hr0.le (-(γ / 2))
    positivity
  have hsqrtQ : ∀ x : ℝ, 0 < x → √(Q * x ^ (-γ)) = √Q * x ^ (-(γ / 2)) := by
    intro x hx
    rw [Real.sqrt_mul hQ, Real.sqrt_eq_rpow (x ^ (-γ)), ← Real.rpow_mul hx.le]
    congr 2
    ring
  have hstepbound : ∀ j (F : Fin d → Vec d → ℝ),
      (∀ i, MemLp (F i) 2 (volume.restrict O.toSet)) →
      (∀ m ∈ inside z O (k + j), ∀ i, ∃ c : ℝ, ∀ x ∈ (sub z (k + j) m).toSet, F i x = c) →
      |T F| ≤ √Q * mesh (k + j) ^ (-(γ / 2)) * √(∑ i, ∫ x in O.toSet, F i x ^ 2) * √EY := by
    intro j F hF hc
    have h1 := abs_pairing_const_le h (Nat.le_add_right k j) (F := F) (M := M) (eY := eY)
      (Q := Q * mesh (k + j) ^ (-γ))
      (mul_nonneg hQ (Real.rpow_nonneg (mesh_pos _).le _)) hF hM heY heY0 hc
      (hpair (k + j) (Nat.le_add_right k j))
    rwa [hsqrtQ _ (mesh_pos _)] at h1
  -- the coarsest level
  have h0 : |T (E 0)| ≤ S := by
    refine (hstepbound 0 (E 0) (hEm 0) fun m hm i =>
      ⟨_, fun x hx => stepAvg_apply hm hx (f i)⟩).trans ?_
    rw [hS, Nat.add_zero, ← hr]
    have hrp := Real.rpow_nonneg hr0.le (-(γ / 2))
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      (mul_nonneg (Real.sqrt_nonneg _) hrp)) (Real.sqrt_nonneg _)
    have hfi : ∀ i, ∫ x in O.toSet, E 0 i x ^ 2 ≤ (κ / r) ^ 2 * VV := by
      intro i
      refine (integral_stepAvg_sq_le h (Nat.le_add_right k 0) (hfm i)).trans ?_
      rw [hVV, ← integral_const_mul]
      refine integral_mono (hfm i).integrable_sq (hV.integrable_sq.const_mul _) fun x => ?_
      have h1 : |fderiv ℝ χ x (Pi.single i 1)| ≤ κ / r := by
        refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
        rw [norm_single_one, mul_one]
        have h2 := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
        rwa [Real.coe_toNNReal _ (div_nonneg hκ hr0.le)] at h2
      change (V x * fderiv ℝ χ x (Pi.single i 1)) ^ 2 ≤ (κ / r) ^ 2 * V x ^ 2
      rw [mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine (Finset.sum_le_sum fun i _ => hfi i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hA]
    have h3 : VV ≤ D :=
      le_add_of_nonneg_left (mul_nonneg (mul_nonneg hP (Real.rpow_nonneg hr0.le _)) hEX0)
    have h4 : 0 ≤ (d : ℝ) * (κ / r) ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have h6 : 0 ≤ (d : ℝ) * (κ / r) ^ 2 * D := mul_nonneg h4 hD0
    calc (d : ℝ) * ((κ / r) ^ 2 * VV) = d * (κ / r) ^ 2 * VV := by ring
      _ ≤ 2 * d * (κ / r) ^ 2 * D := by linarith only [h5, h6]
  -- the increments
  set q : ℝ := (1 / 3 : ℝ) ^ (1 - γ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := third_rpow_lt_one hγ1
  have hinc : ∀ j, |T (E (j + 1)) - T (E j)| ≤ 4 * S * q ^ j := by
    intro j
    rw [← hTsub _ _ (hEm (j + 1)) (hEm j)]
    have hconst : ∀ m ∈ inside z O (k + (j + 1)), ∀ i, ∃ c : ℝ,
        ∀ x ∈ (sub z (k + (j + 1)) m).toSet, E (j + 1) i x - E j i x = c := by
      intro m hm i
      obtain ⟨m', hm', hsub⟩ := exists_parent h (Nat.le_add_right k j)
        (by omega : k + j ≤ k + (j + 1)) hm
      refine ⟨cubeAvg z _ m (f i) - cubeAvg z _ m' (f i), fun x hx => ?_⟩
      simp only [hE]
      rw [stepAvg_apply hm hx, stepAvg_apply hm' (hsub hx)]
    refine (hstepbound (j + 1) (fun i x => E (j + 1) i x - E j i x)
      (fun i => (hEm (j + 1) i).sub (hEm j i)) hconst).trans ?_
    have hn : ∑ i, ∫ x in O.toSet, (E (j + 1) i x - E j i x) ^ 2 ≤ 4 * A * t j ^ (2 - γ) := by
      have h1 : ∀ i, ∫ x in O.toSet, (E (j + 1) i x - E j i x) ^ 2 ≤
          2 * (∫ x in O.toSet, (f i x - E j i x) ^ 2) +
            2 * ∫ x in O.toSet, (f i x - E (j + 1) i x) ^ 2 := by
        intro i
        have i1 : Integrable (fun x => (f i x - E j i x) ^ 2) (volume.restrict O.toSet) :=
          ((hfm i).sub (hEm j i)).integrable_sq
        have i2 : Integrable (fun x => (f i x - E (j + 1) i x) ^ 2) (volume.restrict O.toSet) :=
          ((hfm i).sub (hEm (j + 1) i)).integrable_sq
        have i3 : Integrable (fun x => (E (j + 1) i x - E j i x) ^ 2)
            (volume.restrict O.toSet) := ((hEm (j + 1) i).sub (hEm j i)).integrable_sq
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
        refine integral_mono i3 ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
        nlinarith only [sq_nonneg (E (j + 1) i x - f i x + (E j i x - f i x))]
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h2 : t (j + 1) ^ (2 - γ) ≤ t j ^ (2 - γ) :=
        Real.rpow_le_rpow (ht0 _).le
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ j)) (by linarith)
      have h3 := (hdist (j + 1)).trans (mul_le_mul_of_nonneg_left h2 hA0)
      have h4 := hdist j
      linarith only [h3, h4]
    have hsn : √(∑ i, ∫ x in O.toSet, (E (j + 1) i x - E j i x) ^ 2) ≤
        2 * √A * t j ^ (1 - γ / 2) := by
      refine (Real.sqrt_le_sqrt hn).trans_eq ?_
      have e : 4 * A * t j ^ (2 - γ) = (2 * √A * t j ^ (1 - γ / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA0, ← Real.rpow_natCast (t j ^ (1 - γ / 2)),
          ← Real.rpow_mul (ht0 j).le]
        congr 1
        · ring
        · congr 1
          push_cast
          ring
      rw [e, Real.sqrt_sq (mul_nonneg (by positivity) (Real.rpow_nonneg (ht0 j).le _))]
    have hmp : mesh (k + (j + 1)) ^ (-(γ / 2)) =
        r ^ (-(γ / 2)) * t j ^ (-(γ / 2)) * (1 / 3 : ℝ) ^ (-(γ / 2)) := by
      have e : t (j + 1) = t j * (1 / 3) := pow_succ _ _
      rw [hmesh, e, Real.mul_rpow hr0.le (mul_nonneg (ht0 j).le (by norm_num)),
        Real.mul_rpow (ht0 j).le (by norm_num), mul_assoc]
    have h3γ : (1 / 3 : ℝ) ^ (-(γ / 2)) ≤ 2 := by
      have h1 : (1 / 3 : ℝ) ^ (-(γ / 2)) ≤ (1 / 3 : ℝ) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h2 : (1 / 3 : ℝ) ^ (-(1 / 2) : ℝ) = √3 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv]
      have h3 : √3 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
      exact h1.trans (h2 ▸ h3)
    have htq : t j ^ (-(γ / 2)) * t j ^ (1 - γ / 2) = q ^ j := by
      rw [← Real.rpow_add (ht0 j), show -(γ / 2) + (1 - γ / 2) = 1 - γ by ring, hq]
      simp only [ht]
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
    have hrp := Real.rpow_nonneg hr0.le (-(γ / 2))
    have htp := Real.rpow_nonneg (ht0 j).le (-(γ / 2))
    have htp' := Real.rpow_nonneg (ht0 j).le (1 - γ / 2)
    calc √Q * mesh (k + (j + 1)) ^ (-(γ / 2)) *
          √(∑ i, ∫ x in O.toSet, (E (j + 1) i x - E j i x) ^ 2) * √EY
        ≤ √Q * (r ^ (-(γ / 2)) * t j ^ (-(γ / 2)) * 2) * (2 * √A * t j ^ (1 - γ / 2)) *
            √EY := by
          rw [hmp]
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hsn (Real.sqrt_nonneg _) ?_)
            (Real.sqrt_nonneg _)
          · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3γ
              (mul_nonneg hrp htp)) (Real.sqrt_nonneg _)
          · exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg hrp htp) zero_le_two)
      _ = 4 * S * (t j ^ (-(γ / 2)) * t j ^ (1 - γ / 2)) := by rw [hS]; ring
      _ = 4 * S * q ^ j := by rw [htq]
  -- the remainder
  set MM := ∑ i, ∫ x in O.toSet, M i x ^ 2 with hMM
  have htail : ∀ n, |T f - T (E n)| ≤ √(A * t n) * √MM := by
    intro n
    rw [← hTsub _ _ hfm (hEm n)]
    refine (abs_pairing_le (F := fun i x => f i x - E n i x)
      (fun i => (hfm i).sub (hEm n i)) hM).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((hdist n).trans
      (mul_le_mul_of_nonneg_left ?_ hA0))) (Real.sqrt_nonneg _)
    have h1 := Real.rpow_le_rpow_of_exponent_ge (ht0 n) (ht1 n) (show (1 : ℝ) ≤ 2 - γ by linarith)
    rwa [Real.rpow_one] at h1
  have hbound : ∀ n, |T f| ≤ S + 4 * S * (1 - q)⁻¹ + √(A * t n) * √MM := by
    intro n
    have hsplit : T f = T (E 0) + (∑ j ∈ Finset.range n, (T (E (j + 1)) - T (E j))) +
        (T f - T (E n)) := by
      rw [Finset.sum_range_sub fun j => T (E j)]
      ring
    have hgeo : ∑ j ∈ Finset.range n, q ^ j ≤ (1 - q)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq0 hq1]
      exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun _ _ => pow_nonneg hq0 _
    have h1 : |∑ j ∈ Finset.range n, (T (E (j + 1)) - T (E j))| ≤ 4 * S * (1 - q)⁻¹ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hinc j).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hgeo (mul_nonneg (by norm_num) hS0)
    rw [hsplit]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h0 h1) (htail n))
  have hlim : Tendsto (fun n => S + 4 * S * (1 - q)⁻¹ + √(A * t n) * √MM) atTop
      (𝓝 (S + 4 * S * (1 - q)⁻¹ + √(A * 0) * √MM)) := by
    refine tendsto_const_nhds.add (Tendsto.mul_const _ (Tendsto.sqrt (Tendsto.const_mul _ ?_)))
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hfinal := ge_of_tendsto' hlim hbound
  rw [mul_zero, Real.sqrt_zero, zero_mul, add_zero] at hfinal
  have hsA : √A = √(2 * d) * (κ / r) * √D := by
    rw [hA, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (div_nonneg hκ hr0.le)]
  refine le_trans hfinal (le_of_eq ?_)
  rw [hS, hsA, volumeConst, ← hq]
  ring

theorem abs_volume_le [NeZero d] (h : IsCellUnion (unitCell z) (mesh k) N O) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {κ : ℝ} (hκ : 0 ≤ κ) {χ : Vec d → ℝ} (hχ : IsCutoff z κ k χ)
    {V : Vec d → ℝ} (hV : MemLp V 2 (volume.restrict O.toSet)) {M : Fin d → Vec d → ℝ}
    (hM : ∀ i, MemLp (M i) 2 (volume.restrict O.toSet)) {eX eY : Vec d → ℝ} {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (heX : IntegrableOn eX O.toSet)
    (heX0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ eX x)
    (heY : IntegrableOn eY O.toSet) (heY0 : ∀ᵐ x ∂volume.restrict O.toSet, 0 ≤ eY x)
    (hpoin : ∀ l, k ≤ l → ∀ m ∈ inside z O l,
      ∫ x in (sub z l m).toSet, (V x - cubeAvg z l m V) ^ 2 ≤
        P * mesh l ^ (2 - γ) * ∫ x in (sub z l m).toSet, eX x)
    (hpair : ∀ l, k ≤ l → ∀ m ∈ inside z O l,
      ∑ i, (∫ x in (sub z l m).toSet, M i x) ^ 2 ≤
        Q * mesh l ^ (-γ) * mesh l ^ d * ∫ x in (sub z l m).toSet, eY x) :
    |∑ i, ∫ x in O.toSet, vgrad V χ i x * M i x| ≤
      volumeConst d γ * κ * √Q * mesh k ^ (-(γ / 2)) * (mesh k)⁻¹ *
        √(P * mesh k ^ (2 - γ) * (∫ x in O.toSet, eX x) + ∫ x in O.toSet, V x ^ 2) *
        √(∫ x in O.toSet, eY x) :=
  abs_volume_le_of_pieces h hγ0 hγ1 hκ hχ.lip hχ.piece hV hM hP hQ heX heX0 heY heY0 hpoin hpair

end

end HDHC.C6
