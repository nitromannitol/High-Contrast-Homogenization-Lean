module

public import HDHC.Proofs.Compact.RadiusCovering.Geometry
public import HDHC.Proofs.Compact.SmoothedGradient.Geometry
public import HDHC.Proofs.Compact.SmoothedGradient.Kernel
public import HDHC.Proofs.Compact.SmoothedOscillation.Smoothing
public import HDHC.Proofs.Compact.SmoothedOscillation.Terms
public import HDHC.Proofs.Compact.MeanPotential.Means

/-!
# Assembly of the oscillation bound

Helper for `SmoothedOscillation.Stmt`: the splitting of `b - P_L b` along a chain of lengths into
terms `(I - P_{L'}) P_L b`, the union of the exceptional events, the constants, and the cells near a
region.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal ContDiff

namespace HDHC.CompactK10

open CompactK2 MeanPotential

variable {d : ℕ}

/-- `f²` is at most `B`, both in Lebesgue measure and in counting measure on the region. -/
def BothBounds (𝒰 : Set (Vec d)) (f : Vec d → ℝ) (B : ℝ≥0∞) : Prop :=
  ∫⁻ y in 𝒰, ENNReal.ofReal (f y ^ 2) ≤ B ∧
    ∑' z : {z : Fin d → ℤ | intVec z ∈ 𝒰}, ENNReal.ofReal (f (intVec z) ^ 2) ≤ B

/-- `b - P_{Lr} b` along the chain of lengths `L 0, ..., L N`. -/
theorem chain_bounds {χ₀ : Vec d → ℝ} (hχ : IsBump χ₀) {b : Vec d → ℝ} (hb : Measurable b)
    (hbl : LocallyIntegrable b) {N : ℕ} {L : ℕ → Mat d} (hL : ∀ i ≤ N, (L i).PosDef)
    {Lr : Mat d} (hLr : Lr.PosDef) {𝒰 : Set (Vec d)} {B : ℝ≥0∞}
    (hlast : BothBounds 𝒰 (fun y => b y - kernelMean χ₀ (L N) b y) B)
    (hstep : ∀ i < N,
      BothBounds 𝒰 (fun y => kernelMean χ₀ (L (i + 1)) b y -
        kernelMean χ₀ (L i) (kernelMean χ₀ (L (i + 1)) b) y) B ∧
      BothBounds 𝒰 (fun y => kernelMean χ₀ (L i) b y -
        kernelMean χ₀ (L (i + 1)) (kernelMean χ₀ (L i) b) y) B)
    (h0 : BothBounds 𝒰 (fun y => kernelMean χ₀ (L 0) b y -
        kernelMean χ₀ Lr (kernelMean χ₀ (L 0) b) y) B)
    (hr : BothBounds 𝒰 (fun y => kernelMean χ₀ Lr b y -
        kernelMean χ₀ (L 0) (kernelMean χ₀ Lr b) y) B) :
    BothBounds 𝒰 (fun y => b y - kernelMean χ₀ Lr b y)
      (ENNReal.ofReal ((2 * (N + 1 : ℕ) + 2) * (2 * (N + 1 : ℕ) + 1)) * B) := by
  have hχs : HasCompactSupport χ₀ := hasCompactSupport_bump hχ
  have hPc : ∀ Lm : Mat d, Lm.PosDef → Continuous (kernelMean χ₀ Lm b) := fun Lm hLm =>
    (CompactK10.contDiff_kernelMean hχ.contDiff hχs hLm.det_pos.ne' hbl).continuous
  set Δ : Mat d → Mat d → Vec d → ℝ := fun Li Lo y =>
    kernelMean χ₀ Li b y - kernelMean χ₀ Lo (kernelMean χ₀ Li b) y with hΔ
  have hΔm : ∀ Li Lo : Mat d, Li.PosDef → Lo.PosDef → Measurable (Δ Li Lo) := by
    intro Li Lo hLi hLo
    exact ((hPc Li hLi).sub (CompactK10.contDiff_kernelMean hχ.contDiff hχs
      hLo.det_pos.ne' (hPc Li hLi).locallyIntegrable).continuous).measurable
  have hcomm : ∀ Li Lo : Mat d, Li.PosDef → Lo.PosDef → ∀ y,
      Δ Li Lo y - Δ Lo Li y = kernelMean χ₀ Li b y - kernelMean χ₀ Lo b y := by
    intro Li Lo hLi hLo y
    simp only [hΔ]
    linarith [kernelMean_comm hχ hLo hLi hbl y]
  set x : ℕ → Vec d → ℝ := fun i => if i < N then Δ (L (i + 1)) (L i) else Δ (L 0) Lr with hx
  set z : ℕ → Vec d → ℝ := fun i => if i < N then Δ (L i) (L (i + 1)) else Δ Lr (L 0) with hz
  have hxm : ∀ i, Measurable (x i) := by
    intro i
    simp only [hx]
    split_ifs with h
    · exact hΔm _ _ (hL _ h) (hL _ h.le)
    · exact hΔm _ _ (hL 0 (Nat.zero_le _)) hLr
  have hzm : ∀ i, Measurable (z i) := by
    intro i
    simp only [hz]
    split_ifs with h
    · exact hΔm _ _ (hL _ h.le) (hL _ h)
    · exact hΔm _ _ hLr (hL 0 (Nat.zero_le _))
  set a : Vec d → ℝ := fun y => b y - kernelMean χ₀ (L N) b y with ha
  have ham : Measurable a := hb.sub (hPc _ (hL N le_rfl)).measurable
  have hsum : ∀ y, b y - kernelMean χ₀ Lr b y =
      a y + ∑ i ∈ Finset.range (N + 1), (x i y - z i y) := by
    intro y
    have h1 : ∑ i ∈ Finset.range N, (x i y - z i y) =
        kernelMean χ₀ (L N) b y - kernelMean χ₀ (L 0) b y := by
      rw [← Finset.sum_range_sub (fun i => kernelMean χ₀ (L i) b y) N]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.1 hi
      simp only [hx, hz, ite_eq_left h]
      exact hcomm _ _ (hL _ h) (hL _ h.le) y
    have h2 : x N y - z N y = kernelMean χ₀ (L 0) b y - kernelMean χ₀ Lr b y := by
      simp only [hx, hz, ite_eq_right (lt_irrefl N)]
      exact hcomm _ _ (hL 0 (Nat.zero_le _)) hLr y
    rw [Finset.sum_range_succ, h1, h2]
    simp only [ha]
    ring
  have hxb : ∀ i < N + 1, BothBounds 𝒰 (x i) B := by
    intro i _
    simp only [hx]
    split_ifs with h
    · exact (hstep i h).1
    · exact h0
  have hzb : ∀ i < N + 1, BothBounds 𝒰 (z i) B := by
    intro i _
    simp only [hz]
    split_ifs with h
    · exact (hstep i h).2
    · exact hr
  refine ⟨lintegral_sq_add_sum_le _ ham hxm hzm hsum hlast.1 (fun i hi => (hxb i hi).1)
    (fun i hi => (hzb i hi).1), ?_⟩
  have h1 := lintegral_sq_add_sum_le (Measure.sum fun z : {z : Fin d → ℤ | intVec z ∈ 𝒰} =>
    Measure.dirac (intVec z.1)) (g := fun y => b y - kernelMean χ₀ Lr b y) ham hxm hzm hsum
    (B := B) (by rw [lintegral_centers]; exact hlast.2)
    (fun i hi => by rw [lintegral_centers]; exact (hxb i hi).2)
    (fun i hi => by rw [lintegral_centers]; exact (hzb i hi).2)
  rwa [lintegral_centers] at h1

/-- The union of the three kinds of exceptional events. -/
theorem union_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K t w Cm cnt : ℝ} {N : ℕ}
    {a b : Set Ω} {c : ℕ → Set Ω} (hK : 1 ≤ K) (ht : 0 < t) (hcnt0 : 0 ≤ cnt)
    (hcnt : (N + 2 : ℝ) ≤ cnt)
    (ha : μ a ≤ ENNReal.ofReal ((2 * K) ^ Cm * t ^ (-w)))
    (hb : μ b ≤ ENNReal.ofReal ((2 * K) ^ Cm * t ^ (-w)))
    (hc : ∀ j ∈ Finset.Icc 1 N, μ (c j) ≤ ENNReal.ofReal ((2 * K) ^ Cm * t ^ (-w))) :
    μ (a ∪ b ∪ ⋃ j ∈ Finset.Icc 1 N, c j) ≤
      ENNReal.ofReal ((2 * K) ^ (Cm + cnt) * t ^ (-w)) := by
  have h2K0 : 0 < 2 * K := by linarith
  set p := ENNReal.ofReal ((2 * K) ^ Cm * t ^ (-w)) with hp
  have h3 : μ (⋃ j ∈ Finset.Icc 1 N, c j) ≤ N * p := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum hc).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans
    (add_le_add ha hb)) h3).trans ?_)
  have h4 : p + p + N * p = ENNReal.ofReal (N + 2) * p := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_two, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat]
    ring
  rw [h4, hp, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
  rw [Real.rpow_add h2K0, mul_comm ((2 * K) ^ Cm)]
  exact mul_le_mul_of_nonneg_right (hcnt.trans (le_two_mul_rpow hK hcnt0))
    (Real.rpow_nonneg h2K0.le _)

/-- The constant of the level-one term. -/
theorem levelOne_const {K t U Q C_G Q₀ s : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ t) (hU : 0 ≤ U)
    (hQ₀ : 0 ≤ Q₀) :
    Q₀ * ((2 * K) ^ Q) ^ (d + 2) * ((2 * K) ^ C_G * t ^ s) * U ≤
      (2 * K) ^ (((d : ℝ) + 2) * Q + C_G + Q₀) * t ^ s * U := by
  have h2K0 : 0 < 2 * K := by linarith
  have h3 : ((2 * K) ^ Q) ^ (d + 2) = (2 * K) ^ (((d : ℝ) + 2) * Q) := by
    rw [← Real.rpow_mul_natCast h2K0.le]
    congr 1
    push_cast
    ring
  have h4 : Q₀ ≤ (2 * K) ^ Q₀ := le_two_mul_rpow hK hQ₀
  rw [h3, Real.rpow_add h2K0, Real.rpow_add h2K0]
  have h5 : 0 ≤ (2 * K) ^ (((d : ℝ) + 2) * Q) * ((2 * K) ^ C_G * t ^ s) :=
    mul_nonneg (Real.rpow_nonneg h2K0.le _)
      (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg ht _))
  refine mul_le_mul_of_nonneg_right ?_ hU
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h4 h5).trans_eq (by ring))

/-- The constant of one comparison of two lengths. -/
theorem step_const {K t U r Q C14 Cm δ : ℝ} (hK : 1 ≤ K) (ht : 1 ≤ t) (hU : 0 ≤ U)
    (hC : C14 ≤ Cm - 4 * Q) :
    ((2 * K) ^ Q * t ^ (δ / 4) * ((2 * K) ^ Q * r)) ^ 2 *
        ((2 * K) ^ C14 * t ^ (δ / 2) * U) ≤
      (2 * K) ^ Cm * t ^ δ * (r ^ 2 * U) := by
  have h2K : 1 ≤ 2 * K := by linarith
  have h2K0 : 0 < 2 * K := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have h1 : ((2 * K) ^ Q) ^ 4 = (2 * K) ^ (4 * Q) := by
    rw [← Real.rpow_mul_natCast h2K0.le]
    congr 1
    push_cast
    ring
  have h2 : (t ^ (δ / 4)) ^ 2 * t ^ (δ / 2) = t ^ δ := by
    rw [← Real.rpow_mul_natCast ht0.le, ← Real.rpow_add ht0]
    congr 1
    push_cast
    ring
  have h3 : (2 * K) ^ (4 * Q) * (2 * K) ^ C14 ≤ (2 * K) ^ Cm := by
    rw [← Real.rpow_add h2K0]
    exact Real.rpow_le_rpow_of_exponent_le h2K (by linarith)
  have h4 : ((2 * K) ^ Q * t ^ (δ / 4) * ((2 * K) ^ Q * r)) ^ 2 *
      ((2 * K) ^ C14 * t ^ (δ / 2) * U) =
      (((2 * K) ^ Q) ^ 4 * (2 * K) ^ C14) * ((t ^ (δ / 4)) ^ 2 * t ^ (δ / 2)) *
        (r ^ 2 * U) := by ring
  rw [h4, h1, h2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht0.le _))
    (mul_nonneg (sq_nonneg _) hU)

/-- A cell meeting a unit-size ball about a point of `𝒰` meets the enlargement of `𝒰`. -/
theorem cellsMeeting_near_subset {A : Mat d} (hA : A.PosDef) {r Γ G : ℝ} (hr : 0 < r)
    (h2 : HasRadiusGE (r • A) 1) (hΓ : 0 < Γ) (hΓG : Γ ≤ G) (hG : 0 < G) {𝒰 : Set (Vec d)}
    {y : Vec d} (hy : y ∈ 𝒰) (u : Fin d → ℤ)
    (hu : u ∈ cellsMeeting (ellipsoid y (Γ • (1 : Mat d)))) :
    u ∈ cellsMeeting (enlarge 𝒰 ((G * r) • A)) := by
  obtain ⟨q, hq, h⟩ := hu
  refine ⟨q, hq, y, hy, ?_⟩
  have h1d : (1 : Mat d).det ≠ 0 := by simp
  have hrdet : (r • A).det ≠ 0 := (hA.smul hr).det_pos.ne'
  have h1 : (G * r) • A = G • (r • A) := (smul_smul _ _ _).symm
  rw [mem_ellipsoid_smul_iff h1d hΓ, inv_one, one_mulVec] at h
  rw [h1, mem_ellipsoid_smul_iff hrdet hG]
  have h3 := eLen_inv_mulVec_le_div one_pos h2 hrdet (intVec u + q - y)
  rw [div_one] at h3
  exact h3.trans_lt (h.trans_le hΓG)

end HDHC.CompactK10
