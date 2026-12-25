module

public import HDHC.Defs.Compact.Oscillation
public import HDHC.Defs.Walk.Variance
public import HDHC.Proofs.Compact.LocalMeasurement.Jet
import HDHC.Proofs.Compact.EllipsoidStartSet.Arith
import HDHC.Proofs.Compact.EllipsoidStartSet.Far
import HDHC.Proofs.Compact.EllipsoidStartSet.Geometry
import HDHC.Proofs.Compact.LocalMeasurement.Sample

/-!
# Large times

Helper of `EllipsoidStartSet.Stmt`. The sum over the contacts far from the data, from the estimate
of one box off a set of small probability.
-/

public section

open Matrix MeasureTheory
open scoped ENNReal

namespace HDHC.C17b

open K11

variable {d n : ℕ}

/-- The sum over contacts far from the data, for large times. -/
theorem large_time (hd : 1 ≤ d) {S : Type} [MeasurableSpace S] {𝓦 : WalkEnv d n S}
    (s : WalkConst) {K U t Λ : ℝ} (hΛ : 2 ≤ Λ) (hU : 1 ≤ U) (hUt : U ≤ t)
    (hEnv : 𝓦.IsEnvironment s K U) (a c : (Fin d → ℤ) → Vec d) (N : Finset (Fin d → ℤ))
    (hN : ∀ z ∉ N, a z = 0 ∧ c z = 0) {A O : Mat d} {av : Fin d → ℝ} (hE : IsEigenbasis A O av)
    (hAu : IsUnit A.det) {κ b G δ p B p11 p21 C7 : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hG : 0 ≤ G)
    (hδ4 : δ < 1 / 4) (hC7 : 0 ≤ C7) (hp11 : 0 ≤ p11) (hp21 : 0 ≤ p21)
    (hB : 0 ≤ B)
    (hinv : ∀ u : Vec d, elen (A⁻¹ *ᵥ u) ≤ Λ ^ (κ / 2) * elen u)
    (hav : ∀ i, 0 < av i ∧ 1 ≤ Λ ^ (κ / 2) * av i) (havU : ∀ i, av i ≤ Λ ^ (κ / 2) * √U)
    {I : ℕ} (hI : p + 3 * d + 1 ≤ 3 * δ * I / 8)
    {x₀ : Vec d}
    (hdata : ∀ z, a z ≠ 0 ∨ c z ≠ 0 → elen (A⁻¹ *ᵥ (intVec z - x₀)) ≤ Λ ^ b * √(t / U))
    {P : Contact d n → Prop}
    (hP : ∀ y, P y → ‖y.point - x₀‖ ≤ Λ ^ (b + κ / 2 + 1) * t ^ 3 ∧
      4 * d * Λ ^ (κ / 2) + d * (d * Λ ^ (κ / 2) + I * (Λ ^ G * t ^ (δ / 2) * √(t / U))) +
        Λ ^ b * √(t / U) < elen (A⁻¹ *ᵥ (y.point - x₀)))
    {M : ℝ} (hM : M = b + κ / 2 + 1 + d ^ 2 + d * I + G + κ / 2 + 5)
    (Bad : Set (Sample d S))
    (hbad : 𝓦.law Bad ≤ ENNReal.ofReal (Λ ^ C7 * t ^ (-(2 * (p + 1)))))
    (hgood : ∀ x, x ∉ Bad → ∀ (r r' : Fin d → ℝ) (y₁ : Vec d) (v : Contact d n → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i, r i + Λ ^ G * t ^ (δ / 2) * √(t / U) * av i ≤ r' i) →
      frameBox O y₁ r' ⊆ ellipsoid x₀ ((Λ * t) ^ M • 1) →
      (∀ z ∈ cellsMeeting (frameBox O y₁ r'), ∀ y : Terminal d n,
        (globalNet fun z => (𝓦.field x z)ᵀ).op v (glue z y) +
          t⁻¹ * 𝓦.mass x (glue z y) * v (glue z y) = 0) →
      massiveEnergy t (fun z => (𝓦.field x z)ᵀ) (𝓦.mass x) v (frameBox O y₁ r) ≤
        ENNReal.ofReal (Λ ^ C7 * t ^ (δ / 8) * (t ^ (δ / 2))⁻¹) *
          massiveEnergy t (fun z => (𝓦.field x z)ᵀ) (𝓦.mass x) v (frameBox O y₁ r'))
    (hT1 : ∫⁻ x, 𝓦.totalCost U t (Observation.flux a c) x ∂𝓦.law ≤
      ENNReal.ofReal (Λ ^ p11 * t * B))
    (hT2 : lqNorm 2 (𝓦.totalCost U t (Observation.flux a c)) 𝓦.law ≤
      ENNReal.ofReal (Λ ^ p21 * t * B)) :
    ∑' y : {y // P y}, ∫⁻ x, ENNReal.ofReal
        (t⁻¹ * 𝓦.mass x y.1 * 𝓦.adjoint U t (Observation.flux a c) x y.1 ^ 2) ∂𝓦.law ≤
      ENNReal.ofReal (Λ ^ (4 * d + (b + κ / 2 + 1) * d + 2 + C7 * I + p11 + C7 + p21 + 2) *
        t ^ (-p) * B) := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hΛ1 : 1 ≤ Λ := by linarith only [hΛ]
  have ht1 : 1 ≤ t := hU.trans hUt
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsqd := sqrt_natCast_le d hd
  have hLpos : ∀ x : ℝ, 0 < Λ ^ x := fun x => Real.rpow_pos_of_pos hΛ0 x
  have hLadd : ∀ x y : ℝ, Λ ^ x * Λ ^ y = Λ ^ (x + y) := fun x y => (Real.rpow_add hΛ0 x y).symm
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = b + κ / 2 + 1 := ⟨_, rfl⟩
  rw [← hb'] at hP hM ⊢
  have hb'0 : 0 ≤ b' := by linarith only [hb, hκ, hb']
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Λ ^ (κ / 2) := ⟨_, rfl⟩
  rw [← hk] at hinv hav havU hP
  have hk0 : 0 ≤ k := by rw [hk]; exact (hLpos _).le
  have hsU : 0 < √U := Real.sqrt_pos.2 hU0
  obtain ⟨a0, ha0⟩ : ∃ a0 : ℝ, a0 = √(t / U) := ⟨_, rfl⟩
  have ha0U : a0 * √U = √t := by
    rw [ha0, Real.sqrt_div' _ hU0.le, div_mul_cancel₀ _ hsU.ne']
  have ha00 : 0 < a0 := by
    rw [ha0]
    exact Real.sqrt_pos.2 (div_pos ht0 hU0)
  rw [← ha0] at hdata hP hgood
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Λ ^ G * t ^ (δ / 2) * a0 := ⟨_, rfl⟩
  rw [← hg] at hP hgood
  have hg0 : 0 < g := by
    rw [hg]
    exact mul_pos (mul_pos (hLpos _) (Real.rpow_pos_of_pos ht0 _)) ha00
  obtain ⟨rr, hrr⟩ : ∃ rr : ℕ → Fin d → ℝ, rr = fun (i : ℕ) ν => d + i * (g * av ν) :=
    ⟨_, rfl⟩
  have hrr0 : ∀ i ν, 0 ≤ rr i ν := fun i ν => by
    rw [hrr]
    exact add_nonneg hdr (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hg0.le (hav ν).1.le))
  -- the cells in range
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Λ ^ b' * t ^ 3 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by
    rw [hR]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hΛ1 hb'0) (one_le_pow₀ ht1)
  obtain ⟨Zr, hrange, hcard⟩ := exists_range (d := d) (n := n) x₀ hR1
  rw [← hR] at hP
  have hcardZ : (Zr.card : ℝ) ≤ Λ ^ (4 * d + b' * d) * t ^ (3 * d) := by
    refine hcard.trans ?_
    have h1 : 16 * R ≤ Λ ^ (4 : ℝ) * R := by
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hR1)
      have h2 := two_pow_le_rpow hΛ 4
      norm_num at h2 ⊢
      exact h2
    refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (zero_le_one.trans hR1)) h1 d).trans_eq ?_
    have e1 : (Λ ^ (4 : ℝ)) ^ d = Λ ^ (4 * (d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]
    have e2 : (Λ ^ b') ^ d = Λ ^ (b' * d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le]
    rw [hR, mul_pow, mul_pow, e1, e2, ← pow_mul, ← mul_assoc, hLadd]
  -- the boxes
  obtain ⟨box, hbox⟩ : ∃ box : (Fin d → ℤ) → ℕ → Set (Vec d),
      box = fun z i => frameBox O (intVec z) (rr i) := ⟨_, rfl⟩
  have hnodata : ∀ y, P y → ∀ i ≤ I, ∀ z' ∈ cellsMeeting (box y.1 i),
      ∀ z'' : Fin d → ℤ, (∀ j, |z'' j - z' j| ≤ 1) → a z'' = 0 ∧ c z'' = 0 := by
    intro y hy i hi z' hz' z'' hzz
    by_contra hcon
    have h1 : a z'' ≠ 0 ∨ c z'' ≠ 0 := by
      by_cases h : a z'' = 0
      · exact Or.inr fun h' => hcon ⟨h, h'⟩
      · exact Or.inl h
    rw [hbox, hrr] at hz'
    have h2 := elen_inv_le_of_near hd hE hAu hk0 hg0.le hinv hav hi y z' z'' hz' hzz
      (hdata z'' h1)
    exact absurd h2 (not_le.2 (hP y hy).2)
  have hbox0 : ∀ y, P y → y.1 ∈ cellsMeeting (box y.1 0) := by
    intro y _
    refine ⟨0, fun j => by simp, ?_⟩
    rw [hbox]
    intro ν
    rw [add_zero, sub_self, mulVec_zero, Pi.zero_apply, abs_zero]
    exact hrr0 0 ν
  have hsub : ∀ y, P y → ∀ i ≤ I, box y.1 i ⊆ ellipsoid x₀ ((Λ * t) ^ M • 1) := by
    intro y hy i hi
    have hdd : (d : ℝ) ≤ d ^ 2 := le_self_pow₀ (by exact_mod_cast hd) two_ne_zero
    have hdI0 : (0 : ℝ) ≤ d * I := by positivity
    have hd2 : (0 : ℝ) ≤ d ^ 2 := sq_nonneg _
    have hMY : M = (b' + d ^ 2 + d * I + G + κ / 2) + 5 := by rw [hM]
    rw [hMY, hbox]
    refine box_subset_ball (b' := b') (G := G + κ / 2) hΛ ht1 hd hE.1 I (fun ν => ?_)
      (by rw [← hR]; exact (hrange y (hP y hy).1).2)
      (by linarith only [hdd, hdI0, hG, hκ])
      (by linarith only [hdI0, hG, hκ, hb'0]) (by linarith only [hb'0, hd2])
    have h2 : g * av ν ≤ Λ ^ (G + κ / 2) * t := by
      refine (mul_le_mul_of_nonneg_left (havU ν) hg0.le).trans ?_
      have h3 : g * (k * √U) = Λ ^ (G + κ / 2) * (t ^ (δ / 2) * √t) := by
        rw [hg, hk, ← ha0U, ← hLadd]
        ring
      rw [h3]
      refine mul_le_mul_of_nonneg_left ?_ (hLpos _).le
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
      conv_rhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith only [hδ4])
    have h4 : (i : ℝ) * (g * av ν) ≤ I * (Λ ^ (G + κ / 2) * t) :=
      mul_le_mul (by exact_mod_cast hi) h2 (mul_nonneg hg0.le (hav ν).1.le) (Nat.cast_nonneg _)
    have h5 : (d : ℝ) ≤ d * t := le_mul_of_one_le_right hdr ht1
    rw [hrr]
    dsimp only
    linear_combination h4 + h5
  have hfin : ∀ y, P y → (cellsMeeting (box y.1 I)).Finite := by
    intro y hy
    refine finite_cellsMeeting (y₁ := x₀) (R := (Λ * t) ^ M) fun q hq => ?_
    obtain ⟨u, hu, hqu⟩ := hsub y hy I le_rfl hq
    have hΛt : 0 ≤ (Λ * t) ^ M := Real.rpow_nonneg (mul_nonneg hΛ0.le ht0.le) _
    have hu1 : elen u ≤ 1 := by
      have h1 : elen u ^ 2 < 1 := by rwa [elen_sq]
      nlinarith only [h1, elen_nonneg u]
    rw [hqu, add_sub_cancel_left, smul_mulVec, one_mulVec]
    refine (norm_le_elen _).trans ?_
    rw [elen_smul, abs_of_nonneg hΛt]
    exact mul_le_of_le_one_right hΛt hu1
  -- the decay factor of one box
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ, D0 = t ^ (δ / 2) := ⟨_, rfl⟩
  obtain ⟨qq, hqq⟩ : ∃ qq : ℝ, qq = Λ ^ C7 * t ^ (δ / 8) * D0⁻¹ := ⟨_, rfl⟩
  rw [← hD0, ← hqq] at hgood
  have hqq0 : 0 < qq := by
    rw [hqq, hD0]
    exact mul_pos (mul_pos (hLpos _) (Real.rpow_pos_of_pos ht0 _))
      (inv_pos.2 (Real.rpow_pos_of_pos ht0 _))
  obtain ⟨coef, hcoef⟩ : ∃ coef : ℝ, coef = (Zr.card + 1) * qq ^ I * 3 := ⟨_, rfl⟩
  have hcoef0 : 0 < coef := by
    rw [hcoef]
    have := pow_pos hqq0 I
    positivity
  have hstep : ∀ᵐ x ∂𝓦.law, x ∉ Bad → ∀ y, P y → ∀ i < I, ∀ v : Contact d n → ℝ,
      (∀ z' ∈ cellsMeeting (box y.1 (i + 1)), ∀ yy : Terminal d n,
        (globalNet fun z => (𝓦.field x z)ᵀ).op v (glue z' yy) +
          t⁻¹ * 𝓦.mass x (glue z' yy) * v (glue z' yy) = 0) →
      massiveEnergy t (fun z => (𝓦.field x z)ᵀ) (𝓦.mass x) v (box y.1 i) ≤
        ENNReal.ofReal qq *
          massiveEnergy t (fun z => (𝓦.field x z)ᵀ) (𝓦.mass x) v (box y.1 (i + 1)) := by
    refine Filter.Eventually.of_forall fun x hxB y hy i hi v hv => ?_
    have h1 := hsub y hy (i + 1) hi
    rw [hbox] at h1 hv ⊢
    refine hgood x hxB (rr i) (rr (i + 1)) (intVec y.1) v (hrr0 i) (fun ν => le_of_eq ?_) h1 hv
    rw [hrr]
    dsimp only
    push_cast
    ring
  have hres := far_sum_le hd 𝓦 s hU hUt hEnv a c N hN (P := P) Zr
    (fun y hy => (hrange y (hP y hy).1).1) I box hbox0 hfin hnodata Bad hqq0.le hcoef0
    (le_of_eq hcoef.symm) hstep
  refine hres.trans ?_
  refine le_trans (add_le_add (mul_le_mul' le_rfl hT1)
    (mul_le_mul' (ENNReal.rpow_le_rpow hbad (by norm_num)) hT2)) ?_
  exact final_bound (p := p) hΛ ht1 hB hI hC7 hp11 hp21 hb'0 Zr.card hcardZ hqq hD0 hcoef

end HDHC.C17b
