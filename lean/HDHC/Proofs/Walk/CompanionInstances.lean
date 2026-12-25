module

public import HDHC.Proofs.Network.PriceDuality
public import HDHC.Proofs.Walk.EnvironmentTranspose.Field
public import HDHC.Statements.Walk.CompanionInstances

/-!
# The companions in use

Target `CompanionInstances.Stmt`.

(a) The bounds of the regular cell map give all conditions; the bound of the commutator is symmetric
in the two voltages, so it holds for the transpose as well. (b) With `S = √U D` the first condition
at the current `𝖪 v` gives `E_D(v) ≤ c √U E_A(v)`, and the bounds of `S` divided by `√U` give the
rest.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace WalkW5

variable {d n : ℕ}

private theorem terminal_nonempty (hd : 1 ≤ d) : Nonempty (Terminal d n) :=
  ⟨⟨⟨0, hd⟩, true, fun _ => ⟨0, by positivity⟩⟩⟩

private theorem energy_le_localNormSq {A : CellMap d n} (hn : IsNetwork A) {U : ℝ} (hU : 1 ≤ U)
    (v : Terminal d n → ℝ) : energy A v ≤ localNormSq U A v := by
  have h1 := hn.energy_nonneg v
  have h2 := areaNormSq_nonneg v
  have h3 : energy A v ≤ U * energy A v := le_mul_of_one_le_left h1 hU
  rw [localNormSq]
  linarith

private theorem companion_self (hd : 1 ≤ d) {c U H : ℝ} (hc : 1 ≤ c) (hU : 1 ≤ U) (hH : 1 ≤ H)
    {A : CellMap d n} (hA : IsRegularCellMap U c H A) : IsCompanion U (2 * c ^ 2) H A A := by
  have hn := hA.isNetwork
  have hi := hA.isIrreducible
  have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH
  set c' : ℝ := 2 * c ^ 2 with hc'
  have hcc : c ≤ c' := by nlinarith
  set M : ℝ := c' * H ^ c' with hM
  have hpow : H ^ c ≤ H ^ c' := Real.rpow_le_rpow_of_exponent_le hH hcc
  have hHc : 1 ≤ H ^ c := Real.one_le_rpow hH (zero_le_one.trans hc)
  have h2M : 2 * (c * H ^ c) ≤ M := by
    have h1 : 2 * c ≤ c' := by nlinarith
    calc 2 * (c * H ^ c) = 2 * c * H ^ c := by ring
      _ ≤ c' * H ^ c' := mul_le_mul h1 hpow (by positivity) (by positivity)
  have hcM : c * H ^ c ≤ M := by
    have : 0 ≤ c * H ^ c := by positivity
    linarith
  have hcomm : ∀ (ℓ v w : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      |commutator A ℓ v ⬝ᵥ w| ≤
        M * b * √(localNormSq U A v) * (√(energy A w) + √(areaNormSq w)) := by
    intro ℓ v w b hb hℓ
    have h1 := hA.bounds.comm ℓ v w b hb hℓ
    have hEv := hn.energy_nonneg v
    have hav := areaNormSq_nonneg v
    have hUE : 0 ≤ U * energy A v := mul_nonneg (zero_le_one.trans hU) hEv
    have h2 : √(U * energy A v * energy A w) ≤ √(localNormSq U A v) * √(energy A w) := by
      rw [Real.sqrt_mul hUE]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      rw [localNormSq]
      linarith
    have h3 : √(areaNormSq v) ≤ √(localNormSq U A v) := by
      refine Real.sqrt_le_sqrt ?_
      rw [localNormSq]
      linarith
    have h4 : √(energy A v) ≤ √(localNormSq U A v) :=
      Real.sqrt_le_sqrt (energy_le_localNormSq hn hU v)
    refine h1.trans ?_
    have h5 : √(U * energy A v * energy A w) + √(areaNormSq v) * √(energy A w) +
        √(areaNormSq w) * √(energy A v) ≤
        2 * (√(localNormSq U A v) * (√(energy A w) + √(areaNormSq w))) := by
      have h6 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (energy A w))
      have h7 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (areaNormSq w))
      have h8 := mul_nonneg (Real.sqrt_nonneg (localNormSq U A v))
        (Real.sqrt_nonneg (areaNormSq w))
      linarith
    refine (mul_le_mul_of_nonneg_left h5 (mul_nonneg (by positivity) hb)).trans ?_
    have h9 := mul_le_mul_of_nonneg_right h2M
      (mul_nonneg hb (mul_nonneg (Real.sqrt_nonneg (localNormSq U A v))
        (add_nonneg (Real.sqrt_nonneg (energy A w)) (Real.sqrt_nonneg (areaNormSq w)))))
    linear_combination h9
  refine ⟨⟨hn, hi, fun ℓ b hb hℓ => ?_⟩, ?_, ?_, hcomm, ?_⟩
  · exact (hA.bounds.voltage ℓ b hb hℓ).trans (mul_le_mul_of_nonneg_right hcM (sq_nonneg _))
  · intro v k hk
    have h0 := PriceN2.price_nonneg hn hi v hk
    have h1 : 1 ≤ √U := Real.one_le_sqrt.2 hU
    have h2 : 1 ≤ c' * √U := one_le_mul_of_one_le_of_one_le (hc.trans hcc) h1
    exact le_mul_of_one_le_left h0 h2
  · intro ℓ v b s hb hℓ hs
    obtain ⟨x⟩ := terminal_nonempty (n := n) hd
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs x)
    have h1 := hA.bounds.product ℓ v b s hb hℓ hs
    have hN : 0 ≤ localNormSq U A v := (hn.energy_nonneg v).trans (energy_le_localNormSq hn hU v)
    refine h1.trans ?_
    rw [← localNormSq]
    have h2 : c * s ^ 2 * energy A v ≤ M * s ^ 2 * localNormSq U A v := by
      have h3 : c ≤ M := (le_mul_of_one_le_right (zero_le_one.trans hc) hHc).trans hcM
      exact mul_le_mul (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
        (energy_le_localNormSq hn hU v) (hn.energy_nonneg v)
        (mul_nonneg (by positivity) (sq_nonneg _))
    have h4 : c * H ^ c * b ^ 2 * localNormSq U A v ≤ M * b ^ 2 * localNormSq U A v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcM (sq_nonneg _)) hN
    have h5 : 0 ≤ M * (2 * s * b) * localNormSq U A v :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hb)) hN
    linear_combination h2 + h4 + h5
  · intro ℓ v w b hb hℓ
    have h1 := hA.transpose.bounds.comm ℓ v w b hb hℓ
    rw [commutator_transpose_dotProduct, abs_neg, energy_transpose]
    rw [commutator_transpose_dotProduct, abs_neg, energy_transpose, energy_transpose] at h1
    have h2 := hA.bounds.comm ℓ w v b hb hℓ
    have hEv := hn.energy_nonneg v
    have hUE : 0 ≤ U * energy A v := mul_nonneg (zero_le_one.trans hU) hEv
    have h3 : √(U * energy A v * energy A w) ≤ √(localNormSq U A v) * √(energy A w) := by
      rw [Real.sqrt_mul hUE]
      refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
      rw [localNormSq]
      linarith [areaNormSq_nonneg v]
    have h4 : √(areaNormSq v) ≤ √(localNormSq U A v) := by
      refine Real.sqrt_le_sqrt ?_
      rw [localNormSq]
      linarith
    have h5 : √(energy A v) ≤ √(localNormSq U A v) :=
      Real.sqrt_le_sqrt (energy_le_localNormSq hn hU v)
    refine h1.trans ?_
    have h6 : √(U * energy A v * energy A w) + √(areaNormSq v) * √(energy A w) +
        √(areaNormSq w) * √(energy A v) ≤
        2 * (√(localNormSq U A v) * (√(energy A w) + √(areaNormSq w))) := by
      have h7 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (energy A w))
      have h8 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg (areaNormSq w))
      have h9 := mul_nonneg (Real.sqrt_nonneg (localNormSq U A v))
        (Real.sqrt_nonneg (areaNormSq w))
      linarith
    refine (mul_le_mul_of_nonneg_left h6 (mul_nonneg (by positivity) hb)).trans ?_
    have h10 := mul_le_mul_of_nonneg_right h2M
      (mul_nonneg hb (mul_nonneg (Real.sqrt_nonneg (localNormSq U A v))
        (add_nonneg (Real.sqrt_nonneg (energy A w)) (Real.sqrt_nonneg (areaNormSq w)))))
    linear_combination h10

private theorem companion_of_scaled {c U H : ℝ} (hc : 1 ≤ c) (hU : 1 ≤ U) (hH : 1 ≤ H)
    (hd : 1 ≤ d) {A D : CellMap d n} (hA : IsRegularCellMap U c H A)
    (hS : IsRegularCellMap 1 c H (√U • D))
    (hle : ∀ v k : Terminal d n → ℝ, IsZeroTotal k → price D v k ≤ c * √U * price A v k) :
    IsCompanion U (2 * c ^ 2) H A D := by
  have hU0 : (0 : ℝ) < U := zero_lt_one.trans_le hU
  set r : ℝ := √U with hr
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 hU
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hrU : r ≤ U := by
    have : r * r = U := Real.mul_self_sqrt hU0.le
    nlinarith
  have hH0 : (0 : ℝ) ≤ H := zero_le_one.trans hH
  have hn : IsNetwork D := by
    have h := hS.isNetwork.smul (inv_nonneg.2 hr0.le)
    rwa [inv_smul_smul₀ hr0.ne'] at h
  have hES : ∀ v : Terminal d n → ℝ, energy (r • D) v = r * energy D v := fun v =>
    energy_smul r D v
  have hi : IsIrreducible D := fun f hf => hS.isIrreducible f (by rw [hES, hf, mul_zero])
  have hAn := hA.isNetwork
  set c' : ℝ := 2 * c ^ 2 with hc'
  have hcc : c ≤ c' := by nlinarith
  set M : ℝ := c' * H ^ c' with hM
  have hpow : H ^ c ≤ H ^ c' := Real.rpow_le_rpow_of_exponent_le hH hcc
  have hHc : 1 ≤ H ^ c := Real.one_le_rpow hH (zero_le_one.trans hc)
  have h2M : 2 * c * (c * H ^ c) ≤ M := by
    calc 2 * c * (c * H ^ c) = c' * H ^ c := by rw [hc']; ring
      _ ≤ c' * H ^ c' := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hcM : c * H ^ c ≤ M :=
    (le_mul_of_one_le_left (by positivity) (by linarith : (1 : ℝ) ≤ 2 * c)).trans h2M
  -- the energy of `D`
  have hED : ∀ v : Terminal d n → ℝ, energy D v ≤ c * r * energy A v := by
    intro v
    have hk : IsZeroTotal (antiPart A *ᵥ v) := PriceN2.isZeroTotal_antiPart_mulVec hAn v
    have h1 := hle v _ hk
    have h2 : price A v (antiPart A *ᵥ v) = energy A v := by
      rw [price, sub_self, PriceN2.dualEnergy_zero hAn, add_zero]
    have h3 : energy D v ≤ price D v (antiPart A *ᵥ v) := by
      obtain ⟨s, hs⟩ := PriceN2.exists_price_solution hn hi v hk
      rw [PriceN2.price_eq_of_solution hn hs]
      exact le_add_of_nonneg_right (hn.energy_nonneg s)
    rw [h2] at h1
    exact h3.trans h1
  have hN : ∀ v : Terminal d n → ℝ, 0 ≤ localNormSq U A v := fun v =>
    (hAn.energy_nonneg v).trans (energy_le_localNormSq hAn hU v)
  have hEDN : ∀ v : Terminal d n → ℝ, energy D v ≤ c * localNormSq U A v := by
    intro v
    refine (hED v).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hc)
    refine (mul_le_mul_of_nonneg_right hrU (hAn.energy_nonneg v)).trans ?_
    rw [localNormSq]
    linarith [areaNormSq_nonneg v]
  -- the commutator, symmetric in the two voltages
  have hsym : ∀ (ℓ v w : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      |commutator D ℓ v ⬝ᵥ w| ≤ c * H ^ c * b *
        ((√(energy D v) + √(areaNormSq v)) * (√(energy D w) + √(areaNormSq w))) := by
    intro ℓ v w b hb hℓ
    have h1 := hS.bounds.comm ℓ v w b hb hℓ
    have h2 : commutator (r • D) ℓ v = r • commutator D ℓ v := by
      simp only [commutator, smul_mulVec, smul_sub, mul_smul_comm]
    rw [h2, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos hr0, one_mul, hES, hES] at h1
    have hEv := hn.energy_nonneg v
    have hEw := hn.energy_nonneg w
    have hsr : √r ≤ r := by
      rw [Real.sqrt_le_left hr0.le]
      nlinarith
    have h3 : √(r * energy D v * (r * energy D w)) = r * (√(energy D v) * √(energy D w)) := by
      rw [show r * energy D v * (r * energy D w) = r ^ 2 * (energy D v * energy D w) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr0.le, Real.sqrt_mul hEv]
    have h4 : ∀ u : Terminal d n → ℝ, √(r * energy D u) ≤ r * √(energy D u) := fun u => by
      rw [Real.sqrt_mul hr0.le]
      exact mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg _)
    refine le_of_mul_le_mul_left ?_ hr0
    refine h1.trans ?_
    rw [h3]
    have h5 := mul_le_mul_of_nonneg_left (h4 w) (Real.sqrt_nonneg (areaNormSq v))
    have h6 := mul_le_mul_of_nonneg_left (h4 v) (Real.sqrt_nonneg (areaNormSq w))
    have h7 : 0 ≤ r * (√(areaNormSq v) * √(areaNormSq w)) :=
      mul_nonneg hr0.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h8 : r * (√(energy D v) * √(energy D w)) + √(areaNormSq v) * √(r * energy D w) +
        √(areaNormSq w) * √(r * energy D v) ≤
        r * ((√(energy D v) + √(areaNormSq v)) * (√(energy D w) + √(areaNormSq w))) := by
      linear_combination h5 + h6 + h7
    refine (mul_le_mul_of_nonneg_left h8 (mul_nonneg (by positivity) hb)).trans (le_of_eq ?_)
    ring
  have hfac : ∀ v : Terminal d n → ℝ,
      √(energy D v) + √(areaNormSq v) ≤ 2 * c * √(localNormSq U A v) := by
    intro v
    have h1 : √(energy D v) ≤ c * √(localNormSq U A v) := by
      refine (Real.sqrt_le_sqrt (hEDN v)).trans ?_
      rw [Real.sqrt_mul (zero_le_one.trans hc)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (zero_le_one.trans hc)]
      nlinarith
    have h2 : √(areaNormSq v) ≤ c * √(localNormSq U A v) := by
      refine (le_mul_of_one_le_left (Real.sqrt_nonneg _) hc).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (zero_le_one.trans hc))
      rw [localNormSq]
      linarith [mul_nonneg hU0.le (hAn.energy_nonneg v)]
    linarith
  have hfin : ∀ (ℓ v w : Terminal d n → ℝ) (b : ℝ), 0 ≤ b → HasLipBound ℓ b →
      c * H ^ c * b *
          ((√(energy D v) + √(areaNormSq v)) * (√(energy D w) + √(areaNormSq w))) ≤
        M * b * √(localNormSq U A v) * (√(energy D w) + √(areaNormSq w)) := by
    intro ℓ v w b hb _
    have hw : 0 ≤ √(energy D w) + √(areaNormSq w) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hfac v) hw)
      (mul_nonneg (show 0 ≤ c * H ^ c by positivity) hb)
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right h2M
      (mul_nonneg hb (mul_nonneg (Real.sqrt_nonneg (localNormSq U A v)) hw))
    linear_combination h2
  refine ⟨⟨hn, hi, fun ℓ b hb hℓ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h1 := hS.bounds.voltage ℓ b hb hℓ
    have h2 : price (r • D) ℓ 0 = r * price D ℓ 0 := by
      conv_lhs => rw [← smul_zero r]
      exact PriceN2.price_smul D ℓ 0 hr0.le
    have h3 : 0 ≤ price D ℓ 0 := PriceN2.price_nonneg hn hi ℓ (by simp [IsZeroTotal])
    rw [h2] at h1
    exact ((le_mul_of_one_le_left h3 hr1).trans h1).trans
      (mul_le_mul_of_nonneg_right hcM (sq_nonneg _))
  · intro v k hk
    exact (hle v k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcc hr0.le) (PriceN2.price_nonneg hAn hA.isIrreducible v hk))
  · intro ℓ v b s hb hℓ hs
    obtain ⟨x⟩ := terminal_nonempty (n := n) hd
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs x)
    have h1 := hS.bounds.product ℓ v b s hb hℓ hs
    rw [hES, hES, one_mul] at h1
    have hEv := hn.energy_nonneg v
    have hav := areaNormSq_nonneg v
    -- the area norm, after division by `r`
    set a : ℝ := areaNormSq v / r with ha
    have ha0 : 0 ≤ a := div_nonneg hav hr0.le
    have har : areaNormSq v = r * a := by rw [ha]; field_simp
    have h2 : energy D (ℓ * v) ≤ c * s ^ 2 * energy D v +
        c * H ^ c * b ^ 2 * (energy D v + a) := by
      refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hr0
      rw [har]
      ring
    have h3 : energy D v + a ≤ c * localNormSq U A v := by
      have h4 : a ≤ c * areaNormSq v :=
        (div_le_self hav hr1).trans (le_mul_of_one_le_left hav hc)
      have h5 : energy D v ≤ c * (U * energy A v) := by
        refine (hED v).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrU (hAn.energy_nonneg v))
          (zero_le_one.trans hc)
      rw [localNormSq]
      linear_combination h4 + h5
    have hNv := hN v
    have h6 : c * s ^ 2 * energy D v ≤ M * s ^ 2 * localNormSq U A v := by
      have h7 : c * c ≤ M := by
        refine le_trans ?_ h2M
        have : c * c ≤ c * (c * H ^ c) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans hc) hHc)
            (zero_le_one.trans hc)
        refine this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have h8 := mul_le_mul_of_nonneg_left (hEDN v)
        (mul_nonneg (zero_le_one.trans hc) (sq_nonneg s))
      have h9 := mul_le_mul_of_nonneg_right h7 (mul_nonneg (sq_nonneg s) hNv)
      linear_combination h8 + h9
    have h10 : c * H ^ c * b ^ 2 * (energy D v + a) ≤ M * b ^ 2 * localNormSq U A v := by
      have h11 := mul_le_mul_of_nonneg_left h3
        (mul_nonneg (show 0 ≤ c * H ^ c by positivity) (sq_nonneg b))
      have h12 : c * (c * H ^ c) ≤ M :=
        (mul_le_mul_of_nonneg_right (by linarith : c ≤ 2 * c) (by positivity)).trans h2M
      have h13 := mul_le_mul_of_nonneg_right h12 (mul_nonneg (sq_nonneg b) hNv)
      linear_combination h11 + h13
    have h14 : 0 ≤ M * (2 * s * b) * localNormSq U A v :=
      mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hb)) hNv
    linear_combination h2 + h6 + h10 + h14
  · intro ℓ v w b hb hℓ
    exact (hsym ℓ v w b hb hℓ).trans (hfin ℓ v w b hb hℓ)
  · intro ℓ v w b hb hℓ
    rw [commutator_transpose_dotProduct, abs_neg, energy_transpose]
    refine (hsym ℓ w v b hb hℓ).trans (le_of_eq_of_le ?_ (hfin ℓ v w b hb hℓ))
    ring

end WalkW5

theorem CompanionInstances.proof : CompanionInstances.Stmt := by
  intro d c hd hc
  refine ⟨2 * c ^ 2, by nlinarith, fun n U H hU hH A hA => ?_⟩
  exact ⟨WalkW5.companion_self hd hc hU hH hA,
    fun D hS hle => WalkW5.companion_of_scaled hc hU hH hd hA hS hle⟩

end HDHC
