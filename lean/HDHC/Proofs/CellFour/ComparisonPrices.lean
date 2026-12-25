module

public import HDHC.Proofs.Network.Prices
public import HDHC.Statements.CellFour.ComparisonPrices

/-!
# The comparison (4.3) with a general constant

The argument is that of `ReductionPrices_of` with `C₀` in place of 32.
-/

@[expose] public section

open Matrix

namespace HDHC

theorem ComparisonPrices_of (hdual : PriceDuality.Stmt) (hval : PriceValues.Stmt)
    (hdef : PriceDefect.Stmt) :
    ComparisonPrices.Stmt := by
  intro X _ C U W hC hU hUW ΛU ΛW nU iU nW iW h
  have hC0 : 0 < C := by linarith
  have hU0 : 0 < U := by linarith
  have hW0 : 0 < W := by linarith
  set u := √U with hu
  set w := √W with hw
  have hu0 : 0 < u := Real.sqrt_pos.2 hU0
  have hw0 : 0 < w := Real.sqrt_pos.2 hW0
  set s := √(W / U) with hs
  have hsuw : s = w / u := Real.sqrt_div hW0.le U
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 ((one_le_div hU0).2 hUW.le)
  have hs0 : 0 < s := by linarith
  have eU := fun f : X → ℝ => nU.energy_nonneg f
  have eW := fun f : X → ℝ => nW.energy_nonneg f
  have hB : ∀ z f : X → ℝ, (pairing ΛU z f + pairing ΛW f z) ^ 2 ≤
      4 * C * s * (energy ΛW z * energy ΛU f) := by
    intro z f
    have h1 : (u * (pairing ΛU z f + pairing ΛW f z)) ^ 2 ≤
        4 * (C * w * energy ΛW z) * (u * energy ΛU f) := by
      refine sq_le_of_forall_nonneg (mul_nonneg (by positivity) (eW z)) fun x y => ?_
      have h2 := h (x • z) (y • f)
      have hp : ∀ (Λ : Matrix X X ℝ) (p q : ℝ) (g k : X → ℝ),
          pairing Λ (p • g) (q • k) = p * q * pairing Λ g k := by
        intro Λ p q g k
        simp only [pairing_eq_dotProduct, mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        ring
      simp only [energy, pairing_smul, hp] at h2 ⊢
      have h3 : u / w * (y * x * (w * pairing ΛW f z)) = u * (y * x * pairing ΛW f z) := by
        field_simp
      rw [h3] at h2
      linarith
    have h4 : w = s * u := by rw [hsuw]; field_simp
    rw [h4, mul_pow] at h1
    have h5 : u ^ 2 * (pairing ΛU z f + pairing ΛW f z) ^ 2 ≤
        u ^ 2 * (4 * C * s * (energy ΛW z * energy ΛU f)) := by linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hA : ∀ f : X → ℝ, energy ΛU f ≤ 4 * C * s * energy ΛW f ∧
      energy ΛW f ≤ 4 * C * s * energy ΛU f := by
    intro f
    have h1 := hB f f
    change (energy ΛU f + energy ΛW f) ^ 2 ≤ _ at h1
    have a0 := eU f
    have b0 := eW f
    constructor
    · rcases a0.eq_or_lt with h2 | h2
      · rw [← h2]; positivity
      · refine le_of_mul_le_mul_right ?_ h2
        nlinarith
    · rcases b0.eq_or_lt with h2 | h2
      · rw [← h2]; positivity
      · refine le_of_mul_le_mul_right ?_ h2
        nlinarith
  have hw1 : ∀ x : ℝ, 0 ≤ x → 4 * C * s * x ≤ 64 * C * s * x := fun x hx => by
    have : 0 ≤ C * s * x := by positivity
    linarith
  refine ⟨fun f => ⟨(hA f).1.trans (hw1 _ (eW f)), (hA f).2.trans (hw1 _ (eU f))⟩,
    fun z f => ?_, ?_⟩
  · refine abs_le_of_sq_le_sq ?_ (by positivity) |>.trans le_rfl
    rw [mul_pow, mul_pow, Real.sq_sqrt hs0.le, Real.sq_sqrt (mul_nonneg (eW z) (eU f))]
    refine (hB z f).trans ?_
    have h1 : 0 ≤ s * (energy ΛW z * energy ΛU f) :=
      mul_nonneg hs0.le (mul_nonneg (eW z) (eU f))
    have h2 : 4 * C ≤ (64 * C) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 h1
    linarith
  -- the pairing of two pairs
  have hJ : ∀ f h' z k : X → ℝ, IsZeroTotal h' → IsZeroTotal k →
      pairPairing f h' z k ^ 2 ≤ 64 * C * s * (price ΛU f h' * price ΛW z k) := by
    intro f h' z k hh hk
    obtain ⟨hp, -, -, -⟩ := hdual X ΛU nU iU f h' hh
    obtain ⟨hq, -, -, -⟩ := hdual X ΛW nW iW z k hk
    have eSU : energy ΛU f ≤ price ΛU f h' := ((hval X ΛU nU iU).1 f).2.2.2 ⟨h', hh, rfl⟩
    have eSW : energy ΛW z ≤ price ΛW z k := ((hval X ΛW nW iW).1 z).2.2.2 ⟨k, hk, rfl⟩
    have h1 := hdef X ΛU nU iU f h' z hh
    have h2 := hdef X ΛW nW iW z k f hk
    have h3 := hB z f
    have h4 : pairPairing f h' z k = (h' - ΛU *ᵥ f) ⬝ᵥ z + (k - ΛW *ᵥ z) ⬝ᵥ f +
        (pairing ΛU z f + pairing ΛW f z) := by
      simp only [pairPairing, pairing_eq_dotProduct, sub_dotProduct]
      rw [dotProduct_comm f k, dotProduct_comm z (ΛU *ᵥ f), dotProduct_comm f (ΛW *ᵥ z)]
      ring
    rw [h4]
    set a₁ := (h' - ΛU *ᵥ f) ⬝ᵥ z
    set a₂ := (k - ΛW *ᵥ z) ⬝ᵥ f
    set a₃ := pairing ΛU z f + pairing ΛW f z
    set q := s * (price ΛU f h' * price ΛW z k) with hqdef
    have hq0 : 0 ≤ q := by positivity
    have hq1 : 0 ≤ C * q := by positivity
    have hq2 : C * q = C * (s * (price ΛU f h' * price ΛW z k)) := rfl
    have g1 : a₁ ^ 2 ≤ 8 * C * q := h1.trans <| by
      have := mul_le_mul_of_nonneg_left ((hA z).1.trans
        (mul_le_mul_of_nonneg_left eSW (by positivity))) hp
      linarith
    have g2 : a₂ ^ 2 ≤ 8 * C * q := h2.trans <| by
      have := mul_le_mul_of_nonneg_left ((hA f).2.trans
        (mul_le_mul_of_nonneg_left eSU (by positivity))) hq
      linarith
    have g3 : a₃ ^ 2 ≤ 4 * C * q := h3.trans <| by
      have h5 := mul_le_mul eSW eSU (eU f) hq
      have := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC0.le hs0.le)
      linarith
    linarith [sq_nonneg (a₁ - a₂), sq_nonneg (3 * a₁ - 4 * a₃), sq_nonneg (3 * a₂ - 4 * a₃)]
  intro f h' hh
  constructor
  · obtain ⟨v, k, hk, hle, heq⟩ := (hdual X ΛU nU iU f h' hh).2.1.1
    have h1 := hJ v k f h' hk hh
    have h2 : pairPairing v k f h' = pairPairing f h' v k := by
      simp only [pairPairing]
      rw [dotProduct_comm v h', dotProduct_comm k f, add_comm]
    rw [h2, ← heq] at h1
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_right hle (hdual X ΛW nW iW f h' hh).1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 64 * C * s)
    linarith
  · obtain ⟨v, k, hk, hle, heq⟩ := (hdual X ΛW nW iW f h' hh).2.1.1
    have h1 := hJ f h' v k hh hk
    rw [← heq] at h1
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left hle (hdual X ΛU nU iU f h' hh).1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 64 * C * s)
    linarith

end HDHC
