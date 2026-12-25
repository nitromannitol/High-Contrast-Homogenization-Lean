module

public import HDHC.Defs.Compact.SanityCarrier
public import HDHC.Statements.Compact.ChainExistence
public import HDHC.Statements.Compact.CompactOneRadius
public import HDHC.Statements.Compact.CompactStep
public import HDHC.Statements.Compact.FirstMomentSmaller
public import HDHC.Statements.Compact.MomentAmplification
public import HDHC.Statements.Compact.PreliminaryMoments

/-!
# Assembly of the induction step

It fixes the order of the constants: `N` from C22, then `c`, then one `E`, then the support
exponent, then the moment and the loss.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

/-- The shortest radius is homogeneous. -/
theorem HasRadiusGE.smul {d : ℕ} {L : Mat d} {ρ : ℝ} (h : HasRadiusGE L ρ) (t : ℝ) :
    HasRadiusGE (t • L) (t * ρ) := by
  intro w
  have hq : vecNormSq ((t • L) *ᵥ w) = t ^ 2 * vecNormSq (L *ᵥ w) := by
    simp only [vecNormSq, vecDot, smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hq, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h w) (sq_nonneg t)

/-- A smaller number is also a bound for the shortest radius. -/
theorem HasRadiusGE.of_le {d : ℕ} {L : Mat d} {ρ ρ' : ℝ} (h : HasRadiusGE L ρ) (h0 : 0 ≤ ρ')
    (hle : ρ' ≤ ρ) : HasRadiusGE L ρ' := by
  intro w
  have hw : 0 ≤ vecNormSq w := by
    simp only [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle 2) hw).trans (h w)

/-- Cutoffs of a high order are cutoffs of a low order. -/
theorem IsCutoff.of_le {d m m' : ℕ} {L : Mat d} {x₀ : Vec d} {θ : Vec d → ℝ}
    (h : IsCutoff L x₀ m' θ) (hm : m ≤ m') : IsCutoff L x₀ m θ where
  contDiff := h.contDiff
  hasCompactSupport := h.hasCompactSupport
  support := h.support
  deriv_le := fun k hk => h.deriv_le k (hk.trans hm)

theorem compactStep_of (hch : ChainExistence.Stmt) (hone : CompactOneRadius.Stmt)
    (hfirst : FirstMomentSmaller.Stmt) (hpre : PreliminaryMoments.Stmt)
    (hamp : MomentAmplification.Stmt) : CompactStep.Stmt := by
  intro d 𝔟 E₀ β e η g Δ m₀ hd hκ hE₀ hβ hm hη hη1 hΔ h1 h3 h4 hC hG
  obtain ⟨cN, hcN⟩ := hch d 𝔟 hd hκ
  have hβ0 : 0 < β := by linarith [hβ.half_lt]
  have h2 : 3 * Δ < β - 1 / 2 := by nlinarith [hβ.half_lt]
  have h2' : 3 * Δ < β * η := by nlinarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hcle : ∀ c, 1 ≤ c → ∀ N, c ≤ cN c N := fun c hc N => by
    simpa [hcN.zero c hc] using hcN.mono c hc (Nat.zero_le N)
  obtain ⟨N, hfirst⟩ :=
    hfirst d 𝔟 E₀ cN β e η g Δ m₀ hd hκ hE₀ hcN hβ hm hη hη1 hΔ h1 h3 h4 hC hG
  have hβ' : IsShape (β - Δ) e :=
    ⟨by linarith, by linarith [hβ.le_four], hβ.quarter_le, hβ.le_half⟩
  refine hone d 𝔟 E₀ (β - Δ) e (m₀ + d + 3) hd hE₀ hβ' fun c hc => ?_
  set ξ : ℝ := 3 * Δ / β with hξdef
  have hξ0 : 0 < ξ := by positivity
  have hξη : ξ < 1 := by rw [hξdef, div_lt_one hβ0]; nlinarith
  have hβξ : β * ξ = 3 * Δ := by rw [hξdef]; field_simp
  have hξd : ξ < d * (2 * Δ) := by
    rw [hξdef, div_lt_iff₀ hβ0]
    nlinarith [hβ.half_lt, mul_pos hΔ hβ0, mul_le_mul_of_nonneg_right hd3 (mul_pos hΔ hβ0).le]
  set E : ℝ := max (E₀ e (cN c N)) (E₀ e (cN c 1))
  have hEc : E₀ e c ≤ E := (hE₀.mono e c _ hc (hcle c hc N)).trans (le_max_left _ _)
  refine ⟨E, hEc, ?_⟩
  obtain ⟨G₁, hG₁, hfirst⟩ := hfirst c E hc (le_max_left _ _)
  obtain ⟨G₂, hG₂, hpre⟩ :=
    hpre d 𝔟 E₀ cN β e ξ m₀ hd hκ hE₀ hcN hβ hm hξ0 hξη hC c E hc (le_max_right _ _)
  have hf : ∀ δ : ℝ, ∃ C : ℝ, 0 < δ → _ := fun δ => by
    by_cases hδ : 0 < δ
    · obtain ⟨C, _, hC⟩ := hfirst δ hδ
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hδ⟩
  have hp : ∀ q δ : ℝ, ∃ C : ℝ, 1 ≤ q → 0 < δ → _ := fun q δ => by
    by_cases hδ : 1 ≤ q ∧ 0 < δ
    · obtain ⟨C, _, hC⟩ := hpre q δ hδ.1 hδ.2
      exact ⟨C, fun _ _ => hC⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hδ⟩
  choose prof₁ hf using hf
  choose prof₂ hp using hp
  set G : ℝ := max G₁ G₂
  have hG0 : 0 ≤ G := hG₁.trans (le_max_left _ _)
  refine ⟨G + 2, by linarith, fun q δ hq hδ => ?_⟩
  obtain ⟨C, hC0, hamp⟩ := hamp d 𝔟 c (2 * Δ) ξ G (m₀ + d + 3) prof₁ prof₂ (by omega) hc
    (by linarith) hξ0.le hξd hG0 q δ hq hδ
  refine ⟨C, hC0, fun n S _ _ V K hn hK hV F hF x₀ b θ hθ => ?_⟩
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  obtain ⟨hS, hrad, -⟩ := hE₀.one_level β e c E hβ hc hEc n S V K hn hK hV F hF
  set r : ℝ := F.radius (β - Δ) e E K with hr
  have hSpos : 0 < F.radius β e E K := (Real.rpow_pos_of_pos hU0 β).trans_le hS
  have hrS : r = F.U ^ (-Δ) * F.radius β e E K := F.radius_sub hU0 β Δ e E K
  have hrpos : 0 < r := by rw [hrS]; positivity
  have hr₁ : r * F.U ^ (-(2 * Δ)) = F.radius β e E K * F.U ^ (-(3 * Δ)) := by
    rw [hrS, show -(3 * Δ) = -Δ + -(2 * Δ) by ring, Real.rpow_add hU0]
    ring
  have hr₁pos : 0 ≤ r * F.U ^ (-(2 * Δ)) := by positivity
  have hΓ : ∀ G', G' ≤ G → (2 * K) ^ G' ≤ (2 * K) ^ G := fun G' h =>
    Real.rpow_le_rpow_of_exponent_le h2K h
  have hrad₁ : HasRadiusGE ((r * F.U ^ (-(2 * Δ))) • F.A) 1 := by
    have h := hrad.smul (F.U ^ (-(3 * Δ)))
    rw [Level.L, smul_smul, mul_comm, ← hr₁] at h
    refine h.of_le zero_le_one ?_
    have hpow : 1 ≤ F.U ^ (-(3 * Δ)) * F.U ^ β := by
      rw [← Real.rpow_add hU0]
      exact Real.one_le_rpow hF.one_le (by linarith)
    nlinarith
  have hmain := hamp n S V K hn hK hV F hF r hrpos hrad₁ (fun δ' hδ' x₁ θ₁ b₁ hθ₁ => ?_)
    (fun q' δ' hq' hδ' x₁ θ₁ b₁ hθ₁ => ?_) x₀ θ b hθ
  · refine le_trans ?_ hmain
    unfold lqNorm
    gcongr with x
    refine localMin_anti F x hrpos.le (by positivity) ?_ x₀ θ b
    have h1 : 1 ≤ (2 * K) ^ G := Real.one_le_rpow h2K hG0
    rw [Real.rpow_add (by linarith), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    push_cast
    nlinarith [mul_le_mul h2K h2K zero_le_one (by linarith)]
  · have h := hf δ' hδ' n S V K hn hK hV F hF x₁ θ₁ b₁ (by rw [← hr₁]; exact hθ₁)
    rw [← hr₁] at h
    refine le_trans (lintegral_mono fun x => ?_) h
    exact localMin_anti F x hr₁pos (by positivity) (hΓ _ (le_max_left _ _)) x₁ θ₁ b₁
  · have h := hp q' δ' hq' hδ' n S V K hn hK hV F hF x₁ θ₁ b₁
      (by rw [hβξ, ← hr₁]; exact hθ₁.of_le (by omega))
    simp only [hβξ, ← hr₁] at h
    refine le_trans ?_ h
    unfold lqNorm
    gcongr with x
    exact localMin_anti F x hr₁pos (by positivity) (hΓ _ (le_max_right _ _)) x₁ θ₁ b₁

end HDHC
