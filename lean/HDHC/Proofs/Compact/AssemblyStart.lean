module

public import HDHC.Proofs.Compact.AssemblyStep
public import HDHC.Statements.Compact.CompactStart
public import HDHC.Statements.Compact.CompactStartFour
public import HDHC.Statements.Compact.FlatFour
public import HDHC.Statements.Compact.FlatPriceMoments
public import HDHC.Statements.Compact.StartFirstMoment

/-!
# Assembly of the starting case
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC

theorem compactStart_of (hone : CompactOneRadius.Stmt) (hfirst : StartFirstMoment.Stmt)
    (hflat : FlatPriceMoments.Stmt) (hamp : MomentAmplification.Stmt) : CompactStart.Stmt := by
  intro d 𝔟 E₀ β e s b₀ hd hE₀ hβ hs hb₀ hβs hF hdec
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hb0 : 0 < b₀ := lt_trans (by positivity) hb₀
  have hdb : 1 < d * b₀ := by rwa [div_lt_iff₀ hd0, mul_comm] at hb₀
  obtain ⟨G, hG, hfirst⟩ := hfirst d hd
  refine hone d 𝔟 E₀ β e 2 hd hE₀ hβ fun c hc => ⟨E₀ e c, le_rfl, ?_⟩
  obtain ⟨a, θ₀, ha, hθ, s', k, C₀, δ₁, cw, hk, hδ₁, -, hdec⟩ := hdec c hc
  have hfirst := hfirst 𝔟 E₀ β e s b₀ c (E₀ e c) hE₀ hβ hs hb0 hβs hc le_rfl (hF c hc) s' a C₀ δ₁
    (k + θ₀) cw ha hδ₁
  have hf : ∀ δ : ℝ, ∃ C : ℝ, 0 < δ → _ := fun δ => by
    by_cases hδ : 0 < δ
    · obtain ⟨C, _, hC⟩ := hfirst δ hδ
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hδ⟩
  have hp : ∀ q : ℝ, ∃ C : ℝ, 1 ≤ q → _ := fun q => by
    by_cases hq : 1 ≤ q
    · obtain ⟨C, _, hC⟩ := hflat d 𝔟 c q hd hc hq
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose prof₁ hf using hf
  choose prof₂ hp using hp
  refine ⟨G + 2, by linarith, fun q δ hq hδ => ?_⟩
  obtain ⟨C, hC0, hamp⟩ := hamp d 𝔟 c b₀ 1 G 2 prof₁ (fun q _ => prof₂ q) (by omega) hc
    hb0 zero_le_one hdb hG q δ hq hδ
  refine ⟨C, hC0, fun n S _ _ V K hn hK hV F hF' x₀ b θ hθ' => ?_⟩
  have hU0 : 0 < F.U := lt_of_lt_of_le one_pos hF'.one_le
  have h2K : (1 : ℝ) ≤ 2 * K := by linarith
  obtain ⟨hS, hrad, -⟩ := hE₀.one_level β e c _ hβ hc le_rfl n S V K hn hK hV F hF'
  set r : ℝ := F.radius β e (E₀ e c) K with hr
  have hrpos : 0 < r := (Real.rpow_pos_of_pos hU0 β).trans_le hS
  have hr₁pos : 0 < r * F.U ^ (-b₀) := by positivity
  have hrad₁ : HasRadiusGE ((r * F.U ^ (-b₀)) • F.A) 1 := by
    have h := hrad.smul (F.U ^ (-b₀))
    rw [Level.L, smul_smul, mul_comm, ← hr] at h
    refine h.of_le zero_le_one ?_
    have hpow : 1 ≤ F.U ^ (-b₀) * F.U ^ β := by
      rw [← Real.rpow_add hU0]
      exact Real.one_le_rpow hF'.one_le (by linarith)
    nlinarith
  obtain ⟨m, κ₀, hm, hD⟩ := hdec n S V K hn hK hV F hF'
  have h1 : 1 ≤ (2 * K) ^ k := Real.one_le_rpow h2K hk
  have h2 : 1 ≤ F.U ^ θ₀ := Real.one_le_rpow hF'.one_le hθ
  have hT1 : 1 ≤ (2 * K) ^ k * F.U ^ θ₀ := one_le_mul_of_one_le_of_one_le h1 h2
  have hT2 : (2 * K) ^ k * F.U ^ θ₀ ≤ (2 * K * F.U) ^ (k + θ₀) := by
    have hKU : 2 * K ≤ 2 * K * F.U := le_mul_of_one_le_right (by linarith) hF'.one_le
    have hUK : F.U ≤ 2 * K * F.U := le_mul_of_one_le_left hU0.le h2K
    rw [Real.rpow_add (by positivity)]
    gcongr
  have hmain := hamp n S V K hn hK hV F hF' r hrpos hrad₁ (fun δ' hδ' x₁ θ₁ b₁ hθ₁ =>
    hf δ' hδ' n S V K hn hK F m κ₀ _ hm hT1 hT2 hD x₁ θ₁ b₁ hθ₁)
    (fun q' δ' hq' hδ' x₁ θ₁ b₁ hθ₁ => ?_) x₀ θ b hθ'
  · refine le_trans ?_ hmain
    unfold lqNorm
    gcongr with x
    refine localMin_anti F x hrpos.le (by positivity) ?_ x₀ θ b
    have h1 : 1 ≤ (2 * K) ^ G := Real.one_le_rpow h2K hG
    rw [Real.rpow_add (by linarith), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    push_cast
    nlinarith [mul_le_mul h2K h2K zero_le_one (by linarith)]
  · refine (hp q' hq' n S V K hn hK hV F hF' _ ((2 * K) ^ G) x₁ θ₁ b₁ hr₁pos hrad₁
      (hθ₁.of_le (by omega))).trans ?_
    have h3 : 1 ≤ F.U ^ δ' := Real.one_le_rpow hF'.one_le hδ'.le
    rw [lossFactor, Real.rpow_one, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact le_mul_of_one_le_right (by positivity) h3

theorem compactStartFour_of (hstart : CompactStart.Stmt) (hflat : FlatFour.Stmt)
    (hdec : LevelDecay.Stmt) : CompactStartFour.Stmt := by
  intro d 𝔟 E₀ hd _ hE₀
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  refine hstart d 𝔟 E₀ 3 (1 / 4) (13 / 8) (1 / 2) (by omega) hE₀
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ (by norm_num) ?_ (by norm_num)
    (fun c hc => hflat d 𝔟 c hd hc)
    fun c hc => ⟨1 / 2, 3, by norm_num, by norm_num,
      hdec d 𝔟 c (1 / 2) 3 (by omega) hc (by norm_num) (lt_min (by norm_num) (by linarith)) ?_⟩
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

end HDHC
