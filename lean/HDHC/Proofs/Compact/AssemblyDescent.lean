module

public import HDHC.Statements.Compact.CompactDescent
public import HDHC.Statements.Compact.CompactFour
public import HDHC.Statements.Compact.CompactMono
public import HDHC.Statements.Compact.CompactStartFour
public import HDHC.Statements.Compact.CompactStep
public import HDHC.Statements.Compact.LongGain

/-!
# Assembly of the induction on `β`
-/

@[expose] public section

namespace HDHC

theorem compactDescent_of (hmono : CompactMono.Stmt) (hstep : CompactStep.Stmt) :
    CompactDescent.Stmt := by
  intro d 𝔟 E₀ β₀ B e m₀ k D hd hκ hE₀ hβ₀ hB hle hm hD hgain hsum hstart
  have key : ∀ j : ℕ, CompactBound d 𝔟 E₀
      (max β₀ (B - ∑ i ∈ Finset.range j, D (m₀ + i * (d + 3)))) e (m₀ + j * (d + 3)) := by
    intro j
    induction j with
    | zero => simpa [max_eq_right hle] using hstart
    | succ j ih =>
      set s : ℝ := ∑ i ∈ Finset.range j, D (m₀ + i * (d + 3)) with hs
      set m : ℕ := m₀ + j * (d + 3) with hmdef
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => (hD _).le
      have hm' : m₀ + (j + 1) * (d + 3) = m + d + 3 := by rw [hmdef]; ring
      rw [Finset.sum_range_succ, ← hs, ← hmdef, hm']
      have hDm := hD m
      rcases le_or_gt (B - s) β₀ with h | h
      · rw [max_eq_left h] at ih
        rw [max_eq_left (by linarith)]
        exact hmono d 𝔟 E₀ β₀ β₀ e e m _ hd hE₀ hβ₀ hβ₀ le_rfl le_rfl (by omega) ih
      · rw [max_eq_right h.le] at ih
        have hsh : IsShape (B - s) e :=
          ⟨by linarith [hβ₀.half_lt], by linarith [hB.le_four], hB.quarter_le, hB.le_half⟩
        obtain ⟨η, g, hη, hη1, h1, h3, h4, hG⟩ :=
          hgain (B - s) m h (by linarith) (by omega) ih
        have hmin : max β₀ (B - (s + D m)) = B - s - min (D m) (B - s - β₀) := by
          rcases le_total (D m) (B - s - β₀) with h' | h'
          · rw [min_eq_left h', max_eq_right (by linarith)]; ring
          · rw [min_eq_right h', max_eq_left (by linarith)]; ring
        rw [hmin]
        exact hstep d 𝔟 E₀ (B - s) e η g _ m hd hκ hE₀ hsh (by omega) hη hη1
          (lt_min hDm (by linarith)) (by linarith [min_le_left (D m) (B - s - β₀)]) h3 h4 ih hG
  have h := key k
  rwa [max_eq_left (by linarith)] at h

theorem compactFour_of (hmono : CompactMono.Stmt) (hstart : CompactStartFour.Stmt)
    (hgain : LongGain.Stmt) (hdesc : CompactDescent.Stmt) : CompactFour.Stmt := by
  intro d β₀ hd hβ₀ hβ₀'
  set δ₀ : ℝ := min (1 / 40) ((2 * β₀ - 1) / 20) with hδ₀
  have hδpos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  set D : ℝ := (2 * β₀ - 1) * (δ₀ / 1000) / 100 with hDdef
  have hDpos : 0 < D := by
    have : 0 < 2 * β₀ - 1 := by linarith
    positivity
  obtain ⟨k, hk⟩ := exists_nat_ge ((3 - β₀) / D)
  rw [div_le_iff₀ hDpos] at hk
  refine ⟨2 + k * (d + 3), by omega, fun 𝔟 E₀ hκ hE₀ e he he' => ?_⟩
  have h4 : IsShape β₀ (1 / 4) := ⟨hβ₀, by linarith, le_rfl, by norm_num⟩
  refine hmono d 𝔟 E₀ β₀ β₀ (1 / 4) e _ _ (by omega) hE₀ h4 ⟨hβ₀, by linarith, he, he'⟩ le_rfl he
    le_rfl ?_
  refine hdesc d 𝔟 E₀ β₀ 3 (1 / 4) 2 k (fun _ => D) (by omega) hκ hE₀ h4
    ⟨by norm_num, by norm_num, le_rfl, by norm_num⟩ hβ₀' le_rfl (fun _ => hDpos) ?_
    (by simpa using hk) (hstart d 𝔟 E₀ hd hκ hE₀)
  intro β m hβ hβ3 hm hC
  have hsh : IsShape β (1 / 4) := ⟨by linarith, by linarith, le_rfl, by norm_num⟩
  have hG := hgain d 𝔟 E₀ β (1 / 4) m hd hκ hE₀ hsh hβ3 hm hC
  set δ : ℝ := min (1 / 40) ((2 * β - 1) / 20) with hδ
  have h1 : δ₀ ≤ δ := min_le_min le_rfl (by linarith)
  have h2 : δ ≤ 1 / 40 := min_le_left _ _
  have h3 : δ ≤ (2 * β - 1) / 20 := min_le_right _ _
  have h5 : 0 < δ := hδpos.trans_le h1
  refine ⟨δ / 1000, δ / 11, by positivity, by linarith, ?_, by nlinarith, by linarith, hG⟩
  have : (2 * β₀ - 1) * δ₀ ≤ (2 * β - 1) * δ :=
    mul_le_mul (by linarith) h1 hδpos.le (by linarith)
  have : 0 < (2 * β₀ - 1) * δ₀ := mul_pos (by linarith) hδpos
  rw [hDdef]
  linarith

end HDHC
