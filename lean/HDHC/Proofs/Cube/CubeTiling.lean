module

public import HDHC.Proofs.Cube.CubeWellPosed
public import HDHC.Proofs.Network.PriceValues
public import HDHC.Statements.Cube.CubeTiling

/-!
# Translated and tiled cubes

Target `CubeTiling.Stmt`, addition to node D2.8-wp.

A translation of the cells adds a constant to the voltage of each cell, which does not change the
price. Minimizers on the small cubes paste to an admissible pair on the large cube.
-/

@[expose] public section

namespace HDHC

namespace CubeQ1

variable {d n : ℕ} {Λ : (Fin d → ℤ) → CellMap d n}

theorem mem_cubeCells {z₀ z : Fin d → ℤ} {L : ℕ} :
    z ∈ cubeCells z₀ L ↔ ∀ i, z₀ i ≤ z i ∧ z i < z₀ i + L := by
  simp [cubeCells]

theorem card_cubeCells (z₀ : Fin d → ℤ) (L : ℕ) : (cubeCells z₀ L).card = L ^ d := by
  simp [cubeCells, Fintype.card_piFinset]

/-- A price on `F'` is a price on its translate `F`, for the translated maps. -/
theorem mem_admissiblePrices_translate (w : Fin d → ℤ) {F F' : Finset (Fin d → ℤ)}
    (hF : ∀ z, z ∈ F ↔ z + w ∈ F') {b : BlockVec d} (hΛ : ∀ z ∈ F', IsNetwork (Λ z)) {r : ℝ}
    (hr : r ∈ admissiblePrices Λ F' b) : r ∈ admissiblePrices (fun z => Λ (z + w)) F b := by
  obtain ⟨f, h, H, rfl⟩ := hr
  have e : F' = F.map (addRightEmbedding w) := by
    ext z
    simp only [Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hz; exact ⟨z - w, (hF _).2 (by simpa using hz), by simp⟩
    · rintro ⟨y, hy, rfl⟩; exact (hF y).1 hy
  have hfl : ∀ (z : Fin d → ℤ) (x : Terminal d n),
      flatVolt b.1 (z + w) x = flatVolt b.1 z x + vecDot b.1 (intVec w) := fun z x => by
    simp only [flatVolt, vecDot, intVec, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun z x => f (z + w) x + -vecDot b.1 (intVec w), fun z => h (z + w), ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · exact fun z hz => H.zeroTotal _ ((hF z).1 hz)
  · intro z hz x hx
    have hx' := (hF _).1 hx
    rw [add_right_comm] at hx'
    have := H.voltage_shared _ ((hF z).1 hz) x hx'
    rw [add_right_comm, this]
  · intro z hz x hx
    have hx' := (hF _).1 hx
    rw [add_right_comm] at hx'
    have := H.current_shared _ ((hF z).1 hz) x hx'
    rw [add_right_comm, this]
  · intro z hz x hx
    have hx' : z + w + x.step ∉ F' := fun h => hx ((hF _).2 (by rwa [add_right_comm]))
    rw [H.voltage_exterior _ ((hF z).1 hz) x hx', hfl]; ring
  · intro z hz x hx
    have hx' : z + w + x.step ∉ F' := fun h => hx ((hF _).2 (by rwa [add_right_comm]))
    exact H.current_exterior _ ((hF z).1 hz) x hx'
  · rw [e, Finset.sum_map, Finset.card_map]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [addRightEmbedding_apply]
    exact (PriceN2.price_add_const (hΛ _ ((hF z).1 hz)) _ _ _).symm

end CubeQ1

open CubeQ1 in
theorem CubeTiling.proof : CubeTiling.Stmt := by
  intro d n _ z₀ Λ b
  refine ⟨fun w L hL hΛ => ?_, fun m k hm hk hΛ => ?_⟩
  · have h1 : ∀ z, z ∈ cubeCells z₀ L ↔ z + w ∈ cubeCells (z₀ + w) L := fun z => by
      simp only [mem_cubeCells, Pi.add_apply]
      exact forall_congr' fun i => by constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have h2 : ∀ z, z ∈ cubeCells (z₀ + w) L ↔ z + -w ∈ cubeCells z₀ L := fun z => by
      rw [h1, neg_add_cancel_right]
    rw [cubePrice, cubePrice]
    congr 1
    ext r
    constructor
    · intro hr
      have := mem_admissiblePrices_translate (Λ := fun z => Λ (z + w)) (-w) h2
        (fun z hz => (hΛ _ ((h1 z).1 hz)).1) hr
      simpa using this
    · exact mem_admissiblePrices_translate w h1 fun z hz => (hΛ z hz).1
  · classical
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
    set B := cubeCells z₀ (m * k) with hB
    let G : (Fin d → ℤ) → Finset (Fin d → ℤ) := fun w => cubeCells (z₀ + (k : ℤ) • w) k
    let ι : (Fin d → ℤ) → (Fin d → ℤ) := fun z i => (z i - z₀ i) / k
    have hG : ∀ w z, z ∈ G w ↔ ι z = w := fun w z => by
      simp only [G, mem_cubeCells, ι, funext_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine forall_congr' fun i => ?_
      constructor
      · rintro ⟨h1, h2⟩
        refine le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hk0).2 (by linarith)))
          ((Int.le_ediv_iff_mul_le hk0).2 (by linarith))
      · intro h
        have h1 := (Int.le_ediv_iff_mul_le hk0).1 h.ge
        have h2 := (Int.ediv_lt_iff_lt_mul hk0).1 (Int.lt_add_one_iff.2 h.le)
        constructor <;> linarith
    have hBι : ∀ z, z ∈ B ↔ ι z ∈ cubeCells (0 : Fin d → ℤ) m := fun z => by
      simp only [hB, mem_cubeCells, ι, Pi.zero_apply, zero_add]
      refine forall_congr' fun i => ?_
      rw [Int.le_ediv_iff_mul_le hk0, Int.ediv_lt_iff_lt_mul hk0]
      push_cast
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    have hGB : ∀ w ∈ cubeCells (0 : Fin d → ℤ) m, ∀ z ∈ G w, z ∈ B := fun w hw z hz => by
      rw [hBι, (hG w z).1 hz]; exact hw
    have hGne : ∀ w, (G w).Nonempty := fun w => ⟨z₀ + (k : ℤ) • w, by
      simp only [G, mem_cubeCells]; exact fun i => ⟨le_rfl, by linarith⟩⟩
    have hmin : ∀ w, ∃ f h : (Fin d → ℤ) → Terminal d n → ℝ, w ∈ cubeCells (0 : Fin d → ℤ) m →
        IsAdmissiblePair (G w) b f h ∧
        cubePrice Λ (G w) b = ((G w).card : ℝ)⁻¹ * ∑ z ∈ G w, price (Λ z) (f z) (h z) := fun w => by
      by_cases hw : w ∈ cubeCells (0 : Fin d → ℤ) m
      · obtain ⟨f, h, H, e⟩ := (((CubeWellPosed.proof d n (G w) (hGne w)).2 Λ
          fun z hz => hΛ z (hGB w hw z hz)).1 b).1
        exact ⟨f, h, fun _ => ⟨H, e⟩⟩
      · exact ⟨0, 0, fun h => absurd h hw⟩
    choose f h hfh using hmin
    have hBne : B.Nonempty := ⟨z₀, by
      rw [hB, mem_cubeCells]
      have : (0 : ℤ) < (m * k : ℕ) := by exact_mod_cast Nat.mul_pos hm hk
      exact fun i => ⟨le_rfl, by linarith⟩⟩
    have hopp : ∀ (z : Fin d → ℤ) (x : Terminal d n), z + x.step + x.opposite.step = z := by
      intro z x
      have : x.opposite.step = -x.step := by
        cases hp : x.positive <;> simp [Terminal.step, Terminal.opposite, hp, Pi.single_neg]
      rw [this, add_neg_cancel_right]
    have hself : ∀ z, z ∈ G (ι z) := fun z => (hG _ _).2 rfl
    -- paste
    have H : IsAdmissiblePair B b (fun z => f (ι z) z) (fun z => h (ι z) z) := by
      refine ⟨fun z hz => ?_, fun z hz x hx => ?_, fun z hz x hx => ?_, fun z hz x hx => ?_,
        fun z hz x hx => ?_⟩
      · exact ((hfh _ ((hBι z).1 hz)).1).zeroTotal z (hself z)
      · have H1 := (hfh _ ((hBι z).1 hz)).1
        have H2 := (hfh _ ((hBι _).1 hx)).1
        by_cases hs : z + x.step ∈ G (ι z)
        · have e := (hG _ _).1 hs
          simp only [e]; exact H1.voltage_shared z (hself z) x hs
        · have hs' : z + x.step + x.opposite.step ∉ G (ι (z + x.step)) := fun h' => by
            rw [hopp] at h'
            exact hs (by rw [(hG _ _).1 h']; exact hself _)
          rw [H1.voltage_exterior z (hself z) x hs, H2.voltage_exterior _ (hself _) _ hs',
            flatVolt_step]
      · have H1 := (hfh _ ((hBι z).1 hz)).1
        have H2 := (hfh _ ((hBι _).1 hx)).1
        by_cases hs : z + x.step ∈ G (ι z)
        · have e := (hG _ _).1 hs
          simp only [e]; exact H1.current_shared z (hself z) x hs
        · have hs' : z + x.step + x.opposite.step ∉ G (ι (z + x.step)) := fun h' => by
            rw [hopp] at h'
            exact hs (by rw [(hG _ _).1 h']; exact hself _)
          rw [H1.current_exterior z (hself z) x hs, H2.current_exterior _ (hself _) _ hs',
            flatCurrent_opposite]
      · exact ((hfh _ ((hBι z).1 hz)).1).voltage_exterior z (hself z) x
          fun h' => hx (hGB _ ((hBι z).1 hz) _ h')
      · exact ((hfh _ ((hBι z).1 hz)).1).current_exterior z (hself z) x
          fun h' => hx (hGB _ ((hBι z).1 hz) _ h')
    refine (((CubeWellPosed.proof d n B hBne).2 Λ hΛ).1 b).2 ⟨_, _, H, rfl⟩ |>.trans (le_of_eq ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (g := ι) (fun z hz => (hBι z).1 hz), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hfil : B.filter (fun z => ι z = w) = G w := by
      ext z
      rw [Finset.mem_filter, hG]
      exact ⟨fun h => h.2, fun h => ⟨hGB w hw z ((hG _ _).2 h), h⟩⟩
    change _ = _ * cubePrice Λ (G w) b
    rw [hfil, (hfh w hw).2, hB, card_cubeCells, card_cubeCells]
    have : ∑ z ∈ G w, price (Λ z) (f (ι z) z) (h (ι z) z) =
        ∑ z ∈ G w, price (Λ z) (f w z) (h w z) :=
      Finset.sum_congr rfl fun z hz => by rw [(hG _ _).1 hz]
    rw [this]
    push_cast
    rw [mul_pow, mul_inv]; ring

end HDHC
