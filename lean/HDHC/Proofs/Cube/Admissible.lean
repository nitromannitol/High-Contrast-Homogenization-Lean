module

public import HDHC.Defs.Cube.Sanity

/-!
# Linear structure and rigidity of admissible pairs

Helpers for the finite cube problem, node D2.8-wp. Admissible pairs add up with their loads and only
their values on the cells of `F` matter. A pair with no current and with a constant voltage in every
cell has the load zero; at the load zero such a voltage vanishes.
-/

@[expose] public section

namespace HDHC

variable {d n : ℕ} {F : Finset (Fin d → ℤ)}

namespace CubeQ1

theorem flatVolt_add (p p' : Vec d) (z : Fin d → ℤ) (x : Terminal d n) :
    flatVolt (p + p') z x = flatVolt p z x + flatVolt p' z x := by
  simp [flatVolt, vecDot, add_mul, Finset.sum_add_distrib]

theorem flatVolt_smul (c : ℝ) (p : Vec d) (z : Fin d → ℤ) (x : Terminal d n) :
    flatVolt (c • p) z x = c * flatVolt p z x := by
  simp only [flatVolt, vecDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem flatCurrent_add (q q' : Vec d) (x : Terminal d n) :
    flatCurrent (q + q') x = flatCurrent q x + flatCurrent q' x := by
  simp [flatCurrent, vecDot, add_mul, Finset.sum_add_distrib, mul_add]

theorem flatCurrent_smul (c : ℝ) (q : Vec d) (x : Terminal d n) :
    flatCurrent (c • q) x = c * flatCurrent q x := by
  simp only [flatCurrent, vecDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem admissible_add {b b' : BlockVec d} {f f' h h' : (Fin d → ℤ) → Terminal d n → ℝ}
    (H : IsAdmissiblePair F b f h) (H' : IsAdmissiblePair F b' f' h') :
    IsAdmissiblePair F (b + b') (f + f') (h + h') where
  zeroTotal z hz := by
    have h1 := H.zeroTotal z hz
    have h2 := H'.zeroTotal z hz
    simp only [IsZeroTotal, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [h1, h2, add_zero]
  voltage_shared z hz x hx := by
    simp only [Pi.add_apply, H.voltage_shared z hz x hx, H'.voltage_shared z hz x hx]
  current_shared z hz x hx := by
    simp only [Pi.add_apply, H.current_shared z hz x hx, H'.current_shared z hz x hx]; ring
  voltage_exterior z hz x hx := by
    simp only [Pi.add_apply, H.voltage_exterior z hz x hx, H'.voltage_exterior z hz x hx,
      Prod.fst_add, flatVolt_add]
  current_exterior z hz x hx := by
    simp only [Pi.add_apply, H.current_exterior z hz x hx, H'.current_exterior z hz x hx,
      Prod.snd_add, flatCurrent_add]

theorem admissible_smul (c : ℝ) {b : BlockVec d} {f h : (Fin d → ℤ) → Terminal d n → ℝ}
    (H : IsAdmissiblePair F b f h) : IsAdmissiblePair F (c • b) (c • f) (c • h) where
  zeroTotal z hz := by
    have h1 := H.zeroTotal z hz
    simp only [IsZeroTotal, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [h1, mul_zero]
  voltage_shared z hz x hx := by simp only [Pi.smul_apply, H.voltage_shared z hz x hx]
  current_shared z hz x hx := by simp only [Pi.smul_apply, H.current_shared z hz x hx, smul_neg]
  voltage_exterior z hz x hx := by
    simp only [Pi.smul_apply, H.voltage_exterior z hz x hx, Prod.smul_fst, flatVolt_smul,
      smul_eq_mul]
  current_exterior z hz x hx := by
    simp only [Pi.smul_apply, H.current_exterior z hz x hx, Prod.smul_snd, flatCurrent_smul,
      smul_eq_mul]

theorem admissible_sub {b b' : BlockVec d} {f f' h h' : (Fin d → ℤ) → Terminal d n → ℝ}
    (H : IsAdmissiblePair F b f h) (H' : IsAdmissiblePair F b' f' h') :
    IsAdmissiblePair F (b - b') (f - f') (h - h') := by
  have := admissible_add H (admissible_smul (-1) H')
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

/-- Only the values on `F` matter. -/
theorem admissible_congr {b : BlockVec d} {f f' h h' : (Fin d → ℤ) → Terminal d n → ℝ}
    (H : IsAdmissiblePair F b f h) (hf : ∀ z ∈ F, f' z = f z) (hh : ∀ z ∈ F, h' z = h z) :
    IsAdmissiblePair F b f' h' where
  zeroTotal z hz := by rw [hh z hz]; exact H.zeroTotal z hz
  voltage_shared z hz x hx := by rw [hf z hz, hf _ hx]; exact H.voltage_shared z hz x hx
  current_shared z hz x hx := by rw [hh z hz, hh _ hx]; exact H.current_shared z hz x hx
  voltage_exterior z hz x hx := by rw [hf z hz]; exact H.voltage_exterior z hz x hx
  current_exterior z hz x hx := by rw [hh z hz]; exact H.current_exterior z hz x hx

/-- The first square of the face in direction `i`, on the side `s`. -/
def faceTerminal (n : ℕ) (i : Fin d) (s : Bool) : Terminal d n :=
  ⟨i, s, fun _ => ⟨0, by positivity⟩⟩

/-- At the load zero, a voltage that is constant in every cell vanishes. -/
theorem volt_eq_zero_of_const [NeZero d] {f h : (Fin d → ℤ) → Terminal d n → ℝ}
    (H : IsAdmissiblePair F 0 f h) (hv : ∀ z ∈ F, ∀ x x', f z x = f z x') :
    ∀ z ∈ F, f z = 0 := by
  classical
  let t : Terminal d n := faceTerminal n 0 true
  suffices h0 : ∀ z ∈ F, f z t = 0 by
    exact fun z hz => funext fun x => (hv z hz x t).trans (h0 z hz)
  intro z hz
  by_contra hne
  have hS : (F.filter fun w => f w t ≠ 0).Nonempty := ⟨z, Finset.mem_filter.2 ⟨hz, hne⟩⟩
  obtain ⟨w, hw, hmax⟩ := (F.filter fun w => f w t ≠ 0).exists_max_image (fun w => w 0) hS
  obtain ⟨hwF, hwne⟩ := Finset.mem_filter.1 hw
  by_cases hs : w + t.step ∈ F
  · have h1 : f (w + t.step) t = f w t := by
      rw [hv _ hs t t.opposite, H.voltage_shared w hwF t hs]
    have h2 := hmax _ (Finset.mem_filter.2 ⟨hs, by rwa [h1]⟩)
    simp [Terminal.step, t, faceTerminal] at h2
  · refine hwne ?_
    rw [H.voltage_exterior w hwF t hs]
    simp [flatVolt, vecDot]

/-- A pair with no current and a constant voltage in every cell has the load zero. -/
theorem load_eq_zero_of_const [NeZero d] (hF : F.Nonempty) {b : BlockVec d}
    {f h : (Fin d → ℤ) → Terminal d n → ℝ} (H : IsAdmissiblePair F b f h)
    (hv : ∀ z ∈ F, ∀ x x', f z x = f z x') (hh : ∀ z ∈ F, h z = 0) : b = 0 := by
  let tm (i : Fin d) (s : Bool) : Terminal d n := faceTerminal n i s
  have hvec : ∀ (a v : Vec d) (i : Fin d) (t : ℝ), vecDot a (v + Pi.single i t) =
      vecDot a v + a i * t := fun a v i t => by
    simp [vecDot, mul_add, Finset.sum_add_distrib, Pi.single_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · -- the voltage minus `p · z` in the cells where it is largest and smallest
    set φ : (Fin d → ℤ) → ℝ := fun z => f z (tm i true) - vecDot b.1 (intVec z) with hφ
    have hstep : ∀ (z : Fin d → ℤ) (s : Bool), intVec (z + (tm i s).step) =
        intVec z + Pi.single i (if s then 1 else -1) := fun z s => by
      funext j
      by_cases hj : j = i
      · subst hj; cases s <;> simp [intVec, Terminal.step, tm, faceTerminal]
      · simp [intVec, Terminal.step, tm, faceTerminal, hj]
    have hin : ∀ z ∈ F, ∀ s : Bool, z + (tm i s).step ∈ F →
        φ (z + (tm i s).step) = φ z - b.1 i * (if s then 1 else -1) := fun z hz s hzs => by
      have h3 := H.voltage_shared z hz (tm i s) hzs
      simp only [hφ]
      rw [hv _ hzs _ (tm i s).opposite, h3, hv z hz _ (tm i true), hstep, hvec]; ring
    have hpt : (tm i true).point = (tm i false).point + Pi.single i 1 := by
      have h := Terminal.point_sub_normal (tm i true)
      have h' : (tm i true).normal = Pi.single i 1 := by
        simp [Terminal.normal, tm, faceTerminal, Terminal.sign]
      rw [h'] at h
      have h'' : (tm i true).opposite = tm i false := rfl
      rw [← h'', ← h]; simp
    have hadd : ∀ v w : Vec d, vecDot b.1 (v + w) = vecDot b.1 v + vecDot b.1 w := fun v w => by
      simp [vecDot, mul_add, Finset.sum_add_distrib]
    have hex : ∀ z ∈ F, ∀ s : Bool, z + (tm i s).step ∉ F → φ z = vecDot b.1 (tm i s).point := by
      intro z hz s hzs
      have h3 := H.voltage_exterior z hz (tm i s) hzs
      simp only [hφ]
      rw [hv z hz _ (tm i s), h3, flatVolt, hadd]; ring
    have hp : vecDot b.1 (tm i true).point = vecDot b.1 (tm i false).point + b.1 i := by
      rw [hpt, hvec, mul_one]
    obtain ⟨z₁, hz₁, hmax⟩ := F.exists_max_image φ hF
    obtain ⟨z₂, hz₂, hmin⟩ := F.exists_min_image φ hF
    change b.1 i = 0
    rcases lt_trichotomy (b.1 i) 0 with hb | hb | hb
    · exfalso
      have e1 : z₁ + (tm i true).step ∉ F := fun h => by
        have := hmax _ h; rw [hin z₁ hz₁ true h] at this; simp at this; linarith
      have e2 : z₂ + (tm i false).step ∉ F := fun h => by
        have := hmin _ h; rw [hin z₂ hz₂ false h] at this; simp at this; linarith
      have := hmax z₂ hz₂
      rw [hex z₁ hz₁ _ e1, hex z₂ hz₂ _ e2] at this
      linarith
    · exact hb
    · exfalso
      have e1 : z₁ + (tm i false).step ∉ F := fun h => by
        have := hmax _ h; rw [hin z₁ hz₁ false h] at this; simp at this; linarith
      have e2 : z₂ + (tm i true).step ∉ F := fun h => by
        have := hmin _ h; rw [hin z₂ hz₂ true h] at this; simp at this; linarith
      have := hmax z₂ hz₂
      rw [hex z₁ hz₁ _ e1, hex z₂ hz₂ _ e2] at this
      linarith
  · obtain ⟨z, hz, hmax⟩ := F.exists_max_image (fun z => z i) hF
    have hz' : z + (tm i true).step ∉ F := fun h => by
      have := hmax _ h
      simp [Terminal.step, tm, faceTerminal] at this
    have h3 := H.current_exterior z hz _ hz'
    rw [hh z hz] at h3
    have h4 : vecDot b.2 (tm i true).normal = b.2 i := by
      simp [vecDot, Terminal.normal, tm, faceTerminal, Terminal.sign, Pi.single_apply]
    rw [flatCurrent, h4] at h3
    have h5 : contactArea d n ≠ 0 := by unfold contactArea mesh; positivity
    exact (mul_eq_zero.1 h3.symm).resolve_left h5

end CubeQ1

end HDHC
