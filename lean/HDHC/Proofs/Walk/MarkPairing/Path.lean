module

public import HDHC.Defs.Walk.Variance
public import HDHC.Defs.Network.CellFacts
public import HDHC.Defs.Walk.SanityChain

/-!
# The mark of a flux observation decays in the start

Helpers for node (6.6)-pair. The data are supported on a finite set of cells and every step moves at
most two cells, so the mark vanishes unless the number of steps is comparable with the distance of
the start. The number of steps is geometric, with a parameter that does not depend on the sample.
Hence the mean of the absolute value of the mark is at most `C (1 + |y|)^{-J}`, with a constant `C`
that does not depend on the sample either. -/

@[expose] public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC.W8

variable {d n : ℕ}

/-- The functions `l_C` of a flux observation, on all terminals. -/
noncomputable def slopeData (a : (Fin d → ℤ) → Vec d) (z : Fin d → ℤ) (y : Contact d n) : ℝ :=
  vecDot (a z) (y.point - intVec z)

/-- The function `k` of a flux observation. -/
noncomputable def currentData (U : ℝ) (c : (Fin d → ℤ) → Vec d) : Contact d n → ℝ :=
  glueSum fun z => (√U)⁻¹ • flatCurrent (c z)

theorem slopeData_glue (a : (Fin d → ℤ) → Vec d) (z : Fin d → ℤ) (b : Terminal d n) :
    slopeData a z (glue z b) = cellFlatVolt (a z) b := by
  rw [slopeData, glue_point, add_sub_cancel_left, cellFlatVolt]

theorem abs_glue_sub_le (z : Fin d → ℤ) (b : Terminal d n) (i : Fin d) :
    |(glue z b).1 i - z i| ≤ 1 := by
  unfold glue
  split
  · simp
  · rcases eq_or_ne i b.dir with h | h
    · subst h
      simp
    · simp [h]

theorem exists_glue_of_rate_ne_zero {M : (Fin d → ℤ) → CellMap d n} {z : Fin d → ℤ}
    {x y : Contact d n} (h : (globalNet M).rate z x y ≠ 0) :
    ∃ a b : Terminal d n, glue z a = x ∧ glue z b = y := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  by_cases hc : glue z a = x ∧ glue z b = y ∧ a ≠ b
  · exact ⟨a, b, hc.1, hc.2.1⟩
  · exact absurd (ite_eq_right hc) hb

theorem glueSum_eq_finset {B : Finset (Fin d → ℤ)} {f : (Fin d → ℤ) → Terminal d n → ℝ}
    (hf : ∀ z ∉ B, f z = 0) (x : Contact d n) :
    glueSum f x = ∑ z ∈ B, ∑ a, if glue z a = x then f z a else 0 :=
  tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => by simp [hf z hz]

theorem exists_of_glueSum_ne_zero {B : Finset (Fin d → ℤ)}
    {f : (Fin d → ℤ) → Terminal d n → ℝ} (hf : ∀ z ∉ B, f z = 0) {x : Contact d n}
    (h : glueSum f x ≠ 0) : ∃ z ∈ B, ∃ a : Terminal d n, glue z a = x := by
  rw [glueSum_eq_finset hf] at h
  obtain ⟨z, hz, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  by_cases hc : glue z a = x
  · exact ⟨z, hz, a, hc⟩
  · exact absurd (ite_eq_right hc) ha

theorem abs_glueSum_le {B : Finset (Fin d → ℤ)} {f : (Fin d → ℤ) → Terminal d n → ℝ}
    (hf : ∀ z ∉ B, f z = 0) (x : Contact d n) : |glueSum f x| ≤ ∑ z ∈ B, ∑ a, |f z a| := by
  rw [glueSum_eq_finset hf]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  split
  · exact le_rfl
  · simp

/-- The jump sum, the occupation sum and the reach of a path of positive weight. -/
theorem mark_path_bounds {M : (Fin d → ℤ) → CellMap d n}
    {W : KilledWalk (Fin d → ℤ) (Contact d n)} (hW : W.net = globalNet M)
    {B : Finset (Fin d → ℤ)} {a : (Fin d → ℤ) → Vec d} (ha : ∀ z ∉ B, a z = 0)
    {g : Contact d n → ℝ} {Ca Cg : ℝ} (hCa0 : 0 ≤ Ca)
    (hCa : ∀ z (b b' : Terminal d n), |cellFlatVolt (a z) b - cellFlatVolt (a z) b'| ≤ Ca)
    (hCg : ∀ v, |g v| ≤ Cg)
    (hg : ∀ v, g v ≠ 0 → ∃ z ∈ B, ∃ b : Terminal d n, glue z b = v)
    (l : List (WalkStep (Fin d → ℤ) (Contact d n))) (x : Contact d n)
    (h : W.pathWeight x l ≠ 0) :
    |WalkPath.jumpSum (slopeData a) x l| ≤ Ca * l.length ∧
      |WalkPath.occupation g x l| ≤ Cg * (l.length + 1) ∧
      (WalkPath.jumpSum (slopeData a) x l ≠ 0 ∨ WalkPath.occupation g x l ≠ 0 →
        ∃ z ∈ B, ∀ i, |x.1 i - z i| ≤ 2 * (l.length : ℤ) + 1) := by
  have hnear : ∀ v, g v ≠ 0 → ∃ z ∈ B, ∀ i, |v.1 i - z i| ≤ 1 := fun v hv => by
    obtain ⟨z, hz, b, rfl⟩ := hg v hv
    exact ⟨z, hz, abs_glue_sub_le z b⟩
  induction l generalizing x with
  | nil =>
    have h1 : WalkPath.occupation g x ([] : List (WalkStep (Fin d → ℤ) (Contact d n))) = g x := by
      simp [WalkPath.occupation, WalkPath.positions]
    refine ⟨by simp [WalkPath.jumpSum], by simpa [h1] using hCg x, fun h2 => ?_⟩
    rcases h2 with h2 | h2
    · exact absurd rfl h2
    · rw [h1] at h2
      obtain ⟨z, hz, h3⟩ := hnear x h2
      exact ⟨z, hz, fun i => by simpa using h3 i⟩
  | cons s l ih =>
    have hocc : WalkPath.occupation g x (s :: l) = g x + WalkPath.occupation g s.2 l := by
      simp [WalkPath.occupation, WalkPath.positions]
    have hjs : WalkPath.jumpSum (slopeData a) x (s :: l) =
        s.1.elim 0 (fun c => slopeData a c x - slopeData a c s.2) +
          WalkPath.jumpSum (slopeData a) s.2 l := rfl
    rw [KilledWalk.pathWeight, mul_ne_zero_iff, mul_ne_zero_iff] at h
    obtain ⟨⟨-, hs⟩, hl⟩ := h
    obtain ⟨i1, i2, i3⟩ := ih s.2 hl
    -- the first step
    have hstep : |s.1.elim 0 (fun c => slopeData a c x - slopeData a c s.2)| ≤ Ca ∧
        (∀ i, |x.1 i - s.2.1 i| ≤ 2) ∧
        (s.1.elim 0 (fun c => slopeData a c x - slopeData a c s.2) ≠ 0 →
          ∃ z ∈ B, ∀ i, |x.1 i - z i| ≤ 1) := by
      obtain ⟨o, y⟩ := s
      cases o with
      | none =>
        have hy : y = x := by
          by_contra hne
          exact hs (ite_eq_right hne)
        subst hy
        exact ⟨by simpa using hCa0, fun i => by simp, fun h => absurd rfl h⟩
      | some c =>
        have hr : (globalNet M).rate c x y ≠ 0 := by
          rw [← hW]
          intro h0
          refine hs ?_
          change (W.net.rate c x y : ℝ≥0∞) / _ = 0
          rw [h0, ENNReal.coe_zero, ENNReal.zero_div]
        obtain ⟨b, b', hb, hb'⟩ := exists_glue_of_rate_ne_zero hr
        have e : slopeData a c x - slopeData a c y =
            cellFlatVolt (a c) b - cellFlatVolt (a c) b' := by
          rw [← hb, ← hb', slopeData_glue, slopeData_glue]
        refine ⟨?_, fun i => ?_, fun h1 => ?_⟩
        · change |slopeData a c x - slopeData a c y| ≤ Ca
          rw [e]
          exact hCa c b b'
        · have h1 := abs_glue_sub_le c b i
          have h2 := abs_glue_sub_le c b' i
          rw [hb] at h1
          rw [hb'] at h2
          have h3 := abs_sub_le (x.1 i) (c i) (y.1 i)
          rw [abs_sub_comm (c i)] at h3
          change |x.1 i - y.1 i| ≤ 2
          omega
        · have hc : c ∈ B := by
            by_contra hc
            refine h1 ?_
            change slopeData a c x - slopeData a c y = 0
            simp [slopeData, ha c hc, vecDot]
          refine ⟨c, hc, fun i => ?_⟩
          have h2 := abs_glue_sub_le c b i
          rwa [hb] at h2
    obtain ⟨j1, j2, j3⟩ := hstep
    refine ⟨?_, ?_, fun h2 => ?_⟩
    · rw [hjs, List.length_cons]
      refine (abs_add_le _ _).trans ((add_le_add j1 i1).trans (le_of_eq ?_))
      push_cast
      ring
    · rw [hocc, List.length_cons]
      refine (abs_add_le _ _).trans ((add_le_add (hCg x) i2).trans (le_of_eq ?_))
      push_cast
      ring
    · have htail : WalkPath.jumpSum (slopeData a) s.2 l ≠ 0 ∨ WalkPath.occupation g s.2 l ≠ 0 →
          ∃ z ∈ B, ∀ i, |x.1 i - z i| ≤ 2 * ((s :: l).length : ℤ) + 1 := fun h3 => by
        obtain ⟨z, hz, h4⟩ := i3 h3
        refine ⟨z, hz, fun i => ?_⟩
        have h5 := abs_sub_le (x.1 i) (s.2.1 i) (z i)
        have h6 := j2 i
        have h7 := h4 i
        rw [List.length_cons]
        push_cast
        omega
      have hshort : (∃ z ∈ B, ∀ i, |x.1 i - z i| ≤ 1) →
          ∃ z ∈ B, ∀ i, |x.1 i - z i| ≤ 2 * ((s :: l).length : ℤ) + 1 := by
        rintro ⟨z, hz, h4⟩
        exact ⟨z, hz, fun i => (h4 i).trans (by omega)⟩
      by_cases hgx : g x ≠ 0
      · exact hshort (hnear x hgx)
      by_cases hhd : s.1.elim 0 (fun c => slopeData a c x - slopeData a c s.2) ≠ 0
      · exact hshort (j3 hhd)
      rw [not_not] at hgx hhd
      refine htail ?_
      rcases h2 with h2 | h2
      · rw [hjs, hhd, zero_add] at h2
        exact Or.inl h2
      · rw [hocc, hgx, zero_add] at h2
        exact Or.inr h2

/-- The mean of the absolute value of the mark decays in the start, uniformly in the sample. -/
theorem exists_lexpect_mark_le {B : Finset (Fin d → ℤ)} {a c : (Fin d → ℤ) → Vec d}
    (ha : ∀ z ∉ B, a z = 0) (hc : ∀ z ∉ B, c z = 0) (U t κ : ℝ) (ht : 1 ≤ t) (hκ : 0 < κ)
    (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : (Fin d → ℤ) → CellMap d n)
      (W : KilledWalk (Fin d → ℤ) (Contact d n)), W.IsAdmissible → W.net = globalNet M →
      W.clock = κ → W.time = t → (∀ x, contactArea d n ≤ W.mass x) → ∀ x : Contact d n,
      W.lexpect x (fun l => ENNReal.ofReal |W.mark (slopeData a) (currentData U c) x l|) ≤
        ENNReal.ofReal (C * ((1 + (latticeSize x.1 : ℝ)) ^ J)⁻¹) := by
  classical
  have ht0 : 0 < t := by linarith
  set f : (Fin d → ℤ) → Terminal d n → ℝ := fun z => (√U)⁻¹ • flatCurrent (c z) with hfdef
  have hf : ∀ z ∉ B, f z = 0 := fun z hz => by
    funext b
    simp [hfdef, hc z hz, flatCurrent, vecDot]
  set Ca : ℝ := ∑ z ∈ B, ∑ b : Terminal d n, 2 * |cellFlatVolt (a z) b| with hCadef
  have hCa0 : 0 ≤ Ca := Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun b _ => by positivity
  have hCa : ∀ z (b b' : Terminal d n),
      |cellFlatVolt (a z) b - cellFlatVolt (a z) b'| ≤ Ca := fun z b b' => by
    by_cases hz : z ∈ B
    · have h1 : ∀ e : Terminal d n, 2 * |cellFlatVolt (a z) e| ≤ Ca := fun e =>
        (Finset.single_le_sum (f := fun e => 2 * |cellFlatVolt (a z) e|)
          (fun _ _ => by positivity) (Finset.mem_univ e)).trans
          (Finset.single_le_sum
            (f := fun z => ∑ b : Terminal d n, 2 * |cellFlatVolt (a z) b|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hz)
      have h2 := abs_sub (cellFlatVolt (a z) b) (cellFlatVolt (a z) b')
      linarith [h1 b, h1 b']
    · have h0 : ∀ e : Terminal d n, cellFlatVolt (a z) e = 0 := fun e => by
        simp [cellFlatVolt, ha z hz, vecDot]
      rw [h0, h0, sub_zero, abs_zero]
      exact hCa0
  set Ck : ℝ := (∑ z ∈ B, ∑ b, |f z b|) / contactArea d n with hCk
  have hCk0 : 0 ≤ Ck := div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (contactArea_pos d n).le
  set R : ℕ := B.sup latticeSize with hR
  set CZ : ℝ := Ca + t * Ck with hCZ
  have hCZ0 : 0 ≤ CZ := add_nonneg hCa0 (mul_nonneg ht0.le hCk0)
  -- the geometric law of the number of steps
  set θ : ℝ := κ / (κ + 1 / t) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).2 (by
    have : 0 < 1 / t := by positivity
    linarith)
  have hsum : Summable fun k : ℕ => (1 - θ) * θ ^ k * ((k : ℝ) + 1) ^ (J + 1) := by
    have h1 : Summable fun k : ℕ => ((k : ℝ)) ^ (J + 1) * θ ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one (J + 1)
        (by rwa [Real.norm_eq_abs, abs_of_nonneg hθ0])
    have h2 : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (J + 1) * θ ^ (k + 1) :=
      (summable_nat_add_iff 1).2 h1
    rcases eq_or_lt_of_le hθ0 with h0 | h0
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      rw [← h0, zero_pow (by simpa using hk), mul_zero, zero_mul]
    · refine (h2.mul_left ((1 - θ) / θ)).congr fun k => ?_
      push_cast
      field_simp
      ring
  set Mg : ℝ := ∑' k : ℕ, (1 - θ) * θ ^ k * ((k : ℝ) + 1) ^ (J + 1) with hMg
  have hterm : ∀ k : ℕ, 0 ≤ (1 - θ) * θ ^ k * ((k : ℝ) + 1) ^ (J + 1) := fun k => by
    have : 0 ≤ 1 - θ := by linarith
    positivity
  have hMg0 : 0 ≤ Mg := tsum_nonneg hterm
  refine ⟨CZ * ((R : ℝ) + 2) ^ J * Mg, mul_nonneg (mul_nonneg hCZ0 (by positivity)) hMg0, ?_⟩
  intro M W hW hnet hclock htime hmass x
  have hk : ∀ v, |currentData U c v / W.mass v| ≤ Ck := fun v => by
    rw [abs_div, abs_of_pos (hW.mass_pos v), hCk]
    exact div_le_div₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (abs_glueSum_le hf v) (contactArea_pos d n) (hmass v)
  have hk' : ∀ v, currentData U c v / W.mass v ≠ 0 → ∃ z ∈ B, ∃ b : Terminal d n,
      glue z b = v := fun v hv =>
    exists_of_glueSum_ne_zero hf (left_ne_zero_of_mul (div_eq_mul_inv _ (W.mass v) ▸ hv))
  set P : ℝ := ((1 + (latticeSize x.1 : ℝ)) ^ J)⁻¹ with hP
  have hP0 : 0 ≤ P := by positivity
  set Φ : ℕ → ℝ := fun k => CZ * ((R : ℝ) + 2) ^ J * ((k : ℝ) + 1) ^ (J + 1) * P with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => by positivity
  have hpt : ∀ l, W.pathWeight x l * ENNReal.ofReal
      |W.mark (slopeData a) (currentData U c) x l| ≤
      W.pathWeight x l * ENNReal.ofReal (Φ l.length) := fun l => by
    by_cases h0 : W.pathWeight x l = 0
    · rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    obtain ⟨j1, j2, j3⟩ := mark_path_bounds hnet ha hCa0 hCa hk hk' l x h0
    have hmk : W.mark (slopeData a) (currentData U c) x l =
        WalkPath.jumpSum (slopeData a) x l + (W.clock + 1 / W.time)⁻¹ *
          WalkPath.occupation (fun v => currentData U c v / W.mass v) x l := rfl
    by_cases hz : W.mark (slopeData a) (currentData U c) x l = 0
    · rw [hz, abs_zero]
      exact hΦ0 _
    have hne : WalkPath.jumpSum (slopeData a) x l ≠ 0 ∨
        WalkPath.occupation (fun v => currentData U c v / W.mass v) x l ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hz (by rw [hmk, h.1, h.2, mul_zero, add_zero])
    obtain ⟨z, hz', hdist⟩ := j3 hne
    have hreach : latticeSize x.1 ≤ 2 * l.length + 1 + R := by
      refine Finset.sup_le fun i _ => ?_
      have h1 : (z i).natAbs ≤ R :=
        (Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)).trans
          (Finset.le_sup (f := latticeSize) hz')
      have h2 := abs_le.1 (hdist i)
      omega
    have hZ : |W.mark (slopeData a) (currentData U c) x l| ≤ CZ * ((l.length : ℝ) + 1) := by
      have h1 : |(W.clock + 1 / W.time)⁻¹| ≤ t := by
        rw [hclock, htime, abs_of_nonneg (by positivity)]
        refine inv_le_of_inv_le₀ ht0 ?_
        rw [one_div]
        linarith
      rw [hmk, hCZ]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have h2 := mul_le_mul h1 j2 (abs_nonneg _) ht0.le
      have h3 : Ca * (l.length : ℝ) ≤ Ca * ((l.length : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hCa0
      refine (add_le_add (j1.trans h3) h2).trans (le_of_eq (by ring))
    have hdec : (1 + (latticeSize x.1 : ℝ)) ≤ ((R : ℝ) + 2) * ((l.length : ℝ) + 1) := by
      have h1 : (latticeSize x.1 : ℝ) ≤ 2 * l.length + 1 + R := by exact_mod_cast hreach
      have h2 : (0 : ℝ) ≤ (R : ℝ) * l.length := by positivity
      linarith only [h1, h2]
    have h1 : 1 ≤ (((R : ℝ) + 2) * ((l.length : ℝ) + 1)) ^ J * P := by
      rw [hP, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) hdec J
    calc |W.mark (slopeData a) (currentData U c) x l| ≤ CZ * ((l.length : ℝ) + 1) := hZ
      _ ≤ CZ * ((l.length : ℝ) + 1) *
            ((((R : ℝ) + 2) * ((l.length : ℝ) + 1)) ^ J * P) :=
          le_mul_of_one_le_right (mul_nonneg hCZ0 (by positivity)) h1
      _ = Φ l.length := by
          simp only [hΦ]
          rw [mul_pow, pow_succ ((l.length : ℝ) + 1) J]
          ring
  have hlen : W.lexpect x (fun l => ENNReal.ofReal (Φ l.length)) =
      ∑' k : ℕ, ENNReal.ofReal (Φ k) *
        W.lexpect x (fun l => if l.length = k then 1 else 0) := by
    simp only [KilledWalk.lexpect, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun l => ?_
    rw [tsum_eq_single l.length fun k hk => by simp [Ne.symm hk]]
    simp [mul_comm]
  have hθW : W.theta = θ := by rw [KilledWalk.theta, hclock, htime]
  refine (ENNReal.tsum_le_tsum hpt).trans ?_
  change W.lexpect x (fun l => ENNReal.ofReal (Φ l.length)) ≤ _
  rw [hlen]
  have h1 : ∀ k : ℕ, ENNReal.ofReal (Φ k) *
      W.lexpect x (fun l => if l.length = k then 1 else 0) =
      ENNReal.ofReal (CZ * ((R : ℝ) + 2) ^ J * P) *
        ENNReal.ofReal ((1 - θ) * θ ^ k * ((k : ℝ) + 1) ^ (J + 1)) := fun k => by
    rw [KilledWalk.prob_length hW k x, hθW, ← ENNReal.ofReal_pow hθ0,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (hΦ0 k),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCZ0 (by positivity)) hP0)]
    congr 1
    rw [hΦ]
    ring
  rw [tsum_congr h1, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hterm hsum,
    ← hMg, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCZ0 (by positivity)) hP0)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

end HDHC.W8
