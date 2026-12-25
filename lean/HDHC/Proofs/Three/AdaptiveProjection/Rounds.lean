module

public import HDHC.Proofs.Three.AdaptiveProjection.RoundLaw

/-!
# Independent rounds on one array

Helpers for `AdaptiveProjection.Stmt`. `n` independent rounds are run on one array. The bound for
fixed seeds, averaged over the seeds, gives `sq_sum_pairing_le`: the mean over the seeds of the sum
of the round `k` pairs with `F` as `(1/n) Σ_a w_a Σ_i E[F · incr i · (1 - p_i/n)^k]`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace HDHC.AdaptiveProjection

variable {I : Type*} [DecidableEq I] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (μ i)] {F : (∀ i, S i) → ℝ} {A : Finset I}
  {J : Type*} [Fintype J] {Ξ : J → Type*} [∀ a, MeasurableSpace (Ξ a)]
  {ν : ∀ a, Measure (Ξ a)} [∀ a, IsProbabilityMeasure (ν a)] {w : J → ℝ}
  {L : ∀ a, Ξ a → (∀ i, S i) → List I} [Countable I]

/-- For a fixed array the rounds are independent. -/
theorem integral_roundSum_pi (hF : Measurable F) (hw : ∀ a, 0 ≤ w a) {n : ℕ} {N : ℝ}
    (hN : 0 < N) (hwN : ∑ a, w a ≤ N)
    (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l}) (k : Fin n)
    (x : ∀ i, S i) :
    ∫ ω, roundSum μ F A (fun j => roundReading L (ω j)) k x
        ∂Measure.pi (fun _ : Fin n => roundLaw ν w N) =
      (∑ a, w a * ∑ i ∈ A, ∫ ξ, incr μ F A (L a ξ) i x *
        (1 - load ν w L i x / N) ^ (k : ℕ) ∂ν a) / N := by
  classical
  have := isProbabilityMeasure_roundLaw (ν := ν) hw hN hwN
  set κ := roundLaw ν w N
  have hM := measurableSet_roundReading hm
  have hθ : ∀ i, Measurable fun θ : Σ _ : Option J, ∀ a, Ξ a =>
      incr μ F A (roundReading L θ) i x := fun i =>
    (measurable_incr_joint hF hM i).comp measurable_prodMk_right
  have hseen : ∀ i, MeasurableSet
      {ω : Fin n → Σ _ : Option J, ∀ a, Ξ a | i ∈ seen (fun j => roundReading L (ω j)) k x} := by
    intro i
    refine (measurable_prodMk_right (y := x)) (measurableSet_mem_seen
      (M := fun (ω : Fin n → Σ _ : Option J, ∀ a, Ξ a) j => roundReading L (ω j))
      (fun j l => ?_) k i)
    have hv : Measurable fun p : (Fin n → Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i => (p.1 j, p.2) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    exact hv (hM l)
  have one : ∀ i, ∫ ω, (if i ∈ seen (fun j => roundReading L (ω j)) k x then 0
        else incr μ F A (roundReading L (ω k)) i x) ∂Measure.pi (fun _ : Fin n => κ) =
      (∫ θ, incr μ F A (roundReading L θ) i x ∂κ) *
        (∫ θ, (if i ∈ roundReading L θ x then (0 : ℝ) else 1) ∂κ) ^ (k : ℕ) := by
    intro i
    let f : Fin n → (Σ _ : Option J, ∀ a, Ξ a) → ℝ := fun j θ =>
      if j = k then incr μ F A (roundReading L θ) i x
      else if j < k then (if i ∈ roundReading L θ x then 0 else 1) else 1
    have e : ∀ ω : Fin n → Σ _ : Option J, ∀ a, Ξ a,
        (if i ∈ seen (fun j => roundReading L (ω j)) k x then 0
          else incr μ F A (roundReading L (ω k)) i x) = ∏ j, f j (ω j) := by
      intro ω
      have hk : f k (ω k) = incr μ F A (roundReading L (ω k)) i x := ite_eq_left rfl
      rw [← Finset.mul_prod_erase _ (fun j => f j (ω j)) (Finset.mem_univ k), hk]
      have hrest : ∏ j ∈ Finset.univ.erase k, f j (ω j) =
          if i ∈ seen (fun j => roundReading L (ω j)) k x then 0 else 1 := by
        split_ifs with h
        · obtain ⟨j, hj, hij⟩ := mem_seen.1 h
          refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj.ne, Finset.mem_univ j⟩) ?_
          simp only [f, ite_eq_right hj.ne, ite_eq_left hj, ite_eq_left hij]
        · refine Finset.prod_eq_one fun j hj => ?_
          have hjk := (Finset.mem_erase.1 hj).1
          simp only [f, ite_eq_right hjk]
          split_ifs with h1 h2
          · exact absurd (mem_seen.2 ⟨j, h1, h2⟩) h
          all_goals rfl
      rw [hrest]
      split_ifs <;> simp
    simp only [e]
    rw [integral_fintype_prod_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have hfk : f k = fun θ => incr μ F A (roundReading L θ) i x :=
      funext fun θ => ite_eq_left rfl
    rw [hfk]
    congr 1
    rw [← Finset.prod_subset (s₁ := Finset.Iio k)
      (fun j hj => Finset.mem_erase.2 ⟨(Finset.mem_Iio.1 hj).ne, Finset.mem_univ j⟩)]
    · rw [Finset.prod_congr rfl fun j hj => ?_, Finset.prod_const, Fin.card_Iio]
      have hj' := Finset.mem_Iio.1 hj
      exact integral_congr_ae (.of_forall fun θ => by
        simp only [f, ite_eq_right hj'.ne, ite_eq_left hj'])
    · intro j hj hj'
      have h1 := (Finset.mem_erase.1 hj).1
      have h2 : ¬ j < k := fun h => hj' (Finset.mem_Iio.2 h)
      simp [f, h1, h2]
  have hZi : ∀ i, Integrable
      (fun ω : Fin n → Σ _ : Option J, ∀ a, Ξ a =>
        if i ∈ seen (fun j => roundReading L (ω j)) k x then 0
        else incr μ F A (roundReading L (ω k)) i x) (Measure.pi fun _ : Fin n => κ) := by
    intro i
    refine Integrable.of_bound ?_ (envelope μ F A i x) (.of_forall fun ω => ?_)
    · exact (Measurable.ite (hseen i) measurable_const
        ((hθ i).comp (measurable_pi_apply k))).aestronglyMeasurable
    · split_ifs
      · simpa using envelope_nonneg i x
      · exact abs_incr_le _ _ _
  simp only [roundSum]
  rw [integral_finsetSum _ fun i _ => hZi i]
  simp only [one, κ, integral_incr_roundReading hF hw hN hwN hm,
    integral_notMem_roundReading hw hN hwN hm]
  have e2 : ∀ a i, ∫ ξ, incr μ F A (L a ξ) i x * (1 - load ν w L i x / N) ^ (k : ℕ) ∂ν a =
      (∫ ξ, incr μ F A (L a ξ) i x ∂ν a) * (1 - load ν w L i x / N) ^ (k : ℕ) :=
    fun a i => integral_mul_const _ _
  simp only [e2, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- The mean over all seeds of the pairing of `F` with the sum of the round `k`. -/
theorem integral_pi_integral_mul_roundSum (hF : Measurable F)
    (hF2 : MemLp F 2 (Measure.infinitePi μ)) (hw : ∀ a, 0 ≤ w a) {n : ℕ} {N : ℝ} (hN : 0 < N)
    (hwN : ∑ a, w a ≤ N) (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l})
    (k : Fin n)
    (hjoint : Integrable
      (fun p : (Fin n → Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i =>
        F p.2 * roundSum μ F A (fun j => roundReading L (p.1 j)) k p.2)
      ((Measure.pi fun _ : Fin n => roundLaw ν w N).prod (Measure.infinitePi μ))) :
    ∫ ω, ∫ x, F x * roundSum μ F A (fun j => roundReading L (ω j)) k x ∂Measure.infinitePi μ
        ∂Measure.pi (fun _ : Fin n => roundLaw ν w N) =
      (pairing μ F A ν w L fun y => (1 - y / N) ^ (k : ℕ)) / N := by
  have := isProbabilityMeasure_roundLaw (ν := ν) hw hN hwN
  set Q := Measure.infinitePi μ
  have swap : ∫ ω, ∫ x, F x * roundSum μ F A (fun j => roundReading L (ω j)) k x ∂Q
        ∂Measure.pi (fun _ : Fin n => roundLaw ν w N) =
      ∫ x, ∫ ω, F x * roundSum μ F A (fun j => roundReading L (ω j)) k x
        ∂Measure.pi (fun _ : Fin n => roundLaw ν w N) ∂Q :=
    (integral_prod _ hjoint).symm.trans (integral_prod_symm _ hjoint)
  rw [swap]
  simp only [integral_const_mul, integral_roundSum_pi hF hw hN hwN hm, mul_div_assoc']
  rw [integral_div, pairing]
  congr 1
  have hG : ∀ a i, Integrable (fun p : Ξ a × ∀ i, S i =>
      F p.2 * incr μ F A (L a p.1) i p.2 * (1 - load ν w L i p.2 / N) ^ (k : ℕ))
      ((ν a).prod Q) := by
    intro a i
    refine ((hF2.abs.integrable_mul (memLp_envelope hF hF2 i (A := A))).comp_snd (ν a)).mono'
      (((hF.comp measurable_snd).mul (measurable_incr_joint hF (hm a) i)).mul
        (((measurable_const.sub ((measurable_load hm i).div_const _)).pow_const _).comp
          measurable_snd)).aestronglyMeasurable (.of_forall fun p => ?_)
    have h1 : |1 - load ν w L i p.2 / N| ≤ 1 := by
      have h2 := (load_le hw i p.2 (ν := ν) (L := L)).trans hwN
      have h3 : load ν w L i p.2 / N ≤ 1 := (div_le_one hN).2 h2
      have h4 : 0 ≤ load ν w L i p.2 / N := div_nonneg (load_nonneg hw _ _) hN.le
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs (1 - _)]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) h1)).trans ?_
    exact mul_le_mul_of_nonneg_left (abs_incr_le _ _ _) (norm_nonneg _)
  have hx : ∀ a i, Integrable (fun x => ∫ ξ, F x * incr μ F A (L a ξ) i x *
      (1 - load ν w L i x / N) ^ (k : ℕ) ∂ν a) Q := fun a i => (hG a i).integral_prod_right
  have e : ∀ x, F x * (∑ a, w a * ∑ i ∈ A, ∫ ξ, incr μ F A (L a ξ) i x *
        (1 - load ν w L i x / N) ^ (k : ℕ) ∂ν a) =
      ∑ a, w a * ∑ i ∈ A, ∫ ξ, F x * incr μ F A (L a ξ) i x *
        (1 - load ν w L i x / N) ^ (k : ℕ) ∂ν a := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ => (mul_assoc _ _ _).symm)
  simp only [e]
  rw [integral_finsetSum _ fun a _ => (integrable_finsetSum _ fun i _ => hx a i).const_mul (w a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hx a i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (integral_integral_swap (f := fun ξ x => F x * incr μ F A (L a ξ) i x *
    (1 - load ν w L i x / N) ^ (k : ℕ)) (hG a i)).symm

/-- **The inequality of the rounds.** -/
theorem sq_sum_pairing_le (hF : Measurable F) (hF2 : MemLp F 2 (Measure.infinitePi μ))
    (hw : ∀ a, 0 ≤ w a) (hL : ∀ a ξ, IsReading A (L a ξ))
    (hm : ∀ a l, MeasurableSet {p : Ξ a × ∀ i, S i | L a p.1 p.2 = l})
    {n : ℕ} (hn : 0 < n) (hwn : ∑ a, w a ≤ n) (c : Fin n → ℝ) :
    (∑ k : Fin n, c k * pairing μ F A ν w L fun y => (1 - y / n) ^ (k : ℕ)) ^ 2 ≤
      (∫ x, F x ^ 2 ∂Measure.infinitePi μ) * energy μ F A ν w L * n * ∑ k, c k ^ 2 := by
  set Q := Measure.infinitePi μ
  set N : ℝ := (n : ℝ)
  have hN : 0 < N := Nat.cast_pos.2 hn
  have := isProbabilityMeasure_roundLaw (ν := ν) hw hN hwn
  set κ := roundLaw ν w N
  set P : Measure (Fin n → Σ _ : Option J, ∀ a, Ξ a) := Measure.pi fun _ => κ with hP
  have hM := measurableSet_roundReading hm
  let M : (Fin n → Σ _ : Option J, ∀ a, Ξ a) → Fin n → (∀ i, S i) → List I :=
    fun ω j => roundReading L (ω j)
  have hMj : ∀ j l, MeasurableSet
      {p : (Fin n → Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i | M p.1 j p.2 = l} := by
    intro j l
    have hv : Measurable fun p : (Fin n → Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i => (p.1 j, p.2) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    exact hv (hM l)
  let E : (∀ i, S i) → ℝ := fun x => ∑ i ∈ A, envelope μ F A i x
  have hE : MemLp E 2 Q := memLp_finsetSum _ fun i _ => memLp_envelope hF hF2 i
  have hF1 : Integrable (fun x => |F x| * E x) Q := hF2.abs.integrable_mul hE
  have hjoint : ∀ k, Integrable
      (fun p : (Fin n → Σ _ : Option J, ∀ a, Ξ a) × ∀ i, S i =>
        F p.2 * roundSum μ F A (M p.1) k p.2) (P.prod Q) := by
    intro k
    refine (hF1.comp_snd P).mono' ((hF.comp measurable_snd).mul
      (measurable_roundSum hF hMj k)).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_roundSum_le _ _ _) (norm_nonneg _)
  let β : (Σ _ : Option J, ∀ a, Ξ a) → ℝ := fun θ =>
    ∑ i ∈ A, ∫ x, incr μ F A (roundReading L θ) i x ^ 2 ∂Q
  have hmθ : ∀ θ l, MeasurableSet {x | roundReading L θ x = l} := fun θ l =>
    measurable_prodMk_left (x := θ) (hM l)
  have hβm : Measurable β := Finset.measurable_sum _ fun i _ =>
    (StronglyMeasurable.integral_prod_right' (ν := Q)
      ((measurable_incr_joint hF hM i).pow_const 2).stronglyMeasurable).measurable
  have hβ : Integrable β κ := by
    refine Integrable.of_bound hβm.aestronglyMeasurable
      (∑ i ∈ A, ∫ x, envelope μ F A i x ^ 2 ∂Q) (.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ => integral_mono
      (memLp_incr hF hF2 (hmθ θ) i).integrable_sq (memLp_envelope hF hF2 i).integrable_sq
      fun x => ?_
    exact sq_le_sq' (abs_le.1 (abs_incr_le _ _ _)).1 (abs_le.1 (abs_incr_le _ _ _)).2
  have hβint : ∀ k : Fin n, Integrable (fun ω => β (ω k)) P := fun k =>
    integrable_comp_eval (μ := fun _ : Fin n => κ) (i := k) hβ
  let T : Fin n → (Fin n → Σ _ : Option J, ∀ a, Ξ a) → ℝ := fun k ω =>
    ∫ x, F x * roundSum μ F A (M ω) k x ∂Q
  have hT : ∀ k, Integrable (T k) P := fun k => (hjoint k).integral_prod_left
  let G : (Fin n → Σ _ : Option J, ∀ a, Ξ a) → ℝ := fun ω => ∑ k, c k * T k ω
  have hG : ∀ ω, G ω = ∫ x, F x * ∑ k, c k * roundSum μ F A (M ω) k x ∂Q := by
    intro ω
    have hz : ∀ k, MemLp (roundSum μ F A (M ω) k) 2 Q := fun k =>
      memLp_roundSum hF hF2 (fun j l => hmθ (ω j) l) k
    have e : ∀ x, F x * ∑ k, c k * roundSum μ F A (M ω) k x =
        ∑ k, c k * (F x * roundSum μ F A (M ω) k x) := fun x => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hi : ∀ k, Integrable (fun x => c k * (F x * roundSum μ F A (M ω) k x)) Q := fun k =>
      (hF2.integrable_mul (hz k)).const_mul _
    simp only [G, T, e]
    rw [integral_finsetSum _ fun k _ => hi k]
    exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
  have hG2 : MemLp G 2 P := by
    refine MemLp.of_bound
      (integrable_finsetSum _ fun k _ => (hT k).const_mul _).aestronglyMeasurable
      (∑ k, |c k| * ∫ x, |F x| * E x ∂Q) (.of_forall fun ω => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hF1 (.of_forall fun x => ?_))
      (abs_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (abs_roundSum_le _ _ _) (norm_nonneg _)
  have fixed : ∀ ω, G ω ^ 2 ≤ (∫ x, F x ^ 2 ∂Q) * ∑ k, c k ^ 2 * β (ω k) := fun ω => by
    rw [hG]
    exact sq_integral_mul_sum_roundSum_le hF hF2 (fun j => isReading_roundReading hL (ω j))
      (fun j l => hmθ (ω j) l) c
  have hGmean : ∫ ω, G ω ∂P =
      (∑ k : Fin n, c k * pairing μ F A ν w L fun y => (1 - y / N) ^ (k : ℕ)) / N := by
    simp only [G]
    rw [integral_finsetSum _ fun k _ => (hT k).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, mul_div_assoc]
    congr 1
    exact integral_pi_integral_mul_roundSum hF hF2 hw hN hwn hm k (hjoint k)
  have jensen : (∫ ω, G ω ∂P) ^ 2 ≤ ∫ ω, G ω ^ 2 ∂P := by
    have h := ProbabilityTheory.variance_nonneg G P
    rw [ProbabilityTheory.variance_eq_sub hG2, sub_nonneg] at h
    exact h
  have total : (∫ ω, G ω ∂P) ^ 2 ≤
      (∫ x, F x ^ 2 ∂Q) * ∑ k, c k ^ 2 * (energy μ F A ν w L / N) := by
    have hi : ∀ k, Integrable (fun ω => c k ^ 2 * β (ω k)) P := fun k => (hβint k).const_mul _
    refine jensen.trans ((integral_mono hG2.integrable_sq
      ((integrable_finsetSum _ fun k _ => hi k).const_mul _) fixed).trans_eq ?_)
    rw [integral_const_mul, integral_finsetSum _ fun k _ => hi k]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, ← integral_energy_roundReading hF hF2 hw hN hwn hm]
    congr 1
    exact integral_comp_eval (μ := fun _ : Fin n => κ) (i := k) hβm.aestronglyMeasurable
  rw [hGmean, ← Finset.sum_mul, div_pow, div_le_iff₀ (pow_pos hN 2)] at total
  refine total.trans_eq ?_
  field_simp

end HDHC.AdaptiveProjection
