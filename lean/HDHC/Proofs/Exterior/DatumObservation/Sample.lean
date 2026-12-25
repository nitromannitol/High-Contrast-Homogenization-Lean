module

public import HDHC.Statements.ThreeStart.AdjointFar
public import HDHC.Proofs.Exterior.DatumObservation.Identity
import HDHC.Proofs.Walk.FluxVariance.Basic
import HDHC.Proofs.Walk.WalkProjection.Sum

/-!
# The difference of the two observations: one sample

By the identity of `Identity.lean` and the Cauchy–Schwarz inequality with the weights
`(1 + |z - x₀|)^{±10}`, the difference of the observations is bounded by the product of a weighted
sum of the mass of the adjoint solution outside the region of the datum and a weighted sum of the
speed mass. The first sum is split into the cells near `x₀` and dyadic annuli.
-/

@[expose] public section

open Matrix
open scoped ENNReal

namespace HDHC.ExtG

open HDHC.Change

/-- `1 + |z - x₀|`. -/
def rhoAt {d : ℕ} (x₀ : Vec d) (z : Fin d → ℤ) : ℝ := 1 + ‖intVec z - x₀‖

theorem one_le_rhoAt {d : ℕ} (x₀ : Vec d) (z : Fin d → ℤ) : 1 ≤ rhoAt x₀ z :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- The inverse eighth powers of the distances from a point of `ℝ⁴` to the lattice have a sum that
is bounded uniformly in the point. -/
theorem exists_sum_rhoAt_le : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ x₀ : Vec 4,
    ∑' z, ENNReal.ofReal ((rhoAt x₀ z ^ 8)⁻¹) ≤ c := by
  set f : ℤ → ℝ≥0∞ := fun k => 4 * ENNReal.ofReal (((1 + |(k : ℝ)|) ^ 2)⁻¹) with hf
  have hfin : ∑' k, f k ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) W8.tsum_inv_one_add_abs_sq_ne_top
  refine ⟨(∑' k, f k) ^ 4, ENNReal.pow_ne_top hfin, fun x₀ => ?_⟩
  set a : Fin 4 → ℤ := fun i => ⌊x₀ i⌋ with ha
  have h1 : ∀ z : Fin 4 → ℤ, ENNReal.ofReal ((rhoAt x₀ z ^ 8)⁻¹) ≤ ∏ i, f ((z - a) i) := by
    intro z
    have hr : 0 < rhoAt x₀ z := zero_lt_one.trans_le (one_le_rhoAt _ _)
    have h2 : ∀ i, (rhoAt x₀ z ^ 2)⁻¹ ≤
        4 * ((1 + |(((z - a) i : ℤ) : ℝ)|) ^ 2)⁻¹ := fun i => by
      have h3 : |(z i : ℝ) - x₀ i| ≤ ‖intVec z - x₀‖ := by
        have := norm_le_pi_norm (intVec z - x₀) i
        simpa [intVec, Real.norm_eq_abs] using this
      have h4 : 1 + |(((z - a) i : ℤ) : ℝ)| ≤ 2 * rhoAt x₀ z := by
        have h5 : |x₀ i - a i| ≤ 1 := by
          rw [ha, abs_le]
          constructor
          · linarith [Int.floor_le (x₀ i)]
          · linarith [Int.lt_floor_add_one (x₀ i)]
        have h6 := abs_sub_le (z i : ℝ) (x₀ i) (a i : ℝ)
        rw [rhoAt, Pi.sub_apply, Int.cast_sub]
        linarith [norm_nonneg (intVec z - x₀)]
      have h5 : (1 + |(((z - a) i : ℤ) : ℝ)|) ^ 2 ≤ 4 * rhoAt x₀ z ^ 2 :=
        (pow_le_pow_left₀ (by positivity) h4 2).trans_eq (by ring)
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
        mul_comm]
      exact h5
    have h6 : (rhoAt x₀ z ^ 8)⁻¹ = ∏ _i : Fin 4, (rhoAt x₀ z ^ 2)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]
    rw [h6, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_le_prod fun i _ => ?_
    refine (ENNReal.ofReal_le_ofReal (h2 i)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine (ENNReal.tsum_le_tsum h1).trans_eq ?_
  rw [← W8.tsum_pi_prod f 4]
  exact (Equiv.subRight a).tsum_eq fun w => ∏ i, f (w i)

variable {n k : ℕ} {U κ₀ c t : ℝ} {A : (Fin 4 → ℤ) → CellMap 4 n} {H : (Fin 4 → ℤ) → ℝ}
  {m : Contact 4 n → ℝ}

/-- The weighted Cauchy–Schwarz inequality for a sum over the terminals. -/
theorem sq_tsum_le_weighted {α : Type*} {μ v g B : α → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hB : ∀ x, 0 < B x) (hs : Summable fun x => μ x * v x * g x) (P : α → Prop) [DecidablePred P]
    (h0 : ∀ x, ¬P x → g x = 0) :
    ENNReal.ofReal ((∑' x, μ x * v x * g x) ^ 2) ≤
      (∑' x, ENNReal.ofReal (μ x) * ENNReal.ofReal (if P x then (|v x| * B x) ^ 2 else 0)) *
        ∑' x, ENNReal.ofReal (μ x) * ENNReal.ofReal ((|g x| / B x) ^ 2) := by
  have h1 : ENNReal.ofReal |∑' x, μ x * v x * g x| ≤
      ∑' x, ENNReal.ofReal (μ x) * (ENNReal.ofReal (if P x then |v x| * B x else 0) *
        ENNReal.ofReal (|g x| / B x)) := by
    have h2 : |∑' x, μ x * v x * g x| ≤ ∑' x, |μ x * v x * g x| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hs.abs]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : P x
    · rw [ite_eq_left hx, ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hB x).le),
        ← ENNReal.ofReal_mul (hμ x)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hμ x)]
      have := (hB x).ne'
      field_simp
    · simp [h0 x hx]
  have h3 := pow_le_pow_left' h1 2
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] at h3
  refine h3.trans ((W8.tsum_mul_sq_le _ _ _).trans (le_of_eq ?_))
  congr 1
  · refine tsum_congr fun x => ?_
    split_ifs
    · rw [ENNReal.ofReal_pow (mul_nonneg (abs_nonneg _) (hB x).le)]
    · simp
  · exact tsum_congr fun x => by
      rw [ENNReal.ofReal_pow (div_nonneg (abs_nonneg _) (hB x).le)]

/-- A sum over the terminals, cell by cell. -/
theorem tsum_contact_eq {d n : ℕ} (F : Contact d n → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑' x, ENNReal.ofReal (F x) = ∑' z, ENNReal.ofReal (faceSum z F) := by
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun z => ?_
  rw [tsum_fintype, faceSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => hF _]

/-- The difference of the observations of the affine datum and of the bounded datum: the mass of
the adjoint solution in the cells outside `Z`, weighted with `(1 + |z - x₀|)^10`, times the speed
mass weighted with `(1 + |z - x₀|)^{-8}`. -/
theorem sq_affine_sub_le (ht : 1 ≤ t) (f : IsNetworkField U c κ₀ A H) (s : IsSpeedMass c k A H m)
    {B : Finset (Fin 4 → ℤ)} {a a' : (Fin 4 → ℤ) → Vec 4} (ha : ∀ z ∉ B, a z = 0)
    (ha' : ∀ z ∉ B, a' z = 0) {f₀ : Contact 4 n → ℝ} (hf : f₀.support.Finite) (p x₀ : Vec 4)
    {R : Set (Vec 4)} (hR : ∀ x : Contact 4 n, x.point ∈ R → f₀ x = vecDot p (x.point - x₀))
    (hR' : ∀ x : Contact 4 n, x.point ∉ R → f₀ x = 0) (Z : Set (Fin 4 → ℤ)) [DecidablePred (· ∈ Z)]
    (hZ : ∀ x : Contact 4 n, x.1 ∈ Z → x.point ∈ R) :
    let w := (Observation.flux a a').adjoint κ₀ U t A m
    ENNReal.ofReal ((Observation.fluxValue U A a a' (affineVolt κ₀ t A m p) -
          Observation.fluxValue U A a a' ((fieldWalk κ₀ A m t).resolvent f₀)) ^ 2) ≤
      ENNReal.ofReal (64 * vecNormSq p * t⁻¹) *
        (∑' z, ENNReal.ofReal (rhoAt x₀ z ^ 10) *
          (if z ∈ Z then 0 else ENNReal.ofReal (t⁻¹ * faceSum z fun x => m x * w x ^ 2))) *
        ∑' z, ENNReal.ofReal ((rhoAt x₀ z ^ 8)⁻¹) * ENNReal.ofReal (faceSum z m) := by
  classical
  intro w
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos 4 n).le.trans (s.area_le x)
  have hp0 : 0 ≤ vecNormSq p := by
    rw [vecNormSq, vecDot]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  obtain ⟨hsum, heq⟩ := affine_sub_resolvent (by norm_num) ht f s ha ha' hf p x₀
  set g : Contact 4 n → ℝ := fun x => vecDot p (x.point - x₀) - f₀ x with hg
  have hg0 : ∀ x : Contact 4 n, ¬x.point ∉ R → g x = 0 := fun x hx => by
    simp only [hg, hR x (not_not.1 hx), sub_self]
  set ρ : Contact 4 n → ℝ := fun x => rhoAt x₀ x.1 with hρ
  have hρ0 : ∀ x, 0 < ρ x := fun x => zero_lt_one.trans_le (one_le_rhoAt _ _)
  have h1 := sq_tsum_le_weighted (μ := m) (v := w) (g := g) (B := fun x => ρ x ^ 5) hm0
    (fun x => pow_pos (hρ0 x) 5) hsum (fun x => x.point ∉ R) hg0
  -- the sum with the mass of the adjoint solution
  have hX : ∑' x, ENNReal.ofReal (m x) *
        ENNReal.ofReal (if x.point ∉ R then (|w x| * ρ x ^ 5) ^ 2 else 0) ≤
      ENNReal.ofReal t * ∑' z, ENNReal.ofReal (rhoAt x₀ z ^ 10) *
        (if z ∈ Z then 0 else ENNReal.ofReal (t⁻¹ * faceSum z fun x => m x * w x ^ 2)) := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have hr : 0 ≤ rhoAt x₀ z ^ 10 := by
      have := one_le_rhoAt x₀ z
      positivity
    rw [tsum_fintype]
    split_ifs with hz
    · rw [mul_zero, mul_zero]
      refine (Finset.sum_eq_zero fun σ _ => ?_).le
      rw [ite_eq_right (not_not.2 (hZ (z, σ) hz)), ENNReal.ofReal_zero, mul_zero]
    · have h2 : ENNReal.ofReal t * (ENNReal.ofReal (rhoAt x₀ z ^ 10) *
            ENNReal.ofReal (t⁻¹ * faceSum z fun x => m x * w x ^ 2)) =
          ∑ σ : FacePlace 4 n, ENNReal.ofReal (rhoAt x₀ z ^ 10) *
            ENNReal.ofReal (m (z, σ) * w (z, σ) ^ 2) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul ht0.le, mul_inv_cancel_left₀ ht0.ne', faceSum,
          ENNReal.ofReal_sum_of_nonneg fun σ _ => mul_nonneg (hm0 _) (sq_nonneg _),
          Finset.mul_sum]
      rw [h2]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← ENNReal.ofReal_mul (hm0 _), ← ENNReal.ofReal_mul hr]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : Contact.point (z, σ) ∈ R
      · rw [ite_eq_right (not_not.2 hx), mul_zero]
        exact mul_nonneg hr (mul_nonneg (hm0 _) (sq_nonneg _))
      · rw [ite_eq_left hx, mul_pow, sq_abs]
        refine le_of_eq ?_
        simp only [hρ]
        ring
  -- the sum with the datum
  have hY : ∑' x, ENNReal.ofReal (m x) * ENNReal.ofReal ((|g x| / ρ x ^ 5) ^ 2) ≤
      ENNReal.ofReal (64 * vecNormSq p) *
        ∑' z, ENNReal.ofReal ((rhoAt x₀ z ^ 8)⁻¹) * ENNReal.ofReal (faceSum z m) := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have hr : 0 < rhoAt x₀ z := zero_lt_one.trans_le (one_le_rhoAt _ _)
    rw [tsum_fintype, faceSum, ENNReal.ofReal_sum_of_nonneg fun σ _ => hm0 _, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have h2 : |g (z, σ)| ≤ 8 * √(vecNormSq p) * rhoAt x₀ z := by
      by_cases hx : Contact.point (z, σ) ∈ R
      · rw [hg0 _ (not_not.2 hx), abs_zero]
        positivity
      have h3 : ‖Contact.point (z, σ) - x₀‖ ≤ 2 * rhoAt x₀ z := by
        have h4 := Change.norm_point_sub_le (z, σ)
        have h5 := norm_sub_le_norm_sub_add_norm_sub (Contact.point (z, σ)) (intVec z) x₀
        dsimp only at h4
        rw [rhoAt]
        linarith [norm_nonneg (intVec z - x₀)]
      have h4 : ∀ i, |p i * (Contact.point (z, σ) - x₀) i| ≤
          √(vecNormSq p) * (2 * rhoAt x₀ z) := fun i => by
        rw [abs_mul]
        refine mul_le_mul (Real.abs_le_sqrt ?_) ((norm_le_pi_norm _ i).trans h3) (abs_nonneg _)
          (Real.sqrt_nonneg _)
        rw [sq]
        exact Finset.single_le_sum (f := fun j => p j * p j) (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      simp only [hg, hR' _ hx, sub_zero, vecDot]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h4 i).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by push_cast; ring)
    have h3 : (|g (z, σ)| / ρ (z, σ) ^ 5) ^ 2 ≤ 64 * vecNormSq p * (rhoAt x₀ z ^ 8)⁻¹ := by
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hp0] at h4
      rw [div_pow]
      refine (div_le_div_of_nonneg_right h4 (sq_nonneg _)).trans (le_of_eq ?_)
      simp only [hρ]
      field_simp
      ring
    rw [← ENNReal.ofReal_mul (hm0 _), ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hr.le 8)),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left h3 (hm0 _)).trans (le_of_eq ?_))
    ring
  rw [heq, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  refine (mul_le_mul_right (h1.trans (mul_le_mul' hX hY)) _).trans (le_of_eq ?_)
  have h2 : ENNReal.ofReal (t⁻¹ ^ 2) * ENNReal.ofReal t = ENNReal.ofReal t⁻¹ := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), sq, mul_assoc, inv_mul_cancel₀ ht0.ne', mul_one]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 64 * vecNormSq p), ← h2]
  ring

/-- The square of the observation of the bounded datum: the mass of the adjoint solution times the
mass of the datum. -/
theorem sq_datum_le (ht : 1 ≤ t) (f : IsNetworkField U c κ₀ A H) (s : IsSpeedMass c k A H m)
    {B : Finset (Fin 4 → ℤ)} {a a' : (Fin 4 → ℤ) → Vec 4} (ha : ∀ z ∉ B, a z = 0)
    (ha' : ∀ z ∉ B, a' z = 0) {f₀ : Contact 4 n → ℝ} (hf : f₀.support.Finite) :
    let w := (Observation.flux a a').adjoint κ₀ U t A m
    ENNReal.ofReal (Observation.fluxValue U A a a' ((fieldWalk κ₀ A m t).resolvent f₀) ^ 2) ≤
      (∑' z, ENNReal.ofReal (t⁻¹ * faceSum z fun x => m x * w x ^ 2)) *
        ∑' z, ENNReal.ofReal (t⁻¹ * faceSum z fun x => m x * f₀ x ^ 2) := by
  classical
  intro w
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hm0 : ∀ x, 0 ≤ m x := fun x => (contactArea_pos 4 n).le.trans (s.area_le x)
  obtain ⟨-, heq⟩ := value_resolvent (by norm_num) ht f s ha ha' hf
  have hs : Summable fun x => m x * w x * f₀ x :=
    summable_of_hasFiniteSupport (hf.subset fun x hx h0 => hx (by simp only [h0, mul_zero]))
  have h1 := sq_tsum_le_weighted (μ := m) (v := w) (g := f₀) (B := fun _ => 1) hm0
    (fun _ => one_pos) hs (fun _ => True) fun _ h => (h trivial).elim
  simp only [ite_true, mul_one, div_one, sq_abs] at h1
  have h2 : ∀ v : Contact 4 n → ℝ,
      ∑' x, ENNReal.ofReal (m x) * ENNReal.ofReal (v x ^ 2) =
        ENNReal.ofReal t * ∑' z, ENNReal.ofReal (t⁻¹ * faceSum z fun x => m x * v x ^ 2) := by
    intro v
    simp only [← ENNReal.ofReal_mul (hm0 _)]
    rw [tsum_contact_eq _ fun x => mul_nonneg (hm0 x) (sq_nonneg _), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.ofReal_mul ht0.le, mul_inv_cancel_left₀ ht0.ne']
  rw [h2, h2] at h1
  rw [heq, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  have h3 : ENNReal.ofReal (t⁻¹ ^ 2) * (ENNReal.ofReal t * ENNReal.ofReal t) = 1 := by
    rw [← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  rw [mul_mul_mul_comm, ← mul_assoc, h3, one_mul]

end HDHC.ExtG
