module

public import HDHC.Statements.Compact.ChainExistence
public import HDHC.Statements.Exterior.PlatePrice
public import HDHC.Statements.Exterior.ThinScales
public import HDHC.Proofs.Compact.LowerLevelMeans.LevelBounds
public import HDHC.Proofs.Compact.TailFour.Kernel
public import HDHC.Proofs.Compact.ShapeAxioms.Forms
public import HDHC.Proofs.Three.DeterminantRatio.LevelComparison

/-!
# The level below, for the price of the plates

The level `Z = U^{9/10 - 5κ}` of the proof of the lemma on the price of the plates: a reduction of
`Λ_U` at `Z`, its radius `S_Z ≤ (2K)^C r U^{-2κ}` with `r = U^{9/20}`, the matrix `A_Z` along the
first eigenvector and across it, and the bound for the skew part `K_Z`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtE

/-- A vector is the sum of its coefficients in an orthonormal family of four vectors. -/
theorem sum_coeff_smul {e : Fin 4 → Vec 4}
    (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0) (w : Vec 4) :
    ∑ i, vecDot (e i) w • e i = w := by
  set B : Mat 4 := Matrix.of fun i j => e i j with hB
  have h1 : B * Bᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply, ← ho i j]
    rfl
  have h2 : Bᵀ * B = 1 := mul_eq_one_comm.1 h1
  have h3 : Bᵀ *ᵥ (B *ᵥ w) = w := by rw [mulVec_mulVec, h2, one_mulVec]
  conv_rhs => rw [← h3]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Across the first vector the form of `M` is at most the bound for the other eigenvalues. -/
theorem form_le_of_orthogonal {M : Mat 4} {e : Fin 4 → Vec 4} {ev : Fin 4 → ℝ}
    (ho : ∀ i j, vecDot (e i) (e j) = if i = j then 1 else 0)
    (he : ∀ i, M *ᵥ e i = ev i • e i) {T : ℝ} (hT : ∀ i, i ≠ 0 → ev i ≤ T) {w : Vec 4}
    (hw : vecDot (e 0) w = 0) : w ⬝ᵥ (M *ᵥ w) ≤ T * vecNormSq w := by
  set c : Fin 4 → ℝ := fun i => vecDot (e i) w with hc
  have hexp : ∑ i, c i • e i = w := sum_coeff_smul ho w
  have hdot : ∀ i, w ⬝ᵥ e i = c i := fun i => dotProduct_comm _ _
  have hMw : M *ᵥ w = ∑ i, (c i * ev i) • e i := by
    conv_lhs => rw [← hexp]
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, he, smul_smul]
  have h1 : w ⬝ᵥ (M *ᵥ w) = ∑ i, ev i * c i ^ 2 := by
    rw [hMw, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [dotProduct_smul, hdot, smul_eq_mul]; ring
  have h2 : vecNormSq w = ∑ i, c i ^ 2 := by
    have : w ⬝ᵥ w = ∑ i, c i ^ 2 := by
      conv_lhs => arg 2; rw [← hexp]
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [dotProduct_smul, hdot, smul_eq_mul, sq]
    exact this
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i = 0
  · have : c i = 0 := by rw [hi]; exact hw
    simp [this]
  · exact mul_le_mul_of_nonneg_right (hT i hi) (sq_nonneg _)

/-- A skew matrix that is small across a unit vector is small. -/
theorem vecNormSq_skew_le {Km : Mat 4} (hK : Kmᵀ = -Km) {v : Vec 4} (hv : vecDot v v = 1) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ a, vecDot v a = 0 → vecNormSq (Km *ᵥ a) ≤ B * vecNormSq a) (w : Vec 4) :
    vecNormSq (Km *ᵥ w) ≤ 2 * B * vecNormSq w := by
  have hdd : ∀ x : Vec 4, vecNormSq x = x ⬝ᵥ x := fun _ => rfl
  have hsk : ∀ x y : Vec 4, x ⬝ᵥ (Km *ᵥ y) = -((Km *ᵥ x) ⬝ᵥ y) := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hK, neg_mulVec, neg_dotProduct]
  have hvv : vecNormSq v = 1 := by rw [hdd]; exact hv
  -- the image of `v`
  have horth : vecDot v (Km *ᵥ v) = 0 := by
    have h1 := hsk v v
    rw [dotProduct_comm (Km *ᵥ v)] at h1
    change v ⬝ᵥ (Km *ᵥ v) = 0
    linarith
  have hKv : vecNormSq (Km *ᵥ v) ≤ B := by
    set a := Km *ᵥ v with ha
    have h1 : vecNormSq a = -(vecDot v (Km *ᵥ a)) := by
      rw [hdd]
      have := hsk v a
      change a ⬝ᵥ a = -(v ⬝ᵥ (Km *ᵥ a))
      rw [this, neg_neg]
    have h2 := vecDot_sq_le v (Km *ᵥ a)
    rw [hvv, one_mul] at h2
    have h3 : vecNormSq a * vecNormSq a ≤ B * vecNormSq a := by
      have : vecNormSq a ^ 2 = vecDot v (Km *ᵥ a) ^ 2 := by rw [h1, neg_sq]
      rw [← sq, this]
      exact h2.trans (h a horth)
    rcases (vecNormSq_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0]; exact hB
    · exact le_of_mul_le_mul_right h3 h0
  set c : ℝ := vecDot v w with hc
  set a : Vec 4 := w - c • v with ha
  have hwa : w = c • v + a := by rw [ha]; abel
  have hva : vecDot v a = 0 := by
    change v ⬝ᵥ a = 0
    rw [ha, dotProduct_sub, dotProduct_smul, show v ⬝ᵥ v = 1 from hv, smul_eq_mul, mul_one]
    exact sub_self c
  have hsum : ∀ x y : Vec 4, vecNormSq (x + y) ≤ 2 * vecNormSq x + 2 * vecNormSq y := by
    intro x y
    simp only [vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]
  have hw2 : vecNormSq w = c ^ 2 + vecNormSq a := by
    rw [hdd, hdd]
    conv_lhs => rw [hwa]
    have h1 : v ⬝ᵥ a = 0 := hva
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm a v, h1, show v ⬝ᵥ v = 1 from hv]
    ring
  have h1 : vecNormSq (c • (Km *ᵥ v)) = c ^ 2 * vecNormSq (Km *ᵥ v) :=
    CompactK1.vecNormSq_smul _ _
  have h2 : Km *ᵥ w = c • (Km *ᵥ v) + Km *ᵥ a := by
    conv_lhs => rw [hwa]
    rw [mulVec_add, mulVec_smul]
  rw [h2]
  refine (hsum _ _).trans ?_
  rw [h1, hw2]
  have h3 := h a hva
  have h4 := mul_le_mul_of_nonneg_left hKv (sq_nonneg c)
  nlinarith

/-- The level `Z = U^{9/10 - 5κ}` below `U`, with the bounds used for the price of the plates. -/
theorem exists_levelZ (hch : ChainExistence.Stmt) (hlim : LimitVoltage.Stmt)
    (hdec : LevelDecay.Stmt) (hsc : ThinScales.Stmt) (q : ThinConst) (hq : q.IsValid) :
    ∃ cZ C : ℝ, 1 ≤ cZ ∧ 0 ≤ C ∧
      ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (D : ThinData n S),
      IsThinSetting q D → ∃ G : Level 4 n S,
        G.U = D.F.U ^ (9 / 10 - 5 * Exterior.kap) ∧ IsLevel D.V cZ G ∧
        IsReduction D.V q.𝔟.compare G D.F ∧
        (∀ E : ℝ, G.radius Exterior.bet (1 / 4) E D.K ≤
          (2 * D.K) ^ (E + C) * D.F.U ^ (9 / 20 - 2 * Exterior.kap)) ∧
        vecNormSq (G.A *ᵥ D.e 0) ≤ (2 * D.K) ^ C * G.U ∧
        (∀ i, i ≠ 0 → vecNormSq (G.A *ᵥ D.e i) ≤ (2 * D.K) ^ C * D.F.U ^ Exterior.kap) ∧
        ∀ w, vecNormSq (G.Km *ᵥ w) ≤ (2 * D.K) ^ C * D.F.U ^ Exterior.kap * vecNormSq w := by
  obtain ⟨cN, hcN⟩ := hch 4 q.𝔟 (by norm_num) hq.compare
  obtain ⟨Cs, -, hscale⟩ := hsc q hq
  set cZ : ℝ := cN q.c 1 with hcZ
  have hc1 : 1 ≤ cZ := by
    have h := hcN.mono q.c hq.one_le_c (Nat.zero_le 1)
    rw [hcN.zero q.c hq.one_le_c] at h
    exact hq.one_le_c.trans h
  set cc : ℝ := q.𝔟.compare with hcc
  have hcc2 : (2000 : ℝ) ≤ cc := hq.compare
  obtain ⟨κc, -, hcmp⟩ := ThreeRatio.exists_level_comparison hlim 4 q.𝔟 cZ (by norm_num)
    (le_trans (by norm_num) hcc2) hc1
  obtain ⟨C₁, hC₁, hbd⟩ := CompactK12.exists_level_bounds hdec 4 q.𝔟 cZ (by norm_num) hc1
  refine ⟨cZ, C₁ + 8 * cc, hc1, by positivity, fun n S _ _ D h => ?_⟩
  have hK : 1 < D.K := h.one_lt
  have h2K : 1 ≤ 2 * D.K := by linarith
  have h2K0 : 0 < 2 * D.K := by linarith
  have hm := h.level.massLevel
  have hF := hm.level
  set U : ℝ := D.F.U with hUdef
  have hU : 1 ≤ U := hF.one_le
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hκ0 : (0 : ℝ) < Exterior.kap := by norm_num [Exterior.kap]
  set Z : ℝ := U ^ (9 / 10 - 5 * Exterior.kap) with hZ
  have hZ1 : 1 ≤ Z := Real.one_le_rpow hU (by norm_num [Exterior.kap])
  have hZU : Z ≤ U := by
    conv_rhs => rw [← Real.rpow_one U]
    exact Real.rpow_le_rpow_of_exponent_le hU (by norm_num [Exterior.kap])
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ1
  obtain ⟨H, hH0, hH, hred⟩ := hcN.chain q.c 1 hq.one_le_c n S D.V D.K h.mesh hK hm.cellEnv D.F hF
    (fun j => if j = 0 then U else Z) (by simp [hUdef])
    (by
      intro i j hij
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · simp [hi, hj]
        · simpa [hi, hj] using hZU
      · have hj : j ≠ 0 := by omega
        simp [hi, hj])
    (by intro j; by_cases hj : j = 0 <;> simp [hj, hU, hZ1])
  set G := H 1 with hGdef
  have hGU : G.U = Z := by simpa using (hH 1 le_rfl).1
  have hG : IsLevel D.V cZ G := (hH 1 le_rfl).2
  have hFz : IsLevel D.V cZ D.F := by
    have h0 := (hH 0 (Nat.zero_le 1)).2
    rwa [hH0] at h0
  have hR : IsReduction D.V cc G D.F := by
    have h0 := hred 0 one_pos
    rwa [hH0] at h0
  have hcompare := (hcmp n S D.V D.K hK hm.cellEnv D.F hFz).2 G hG hR
  obtain ⟨-, hup, hskew, -, -⟩ := hbd n S D.V D.K h.mesh hK hm.cellEnv G hG
  -- the constants
  have h8 : 8 * cc ≤ (2 * D.K) ^ (8 * cc) := by
    have h5 := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := 8 * cc) (by linarith)
    rw [show (1 : ℝ) + 1 = 2 by norm_num, mul_one] at h5
    exact (le_trans (by linarith) h5).trans
      (Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith))
  set k : ℝ := (2 * D.K) ^ C₁ with hk
  have hk1 : 1 ≤ k := Real.one_le_rpow h2K hC₁
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  set B : ℝ := (2 * D.K) ^ (C₁ + 8 * cc) with hB
  have hBk : B = k * (2 * D.K) ^ (8 * cc) := Real.rpow_add h2K0 _ _
  have h8B : 8 * cc * k ≤ B := by
    rw [hBk, mul_comm k]
    exact mul_le_mul_of_nonneg_right h8 hk0.le
  have h8k : 8 * cc ≤ 8 * cc * k := le_mul_of_one_le_right (by linarith) hk1
  have hkB : k ≤ B := (le_mul_of_one_le_left hk0.le (by linarith : (1 : ℝ) ≤ 8 * cc)).trans h8B
  -- the eigenvalues of `M_U`
  obtain ⟨-, -, -, -, -, h0, hi, -⟩ := hscale n S D h
  have hnt2 : D.timeLength ^ 2 = D.t / U := by
    have ht : 0 ≤ D.t := (Real.rpow_nonneg hU0.le _).trans h.le_time
    exact Real.sq_sqrt (div_nonneg ht hU0.le)
  have hnt0 : 0 ≤ D.timeLength := Real.sqrt_nonneg _
  have hlow : U ^ (1 + Exterior.alp) ≤ D.timeLength ^ 2 := by
    rw [hnt2, le_div_iff₀ hU0]
    refine le_of_eq_of_le ?_ h.le_time
    conv_lhs => arg 2; rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU0]
    congr 1; ring
  have hhigh : D.timeLength ^ 2 ≤ 2 * U ^ (1 + Exterior.alp) := by
    rw [hnt2, div_le_iff₀ hU0]
    refine h.time_le.trans (le_of_eq ?_)
    conv_rhs => rw [mul_assoc]; arg 2; arg 2; rw [← Real.rpow_one U]
    rw [← Real.rpow_add hU0]
    change 2 * U ^ (2 + Exterior.alp) = _
    congr 2; ring
  have heig0 : U ^ (1 - Exterior.the) / 2 ≤ D.eig 0 := by
    have hp : 0 < U ^ (1 + (Exterior.alp - Exterior.the) / 2) := Real.rpow_pos_of_pos hU0 _
    have h1 : 0 < D.eig 0 := by
      by_contra hcon
      rw [Real.sqrt_eq_zero'.2 (not_lt.1 hcon), mul_zero] at h0
      exact absurd (hp.trans_le h0) (lt_irrefl 0)
    have h2 := pow_le_pow_left₀ hp.le h0 2
    rw [mul_pow, Real.sq_sqrt h1.le, ← Real.rpow_mul_natCast hU0.le] at h2
    have h3 : U ^ ((1 + (Exterior.alp - Exterior.the) / 2) * ((2 : ℕ) : ℝ)) =
        U ^ (1 - Exterior.the) * U ^ (1 + Exterior.alp) := by
      rw [← Real.rpow_add hU0]; congr 1; push_cast; ring
    rw [h3] at h2
    have h4 := h2.trans (mul_le_mul_of_nonneg_right hhigh h1.le)
    have h5 : 0 < U ^ (1 + Exterior.alp) := Real.rpow_pos_of_pos hU0 _
    rw [div_le_iff₀ two_pos]
    refine le_of_mul_le_mul_right (h4.trans_eq ?_) h5
    ring
  have heigi : ∀ i, i ≠ 0 → D.eig i ≤ 4 * U ^ Exterior.kap := by
    intro i hi0
    rcases le_or_gt (D.eig i) 0 with hneg | hpos
    · exact hneg.trans (mul_nonneg (by norm_num) (Real.rpow_nonneg hU0.le _))
    have h1 := (hi i hi0).2
    have h2 := pow_le_pow_left₀ (mul_nonneg hnt0 (Real.sqrt_nonneg _)) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le, ← Real.rpow_mul_natCast hU0.le] at h2
    have h3 : U ^ ((1 + Exterior.alp + Exterior.kap) / 2 * ((2 : ℕ) : ℝ)) =
        U ^ Exterior.kap * U ^ (1 + Exterior.alp) := by
      rw [← Real.rpow_add hU0]; congr 1; push_cast; ring
    change D.timeLength ^ 2 * D.eig i ≤
      2 ^ 2 * U ^ ((1 + Exterior.alp + Exterior.kap) / 2 * ((2 : ℕ) : ℝ)) at h2
    rw [h3] at h2
    have h4 := (mul_le_mul_of_nonneg_right hlow hpos.le).trans h2
    have h5 : 0 < U ^ (1 + Exterior.alp) := Real.rpow_pos_of_pos hU0 _
    refine le_of_mul_le_mul_left (h4.trans_eq ?_) h5
    ring
  -- the matrix of the level below
  have hAM : ∀ a : Vec 4, vecNormSq (G.A *ᵥ a) = a ⬝ᵥ (G.M *ᵥ a) := by
    intro a
    rw [CompactK12.vecNormSq_levelA hG, Level.M, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hunit : ∀ i, vecDot (D.e i) (D.e i) = 1 := fun i => by
    rw [h.orthonormal i i, ite_eq_left rfl]
  have hnorm1 : ∀ i, vecNormSq (D.e i) = 1 := hunit
  have hacross : ∀ a, vecDot (D.e 0) a = 0 →
      vecNormSq (G.A *ᵥ a) ≤ 4 * cc * U ^ Exterior.kap * vecNormSq a := by
    intro a ha
    have h1 := (hcompare.1 a).1
    have h2 := form_le_of_orthogonal h.orthonormal h.eigenvector heigi ha
    rw [hAM]
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans_eq ?_)
    ring
  have hUκ : 1 ≤ U ^ Exterior.kap := Real.one_le_rpow hU hκ0.le
  refine ⟨G, hGU, hG, hR, fun E => ?_, ?_, fun i hi0 => ?_, fun w => ?_⟩
  · -- the radius
    have hMe : Z * U ^ (-Exterior.the) / (2 * cc) ≤ opNorm G.M := by
      have h1 := (hcompare.1 (D.e 0)).2
      have h2 : D.e 0 ⬝ᵥ (D.F.M *ᵥ D.e 0) = D.eig 0 := by
        rw [h.eigenvector 0, dotProduct_smul, show D.e 0 ⬝ᵥ D.e 0 = 1 from hunit 0,
          smul_eq_mul, mul_one]
      have h3 : D.e 0 ⬝ᵥ (G.M *ᵥ D.e 0) ≤ opNorm G.M := by
        have h4 := vecDot_sq_le (D.e 0) (G.M *ᵥ D.e 0)
        have h5 := K7.vecNormSq_mulVec_le G.M (D.e 0)
        rw [hnorm1, one_mul] at h4
        rw [hnorm1, mul_one] at h5
        exact le_of_sq_le_sq (h4.trans h5) (norm_nonneg _)
      rw [h2, hGU] at h1
      change D.eig 0 ≤ cc * (U / Z) * _ at h1
      have h6 := (heig0.trans h1).trans
        (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith) (div_nonneg hU0.le hZ0.le)))
      have h7 : U ^ (1 - Exterior.the) = U * U ^ (-Exterior.the) := by
        rw [sub_eq_add_neg, Real.rpow_add hU0, Real.rpow_one]
      rw [h7] at h6
      have h8' : cc * (U / Z) * opNorm G.M = U * (cc * opNorm G.M) / Z := by
        field_simp
      rw [h8', le_div_iff₀ hZ0] at h6
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * cc)]
      exact le_of_mul_le_mul_left (by linarith) hU0
    have hlowpos : 0 < Z * U ^ (-Exterior.the) / (2 * cc) :=
      div_pos (mul_pos hZ0 (Real.rpow_pos_of_pos hU0 _)) (by linarith)
    have hpow : opNorm G.M ^ (-(1 / 4) : ℝ) ≤
        (2 * cc) * Z ^ (-(1 / 4) : ℝ) * U ^ (Exterior.the / 4) := by
      refine (Real.rpow_le_rpow_of_nonpos hlowpos hMe (by norm_num)).trans ?_
      have h2cc0 : (0 : ℝ) ≤ 2 * cc := by linarith
      have hθ : (U ^ (-Exterior.the)) ^ (-(1 / 4) : ℝ) = U ^ (Exterior.the / 4) := by
        rw [← Real.rpow_mul hU0.le (-Exterior.the)]
        congr 1; ring
      have heq : (Z * U ^ (-Exterior.the) / (2 * cc)) ^ (-(1 / 4) : ℝ) =
          (2 * cc) ^ (1 / 4 : ℝ) * Z ^ (-(1 / 4) : ℝ) * U ^ (Exterior.the / 4) := by
        rw [Real.div_rpow (mul_nonneg hZ0.le (Real.rpow_nonneg hU0.le _)) h2cc0,
          Real.mul_rpow hZ0.le (Real.rpow_nonneg hU0.le _), hθ,
          Real.rpow_neg h2cc0 (1 / 4 : ℝ), div_inv_eq_mul]
        ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg hZ0.le _)) (Real.rpow_nonneg hU0.le _)
      conv_rhs => rw [← Real.rpow_one (2 * cc)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hexp : Z ^ (Exterior.bet + 1 / 4) * (Z ^ (-(1 / 4) : ℝ) * U ^ (Exterior.the / 4)) ≤
        U ^ (9 / 20 - 2 * Exterior.kap) := by
      rw [← mul_assoc, ← Real.rpow_add hZ0, hZ, ← Real.rpow_mul hU0.le, ← Real.rpow_add hU0]
      refine Real.rpow_le_rpow_of_exponent_le hU ?_
      norm_num [Exterior.kap, Exterior.the, Exterior.bet, Exterior.eps]
    have h2cc : 2 * cc ≤ (2 * D.K) ^ (C₁ + 8 * cc) := le_trans (by linarith) (h8k.trans h8B)
    unfold Level.radius
    rw [hGU]
    calc (2 * D.K) ^ E * Z ^ (Exterior.bet + 1 / 4) * opNorm G.M ^ (-(1 / 4) : ℝ)
        ≤ (2 * D.K) ^ E * Z ^ (Exterior.bet + 1 / 4) *
            ((2 * cc) * Z ^ (-(1 / 4) : ℝ) * U ^ (Exterior.the / 4)) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg hZ0.le _))
      _ = ((2 * D.K) ^ E * (2 * cc)) *
            (Z ^ (Exterior.bet + 1 / 4) * (Z ^ (-(1 / 4) : ℝ) * U ^ (Exterior.the / 4))) := by ring
      _ ≤ (2 * D.K) ^ (E + (C₁ + 8 * cc)) * U ^ (9 / 20 - 2 * Exterior.kap) := by
          rw [Real.rpow_add h2K0 E]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2cc (Real.rpow_nonneg h2K0.le _)) hexp
            (mul_nonneg (Real.rpow_nonneg hZ0.le _)
              (mul_nonneg (Real.rpow_nonneg hZ0.le _) (Real.rpow_nonneg hU0.le _)))
            (mul_nonneg (Real.rpow_nonneg h2K0.le _) (Real.rpow_nonneg h2K0.le _))
  · have h1 := hup (D.e 0)
    rw [hnorm1, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hkB (hGU ▸ hZ0.le))
  · have h1 := hacross (D.e i) (by rw [h.orthonormal, ite_eq_right (Ne.symm hi0)])
    rw [hnorm1, mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hU0.le _))
    exact le_trans (by linarith) (h8k.trans h8B)
  · have h1 := vecNormSq_skew_le (hG.isMeanMatrix.skew) (hunit 0)
      (B := k * (4 * cc * U ^ Exterior.kap))
      (mul_nonneg hk0.le (mul_nonneg (by linarith) (Real.rpow_nonneg hU0.le _)))
      (fun a ha => (hskew a).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hacross a ha) hk0.le)) w
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (vecNormSq_nonneg _))
    calc 2 * (k * (4 * cc * U ^ Exterior.kap)) = (8 * cc * k) * U ^ Exterior.kap := by ring
      _ ≤ B * U ^ Exterior.kap := mul_le_mul_of_nonneg_right h8B (Real.rpow_nonneg hU0.le _)

end HDHC.ExtE
