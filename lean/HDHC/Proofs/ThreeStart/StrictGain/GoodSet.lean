module

public import HDHC.Defs.Walk.Iteration
public import HDHC.Statements.ThreeStart.FluxResponse
public import HDHC.Statements.Walk.AffineResolvent
public import HDHC.Statements.Walk.GlobalNetwork
public import HDHC.Statements.Walk.LossMoments
public import HDHC.Proofs.ThreeStart.StrictGain.Average
public import HDHC.Proofs.ThreeStart.StrictGain.Constants

/-!
# The flux defect on a good cube

Step 6, on the good event, of the proof of `StrictGain.Stmt`. With `v = u - u_T` one has `𝖠 v = m
φ_T / T`, so `FluxResponse` applies. The first term has the size `ε 𝒟(v) ≲ r^{-1/5} r^{-108/125}`,
which is the critical exponent `-133/125`; the weight of the second term is removed by
`LossMoments`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.StrictGain

variable {n : ℕ} {S : Type} [MeasurableSpace S] {E : WalkEnv 3 n S} {s : WalkConst} {K U : ℝ}

theorem card_latticeBox (k : ℕ) (z : Fin 3 → ℤ) : (latticeBox k z).card = (2 * k + 1) ^ 3 := by
  rw [latticeBox, Pi.card_Icc]
  simp only [Int.card_Icc]
  rw [Finset.prod_congr rfl (g := fun _ => 2 * k + 1) fun i _ => by omega, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The difference of two voltages under the operator of the joined network. -/
theorem op_sub (h : GlobalNetwork.Stmt) {A : (Fin 3 → ℤ) → CellMap 3 n}
    (hA : ∀ z, IsNetwork (A z)) (v w : Contact 3 n → ℝ) (x : Contact 3 n) :
    (globalNet A).op (fun y => v y - w y) x = (globalNet A).op v x - (globalNet A).op w x := by
  have hr := (h 3 n (by norm_num) A hA).1
  have hs : ∀ f : Contact 3 n → ℝ, Summable fun e : (Fin 3 → ℤ) × Contact 3 n =>
      ((globalNet A).rate e.1 x e.2 : ℝ) * (f x - f e.2) := by
    intro f
    refine summable_of_hasFiniteSupport ((hr.finite_out x).subset fun e he => ?_)
    intro h0
    refine Function.mem_support.1 he ?_
    change ((globalNet A).rate e.1 x e.2 : ℝ) * (f x - f e.2) = 0
    rw [h0, NNReal.coe_zero, zero_mul]
  unfold RateNetwork.op
  rw [← (hs v).tsum_sub (hs w)]
  exact tsum_congr fun e => by ring

/-- `lqNorm 2` of the average over `Q` of the sums of powers of the weights near each cell. -/
theorem weightSum_lq_le (hE : E.IsEnvironment s K U) (k : ℕ) {c₁ B r : ℝ} (hc₁ : 1 ≤ c₁)
    (hB : 2 ≤ B) (hK : 1 ≤ 2 * K) (hKB : 2 * K ≤ B) (Q : Finset (Fin 3 → ℤ))
    (hQ : Q.Nonempty) :
    lqNorm 2 (fun x => (Q.card : ℝ≥0∞)⁻¹ * ∑ z ∈ Q, ∑ z' ∈ latticeBox k z,
        ENNReal.ofReal (E.weights x z') ^ c₁) E.law ≤
      (((2 * k + 1) ^ 3 : ℕ) : ℝ≥0∞) * mon B r |s.cH (c₁ * 2)| 0 := by
  set N : ℕ := (2 * k + 1) ^ 3 with hN
  set M := mon B r |s.cH (c₁ * 2)| 0 with hM
  have hM1 : 1 ≤ M := by
    rw [hM, mon, Real.rpow_zero, mul_one]
    exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by linarith) (abs_nonneg _))
  have hm : ∀ z' : Fin 3 → ℤ, Measurable fun x : Sample 3 S =>
      ENNReal.ofReal (E.weights x z') ^ c₁ := fun z' =>
    (hE.measurable_weight.comp (measurable_pi_apply z')).ennreal_ofReal.pow_const c₁
  have hmom : ∀ z', ∫⁻ x, (ENNReal.ofReal (E.weights x z') ^ c₁) ^ (2 : ℝ) ∂E.law ≤ M := by
    intro z'
    simp only [← ENNReal.rpow_mul]
    refine (weights_moment hE z' (by linarith : (1 : ℝ) ≤ c₁ * 2)).trans (ofReal_le_mon ?_)
    rw [Real.rpow_zero, mul_one]
    exact rpow_le_base_rpow hK hKB
  have hbox : ∀ (z : Fin 3 → ℤ) (x : Sample 3 S),
      (∑ z' ∈ latticeBox k z, ENNReal.ofReal (E.weights x z') ^ c₁) ^ (2 : ℝ) ≤
        (N : ℝ≥0∞) * ∑ z' ∈ latticeBox k z,
          (ENNReal.ofReal (E.weights x z') ^ c₁) ^ (2 : ℝ) := by
    intro z x
    have hne : (latticeBox k z).Nonempty := by
      rw [← Finset.card_pos, card_latticeBox]
      positivity
    have h := rpow_average_le (latticeBox k z) hne
      (fun z' => ENNReal.ofReal (E.weights x z') ^ c₁) (p := 2) (by norm_num)
    rw [card_latticeBox, ← hN, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h
    have h0 : (N : ℝ≥0∞) ≠ 0 := by
      have : N ≠ 0 := by positivity
      exact_mod_cast this
    have h1 := mul_le_mul_right h ((N : ℝ≥0∞) ^ (2 : ℝ))
    have h2 : (N : ℝ≥0∞) ^ (2 : ℝ) * ((N : ℝ≥0∞)⁻¹) ^ (2 : ℝ) = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), ENNReal.one_rpow]
    have h3 : (N : ℝ≥0∞) ^ (2 : ℝ) * (N : ℝ≥0∞)⁻¹ = N := by
      rw [ENNReal.rpow_two, sq, mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _),
        mul_one]
    rwa [← mul_assoc, ← mul_assoc, h2, h3, one_mul] at h1
  have hint : ∫⁻ x, ((Q.card : ℝ≥0∞)⁻¹ * ∑ z ∈ Q, ∑ z' ∈ latticeBox k z,
      ENNReal.ofReal (E.weights x z') ^ c₁) ^ (2 : ℝ) ∂E.law ≤
        (N : ℝ≥0∞) * ((N : ℝ≥0∞) * M) := by
    refine (lintegral_mono fun x => (rpow_average_le Q hQ _ (by norm_num : (1 : ℝ) ≤ 2)).trans
      (mul_le_mul_right (Finset.sum_le_sum fun z _ => hbox z x) _)).trans ?_
    have hg : ∀ z : Fin 3 → ℤ, Measurable fun x : Sample 3 S => (N : ℝ≥0∞) *
        ∑ z' ∈ latticeBox k z, (ENNReal.ofReal (E.weights x z') ^ c₁) ^ (2 : ℝ) := fun z =>
      (Finset.measurable_sum _ fun z' _ => (hm z').pow_const _).const_mul _
    rw [lintegral_average Q hQ (f := fun z x => (N : ℝ≥0∞) *
      ∑ z' ∈ latticeBox k z, (ENNReal.ofReal (E.weights x z') ^ c₁) ^ (2 : ℝ)) hg]
    refine average_le Q hQ fun z _ => ?_
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
      lintegral_finsetSum _ fun z' _ => (hm z').pow_const _]
    refine mul_le_mul_right ((Finset.sum_le_card_nsmul _ _ M fun z' _ => hmom z').trans_eq ?_) _
    rw [nsmul_eq_mul, card_latticeBox]
  refine (ENNReal.rpow_le_rpow hint (by norm_num)).trans ?_
  have h4 : (N : ℝ≥0∞) * ((N : ℝ≥0∞) * M) ≤ ((N : ℝ≥0∞) * M) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, sq]
    exact mul_le_mul_left (le_mul_of_one_le_right' hM1) _
  refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul]
  norm_num

/-- The number of cells near a tile is polynomial in `r`. -/
theorem card_near_le {k m : ℕ} {K r : ℝ} (hK : 1 ≤ K) (hr : 1 ≤ r)
    (hm : (m : ℝ) ≤ 2 * r ^ (1 / 4 : ℝ)) (z₀ : Fin 3 → ℤ) :
    (((cubeCells z₀ (m ^ 2)).biUnion (latticeBox k)).card : ℝ) ≤
      (2 * K * r) ^ ((3 * (4 + 2 * k) + 2 : ℕ) : ℝ) := by
  have hr0 : 0 < r := by linarith
  have h1 : (cubeCells z₀ (m ^ 2)).biUnion (latticeBox k) ⊆
      cubeCells (fun i => z₀ i - k) (m ^ 2 + 2 * k) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.1 hz
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Ico.2 ?_
    have h2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hy i)
    rw [latticeBox, Finset.mem_Icc] at hzy
    have h3 := hzy.1 i
    have h4 := hzy.2 i
    dsimp only at h3 h4
    push_cast at h2 ⊢
    omega
  have h5 := Finset.card_le_card h1
  rw [card_cubeCells] at h5
  have h6 : ((m ^ 2 + 2 * k : ℕ) : ℝ) ≤ (4 + 2 * k : ℕ) * r ^ (1 / 2 : ℝ) := by
    have h7 : (m : ℝ) ^ 2 ≤ 4 * r ^ (1 / 2 : ℝ) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 4 : ℝ)), ← Real.rpow_mul hr0.le]
      norm_num
    have h8 : (1 : ℝ) ≤ r ^ (1 / 2 : ℝ) := Real.one_le_rpow hr (by norm_num)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 * k)]
  have h9 : ((4 + 2 * k : ℕ) * r ^ (1 / 2 : ℝ)) ^ 3 ≤ ((4 + 2 * k : ℕ) : ℝ) ^ 3 * r ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 2 : ℝ)), ← Real.rpow_mul hr0.le,
      ← Real.rpow_natCast r 2]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr ?_) (by positivity)
    norm_num
  have h10 : ((4 + 2 * k : ℕ) : ℝ) ^ 3 ≤ 2 ^ (3 * (4 + 2 * k)) := by
    rw [mul_comm 3, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    exact_mod_cast (Nat.lt_two_pow_self (n := 4 + 2 * k)).le
  have h11 : (2 : ℝ) ^ (3 * (4 + 2 * k)) * r ^ 2 ≤
      (2 * K * r) ^ (3 * (4 + 2 * k) + 2) := by
    rw [mul_pow (2 * K) r]
    refine mul_le_mul ?_ (pow_le_pow_right₀ hr (by omega)) (by positivity) (by positivity)
    have h12 : (2 : ℝ) ≤ 2 * K := by linarith only [hK]
    exact (pow_le_pow_right₀ one_le_two (Nat.le_add_right _ 2)).trans
      (pow_le_pow_left₀ zero_le_two h12 _)
  rw [Real.rpow_natCast]
  calc (((cubeCells z₀ (m ^ 2)).biUnion (latticeBox k)).card : ℝ)
      ≤ ((m ^ 2 + 2 * k : ℕ) : ℝ) ^ 3 := by exact_mod_cast h5
    _ ≤ ((4 + 2 * k : ℕ) * r ^ (1 / 2 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h6 3
    _ ≤ _ := h9.trans ((mul_le_mul_of_nonneg_right h10 (by positivity)).trans h11)

/-- Step 6 on the good event. -/
theorem good_part (hfr : FluxResponse.Stmt) (hlm : LossMoments.Stmt)
    (hres : AffineResolvent.Stmt) (hgn : GlobalNetwork.Stmt) (s : WalkConst)
    {aT aτ ap cg : ℝ} (haτ : 0 ≤ aτ) : ∃ a : ℝ,
    ∀ (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S] (E : WalkEnv 3 n S) (K U : ℝ),
      1 ≤ K → 1 ≤ U → E.IsEnvironment s K U → E.HasAdmissibleMass s U →
      ∀ (T Km : Mat 3), T.PosDef → Kmᵀ = -Km →
      (∀ b : Vec 3, b ⬝ᵥ T *ᵥ b ≤ (2 * K * U) ^ aτ * vecNormSq b ∧
        vecNormSq (Km *ᵥ b) ≤ ((2 * K * U) ^ aτ) ^ 2 * vecNormSq b) →
      ∀ (p : Vec 3) (u : Sample 3 S → Contact 3 n → ℝ), (∀ y, Measurable fun x => u x y) →
      HasStationaryDiff E.law u →
      (∀ᵐ x ∂E.law, ∀ y, (globalNet (E.field x)).op (u x) y = 0) →
      ∀ (T₀ r : ℝ) (j m : ℕ) (z₀ : Fin 3 → ℤ) (e : ℝ≥0∞), 1 ≤ r →
      r ^ (1 / 4 : ℝ) ≤ m → (m : ℝ) ≤ 2 * r ^ (1 / 4 : ℝ) →
      r ^ (9 / 5 : ℝ) ≤ dyadicTime T₀ j →
      (∀ y, Measurable fun x => E.corr p (dyadicTime T₀ j) x y) →
      IsStationaryFun E.law (E.corr p (dyadicTime T₀ j)) →
      E.corrLevel p T₀ j ≤ mon (2 * K * U) r aT (-(108 / 125)) * e →
      E.meanEnergy (fun x y => u x y - E.volt p (dyadicTime T₀ j) x y) ≤
        mon (2 * K * U) r aT (-(108 / 125)) * e →
      ENNReal.ofReal (vecNormSq p) ≤ mon (2 * K * U) r ap 0 * e →
      ∀ N : Set (Sample 3 S), MeasurableSet N →
      (∀ x ∉ N, IsGoodCube U ((2 * K * U) ^ cg * (m : ℝ) ^ (-(4 / 5) : ℝ)) (E.field x) T Km
        (cubeCells z₀ (m ^ 2))) →
      ∫⁻ x in Nᶜ, ENNReal.ofReal (vecNormSq (avgFlux E U (T + Km)
          (fun x y => u x y - E.volt p (dyadicTime T₀ j) x y) (cubeCells z₀ (m ^ 2)) x))
        ∂E.law ≤ mon (2 * K * U) r a (-(21 / 20)) * e := by
  obtain ⟨k, hfr⟩ := hfr 3 (by norm_num)
  set c₁ : ℝ := max s.c 1 with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hsc : s.c ≤ c₁ := le_max_left _ _
  obtain ⟨cf, hcf1, hfr⟩ := hfr s.N c₁ hc₁1
  obtain ⟨car, har⟩ := (hres 3 (by norm_num)).1 1
  obtain ⟨cl, q', hlm⟩ := hlm 3 s cf ((3 * (4 + 2 * k) + 2 : ℕ) : ℝ) 2 3 (1 / 100)
    (by norm_num) hcf1 (by norm_cast; omega) one_lt_two (by norm_num) (by norm_num)
  obtain ⟨nf, hnf⟩ := pow_unbounded_of_one_lt cf one_lt_two
  obtain ⟨na, hna⟩ := pow_unbounded_of_one_lt (car ^ 2 * c₁) one_lt_two
  obtain ⟨nb, hnb⟩ := pow_unbounded_of_one_lt ((((2 * s.k + 1) ^ 3 : ℕ)) : ℝ) one_lt_two
  set aK : ℝ := nf + (aτ + 1) * cf + (|cg| + 1) with haK
  set aM : ℝ := na + ap + (nb + |s.cH (c₁ * 2)|) with haM
  set aZ : ℝ := |cl| + max aT aM + 1 with haZ
  set aE : ℝ := |cg| + aT with haE
  refine ⟨aK + (max aE ((4 : ℕ) + aZ) + 1), ?_⟩
  intro n S _ _ E K U hK hU hE hm T Km hT hKm hTb p u hum hud hop T₀ r j m z₀ e hr hm1 hm2 hrt
    hcm hcs hcorr hdec hp N hN hgood
  set t := dyadicTime T₀ j with ht
  set B : ℝ := 2 * K * U with hBdef
  have hU0 : 0 < U := by linarith
  have hB : 2 ≤ B := by
    have := mul_le_mul hK hU zero_le_one (by linarith)
    rw [hBdef]
    linarith
  have hB0 : 0 < B := by linarith
  have hUB : U ≤ B := le_mul_of_one_le_left hU0.le (by linarith)
  have hKB : 2 * K ≤ B := le_mul_of_one_le_right (by linarith) hU
  have hr0 : 0 < r := by linarith
  have ht1 : 1 ≤ t := le_trans (Real.one_le_rpow hr (by norm_num)) hrt
  have ht0 : 0 < t := by linarith
  have hm0 : (0 : ℝ) < m := (Real.rpow_pos_of_pos hr0 _).trans_le hm1
  have hm0' : 0 < m := by exact_mod_cast hm0
  set Q := cubeCells z₀ (m ^ 2) with hQdef
  have hQcard : Q.card = (m ^ 2) ^ 3 := card_cubeCells _ _
  have hQ : Q.Nonempty := by
    rw [← Finset.card_pos, hQcard]
    positivity
  set v : Sample 3 S → Contact 3 n → ℝ := fun x y => u x y - E.volt p t x y with hv
  have hvolt : ∀ y, Measurable fun x => E.volt p t x y := by
    intro y
    have h1 : (fun x => E.volt p t x y) = fun x => E.corr p t x y + vecDot p y.point := by
      funext x
      simp [WalkEnv.corr]
    rw [h1]
    exact (hcm y).add_const _
  have hvm : ∀ y, Measurable fun x => v x y := fun y => (hum y).sub (hvolt y)
  have hvd : HasStationaryDiff E.law v := by
    intro a
    filter_upwards [hud a, hcs a] with x h1 h2 y y'
    have h3 := h1 y y'
    have h4 : ∀ y, E.volt p t (shiftSample a x) y - E.volt p t x (shiftContact a y) =
        vecDot p y.point - vecDot p (shiftContact a y).point := by
      intro y
      have h5 := h2 y
      simp only [WalkEnv.corr] at h5
      linarith
    have h6 : ∀ y : Contact 3 n, vecDot p (shiftContact a y).point =
        vecDot p y.point + vecDot p (intVec a) := by
      intro y
      have h7 : (shiftContact a y).point = y.point + intVec a := by
        funext i
        simp only [Contact.point, shiftContact, intVec, Pi.add_apply, Int.cast_add]
        ring
      rw [h7]
      exact dotProduct_add p y.point (intVec a)
    simp only [hv]
    linarith [h4 y, h4 y', h6 y, h6 y']
  -- the cells near the tile and the two random variables of the second term
  set A := Q.biUnion (latticeBox k) with hAdef
  have hself : ∀ (k : ℕ) (z : Fin 3 → ℤ), z ∈ latticeBox k z := by
    intro k z
    rw [latticeBox, Finset.mem_Icc]
    exact ⟨fun i => by dsimp only; omega, fun i => by dsimp only; omega⟩
  have hA : A.Nonempty := by
    obtain ⟨z, hz⟩ := hQ
    exact ⟨z, Finset.mem_biUnion.2 ⟨z, hz, hself k z⟩⟩
  set Y : Sample 3 S → ℝ≥0∞ := fun x => A.sup fun z => ENNReal.ofReal (E.weights x z) ^ cf
    with hY
  set Z : Sample 3 S → ℝ≥0∞ := fun x => (Q.card : ℝ≥0∞)⁻¹ * ∑ z ∈ Q,
    ENNReal.ofReal ((t ^ 2)⁻¹ * faceSum z fun y => E.mass x y * E.corr p t x y ^ 2) with hZ
  set Ev : Sample 3 S → ℝ≥0∞ := fun x =>
    (Q.card : ℝ≥0∞)⁻¹ * ∑ z ∈ Q, ENNReal.ofReal (cellE (E.field x) z (v x)) with hEv
  set ε : ℝ := B ^ cg * (m : ℝ) ^ (-(4 / 5) : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  set τ : ℝ := B ^ aτ with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow (by linarith) haτ
  set K1 : ℝ := cf * (τ * U) ^ cf * (1 + ε) with hK1
  have hcf0 : 0 ≤ cf := by linarith
  have hK10 : 0 ≤ K1 :=
    mul_nonneg (mul_nonneg hcf0 (Real.rpow_nonneg (by positivity) _)) (by linarith)
  set s2 : ℝ := ((m ^ 2 : ℕ) : ℝ) ^ 2 with hs2
  have hfm : ∀ z, Measurable fun x : Sample 3 S =>
      ENNReal.ofReal ((t ^ 2)⁻¹ * faceSum z fun y => E.mass x y * E.corr p t x y ^ 2) := fun z =>
    ((Finset.measurable_sum _ fun f _ =>
      (hE.measurable_mass _).mul ((hcm _).pow_const 2)).const_mul _).ennreal_ofReal
  have hZm : Measurable Z := (Finset.measurable_sum _ fun z _ => hfm z).const_mul _
  have hEm : ∀ z, Measurable fun x : Sample 3 S =>
      ENNReal.ofReal (cellE (E.field x) z (v x)) := by
    intro z
    have h3 := ((measurable_energy_map hE).comp (measurable_cellPair hvm z)).ennreal_ofReal
    exact h3
  have hEvm : Measurable Ev := (Finset.measurable_sum _ fun z _ => hEm z).const_mul _
  -- the pointwise bound on the good event
  have hpt : ∀ᵐ x ∂E.law, x ∉ N →
      ENNReal.ofReal (vecNormSq (avgFlux E U (T + Km) v Q x)) ≤
        ENNReal.ofReal K1 * (ENNReal.ofReal ε * Ev x + ENNReal.ofReal s2 * (Y x * Z x)) := by
    filter_upwards [hE.isNetworkField, hE.isSpeedMass, hm, hop] with x hnf' hsm hmx hopx hx
    obtain ⟨D, hD, hDm⟩ := hmx
    have hnet : ∀ z, IsNetwork (E.field x z) := fun z => (hnf'.regular z).isNetwork
    have hH1 : ∀ z, 1 ≤ E.weights x z := hnf'.one_le_H
    set h : ℝ := A.sup' hA (E.weights x) with hh
    have hbound : ∀ z ∈ Q, WeightBound (E.weights x) k z h := fun z hz z' hz' =>
      Finset.le_sup' (E.weights x) (Finset.mem_biUnion.2 ⟨z, hz, hz'⟩)
    have hsource : ∀ y : Contact 3 n, contactCells y ⊆ Q →
        (globalNet (E.field x)).op (v x) y = D.mass y * (E.corr p t x y / t) := by
      intro y _
      have h1 := ((har n s.k U E.rateBound s.c s.c (E.field x) (E.weights x) (E.mass x) hnf' hsm
        t ht1).2 p y).1
      have h2 : (globalNet (E.field x)).op (E.volt p t x) y =
          -(t⁻¹ * E.mass x y * E.corr p t x y) := h1
      rw [hv, op_sub hgn hnet, hopx y, h2, ← hDm]
      ring
    have hf := hfr n U E.rateBound (E.field x) (E.weights x) (networkField_mono hnf' hsc) D
      (admissible_mono hD hnf' hsc) T Km τ hT hKm hτ1 hTb z₀ (m ^ 2)
      (Nat.one_le_pow _ _ hm0') h ε hbound hε0 (hgood x hx) (v x) (fun y => E.corr p t x y / t)
      hsource
    have hcardR : (((m ^ 2 : ℕ) : ℝ) ^ 3) = (Q.card : ℝ) := by rw [hQcard]; push_cast; ring
    rw [hcardR] at hf
    have hmass : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos 3 n).le.trans (hsm.area_le y)
    set I : ℝ := (Q.card : ℝ)⁻¹ * ∑ z ∈ Q, cellE (E.field x) z (v x) with hI
    set J : ℝ := (Q.card : ℝ)⁻¹ * ∑ z ∈ Q,
      (t ^ 2)⁻¹ * faceSum z (fun y => E.mass x y * E.corr p t x y ^ 2) with hJ
    set J' : ℝ := (Q.card : ℝ)⁻¹ * ∑ z ∈ Q, faceSum z (fun y =>
      if contactCells y ⊆ Q then D.mass y * (E.corr p t x y / t) ^ 2 else 0) with hJ'
    have hI0 : ∀ z ∈ Q, 0 ≤ cellE (E.field x) z (v x) := fun z _ => (hnet z).energy_nonneg _
    have hface : ∀ z, 0 ≤ faceSum z (fun y => E.mass x y * E.corr p t x y ^ 2) := fun z =>
      Finset.sum_nonneg fun f _ => mul_nonneg (hmass _) (sq_nonneg _)
    have hJ0 : ∀ z ∈ Q, 0 ≤ (t ^ 2)⁻¹ * faceSum z (fun y => E.mass x y * E.corr p t x y ^ 2) :=
      fun z _ => mul_nonneg (by positivity) (hface z)
    have hJJ : J' ≤ J := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_)
        (inv_nonneg.2 (Nat.cast_nonneg _))
      rw [faceSum, faceSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ => ?_
      have h0 : (t ^ 2)⁻¹ * (E.mass x (z, f) * E.corr p t x (z, f) ^ 2) =
          D.mass (z, f) * (E.corr p t x (z, f) / t) ^ 2 := by
        rw [← hDm, div_pow, div_eq_inv_mul]
        ring
      split_ifs
      · exact h0.ge
      · exact mul_nonneg (by positivity) (mul_nonneg (hmass _) (sq_nonneg _))
    have h1 : ENNReal.ofReal (h ^ cf) ≤ Y x := by
      obtain ⟨z, hz, hzh⟩ := Finset.exists_mem_eq_sup' hA (E.weights x)
      rw [hh, hzh, ← ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le (hH1 z))]
      exact Finset.le_sup (f := fun z => ENNReal.ofReal (E.weights x z) ^ cf) hz
    have hh0 : 0 ≤ h ^ cf := by
      obtain ⟨z, -, hzh⟩ := Finset.exists_mem_eq_sup' hA (E.weights x)
      exact Real.rpow_nonneg (by rw [hh, hzh]; exact zero_le_one.trans (hH1 z)) _
    have hI' : 0 ≤ I :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg hI0)
    have hJ'' : 0 ≤ J :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg hJ0)
    have hf2 : vecNormSq (avgFlux E U (T + Km) v Q x) ≤ K1 * (ε * I + s2 * (h ^ cf * J)) := by
      have h3 : avgFlux E U (T + Km) v Q x =
          (Q.card : ℝ)⁻¹ • ∑ z ∈ Q, fluxDefect U (T + Km) (E.field x z) (cellVolt (v x) z) := rfl
      rw [h3]
      refine hf.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hK10)
      have h4 := mul_le_mul_of_nonneg_left hJJ (mul_nonneg hh0 (sq_nonneg ((m ^ 2 : ℕ) : ℝ)))
      exact h4.trans_eq (by rw [hs2]; ring)
    refine (ENNReal.ofReal_le_ofReal hf2).trans ?_
    have hs20 : 0 ≤ s2 := sq_nonneg _
    rw [ENNReal.ofReal_mul hK10, ENNReal.ofReal_add (mul_nonneg hε0 hI')
      (mul_nonneg hs20 (mul_nonneg hh0 hJ'')), ENNReal.ofReal_mul hε0, ENNReal.ofReal_mul hs20,
      ENNReal.ofReal_mul hh0, hI, hJ, ofReal_average Q hQ hI0, ofReal_average Q hQ hJ0]
    exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (mul_le_mul_left h1 _) _)) _
  -- the energy term
  have hEvint : ∫⁻ x, Ev x ∂E.law ≤ mon B r aT (-(108 / 125)) * e := by
    rw [hEv, lintegral_average Q hQ
      (f := fun z x => ENNReal.ofReal (cellE (E.field x) z (v x))) hEm]
    refine average_le Q hQ fun z _ => ?_
    have h1 := lintegral_cell hE hvm hvd (fun y f => ENNReal.ofReal (energy (E.map y) f))
      (measurable_energy_map hE).ennreal_ofReal
      (fun y f f' c hn hf => by rw [energy_add_const hn hf]) z
    exact h1.trans_le hdec
  -- the second term
  have hZint : ∫⁻ x, Z x ∂E.law ≤ mon B r aT (-(333 / 125)) * e := by
    have h1 : ∀ z, ∫⁻ x, ENNReal.ofReal ((t ^ 2)⁻¹ *
        faceSum z fun y => E.mass x y * E.corr p t x y ^ 2) ∂E.law =
          ENNReal.ofReal t⁻¹ * E.corrLevel p T₀ j := by
      intro z
      have h2 : ENNReal.ofReal (t ^ 2)⁻¹ = ENNReal.ofReal t⁻¹ * ENNReal.ofReal t⁻¹ := by
        rw [← ENNReal.ofReal_mul (by positivity), sq, mul_inv]
      simp only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (t ^ 2)⁻¹)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_faceSum hE hcm hcs z, h2,
        mul_assoc]
      rfl
    have h3 : ENNReal.ofReal t⁻¹ ≤ mon B r 0 (-(9 / 5)) := by
      refine ofReal_le_mon ?_
      rw [Real.rpow_zero, one_mul, Real.rpow_neg hr0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hr0 _) hrt
    rw [hZ, lintegral_average Q hQ (f := fun z x => ENNReal.ofReal ((t ^ 2)⁻¹ *
      faceSum z fun y => E.mass x y * E.corr p t x y ^ 2)) hfm]
    refine average_le Q hQ fun z _ => ?_
    rw [h1]
    refine (mul_le_mon hB hr h3 hcorr).trans_eq ?_
    norm_num
  set M : ℝ≥0∞ := ENNReal.ofReal (car ^ 2 * c₁) * ENNReal.ofReal (vecNormSq p) *
    ((((2 * s.k + 1) ^ 3 : ℕ) : ℝ≥0∞) * mon B r |s.cH (c₁ * 2)| 0) with hM
  have hMle : M ≤ mon B r aM 0 * e := by
    have h1 : ENNReal.ofReal (car ^ 2 * c₁) ≤ mon B r na 0 := ofReal_le_mon_const hB hna.le
    have h2 : ((((2 * s.k + 1) ^ 3 : ℕ)) : ℝ≥0∞) ≤ mon B r nb 0 := by
      rw [← ENNReal.ofReal_natCast]
      exact ofReal_le_mon_const hB hnb.le
    refine (mul_le_mul' (mul_le_mul' h1 hp) (mul_le_mul' h2 le_rfl)).trans_eq ?_
    rw [mon_mul hB hr, ← mul_assoc (mon B r na 0), mon_mul hB hr, mul_right_comm,
      mon_mul hB hr, haM]
    norm_num
  have hZlq : lqNorm 2 Z E.law ≤ M := by
    set W : Sample 3 S → ℝ≥0∞ := fun x => (Q.card : ℝ≥0∞)⁻¹ * ∑ z ∈ Q,
      ∑ z' ∈ latticeBox s.k z, ENNReal.ofReal (E.weights x z') ^ c₁ with hW
    set C : ℝ≥0∞ := ENNReal.ofReal (car ^ 2 * c₁) * ENNReal.ofReal (vecNormSq p) with hC
    have hCtop : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h1 : ∀ᵐ x ∂E.law, Z x ≤ C * W x := by
      filter_upwards [hE.isNetworkField, hE.isSpeedMass] with x hnf' hsm
      have hH1 : ∀ z, 1 ≤ E.weights x z := hnf'.one_le_H
      rw [hZ, hW]
      dsimp only
      rw [mul_left_comm C, Finset.mul_sum Q _ C]
      refine mul_le_mul_right (Finset.sum_le_sum fun z _ => ?_) _
      have hne : (latticeBox s.k z).Nonempty := ⟨z, hself _ _⟩
      set h : ℝ := (latticeBox s.k z).sup' hne (E.weights x) with hh
      have hbound : WeightBound (E.weights x) s.k z h := fun z' hz' =>
        Finset.le_sup' (E.weights x) hz'
      have hres' := (har n s.k U E.rateBound s.c s.c (E.field x) (E.weights x) (E.mass x) hnf' hsm
        t ht1).2 p
      have hphi : ∀ y, E.corr p t x y ^ 2 ≤ car ^ 2 * t ^ 2 * vecNormSq p := by
        intro y
        have h2 : |E.corr p t x y| ≤ car * t * √(vecNormSq p) := (hres' y).2 rfl
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rwa [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (vecNormSq_nonneg p)] at h3
      have hmass : ∀ y, 0 ≤ E.mass x y := fun y => (contactArea_pos 3 n).le.trans (hsm.area_le y)
      have h4 : (t ^ 2)⁻¹ * faceSum z (fun y => E.mass x y * E.corr p t x y ^ 2) ≤
          car ^ 2 * vecNormSq p * faceSum z (E.mass x) := by
        rw [inv_mul_le_iff₀ (by positivity), faceSum, faceSum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun f _ => ?_
        exact (mul_le_mul_of_nonneg_left (hphi (z, f)) (hmass _)).trans_eq (by ring)
      obtain ⟨z', hz', hzh⟩ := Finset.exists_mem_eq_sup' hne (E.weights x)
      have hh1 : 1 ≤ h := by rw [hh, hzh]; exact hH1 z'
      have h5 : s.c * h ^ s.c ≤ c₁ * h ^ c₁ := by
        rcases le_or_gt 0 s.c with h6 | h6
        · exact mul_rpow_mono h6 hsc hh1
        · exact (mul_neg_of_neg_of_pos h6 (Real.rpow_pos_of_pos (by linarith) _)).le.trans
            (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      have h7 : (t ^ 2)⁻¹ * faceSum z (fun y => E.mass x y * E.corr p t x y ^ 2) ≤
          car ^ 2 * c₁ * vecNormSq p * h ^ c₁ := by
        refine h4.trans ((mul_le_mul_of_nonneg_left ((hsm.mass_le z h hbound).trans h5)
          (mul_nonneg (sq_nonneg _) (vecNormSq_nonneg p))).trans_eq (by ring))
      have h8 : ENNReal.ofReal (h ^ c₁) ≤
          ∑ z' ∈ latticeBox s.k z, ENNReal.ofReal (E.weights x z') ^ c₁ := by
        rw [hh, hzh, ← ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le (hH1 z'))]
        exact Finset.single_le_sum (f := fun z => ENNReal.ofReal (E.weights x z) ^ c₁)
          (fun _ _ => zero_le) hz'
      have h9 : 0 ≤ car ^ 2 * c₁ := mul_nonneg (sq_nonneg _) (by linarith)
      refine (ENNReal.ofReal_le_ofReal h7).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg h9 (vecNormSq_nonneg p)), ENNReal.ofReal_mul h9]
      exact mul_le_mul_right h8 _
    have h10 : lqNorm 2 Z E.law ≤ C * lqNorm 2 W E.law := by
      have h11 : ∫⁻ x, Z x ^ (2 : ℝ) ∂E.law ≤ C ^ (2 : ℝ) * ∫⁻ x, W x ^ (2 : ℝ) ∂E.law := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hCtop)]
        refine lintegral_mono_ae (h1.mono fun x hx => ?_)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.rpow_le_rpow hx (by norm_num)
      refine (ENNReal.rpow_le_rpow h11 (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
      rfl
    exact h10.trans (mul_le_mul_right (weightSum_lq_le hE s.k hc₁1 hB (by linarith) hKB Q hQ) C)
  -- removing the weights
  have hcard : (A.card : ℝ) ≤ (2 * K * r) ^ ((3 * (4 + 2 * k) + 2 : ℕ) : ℝ) :=
    card_near_le hK hr hm2 z₀
  have hZlq' : lqNorm 2 Z E.law ≤
      ENNReal.ofReal ((2 * K * r) ^ ((3 * (4 + 2 * k) + 2 : ℕ) : ℝ)) * M := by
    refine hZlq.trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_))
    refine Real.one_le_rpow ?_ (Nat.cast_nonneg _)
    exact one_le_mul_of_one_le_of_one_le (by linarith) hr
  have hYZ : ∫⁻ x, Y x * Z x ∂E.law ≤ mon B r aZ (-(333 / 125) + 1 / 100) * e := by
    have h1 := ((hlm n S E K U hK hU hE r A hr hcard).2.2 Z M hZm hZlq').1
    have h2 : lossFactor K r cl (1 / 100) ≤ mon B r |cl| (1 / 100) :=
      lossFactor_le_mon (by linarith) hKB hr
    have h3 : ENNReal.ofReal (r ^ (-(3 : ℝ))) * M ≤ mon B r aM (-(3 : ℝ)) * e := by
      have h4 : ENNReal.ofReal (r ^ (-(3 : ℝ))) ≤ mon B r 0 (-(3 : ℝ)) :=
        ofReal_le_mon (by rw [Real.rpow_zero, one_mul])
      refine (mul_le_mon hB hr h4 hMle).trans_eq ?_
      norm_num
    have h5 : ∫⁻ x, Z x ∂E.law + ENNReal.ofReal (r ^ (-(3 : ℝ))) * M ≤
        mon B r (max aT aM + 1) (-(333 / 125)) * e :=
      add_le_mon hB hr hZint h3 (le_max_left _ _) (le_max_right _ _) le_rfl (by norm_num)
    refine h1.trans ((mul_le_mon hB hr h2 h5).trans (mul_le_mul_left (mon_mono hB hr ?_ ?_) e))
    · rw [haZ]
      linarith
    · linarith
  -- the sum
  have hK1le : ENNReal.ofReal K1 ≤ mon B r aK 0 := by
    refine ofReal_le_mon ?_
    rw [Real.rpow_zero, mul_one, hK1, haK, Real.rpow_add hB0, Real.rpow_add hB0]
    have h1 : cf ≤ B ^ (nf : ℝ) := by
      rw [Real.rpow_natCast]
      exact hnf.le.trans (pow_le_pow_left₀ zero_le_two hB nf)
    have h2 : (τ * U) ^ cf ≤ B ^ ((aτ + 1) * cf) := by
      rw [Real.rpow_mul hB0.le]
      refine Real.rpow_le_rpow (by positivity) ?_ hcf0
      rw [Real.rpow_add hB0, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hUB (by positivity)
    have h3 : 1 + ε ≤ B ^ (|cg| + 1) := by
      have h4 : (m : ℝ) ^ (-(4 / 5) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm0') (by norm_num)
      have h5 : ε ≤ B ^ |cg| := by
        rw [hε, ← mul_one (B ^ |cg|)]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self _)) h4
          (by positivity) (by positivity)
      have h6 : (1 : ℝ) ≤ B ^ |cg| := Real.one_le_rpow (by linarith) (abs_nonneg _)
      rw [Real.rpow_add hB0, Real.rpow_one]
      calc 1 + ε ≤ B ^ |cg| + B ^ |cg| := add_le_add h6 h5
        _ = B ^ |cg| * 2 := by ring
        _ ≤ B ^ |cg| * B := mul_le_mul_of_nonneg_left hB (by positivity)
    exact mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (by positivity)) h3
      (by linarith) (by positivity)
  have hεle : ENNReal.ofReal ε ≤ mon B r |cg| (-(1 / 5)) := by
    refine ofReal_le_mon (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (le_abs_self _)) ?_ (by positivity) (by positivity))
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) hm1
      (by norm_num : (-(4 / 5) : ℝ) ≤ 0)
    rw [← Real.rpow_mul hr0.le] at h1
    exact h1.trans_eq (by norm_num)
  have hs2le : ENNReal.ofReal s2 ≤ mon B r (4 : ℕ) 1 := by
    refine ofReal_le_mon ?_
    rw [Real.rpow_natCast, Real.rpow_one, hs2]
    push_cast
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm2 4
    have h2 : (2 * r ^ (1 / 4 : ℝ)) ^ 4 = 16 * r := by
      rw [mul_pow, ← Real.rpow_natCast (r ^ (1 / 4 : ℝ)), ← Real.rpow_mul hr0.le]
      norm_num
    have h3 : (16 : ℝ) ≤ B ^ 4 := by
      have := pow_le_pow_left₀ zero_le_two hB 4
      norm_num at this ⊢
      linarith
    have h4 : ((m : ℝ) ^ 2) ^ 2 = (m : ℝ) ^ 4 := by ring
    rw [h4]
    exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right h3 hr0.le))
  have h1 : ENNReal.ofReal ε * ∫⁻ x, Ev x ∂E.law ≤ mon B r aE (-(133 / 125)) * e := by
    refine (mul_le_mon hB hr hεle hEvint).trans_eq ?_
    rw [haE]
    norm_num
  have h2 : ENNReal.ofReal s2 * ∫⁻ x, Y x * Z x ∂E.law ≤
      mon B r ((4 : ℕ) + aZ) (-(133 / 125)) * e := by
    refine (mul_le_mon hB hr hs2le hYZ).trans (mul_le_mul_left (mon_mono hB hr le_rfl ?_) e)
    norm_num
  have h3 := add_le_mon hB hr h1 h2 (le_max_left aE ((4 : ℕ) + aZ)) (le_max_right _ _)
    (le_refl (-(133 / 125) : ℝ)) le_rfl
  have h4 : ∫⁻ x in Nᶜ, ENNReal.ofReal (vecNormSq (avgFlux E U (T + Km) v Q x)) ∂E.law ≤
      ∫⁻ x, ENNReal.ofReal K1 *
        (ENNReal.ofReal ε * Ev x + ENNReal.ofReal s2 * (Y x * Z x)) ∂E.law := by
    rw [← lintegral_indicator hN.compl]
    refine lintegral_mono_ae (hpt.mono fun x hx => ?_)
    by_cases hxN : x ∈ N
    · rw [Set.indicator_of_notMem (by simpa using hxN)]
      exact zero_le
    · rw [Set.indicator_of_mem (by simpa using hxN)]
      exact hx hxN
  have hYm : Measurable Y := by
    have h5 : Y = A.sup fun z x => ENNReal.ofReal (E.weights x z) ^ cf := by
      funext x
      rw [Finset.sup_apply]
    rw [h5]
    exact Finset.sup_induction (p := Measurable) measurable_const (fun _ hf _ hg => hf.sup hg)
      fun z _ => (hE.measurable_weight.comp (measurable_pi_apply z)).ennreal_ofReal.pow_const cf
  refine h4.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hEvm.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mon hB hr hK1le h3).trans (mul_le_mul_left (mon_mono hB hr le_rfl ?_) e)
  norm_num

end HDHC.StrictGain
