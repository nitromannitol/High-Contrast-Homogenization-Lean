module

public import HDHC.Defs.Network.Facts
public import HDHC.Statements.CellFour.InnerMeanBound
public import HDHC.Statements.CellFour.InteriorTest
public import HDHC.Statements.CellFour.NoNodeObstruction
public import HDHC.Statements.CellFour.RecoveredVoltages
public import HDHC.Statements.Cell.RobinClass

/-!
# The conditions (4.5) are not separated

Proposition 3.2 is applied to the voltage gradients of `RecoveredVoltages.Stmt`.
-/

@[expose] public section

namespace HDHC

/-- The last lines of the proof: with `y = cr K = x H`, a lower bound of the constant term. -/
theorem obstruction_arith {ci x c H l ρ B E a δ M cr K q F : ℝ} (hci : 1 ≤ ci) (hx : 1 ≤ x)
    (hH : 1 ≤ H) (hl : 1 ≤ l) (hlρ : l < ρ) (hρ : 1 ≤ ρ) (hM0 : 0 ≤ M) (hM2 : M ^ 2 = E + a + δ)
    (hE : 0 ≤ E) (hA0 : 0 ≤ a) (hEM : √E ≤ M) (hKx : cr * K = x * H)
    (hcdef : c = ci * x + x ^ 2 + ci + 2) (hB : c * H ^ c ≤ B) (hB0 : 0 < B)
    (hP : |q| ≤ ci * 2 * E + ci * H ^ ci * ρ * (cr * K / (B * l)) * M * √E)
    (hu4 : F ≤ (cr * K * M) ^ 2) :
    0 ≤ max 32 (2 * ci + 1) * (E + a) + l / ρ * q + δ - B⁻¹ * F := by
  have hcix : 0 ≤ ci * x := by positivity
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hHc : ∀ r, 0 ≤ r → r ≤ c → H ^ r ≤ H ^ c := fun r _ hr =>
    Real.rpow_le_rpow_of_exponent_le hH hr
  have hHc1 : 1 ≤ H ^ c := Real.one_le_rpow hH (by linarith)
  have hy : 0 ≤ cr * K := by rw [hKx]; positivity
  have ht0 : 0 ≤ l / ρ := by positivity
  have ht1 : l / ρ ≤ 1 := (div_le_one (by linarith)).2 hlρ.le
  have hHci : 0 ≤ H ^ ci := Real.rpow_nonneg (by linarith) _
  have e1 : |l / ρ * q| ≤ 2 * ci * E + ci * H ^ ci * (cr * K / B) * M ^ 2 := by
    rw [abs_mul, abs_of_nonneg ht0]
    refine (mul_le_mul_of_nonneg_left hP ht0).trans ?_
    have h1 : l / ρ * (ci * 2 * E) ≤ ci * 2 * E := mul_le_of_le_one_left (by positivity) ht1
    have h2 : l / ρ * (ci * H ^ ci * ρ * (cr * K / (B * l)) * M * √E) =
        ci * H ^ ci * (cr * K / B) * (M * √E) := by
      have : ρ ≠ 0 := by linarith
      have : l ≠ 0 := by linarith
      field_simp
    have h3 : M * √E ≤ M ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left hEM hM0
    have h4 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ ci * H ^ ci * (cr * K / B))
    rw [mul_add, h2]
    linarith
  have e2 : ci * H ^ ci * (x * H) + (x * H) ^ 2 ≤ B := by
    have h1 : H ^ ci * H ≤ H ^ c := by
      rw [← Real.rpow_add_one (by linarith)]
      exact hHc _ (by linarith) (by linarith)
    have h2 : H ^ 2 ≤ H ^ c := by
      rw [← Real.rpow_two]
      exact hHc _ (by norm_num) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 hcix
    have h4 := mul_le_mul_of_nonneg_left h2 hx2
    have h5 : (ci * x + x ^ 2) * H ^ c ≤ c * H ^ c :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc _ = ci * x * (H ^ ci * H) + x ^ 2 * H ^ 2 := by ring
      _ ≤ _ := by linarith
  have e3 : ci * H ^ ci * (cr * K / B) * M ^ 2 + B⁻¹ * (cr * K * M) ^ 2 ≤ M ^ 2 := by
    rw [hKx]
    have h1 : ci * H ^ ci * (x * H / B) * M ^ 2 + B⁻¹ * (x * H * M) ^ 2 =
        (ci * H ^ ci * (x * H) + (x * H) ^ 2) / B * M ^ 2 := by field_simp
    rw [h1]
    exact mul_le_of_le_one_left (sq_nonneg M) ((div_le_one hB0).2 e2)
  have e4 : (2 * ci + 1) * (E + a) ≤ max 32 (2 * ci + 1) * (E + a) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have e5 : 2 * ci * E ≤ 2 * ci * (E + a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e6 := mul_le_mul_of_nonneg_left hu4 (inv_nonneg.2 hB0.le)
  have e7 := (abs_le.1 e1).1
  linarith

theorem NoNodeObstruction_of (hrec : RecoveredVoltages.Stmt) (hint : InteriorTest.Stmt)
    (hmean : InnerMeanBound.Stmt) (hrobin : RobinClass.Stmt) : NoNodeObstruction.Stmt := by
  intro d hd γ hγ hγ1 a₀ b hab
  obtain ⟨cr, hcr, hrec⟩ := hrec d (by omega)
  obtain ⟨ci, hci, hint⟩ := hint d hd γ hγ hγ1 a₀ b hab
  obtain ⟨cm, hcm, hmean⟩ := hmean d hd γ hγ hγ1 b
  obtain ⟨cR, hcR, hrobin⟩ := hrobin d hd γ hγ hγ1
  have hx : 1 ≤ cr * (cm + 1) := one_le_mul_of_one_le_of_one_le hcr (by linarith)
  set x := cr * (cm + 1) with hxdef
  set c := ci * x + x ^ 2 + ci + 2 with hcdef
  have hcix : 0 ≤ ci * x := by positivity
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hxc : x ≤ c := by nlinarith
  refine ⟨max 32 (2 * ci + 1), c, le_max_left _ _, by linarith, ?_⟩
  intro ρ H l B hH hl hlρ hB a ha n hn Λ hΛ Mm hMm ι _ li hli O hO
  have hρ : 1 ≤ ρ := by linarith
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | h
    · have h1 := hab.separated
      have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h3 : (1 : ℝ) ≤ 3 ^ a₀ := one_le_pow₀ (by norm_num)
      simp only [pow_zero] at h1
      nlinarith
    · exact h
  have hdep : 1 ≤ nodeDepth l := le_max_left _ _
  have hn1 : 1 ≤ n := (Nat.mul_le_mul hb hdep).trans hn
  -- the network `P`
  have nΛ : IsNetwork Λ :=
    (hrobin ρ H hρ hH 0 a ha n hn1 Λ hΛ _ le_rfl).isNetwork (by linarith)
  have nP : IsNetwork (ρ • Λ) := nΛ.smul (by linarith)
  set z := onTerminals O.zh with hz
  set E := energy (ρ • Λ) z with hEdef
  have hE : 0 ≤ E := nP.energy_nonneg z
  set V := nodeDeviation Mm O.zh with hVdef
  have hV : 0 ≤ V := Finset.sum_nonneg fun p _ => by positivity
  set h := mesh (b * nodeDepth l) with hh
  have hh0 : 0 < h := mesh_pos _
  set A := E + (h ^ 2)⁻¹ * V with hAdef
  have hA0 : 0 ≤ (h ^ 2)⁻¹ * V := by positivity
  set δ := O.D.δ ^ 2 + ∑ i, (O.Di i).δ ^ 2 with hδ
  have hδ0 : 0 ≤ δ := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  set M := √(A + δ) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = A + δ := Real.sq_sqrt (by linarith)
  have hEM : √E ≤ M := Real.sqrt_le_sqrt (by linarith)
  -- the size of `z` and of `ẑ` at one node
  obtain ⟨hm1, hm2⟩ := hmean ρ H hρ hH a ha n (nodeDepth l) hn1 Λ hΛ Mm hMm _ z hO.parent_mean
  have hdev : ∀ p, ‖O.zh (Sum.inr p) - nodeMean Mm z p‖ ≤ h * M := fun p => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h1 : ‖O.zh (Sum.inr p) - nodeMean Mm z p‖ ^ 2 ≤ V :=
      Finset.single_le_sum (f := fun p => ‖O.zh (Sum.inr p) - nodeMean Mm z p‖ ^ 2)
        (fun p _ => by positivity) (Finset.mem_univ p)
    have h2 : V = h ^ 2 * ((h ^ 2)⁻¹ * V) := by field_simp
    rw [mul_pow, hM2]
    refine h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    linarith
  have hh1 : h ≤ 1 := by
    rw [hh, mesh]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  set K := (cm + 1) * H with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith) hH
  let p₀ : InnerNode d b (nodeDepth l) := ⟨⟨0, hdep⟩, fun _ => ⟨0, by positivity⟩⟩
  have hp₀ : p₀.depth = 1 := rfl
  have hKz : areaNormSq z ≤ (K * M) ^ 2 := by
    refine hm1.trans ?_
    have h1 : E ≤ M ^ 2 := by linarith
    have h2 : (cm * H) ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rw [hK]; nlinarith) 2
    rw [show (K * M) ^ 2 = K ^ 2 * M ^ 2 from mul_pow K M 2]
    exact mul_le_mul h2 h1 hE (sq_nonneg K)
  have hKp : ‖O.zh (Sum.inr p₀)‖ ≤ K * M := by
    have h1 := hm2 p₀ hp₀
    have h2 := hdev p₀
    have h3 : ‖O.zh (Sum.inr p₀)‖ ≤ ‖O.zh (Sum.inr p₀) - nodeMean Mm z p₀‖ +
        ‖nodeMean Mm z p₀‖ := by
      simpa using norm_add_le (O.zh (Sum.inr p₀) - nodeMean Mm z p₀) (nodeMean Mm z p₀)
    have h4 : cm * H * √E ≤ cm * H * M := mul_le_mul_of_nonneg_left hEM (by positivity)
    have h5 : h * M ≤ H * M := mul_le_mul_of_nonneg_right (hh1.trans hH) hM0
    rw [hK]
    linarith
  -- the voltage gradients
  have hHc : ∀ r, 0 ≤ r → r ≤ c → H ^ r ≤ H ^ c := fun r _ hr =>
    Real.rpow_le_rpow_of_exponent_le hH hr
  have hHc1 : 1 ≤ H ^ c := Real.one_le_rpow hH (by linarith)
  have hB1 : c ≤ B := le_trans (le_mul_of_one_le_right (by linarith) hHc1) hB
  have hB0 : 0 < B := by linarith
  have hcrB : cr ≤ B := by nlinarith
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := hrec n b (nodeDepth l) ι B l li hcrB hl rfl
    (fun i => ⟨(hli i).1, (hli i).2.le⟩) O hO M K p₀ hM0 hK1 hp₀ (by linarith) hKz hKp
  set β := cr * K / (B * l) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hlay : IsLayeredTest (b := b) (N := nodeDepth l) β 2 M (nodeMean Mm z) u := by
    refine ⟨hu2, fun p v => (hu3 p v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
    have h1 : ‖v - O.zh (Sum.inr p)‖ ≤ ‖v - nodeMean Mm z p‖ +
        ‖O.zh (Sum.inr p) - nodeMean Mm z p‖ := by
      simpa [norm_sub_rev] using norm_sub_le (v - nodeMean Mm z p)
        (O.zh (Sum.inr p) - nodeMean Mm z p)
    have h2 : h ≤ mesh (b * p.depth) := by
      rw [hh, mesh, mesh]
      refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_)
      exact Nat.mul_le_mul le_rfl p.gen.2
    have h3 := mul_le_mul_of_nonneg_right h2 hM0
    linarith [hdev p]
  have hP := hint ρ H hρ hH a ha n (nodeDepth l) hn1 hn Λ hΛ Mm hMm _ z M 2 β hO.parent_mean hEM
    (by norm_num) hβ0 u hlay
  have hfc : (fun x : Terminal d n => u (nodeDepth l) x.point (z x)) = onTerminals O.D.fc :=
    funext hu1
  rw [hfc] at hP
  set q := pairing (ρ • Λ) (onTerminals O.D.fc) z with hq
  have key := obstruction_arith hci hx hH hl hlρ hρ hM0 hM2 hE hA0 hEM
    (by rw [hK, hxdef]; ring : cr * K = x * H) hcdef hB hB0 hP hu4
  have goal_eq : parentBias (max 32 (2 * ci + 1)) (l / ρ) (ρ • Λ) Mm O.D O.zh +
      (O.D.defect B + ∑ i, (O.Di i).defect B) =
      max 32 (2 * ci + 1) * A + l / ρ * q + δ -
        B⁻¹ * (areaNormSq (onTerminals O.D.fc) + ∑ i, areaNormSq (onTerminals (O.Di i).fc)) := by
    simp only [parentBias, nodeEnergy, NodeTest.defect, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hδ, hAdef, hVdef, hEdef, hq, hz, hh]
    ring
  rw [goal_eq]
  exact key

end HDHC
