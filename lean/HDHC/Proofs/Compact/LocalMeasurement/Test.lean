module

public import HDHC.Proofs.Compact.LocalMeasurement.Cells
public import HDHC.Defs.Walk.Observation
public import HDHC.Defs.Compact.Oscillation

/-!
# The test with `η v` and the pairing with a correction

Helper of `LocalMeasurement.Stmt`. Sums over the terminals of a finite set of cells, the Caccioppoli
identity for a solution of `𝖠 v + t⁻¹ m v = 0`, and the pairing of `X_v` with a flat datum and a
correction.
-/

@[expose] public section

open Matrix

namespace HDHC.K11

variable {d n : ℕ}

/-! ## The two cells of a terminal -/

/-- The set `N` of cells holds both cells of every terminal where `f` is not zero. -/
def Fits (N : Finset (Fin d → ℤ)) (f : Contact d n → ℝ) : Prop :=
  ∀ z a, f (glue z a) ≠ 0 → z ∈ N

/-- The terminals of the cells of `N`. -/
def contactsOf (n : ℕ) (N : Finset (Fin d → ℤ)) : Finset (Contact d n) :=
  (N ×ˢ Finset.univ).image fun p : (Fin d → ℤ) × Terminal d n => glue p.1 p.2

theorem mem_contactsOf {N : Finset (Fin d → ℤ)} {z : Fin d → ℤ} (hz : z ∈ N) (a : Terminal d n) :
    glue z a ∈ contactsOf n N :=
  Finset.mem_image.2 ⟨(z, a), Finset.mem_product.2 ⟨hz, Finset.mem_univ _⟩, rfl⟩

theorem glueSum_eq_sum {N : Finset (Fin d → ℤ)} {g : (Fin d → ℤ) → Terminal d n → ℝ}
    (hg : ∀ z ∉ N, g z = 0) (x : Contact d n) :
    glueSum g x = ∑ z ∈ N, ∑ a, if glue z a = x then g z a else 0 :=
  tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => by
    rw [hg z hz, Pi.zero_apply, ite_self]

/-- Summation by terminals. -/
theorem sum_glue_mul (N : Finset (Fin d → ℤ)) (f : Contact d n → ℝ)
    (g : (Fin d → ℤ) → Terminal d n → ℝ) (hg : ∀ z ∉ N, g z = 0) :
    ∑ z ∈ N, ∑ a, f (glue z a) * g z a = ∑ x ∈ contactsOf n N, f x * glueSum g x := by
  have h : ∀ x, f x * glueSum g x =
      ∑ z ∈ N, ∑ a, if glue z a = x then f (glue z a) * g z a else 0 := by
    intro x
    rw [glueSum_eq_sum hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  simp only [h]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_contactsOf hz a)]

/-- The positive and the negative name of a terminal. -/
theorem glue_eq_iff (z : Fin d → ℤ) (a : Terminal d n) (x : Contact d n) :
    glue z a = x ↔ (z = x.1 ∧ a = ⟨x.2.1, true, x.2.2⟩) ∨
      (z = x.1 + Pi.single x.2.1 1 ∧ a = ⟨x.2.1, false, x.2.2⟩) := by
  constructor
  · rintro rfl
    obtain ⟨j, p, r⟩ := a
    cases p
    · refine Or.inr ⟨(sub_add_cancel z (Pi.single j 1)).symm, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Prod.ext (add_sub_cancel_right x.1 (Pi.single x.2.1 1)) rfl

/-- Both cells of a terminal of a set that fits are counted. -/
theorem glueSum_indicator {N : Finset (Fin d → ℤ)} (x : Contact d n)
    (hx : ∀ z a, glue z a = x → z ∈ N) :
    glueSum (fun z (_ : Terminal d n) => if z ∈ N then (1 : ℝ) else 0) x = 2 := by
  set p : Terminal d n := ⟨x.2.1, true, x.2.2⟩ with hp
  set q : Terminal d n := ⟨x.2.1, false, x.2.2⟩ with hq
  set z₁ := x.1 with hz₁
  set z₂ := x.1 + Pi.single x.2.1 1 with hz₂
  have h1 : glue z₁ p = x := (glue_eq_iff _ _ _).2 (Or.inl ⟨rfl, rfl⟩)
  have h2 : glue z₂ q = x := (glue_eq_iff _ _ _).2 (Or.inr ⟨rfl, rfl⟩)
  have hm1 := hx _ _ h1
  have hm2 := hx _ _ h2
  have hpq : p ≠ q := by
    intro h
    exact Bool.true_eq_false_eq_False (congrArg Terminal.positive h)
  have h3 : ∀ z, (∑ a : Terminal d n, if glue z a = x then
      (if z ∈ N then (1 : ℝ) else 0) else 0) =
      (if z = z₁ then 1 else 0) + if z = z₂ then 1 else 0 := by
    intro z
    have h4 : ∀ a : Terminal d n, (if glue z a = x then (if z ∈ N then (1 : ℝ) else 0) else 0) =
        (if a = p then (if z = z₁ then 1 else 0) else 0) +
          if a = q then (if z = z₂ then 1 else 0) else 0 := by
      intro a
      by_cases h : glue z a = x
      · rw [ite_eq_left h, ite_eq_left (hx z a h)]
        rcases (glue_eq_iff z a x).1 h with ⟨hz, ha⟩ | ⟨hz, ha⟩
        · rw [← hp] at ha
          rw [ite_eq_left ha, ite_eq_left hz, ite_eq_right (ha ▸ hpq), add_zero]
        · rw [← hq] at ha
          rw [ite_eq_right (ha ▸ hpq.symm), ite_eq_left ha, ite_eq_left hz, zero_add]
      · rw [ite_eq_right h]
        have h5 : ¬(a = p ∧ z = z₁) := fun h' => h (h'.1 ▸ h'.2 ▸ h1)
        have h6 : ¬(a = q ∧ z = z₂) := fun h' => h (h'.1 ▸ h'.2 ▸ h2)
        rw [← ite_and, ← ite_and, ite_eq_right h5, ite_eq_right h6, add_zero]
    simp only [h4, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold glueSum
  simp only [h3]
  rw [tsum_eq_sum (s := {z₁, z₂}) fun z hz => by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [ite_eq_right hz.1, ite_eq_right hz.2, add_zero]]
  have h7 : ∀ w ∈ ({z₁, z₂} : Finset (Fin d → ℤ)), True := fun _ _ => trivial
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_insert_self _ _),
    ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
  norm_num

/-- A sum over the cells counts a terminal of a set that fits twice. -/
theorem sum_glue_eq_two_mul {N : Finset (Fin d → ℤ)} {f : Contact d n → ℝ} (hf : Fits N f) :
    ∑ z ∈ N, ∑ a, f (glue z a) = 2 * ∑ x ∈ contactsOf n N, f x := by
  have h := sum_glue_mul N f (fun z (_ : Terminal d n) => if z ∈ N then (1 : ℝ) else 0)
    fun z hz => by
      funext a
      rw [ite_eq_right hz, Pi.zero_apply]
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun a _ => ?_).trans
    (h.trans (Finset.sum_congr rfl fun x _ => ?_))
  · rw [ite_eq_left hz, mul_one]
  · by_cases hx : f x = 0
    · rw [hx, zero_mul, mul_zero]
    · rw [glueSum_indicator x fun z a h => hf z a (h ▸ hx), mul_comm]

/-! ## The test with `η v` -/

/-- `𝖠 v + t⁻¹ m v = 0` at the terminals of the cells of `W`. -/
def SolvesOn (W : Finset (Fin d → ℤ)) (B : (Fin d → ℤ) → CellMap d n) (m v : Contact d n → ℝ)
    (t : ℝ) : Prop :=
  ∀ z ∈ W, ∀ a : Terminal d n,
    glueSum (fun z' => B z' *ᵥ cellVolt v z') (glue z a) +
      t⁻¹ * (m (glue z a) * v (glue z a)) = 0

/-- The test of the equation with `φ v`, for a function `φ` of the terminals that fits. -/
theorem sum_cutoff_identity {W N : Finset (Fin d → ℤ)} {B : (Fin d → ℤ) → CellMap d n}
    {m v : Contact d n → ℝ} {t : ℝ} (hsol : SolvesOn W B m v t) (hNW : N ⊆ W)
    {φ : Contact d n → ℝ} (hφ : Fits N φ) :
    ∑ z ∈ N, ∑ a, φ (glue z a) * v (glue z a) * (B z *ᵥ cellVolt v z) a +
      t⁻¹ / 2 * ∑ z ∈ N, ∑ a, φ (glue z a) * (m (glue z a) * v (glue z a) ^ 2) = 0 := by
  classical
  have hf : Fits N fun x => φ x * v x := fun z a h => hφ z a (left_ne_zero_of_mul h)
  have hf2 : Fits N fun x => φ x * (m x * v x ^ 2) := fun z a h => hφ z a (left_ne_zero_of_mul h)
  have h2 := sum_glue_eq_two_mul hf2
  set g : (Fin d → ℤ) → Terminal d n → ℝ := fun z => if z ∈ N then B z *ᵥ cellVolt v z else 0
    with hg
  have hg0 : ∀ z ∉ N, g z = 0 := fun z hz => ite_eq_right hz
  have h1 : ∑ z ∈ N, ∑ a, φ (glue z a) * v (glue z a) * (B z *ᵥ cellVolt v z) a =
      ∑ z ∈ N, ∑ a, (φ (glue z a) * v (glue z a)) * g z a :=
    Finset.sum_congr rfl fun z hz => by simp only [hg, ite_eq_left hz]
  have h3 : ∑ x ∈ contactsOf n N, φ x * v x * glueSum g x =
      -(t⁻¹ * ∑ x ∈ contactsOf n N, φ x * (m x * v x ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hfx : φ x = 0
    · simp [hfx]
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    have h4 : glueSum g (glue p.1 p.2) =
        glueSum (fun z' => B z' *ᵥ cellVolt v z') (glue p.1 p.2) := by
      unfold glueSum
      refine tsum_congr fun z => Finset.sum_congr rfl fun a _ => ?_
      split_ifs with h
      · have hzN : z ∈ N := hφ z a (h ▸ hfx)
        simp only [hg, ite_eq_left hzN]
      · rfl
    have h5 := hsol p.1 (hNW (Finset.mem_product.1 hp).1) p.2
    rw [h4, eq_neg_of_add_eq_zero_left h5]
    ring
  rw [h1, sum_glue_mul N (fun x => φ x * v x) g hg0, h3, h2]
  ring

/-! ## The pairing with a flat datum and a correction -/

theorem isZeroTotal_flatCurrent (q : Vec d) : IsZeroTotal (flatCurrent (n := n) q) := by
  unfold IsZeroTotal
  refine Finset.sum_involution (fun a _ => a.opposite) (fun a _ => ?_) (fun a _ _ => ?_)
    (fun _ _ => Finset.mem_univ _) fun a _ => Terminal.opposite_opposite a
  · have h : a.opposite.normal = -a.normal := by
      unfold Terminal.normal Terminal.opposite Terminal.sign
      cases a.positive <;> simp [Pi.single_neg]
    unfold flatCurrent
    rw [h, vecDot_eq_dotProduct, vecDot_eq_dotProduct, dotProduct_neg]
    ring
  · intro h
    have h1 := congrArg Terminal.positive h
    simp [Terminal.opposite] at h1

/-- The current of a correction pairs to zero with every voltage. -/
theorem sum_glue_current {N : Finset (Fin d → ℤ)} {h : (Fin d → ℤ) → Terminal d n → ℝ}
    (hh : IsCurrentField h) (hN : ∀ z ∉ N, h z = 0) (v : Contact d n → ℝ) :
    ∑ z ∈ N, ∑ a, v (glue z a) * h z a = 0 := by
  rw [sum_glue_mul N v h hN]
  exact Finset.sum_eq_zero fun x _ => by rw [hh.2 x, mul_zero]

/-- The cell pairing of `X_v` with the datum `(f, g)`. -/
noncomputable def cellJ (U : ℝ) (B : CellMap d n) (q f g : Terminal d n → ℝ) : ℝ :=
  q ⬝ᵥ g + √U * (f ⬝ᵥ (B *ᵥ q))

theorem abs_sum_cellJ_le {W N : Finset (Fin d → ℤ)} {B : (Fin d → ℤ) → CellMap d n}
    {m v : Contact d n → ℝ} {t U H K : ℝ} (hsol : SolvesOn W B m v t) (hNW : N ⊆ W)
    (hn : ∀ z, IsNetwork (B z)) (hi : ∀ z, IsIrreducible (B z)) (hU : 0 < U) (ht : 0 < t)
    (hm : ∀ x, 0 ≤ m x)
    (f g : (Fin d → ℤ) → Terminal d n → ℝ) (hg : ∀ z, IsZeroTotal (g z))
    {y : Contact d n → ℝ} {h : (Fin d → ℤ) → Terminal d n → ℝ} (hh : IsCurrentField h)
    (hhN : ∀ z ∉ N, h z = 0) (hy : Fits N y)
    (hH : ∑ z ∈ N, (energy (B z) (cellVolt v z) +
      t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2) ≤ H)
    (hK : ∑ z ∈ N, (unitPrice U (B z) (f z + cellVolt y z) (g z + h z) +
      t⁻¹ * ∑ a, m (glue z a) * y (glue z a) ^ 2) ≤ K) :
    |∑ z ∈ N, cellJ U (B z) (cellVolt v z) (f z) (g z)| ≤ 3 * √U * √(H * K) := by
  have hsU : 0 < √U := Real.sqrt_pos.2 hU
  set q : (Fin d → ℤ) → Terminal d n → ℝ := fun z => cellVolt v z with hq
  have hE0 : ∀ z, 0 ≤ energy (B z) (q z) := fun z => (hn z).energy_nonneg _
  have hmv : ∀ z, 0 ≤ ∑ a, m (glue z a) * v (glue z a) ^ 2 := fun z =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hm _) (sq_nonneg _)
  have hmy : ∀ z, 0 ≤ ∑ a, m (glue z a) * y (glue z a) ^ 2 := fun z =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hm _) (sq_nonneg _)
  set Q : (Fin d → ℤ) → ℝ := fun z => unitPrice U (B z) (f z + cellVolt y z) (g z + h z) with hQ
  have hzt : ∀ z, IsZeroTotal (g z + h z) := fun z => by
    have h1 := hg z
    have h2 := hh.1 z
    unfold IsZeroTotal at h1 h2 ⊢
    simp only [Pi.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
  have hQ0 : ∀ z, 0 ≤ Q z := fun z => by
    have h1 : IsZeroTotal ((√U)⁻¹ • (g z + h z)) := PriceN2.isZeroTotal_smul (hzt z) _
    exact PriceN2.price_nonneg (hn z) (hi z) _ h1
  -- the correction
  have hcorr : ∑ z ∈ N, cellJ U (B z) (q z) (cellVolt y z) (h z) =
      -(√U * (t⁻¹ * ∑ x ∈ contactsOf n N, y x * (m x * v x))) := by
    unfold cellJ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ z ∈ N, q z ⬝ᵥ h z = 0 := sum_glue_current hh hhN v
    have h2 : ∑ z ∈ N, cellVolt y z ⬝ᵥ (B z *ᵥ q z) =
        -(t⁻¹ * ∑ x ∈ contactsOf n N, y x * (m x * v x)) := by
      classical
      set g' : (Fin d → ℤ) → Terminal d n → ℝ := fun z => if z ∈ N then B z *ᵥ q z else 0 with hg'
      have hg0 : ∀ z ∉ N, g' z = 0 := fun z hz => ite_eq_right hz
      have h3 : ∑ z ∈ N, cellVolt y z ⬝ᵥ (B z *ᵥ q z) = ∑ z ∈ N, ∑ a, y (glue z a) * g' z a :=
        Finset.sum_congr rfl fun z hz => by
          simp only [hg', ite_eq_left hz, dotProduct, cellVolt]
      rw [h3, sum_glue_mul N y g' hg0, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hfx : y x = 0
      · simp [hfx]
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
      have h4 : glueSum g' (glue p.1 p.2) =
          glueSum (fun z' => B z' *ᵥ cellVolt v z') (glue p.1 p.2) := by
        unfold glueSum
        refine tsum_congr fun z => Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · have hzN : z ∈ N := hy z a (h ▸ hfx)
          simp only [hg', hq, ite_eq_left hzN]
        · rfl
      have h5 := hsol p.1 (hNW (Finset.mem_product.1 hp).1) p.2
      rw [h4, eq_neg_of_add_eq_zero_left h5]
      ring
    rw [h1, h2, zero_add, mul_neg]
  have hsplit : ∑ z ∈ N, cellJ U (B z) (q z) (f z) (g z) =
      (∑ z ∈ N, cellJ U (B z) (q z) (f z + cellVolt y z) (g z + h z)) -
        ∑ z ∈ N, cellJ U (B z) (q z) (cellVolt y z) (h z) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold cellJ
    rw [dotProduct_add, add_dotProduct]
    ring
  have hfit : Fits N fun x => y x * (m x * v x) := fun z a h => hy z a (left_ne_zero_of_mul h)
  have h2 := sum_glue_eq_two_mul hfit
  rw [hsplit, hcorr, sub_neg_eq_add]
  have h3 : ∑ x ∈ contactsOf n N, y x * (m x * v x) =
      (∑ z ∈ N, ∑ a, y (glue z a) * (m (glue z a) * v (glue z a))) / 2 := by rw [h2]; ring
  rw [h3, Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set α : (Fin d → ℤ) → ℝ := fun z => energy (B z) (q z) +
    t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 with hα
  set β : (Fin d → ℤ) → ℝ := fun z => Q z + t⁻¹ * ∑ a, m (glue z a) * y (glue z a) ^ 2 with hβ
  have hα0 : ∀ z, 0 ≤ α z := fun z =>
    add_nonneg (hE0 z) (mul_nonneg (inv_nonneg.2 ht.le) (hmv z))
  have hβ0 : ∀ z, 0 ≤ β z := fun z =>
    add_nonneg (hQ0 z) (mul_nonneg (inv_nonneg.2 ht.le) (hmy z))
  have hterm : ∀ z ∈ N, |cellJ U (B z) (q z) (f z + cellVolt y z) (g z + h z) +
      √U * (t⁻¹ * ((∑ a, y (glue z a) * (m (glue z a) * v (glue z a))) / 2))| ≤
      3 * √U * (√(α z) * √(β z)) := by
    intro z _
    have h4 : |cellJ U (B z) (q z) (f z + cellVolt y z) (g z + h z)| ≤
        √U * (2 * (√(α z) * √(β z))) := by
      refine (abs_pairPairing_le (hn z) (hi z) hU (q z) _ _ (hzt z)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hsU.le
      have h5 : energy (B z) (q z) ≤ α z :=
        le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 ht.le) (hmv z))
      have h6 : Q z ≤ β z := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 ht.le) (hmy z))
      have h7 : 2 * energy (B z) (q z) * Q z ≤ (2 * (√(α z) * √(β z))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hα0 z), Real.sq_sqrt (hβ0 z)]
        have h8 := mul_le_mul h5 h6 (hQ0 z) (hα0 z)
        have h9 := mul_nonneg (hα0 z) (hβ0 z)
        nlinarith
      exact (Real.sqrt_le_sqrt h7).trans_eq (Real.sqrt_sq (by positivity))
    have h10 : |t⁻¹ * ((∑ a, y (glue z a) * (m (glue z a) * v (glue z a))) / 2)| ≤
        √(α z) * √(β z) := by
      have h11 : (∑ a, y (glue z a) * (m (glue z a) * v (glue z a))) ^ 2 ≤
          (∑ a, m (glue z a) * v (glue z a) ^ 2) * ∑ a, m (glue z a) * y (glue z a) ^ 2 := by
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => ?_) (fun a _ => ?_)
          fun a _ => le_of_eq ?_
        · exact mul_nonneg (hm _) (sq_nonneg _)
        · exact mul_nonneg (hm _) (sq_nonneg _)
        · ring
      have h12 : t⁻¹ * ∑ a, m (glue z a) * v (glue z a) ^ 2 ≤ α z := le_add_of_nonneg_left (hE0 z)
      have h13 : t⁻¹ * ∑ a, m (glue z a) * y (glue z a) ^ 2 ≤ β z := le_add_of_nonneg_left (hQ0 z)
      rw [← Real.sqrt_mul (hα0 z)]
      refine Real.abs_le_sqrt ?_
      have h14 := mul_le_mul h12 h13 (mul_nonneg (inv_nonneg.2 ht.le) (hmy z)) (hα0 z)
      have h15 := mul_le_mul_of_nonneg_left h11 (sq_nonneg t⁻¹)
      have h16 := mul_nonneg (hα0 z) (hβ0 z)
      nlinarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hsU]
    have h17 := mul_le_mul_of_nonneg_left h10 hsU.le
    linear_combination h4 + h17
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Real.sum_sqrt_mul_sqrt_le N hα0 hβ0).trans ?_
  have hH0 : 0 ≤ H := (Finset.sum_nonneg fun z _ => hα0 z).trans hH
  rw [Real.sqrt_mul hH0]
  exact mul_le_mul (Real.sqrt_le_sqrt hH) (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end HDHC.K11
