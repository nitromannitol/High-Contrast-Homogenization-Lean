module

public import HDHC.Statements.Exterior.ChargeBound
public import HDHC.Proofs.Walk.GlobalNetwork
public import HDHC.Proofs.Walk.GlobalNetwork.Glue
public import HDHC.Proofs.Walk.PairMass.Network
public import HDHC.Proofs.Walk.SquareIdentity

/-!
# The solution at the zero plate: the cut off and the sums over the cells

Helpers of `ChargeBound`: the `1`-Lipschitz cut off, the energy and the mass over a set of cells
with the bounds of the commutator and of the pairing, and the absorption of the error terms.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtF

variable {d n : ℕ}

/-! ### The cut off -/

/-- One on `P`, zero at distance one or more from `P`, and `1`-Lipschitz. -/
noncomputable def chargeCutoff (P : Finset (Vec d)) (p : Vec d) : ℝ := ⨆ q : P, max 0 (1 - ‖p - q.1‖)

theorem chargeCutoff_nonneg (P : Finset (Vec d)) (p : Vec d) : 0 ≤ chargeCutoff P p :=
  Real.iSup_nonneg fun _ => le_max_left _ _

theorem chargeCutoff_le_one (P : Finset (Vec d)) (p : Vec d) : chargeCutoff P p ≤ 1 :=
  Real.iSup_le (fun _ => max_le zero_le_one (sub_le_self _ (norm_nonneg _))) zero_le_one

theorem le_chargeCutoff {P : Finset (Vec d)} {q : Vec d} (hq : q ∈ P) (p : Vec d) :
    max 0 (1 - ‖p - q‖) ≤ chargeCutoff P p :=
  le_ciSup (f := fun q : P => max 0 (1 - ‖p - q.1‖)) (Finite.bddAbove_range _) ⟨q, hq⟩

theorem chargeCutoff_eq_one {P : Finset (Vec d)} {p : Vec d} (hp : p ∈ P) :
    chargeCutoff P p = 1 :=
  le_antisymm (chargeCutoff_le_one P p) (le_trans (by simp) (le_chargeCutoff hp p))

theorem chargeCutoff_sub_le (P : Finset (Vec d)) (p p' : Vec d) :
    chargeCutoff P p - chargeCutoff P p' ≤ ‖p - p'‖ := by
  rw [sub_le_iff_le_add']
  have h0 : 0 ≤ chargeCutoff P p' + ‖p - p'‖ :=
    add_nonneg (chargeCutoff_nonneg P p') (norm_nonneg _)
  refine Real.iSup_le (fun q => max_le h0 ?_) h0
  have h1 := (le_max_right _ _).trans (le_chargeCutoff q.2 p')
  have h2 := norm_sub_le_norm_sub_add_norm_sub p' p q.1
  rw [norm_sub_rev p' p] at h2
  linarith

theorem exists_near_of_chargeCutoff_ne_zero {P : Finset (Vec d)} {p : Vec d}
    (h : chargeCutoff P p ≠ 0) : ∃ q ∈ P, ‖p - q‖ < 1 := by
  by_contra hc
  push Not at hc
  exact h (le_antisymm (Real.iSup_le (fun q => max_le le_rfl (sub_nonpos.2 (hc q.1 q.2))) le_rfl)
    (chargeCutoff_nonneg P p))

theorem hasLipBound_chargeCutoff (P : Finset (Vec d)) (z : Fin d → ℤ) :
    HasLipBound (cellVolt (fun x : Contact d n => chargeCutoff P x.point) z) 1 := by
  intro a b
  rw [one_mul]
  have h1 : ‖(glue z a).point - (glue z b).point‖ ≤ eucDist a.point b.point := by
    rw [glue_point, glue_point, add_sub_add_left_eq_sub,
      pi_norm_le_iff_of_nonneg (by unfold eucDist; positivity)]
    intro i
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => (a.point - b.point) j * (a.point - b.point) j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  refine abs_sub_le_iff.2 ⟨(chargeCutoff_sub_le P _ _).trans h1,
    (chargeCutoff_sub_le P _ _).trans ?_⟩
  rwa [norm_sub_rev]

/-- Two cells with terminals at distance less than one are neighbors. -/
theorem abs_sub_le_one_of_near {c c' : Fin d → ℤ} {a a' : Terminal d n}
    (h : ‖(glue c a).point - (glue c' a').point‖ < 1) (i : Fin d) : |c i - c' i| ≤ 1 := by
  have h1 := WalkW5.norm_glue_point_sub_le c a
  have h2 := WalkW5.norm_glue_point_sub_le c' a'
  have h3 : ‖intVec c - intVec c'‖ < 2 := by
    have e : intVec c - intVec c' = ((glue c a).point - (glue c' a').point) -
        ((glue c a).point - intVec c) + ((glue c' a').point - intVec c') := by abel
    rw [e]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) ?_
    linarith
  have h4 : |(c i : ℝ) - c' i| < 2 := lt_of_le_of_lt (norm_le_pi_norm (intVec c - intVec c') i) h3
  have h5 : |c i - c' i| < 2 := by exact_mod_cast h4
  omega

/-- The cut off vanishes outside `B` and on the inner plate. -/
theorem mem_of_chargeCutoff_ne_zero {B₁ B₂ B : Set (Fin d → ℤ)}
    (h1 : latticeNbhd 2 B₁ ⊆ B₂) (h2 : latticeNbhd 2 B₂ ⊆ B) {P : Finset (Vec d)}
    (hP : ∀ q ∈ P, ∃ y : Contact d n, y.point = q ∧ y ∈ contactsOf n B₂ ∧
      y ∉ innerContacts n B₂) {x : Contact d n} (hx : chargeCutoff P x.point ≠ 0) :
    x ∈ innerContacts n B ∧ x ∉ contactsOf n (latticeNbhd 1 B₁) := by
  obtain ⟨q, hq, hlt⟩ := exists_near_of_chargeCutoff_ne_zero hx
  obtain ⟨y, rfl, ⟨c₂, hc₂, a₂, ha₂⟩, hni⟩ := hP q hq
  simp only [innerContacts, Set.mem_ofPred_eq, not_forall] at hni
  obtain ⟨c₃, a₃, ha₃, hc₃⟩ := hni
  have near : ∀ c a, glue c a = x → ∀ c' a', glue c' a' = y → ∀ i, |c i - c' i| ≤ 1 :=
    fun c a ha c' a' ha' => abs_sub_le_one_of_near (by rw [ha, ha']; exact hlt)
  constructor
  · intro c a ha
    exact h2 ⟨c₂, hc₂, fun i => (near c a ha c₂ a₂ ha₂ i).trans (by norm_num)⟩
  · rintro ⟨c, ⟨b, hb, hcb⟩, a, ha⟩
    refine hc₃ (h1 ⟨b, hb, fun i => ?_⟩)
    have h3 := near c a ha c₃ a₃ ha₃ i
    have h4 := hcb i
    rw [abs_le] at h3 h4 ⊢
    push_cast at h4 ⊢
    omega

/-! ### The sums over the cells -/

/-- `Σ_C E_C(f)`. -/
noncomputable def chargeEnergy (A : (Fin d → ℤ) → CellMap d n) (f : Contact d n → ℝ)
    (T : Finset (Fin d → ℤ)) : ℝ :=
  ∑ c ∈ T, cellE A c f

/-- `Σ_C Σ_{x ∈ C} m_x f(x)²`. -/
noncomputable def chargeMass (m f : Contact d n → ℝ) (T : Finset (Fin d → ℤ)) : ℝ :=
  ∑ c ∈ T, ∑ a, m (glue c a) * f (glue c a) ^ 2

variable {A : (Fin d → ℤ) → CellMap d n} {m w χ g : Contact d n → ℝ} {T : Finset (Fin d → ℤ)}
  {μ U M c₁ : ℝ}

theorem charge_mass_nonneg (hm : ∀ x, contactArea d n ≤ m x) (x : Contact d n) : 0 ≤ m x :=
  le_trans (by unfold contactArea mesh; positivity) (hm x)

theorem chargeMass_nonneg (hm : ∀ x, contactArea d n ≤ m x) (f : Contact d n → ℝ) :
    0 ≤ chargeMass m f T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (charge_mass_nonneg hm _) (sq_nonneg _)

theorem areaNormSq_le_charge (hm : ∀ x, contactArea d n ≤ m x) (f : Contact d n → ℝ)
    (c : Fin d → ℤ) :
    areaNormSq (cellVolt f c) ≤ ∑ a, m (glue c a) * f (glue c a) ^ 2 := by
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)

theorem areaNormSq_charge_nonneg (f : Terminal d n → ℝ) : 0 ≤ areaNormSq f :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by unfold contactArea mesh; positivity) (sq_nonneg _)

theorem chargeMass_le_pow (hμ : 0 < μ) (ht : μ⁻¹ ≤ U ^ 3) (hA : ∀ z, IsNetwork (A z))
    (hm : ∀ x, contactArea d n ≤ m x) :
    chargeMass m w T ≤ U ^ 3 * (chargeEnergy A w T + μ * chargeMass m w T) := by
  have hE : 0 ≤ chargeEnergy A w T := Finset.sum_nonneg fun c _ => (hA c).energy_nonneg _
  have hN := chargeMass_nonneg (T := T) hm w
  calc chargeMass m w T = μ⁻¹ * (μ * chargeMass m w T) := by
        rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
    _ ≤ U ^ 3 * (chargeEnergy A w T + μ * chargeMass m w T) :=
        mul_le_mul ht (le_add_of_nonneg_left hE) (mul_nonneg hμ.le hN)
          ((inv_nonneg.2 hμ.le).trans ht)

/-- The energy of `χ w`, by the product bound. -/
theorem chargeEnergy_cut_le (hA : ∀ z, IsNetwork (A z)) (hm : ∀ x, contactArea d n ≤ m x)
    (hμ : 0 < μ) (hU : 1 ≤ U) (ht : μ⁻¹ ≤ U ^ 3) (hc : 0 ≤ c₁) (hM : 0 ≤ M)
    (hprod : ∀ c ∈ T, ∀ v : Terminal d n → ℝ, energy (A c) (cellVolt χ c * v) ≤
      c₁ * energy (A c) v + M * (U * energy (A c) v + areaNormSq v)) :
    chargeEnergy A (χ * w) T ≤
      (c₁ + 2 * M * U ^ 3) * (chargeEnergy A w T + μ * chargeMass m w T) := by
  set H := chargeEnergy A w T + μ * chargeMass m w T with hH
  have hE : 0 ≤ chargeEnergy A w T := Finset.sum_nonneg fun c _ => (hA c).energy_nonneg _
  have hN := chargeMass_nonneg (T := T) hm w
  have hEH : chargeEnergy A w T ≤ H := le_add_of_nonneg_right (mul_nonneg hμ.le hN)
  have hNH : chargeMass m w T ≤ U ^ 3 * H := chargeMass_le_pow hμ ht hA hm
  have h1 : chargeEnergy A (χ * w) T ≤
      c₁ * chargeEnergy A w T + M * (U * chargeEnergy A w T + chargeMass m w T) := by
    unfold chargeEnergy chargeMass
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hcT => (hprod c hcT (cellVolt w c)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (areaNormSq_le_charge hm w c)) hM)
  have hUU : U ≤ U ^ 3 := le_self_pow₀ hU (by norm_num)
  have h2 : U * chargeEnergy A w T + chargeMass m w T ≤ 2 * U ^ 3 * H := by
    have h3 : U * chargeEnergy A w T ≤ U ^ 3 * H :=
      mul_le_mul hUU hEH hE (by positivity)
    linarith
  refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left hEH hc)
    (mul_le_mul_of_nonneg_left h2 hM)).trans_eq (by ring))

/-- The sum of the commutator terms over the cells. -/
theorem abs_sum_commutator_le (hA : ∀ z, IsNetwork (A z)) (hm : ∀ x, contactArea d n ≤ m x)
    (hμ : 0 < μ) (hU : 1 ≤ U) (ht : μ⁻¹ ≤ U ^ 3) (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ |w x|)
    (hcomm : ∀ c ∈ T, ∀ v f : Terminal d n → ℝ, |commutator (A c) (cellVolt χ c) v ⬝ᵥ f| ≤
      M * (√(U * energy (A c) v * energy (A c) f) + √(areaNormSq v) * √(energy (A c) f) +
        √(areaNormSq f) * √(energy (A c) v))) :
    |∑ c ∈ T, commutator (A c) (cellVolt χ c) (cellVolt w c) ⬝ᵥ cellVolt g c| ≤
      M * U ^ 2 * (2 * √((chargeEnergy A w T + μ * chargeMass m w T) * chargeEnergy A g T) +
        (chargeEnergy A w T + μ * chargeMass m w T)) := by
  set H := chargeEnergy A w T + μ * chargeMass m w T with hH
  set G := chargeEnergy A g T with hG
  have hE : 0 ≤ chargeEnergy A w T := Finset.sum_nonneg fun c _ => (hA c).energy_nonneg _
  have hN := chargeMass_nonneg (T := T) hm w
  have hH0 : 0 ≤ H := add_nonneg hE (mul_nonneg hμ.le hN)
  have hEH : chargeEnergy A w T ≤ H := le_add_of_nonneg_right (mul_nonneg hμ.le hN)
  have hNH : chargeMass m w T ≤ U ^ 3 * H := chargeMass_le_pow hμ ht hA hm
  have hEc : ∀ (f : Contact d n → ℝ) c, 0 ≤ cellE A c f := fun f c => (hA c).energy_nonneg _
  have hsv : ∑ c ∈ T, areaNormSq (cellVolt w c) ≤ U ^ 3 * H :=
    (Finset.sum_le_sum fun c _ => areaNormSq_le_charge hm w c).trans hNH
  have hsg : ∑ c ∈ T, areaNormSq (cellVolt g c) ≤ U ^ 3 * H := by
    refine le_trans (Finset.sum_le_sum fun c _ => ?_) hsv
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
      (by unfold contactArea mesh; positivity)
    exact pow_le_pow_left₀ (norm_nonneg _) (hg _) 2
  have cs : ∀ (p q : (Fin d → ℤ) → ℝ) (P Q : ℝ), (∀ c, 0 ≤ p c) → (∀ c, 0 ≤ q c) →
      ∑ c ∈ T, p c ≤ P → ∑ c ∈ T, q c ≤ Q → ∑ c ∈ T, √(p c) * √(q c) ≤ √P * √Q :=
    fun p q P Q hp hq hP hQ => (Real.sum_sqrt_mul_sqrt_le T hp hq).trans
      (mul_le_mul (Real.sqrt_le_sqrt hP) (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
  have h1 : ∑ c ∈ T, √(U * cellE A c w * cellE A c g) ≤ √U * (√H * √G) := by
    have e : ∀ c, √(U * cellE A c w * cellE A c g) =
        √U * (√(cellE A c w) * √(cellE A c g)) := fun c => by
      rw [mul_assoc, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ U), Real.sqrt_mul (hEc w c)]
    rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cs _ _ _ _ (hEc w) (hEc g) hEH le_rfl) (Real.sqrt_nonneg _)
  have h2 := cs (fun c => areaNormSq (cellVolt w c)) (fun c => cellE A c g) _ G
    (fun c => areaNormSq_charge_nonneg _) (hEc g) hsv le_rfl
  have h3 := cs (fun c => areaNormSq (cellVolt g c)) (fun c => cellE A c w) _ H
    (fun c => areaNormSq_charge_nonneg _) (hEc w) hsg hEH
  have hsU : √U ≤ U ^ 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [← pow_mul]
      exact le_self_pow₀ hU (by norm_num)⟩
  have hsU3 : √(U ^ 3) ≤ U ^ 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hU (by norm_num)⟩
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ U ^ 3)] at h2 h3
  have h4 : √(U ^ 3) * √H * √H = √(U ^ 3) * H := by
    rw [mul_assoc, Real.mul_self_sqrt hH0]
  have hsum : |∑ c ∈ T, commutator (A c) (cellVolt χ c) (cellVolt w c) ⬝ᵥ cellVolt g c| ≤
      M * (∑ c ∈ T, √(U * cellE A c w * cellE A c g) +
        ∑ c ∈ T, √(areaNormSq (cellVolt w c)) * √(cellE A c g) +
        ∑ c ∈ T, √(areaNormSq (cellVolt g c)) * √(cellE A c w)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun c hcT => hcomm c hcT _ _)
  have h5 : √U * (√H * √G) ≤ U ^ 2 * (√H * √G) :=
    mul_le_mul_of_nonneg_right hsU (by positivity)
  have h6 : √(U ^ 3) * √H * √G ≤ U ^ 2 * (√H * √G) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hsU3 (by positivity)
  have h7 : √(U ^ 3) * H ≤ U ^ 2 * H := mul_le_mul_of_nonneg_right hsU3 hH0
  refine hsum.trans ?_
  rw [Real.sqrt_mul hH0, mul_assoc M]
  refine mul_le_mul_of_nonneg_left ?_ hM
  linarith

/-- The pairing `⟨g, 𝖠 (χ w)⟩` for `g` below `χ w`: the commutator and the equation of `w`. -/
theorem abs_pairing_le (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z))
    (hm : ∀ x, contactArea d n ≤ m x) (hμ : 0 < μ) (hU : 1 ≤ U) (ht : μ⁻¹ ≤ U ^ 3) (hM : 0 ≤ M)
    (hχ : ∀ x, |χ x| ≤ 1) (hg : ∀ x, |g x| ≤ |χ x * w x|)
    (hsupp : ∀ x, χ x ≠ 0 → ∀ c a, glue c a = x → c ∈ T)
    (hsolve : ∀ x, χ x ≠ 0 → (globalNet A).op w x = -(μ * m x * w x))
    (hcomm : ∀ c ∈ T, ∀ v f : Terminal d n → ℝ, |commutator (A c) (cellVolt χ c) v ⬝ᵥ f| ≤
      M * (√(U * energy (A c) v * energy (A c) f) + √(areaNormSq v) * √(energy (A c) f) +
        √(areaNormSq f) * √(energy (A c) v))) :
    |∑' x, g x * (globalNet A).op (χ * w) x| ≤
      (chargeEnergy A w T + μ * chargeMass m w T) +
        M * U ^ 2 * (2 * √((chargeEnergy A w T + μ * chargeMass m w T) * chargeEnergy A g T) +
          (chargeEnergy A w T + μ * chargeMass m w T)) := by
  classical
  have hgw : ∀ x, |g x| ≤ |w x| := fun x => (hg x).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ x))
  have hg0 : ∀ x, χ x = 0 → g x = 0 := fun x hx => by
    have := hg x
    rw [hx, zero_mul, abs_zero] at this
    exact abs_nonpos_iff.1 this
  have hout : ∀ c ∉ T, ∀ a, g (glue c a) = 0 := fun c hc a =>
    hg0 _ (by
      by_contra h
      exact hc (hsupp _ h c a rfl))
  have hop := WalkW5.op_globalNet (d := d) (n := n) GlobalNetwork.proof hd hA
  have e1 : ∑' x, g x * (globalNet A).op (χ * w) x =
      ∑ c ∈ T, ∑ a, g (glue c a) * (A c *ᵥ cellVolt (χ * w) c) a := by
    rw [tsum_congr fun x => by rw [hop (χ * w) x]]
    exact WalkW5.tsum_mul_glueSum fun c hc a => by rw [hout c hc a, zero_mul]
  have e2 : ∑' x, (g x * χ x) * (globalNet A).op w x =
      ∑ c ∈ T, ∑ a, (g (glue c a) * χ (glue c a)) * (A c *ᵥ cellVolt w c) a := by
    rw [tsum_congr fun x => by rw [hop w x]]
    exact WalkW5.tsum_mul_glueSum (φ := fun x => g x * χ x) fun c hc a => by
      rw [hout c hc a, zero_mul, zero_mul]
  have e3 : ∑' x, g x * (globalNet A).op (χ * w) x =
      (∑ c ∈ T, commutator (A c) (cellVolt χ c) (cellVolt w c) ⬝ᵥ cellVolt g c) +
        ∑' x, (g x * χ x) * (globalNet A).op w x := by
    rw [e1, e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : cellVolt (χ * w) c = cellVolt χ c * cellVolt w c := rfl
    rw [this]
    simp only [commutator, Pi.sub_apply, Pi.mul_apply, cellVolt]
    ring
  have h2 : |∑' x, (g x * χ x) * (globalNet A).op w x| ≤ μ * chargeMass m w T := by
    have h0 : ∀ x ∉ WalkW5.cellContacts n T, (g x * χ x) * (globalNet A).op w x = 0 := by
      intro x hx
      by_cases h : χ x = 0
      · rw [h, mul_zero, zero_mul]
      · exact absurd (WalkW5.mk_mem_cellContacts (hsupp x h x.1 _ (W3.glue_posTerm x)) x.2) hx
    rw [tsum_eq_sum h0]
    have h3 : ∀ x, |(g x * χ x) * (globalNet A).op w x| ≤ μ * (m x * w x ^ 2) := by
      intro x
      have hmx := charge_mass_nonneg hm x
      by_cases h : χ x = 0
      · rw [h, mul_zero, zero_mul, abs_zero]
        positivity
      rw [hsolve x h, abs_mul, abs_neg, abs_mul (g x), abs_mul (μ * m x),
        abs_of_nonneg (mul_nonneg hμ.le hmx)]
      have h4 : |g x| * |χ x| ≤ |w x| := by
        refine le_trans ?_ (hgw x)
        exact mul_le_of_le_one_right (abs_nonneg _) (hχ x)
      refine (mul_le_mul_of_nonneg_right h4
        (mul_nonneg (mul_nonneg hμ.le hmx) (abs_nonneg _))).trans_eq ?_
      rw [← sq_abs (w x)]
      ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun x _ => h3 x).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hμ.le
    exact WalkW5.sum_cellContacts_le fun x => mul_nonneg (charge_mass_nonneg hm x) (sq_nonneg _)
  have h1 := abs_sum_commutator_le (T := T) (χ := χ) hA hm hμ hU ht hM hgw hcomm
  have hE : 0 ≤ chargeEnergy A w T := Finset.sum_nonneg fun c _ => (hA c).energy_nonneg _
  rw [e3]
  refine (abs_add_le _ _).trans ((add_le_add h1 (h2.trans (le_add_of_nonneg_left hE))).trans_eq ?_)
  ring

/-! ### The absorption -/

/-- The absorption: `X` is the weighted energy of `𝔥`, `J₁`, `J₂` the two pairings. -/
theorem charge_absorb {E₀ H X I J₁ J₂ G₁ G₂ K N : ℝ} (hH : 0 ≤ H) (hX : 0 ≤ X) (hK : 1 ≤ K)
    (hN : 0 ≤ N) (hE : E₀ ≤ K * H) (h1 : X ≤ E₀ + |J₂|) (h2 : I ≤ 2 * E₀ + 2 * |J₁|)
    (hG1 : G₁ ≤ 2 * E₀ + 8 * X) (hG2 : G₂ ≤ 2 * E₀ + 8 * X)
    (hJ1 : |J₁| ≤ H + N * (2 * √(H * G₁) + H)) (hJ2 : |J₂| ≤ H + N * (2 * √(H * G₂) + H)) :
    I ≤ 6 * (K + (1 + 6 * N * K)) ^ 2 * H := by
  set s := √(H * X) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = H * X := Real.sq_sqrt (mul_nonneg hH hX)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hroot : ∀ G, G ≤ 2 * E₀ + 8 * X → √(H * G) ≤ 2 * K * H + 3 * s := by
    intro G hG
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 : H * G ≤ H * (2 * (K * H) + 8 * X) := mul_le_mul_of_nonneg_left (by linarith) hH
    have h4 : K * H ^ 2 ≤ K ^ 2 * H ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) (sq_nonneg _)
    nlinarith [mul_nonneg (mul_nonneg hK0 hH) hs0]
  set P := 1 + 6 * N * K with hP
  have hP1 : 1 ≤ P := le_add_of_nonneg_right (by positivity)
  have hJ : ∀ J G, G ≤ 2 * E₀ + 8 * X → |J| ≤ H + N * (2 * √(H * G) + H) → |J| ≤ P * (H + s) := by
    intro J G hG hJ
    have h3 : 2 * √(H * G) + H ≤ 6 * K * (H + s) := by
      have h4 := hroot G hG
      have h5 : H ≤ K * H := le_mul_of_one_le_left hH hK
      have h6 : s ≤ K * s := le_mul_of_one_le_left hs0 hK
      linarith
    refine hJ.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hN)).trans ?_)
    have : P * (H + s) = H + s + N * (6 * K * (H + s)) := by rw [hP]; ring
    linarith
  set Q := K + P with hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQ0 : 0 ≤ Q := zero_le_one.trans hQ1
  have hXQ : X ≤ Q * H + Q * s := by
    have h3 := hJ J₂ G₂ hG2 hJ2
    have h4 : P * (H + s) + K * H ≤ Q * H + Q * s := by
      have : Q * H + Q * s = P * (H + s) + K * H + K * s := by rw [hQ]; ring
      have := mul_nonneg hK0 hs0
      linarith
    linarith
  have ham : 2 * Q * s ≤ Q ^ 2 * H + X := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    have e : (2 * Q * s) ^ 2 = 4 * (Q ^ 2 * H) * X := by
      rw [mul_pow, hs2]
      ring
    rw [e]
    exact four_mul_le_sq_add _ _
  have hX3 : X ≤ 3 * Q ^ 2 * H := by
    have h3 : Q * H ≤ Q ^ 2 * H :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hQ1 two_ne_zero) hH
    linarith
  have hsQ : s ≤ 2 * Q * H := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h3 := mul_le_mul_of_nonneg_left hX3 hH
    nlinarith [sq_nonneg (Q * H)]
  have h3 := hJ J₁ G₁ hG1 hJ1
  have h4 : P * (H + s) ≤ P * (H + 2 * Q * H) :=
    mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hP1)
  have h5 : I ≤ 2 * Q * H + 4 * P * Q * H := by
    have : 2 * Q * H + 4 * P * Q * H = 2 * (K * H) + 2 * (P * (H + 2 * Q * H)) := by
      rw [hQ]; ring
    linarith
  have h6 : Q * H ≤ Q ^ 2 * H := mul_le_mul_of_nonneg_right (le_self_pow₀ hQ1 two_ne_zero) hH
  have h7 : P * Q * H ≤ Q ^ 2 * H := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : P ≤ Q) hQ0) hH
  linarith

end HDHC.ExtF
