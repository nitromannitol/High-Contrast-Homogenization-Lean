module

public import HDHC.Statements.Exterior.ChargeBound
public import HDHC.Proofs.Exterior.ChargeBound.Cutoff
public import HDHC.Proofs.Exterior.EquilibriumCharge
public import HDHC.Proofs.Walk.PairMass.Network
public import HDHC.Proofs.Walk.SquareIdentity

/-!
# The solution at the zero plate

The square of a solution `w`, integrated against the charge on the zero plate, is at most `Poly`
times the energy of `w` near the plates.

The solution is multiplied by a cut off `χ` that is `1`-Lipschitz in the positions of the
terminals, equal to one on the outer charge and zero on the inner plate and outside `B`. With
`z = χ w` the square identity gives `⟨z², Γ_{𝖠ᵀ} 𝔥⟩ = ⟨𝔥², Γ_𝖠 z - z 𝖠 z⟩` (at `a = 0`) and
`∫ w² dν = 2 ⟨𝔥, Γ_𝖠 z - z 𝖠 z⟩` (from `a = 1` and `a = -1`). The pairings `⟨𝔥² z, 𝖠 z⟩` and
`⟨𝔥 z, 𝖠 z⟩` are bounded by the commutator bound and the equation of `w`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace HDHC.ExtF

variable {d n : ℕ}

variable {A : (Fin d → ℤ) → CellMap d n} {m w χ g : Contact d n → ℝ} {T : Finset (Fin d → ℤ)}
  {μ U M c₁ : ℝ}

/-! ### The identities and the absorption -/

/-- `Γ_L(α z) ≤ 2 Γ_L(z) + 8 z² Γ_L(h)` for `|α| ≤ 1` with `|δα| ≤ 2 |δh|`. -/
theorem gamma_mul_le_charge {ι V : Type*} {L : RateNetwork ι V} (hL : L.IsRegular)
    {α z h : V → ℝ} (hα : ∀ x, |α x| ≤ 1) (hdiff : ∀ x y, (α x - α y) ^ 2 ≤ 4 * (h x - h y) ^ 2)
    (x : V) : L.gamma (α * z) x ≤ 2 * L.gamma z x + 8 * (z x ^ 2 * L.gamma h x) := by
  have s := fun f : ι × V → ℝ => WalkW5.summable_rate_mul hL x f
  have key : ∑' e : ι × V, (L.rate e.1 x e.2 : ℝ) * ((α * z) x - (α * z) e.2) ^ 2 ≤
      2 * (∑' e : ι × V, (L.rate e.1 x e.2 : ℝ) * (z x - z e.2) ^ 2) +
        8 * z x ^ 2 * ∑' e : ι × V, (L.rate e.1 x e.2 : ℝ) * (h x - h e.2) ^ 2 := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add ((s _).mul_left _) ((s _).mul_left _)]
    refine Summable.tsum_le_tsum (fun e => ?_) (s _) (((s _).mul_left _).add ((s _).mul_left _))
    have h1 : ((α * z) x - (α * z) e.2) ^ 2 ≤
        2 * (z x - z e.2) ^ 2 + 8 * z x ^ 2 * (h x - h e.2) ^ 2 := by
      have e1 : (α * z) x - (α * z) e.2 = α e.2 * (z x - z e.2) + z x * (α x - α e.2) := by
        simp only [Pi.mul_apply]
        ring
      have h2 : (α e.2 * (z x - z e.2)) ^ 2 ≤ (z x - z e.2) ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hα _))
      have h3 : (z x * (α x - α e.2)) ^ 2 ≤ z x ^ 2 * (4 * (h x - h e.2) ^ 2) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hdiff _ _) (sq_nonneg _)
      rw [e1]
      refine add_sq_le.trans ?_
      linarith
    refine (mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)).trans_eq ?_
    ring
  unfold RateNetwork.gamma
  linarith

/-- The square identity at `a = 0`, and the difference of the identities at `a = 1`, `a = -1`. -/
theorem charge_identities (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z)) {𝔥 z : Contact d n → ℝ}
    (h01 : ∀ x, 0 ≤ 𝔥 x ∧ 𝔥 x ≤ 1) (hz : z.support.Finite)
    (hγ : Summable ((globalNet A).gamma z))
    (h0 : ∀ x, z x ^ 2 * 𝔥 x * (globalNet fun c => (A c)ᵀ).op 𝔥 x = 0) :
    (∑' x, z x ^ 2 * (globalNet fun c => (A c)ᵀ).gamma 𝔥 x =
        ∑' x, 𝔥 x ^ 2 * (globalNet A).gamma z x -
          ∑' x, (𝔥 x ^ 2 * z x) * (globalNet A).op z x) ∧
      -∑' x, z x ^ 2 * (globalNet fun c => (A c)ᵀ).op 𝔥 x =
        2 * (∑' x, 𝔥 x * (globalNet A).gamma z x - ∑' x, (𝔥 x * z x) * (globalNet A).op z x) := by
  have hAt : ∀ c, IsNetwork (A c)ᵀ := fun c => (hA c).transpose
  set L := globalNet A with hL
  set L' := globalNet fun c => (A c)ᵀ with hL'
  have hreg : L'.IsRegular := WalkW5.isRegular_globalNet GlobalNetwork.proof hd hAt
  have htr : L'.transpose = L := by
    rw [hL', WalkW5.transpose_globalNet GlobalNetwork.proof hd hAt, hL]
    simp only [transpose_transpose]
  have I : ∀ a : ℝ, ∑' x, (𝔥 x - a) ^ 2 * (L.gamma z x - z x * L.op z x) =
      ∑' x, z x ^ 2 * (L'.gamma 𝔥 x - (𝔥 x - a) * L'.op 𝔥 x) := by
    intro a
    have := SquareIdentity.proof _ _ L' hreg 𝔥 z a (Or.inl hz)
    rw [htr] at this
    exact this.1.trans this.2.1
  have hfin : ∀ f : Contact d n → ℝ, (∀ x, z x = 0 → f x = 0) → Summable f := fun f hf =>
    summable_of_ne_finset_zero (s := hz.toFinset) fun x hx => hf x (by
      by_contra h
      exact hx (hz.mem_toFinset.2 h))
  have hbd : ∀ (f : Contact d n → ℝ) (C : ℝ), (∀ x, |f x| ≤ C) →
      Summable fun x => f x * L.gamma z x := by
    intro f C hf
    refine Summable.of_norm_bounded (hγ.mul_left C) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (WalkW5.rate_gamma_nonneg z x)]
    exact mul_le_mul_of_nonneg_right (hf x) (WalkW5.rate_gamma_nonneg z x)
  have h𝔥 : ∀ x, |𝔥 x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(h01 x).1], (h01 x).2⟩
  have s1 : Summable fun x => 𝔥 x * L.gamma z x := hbd _ 1 h𝔥
  have s2 : Summable fun x => 𝔥 x ^ 2 * L.gamma z x := hbd _ 1 fun x => by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h𝔥 x)
  have p1 : Summable fun x => (𝔥 x * z x) * L.op z x := hfin _ fun x hx => by
    rw [hx, mul_zero, zero_mul]
  have p2 : Summable fun x => (𝔥 x ^ 2 * z x) * L.op z x := hfin _ fun x hx => by
    rw [hx, mul_zero, zero_mul]
  have q : ∀ k : Contact d n → ℝ, Summable fun x => z x ^ 2 * k x := fun k =>
    hfin _ fun x hx => by rw [hx, zero_pow two_ne_zero, zero_mul]
  constructor
  · rw [← Summable.tsum_sub s2 p2]
    have h1 := I 0
    have e1 : ∑' x, (𝔥 x - 0) ^ 2 * (L.gamma z x - z x * L.op z x) =
        ∑' x, (𝔥 x ^ 2 * L.gamma z x - (𝔥 x ^ 2 * z x) * L.op z x) :=
      tsum_congr fun x => by ring
    have e2 : ∑' x, z x ^ 2 * (L'.gamma 𝔥 x - (𝔥 x - 0) * L'.op 𝔥 x) =
        ∑' x, z x ^ 2 * L'.gamma 𝔥 x := tsum_congr fun x => by
      linear_combination -(h0 x)
    rw [← e1, h1, e2]
  · have s3 : ∀ a : ℝ, Summable fun x => (𝔥 x - a) ^ 2 * (L.gamma z x - z x * L.op z x) := by
      intro a
      have t1 : Summable fun x => (𝔥 x - a) ^ 2 * L.gamma z x :=
        hbd _ ((1 + |a|) ^ 2) fun x => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (h𝔥 x) le_rfl)) 2
      have t2 : Summable fun x => (𝔥 x - a) ^ 2 * (z x * L.op z x) := hfin _ fun x hx => by
        rw [hx, zero_mul, mul_zero]
      exact (t1.sub t2).congr fun x => (mul_sub _ _ _).symm
    have h1 : ∑' x, ((𝔥 x - 1) ^ 2 * (L.gamma z x - z x * L.op z x) -
          (𝔥 x - -1) ^ 2 * (L.gamma z x - z x * L.op z x)) =
        -4 * (∑' x, 𝔥 x * L.gamma z x - ∑' x, (𝔥 x * z x) * L.op z x) := by
      rw [← Summable.tsum_sub s1 p1, ← tsum_mul_left]
      exact tsum_congr fun x => by ring
    have h2 : ∑' x, (z x ^ 2 * (L'.gamma 𝔥 x - (𝔥 x - 1) * L'.op 𝔥 x) -
          z x ^ 2 * (L'.gamma 𝔥 x - (𝔥 x - -1) * L'.op 𝔥 x)) =
        2 * ∑' x, z x ^ 2 * L'.op 𝔥 x := by
      rw [← tsum_mul_left]
      exact tsum_congr fun x => by ring
    rw [Summable.tsum_sub (s3 1) (s3 (-1)), I 1, I (-1), ← Summable.tsum_sub (q _) (q _), h2] at h1
    linarith

/-! ### The statement -/

/-- E37 with the three facts about the equilibrium function and the two cell bounds as
hypotheses, and explicit constants. -/
theorem charge_bound_core (hd : 1 ≤ d) (hA : ∀ z, IsNetwork (A z))
    (hm : ∀ x, contactArea d n ≤ m x) (hμ : 0 < μ) (hU : 1 ≤ U) (ht : μ⁻¹ ≤ U ^ 3)
    (hc : 1 ≤ c₁) (hM : 0 ≤ M) {B₁ B₂ B : Set (Fin d → ℤ)} (hB : B.Finite)
    (h1 : latticeNbhd 2 B₁ ⊆ B₂) (h2 : latticeNbhd 2 B₂ ⊆ B)
    (hprod : ∀ c ∈ B, ∀ ℓ v : Terminal d n → ℝ, HasLipBound ℓ 1 → (∀ x, |ℓ x| ≤ 1) →
      energy (A c) (ℓ * v) ≤ c₁ * energy (A c) v + M * (U * energy (A c) v + areaNormSq v))
    (hcomm : ∀ c ∈ B, ∀ ℓ v f : Terminal d n → ℝ, HasLipBound ℓ 1 →
      |commutator (A c) ℓ v ⬝ᵥ f| ≤ M * (√(U * energy (A c) v * energy (A c) f) +
        √(areaNormSq v) * √(energy (A c) f) + √(areaNormSq f) * √(energy (A c) v)))
    {𝔥 : Contact d n → ℝ} (heq : IsEquilibrium A B₁ B₂ 𝔥) (h01 : ∀ x, 0 ≤ 𝔥 x ∧ 𝔥 x ≤ 1)
    (hnonpos : ∀ x ∉ innerContacts n B₂, (globalNet fun c => (A c)ᵀ).op 𝔥 x ≤ 0)
    (hzero : ∀ x ∉ contactsOf n B₂ \ innerContacts n B₂, outerCharge A 𝔥 x = 0)
    (hw : SolvesOn A m μ w (innerContacts n B)) :
    ∑' x, outerCharge A 𝔥 x * w x ^ 2 ≤
      6 * (c₁ + 2 * M * U ^ 3 + (1 + 6 * (M * U ^ 2) * (c₁ + 2 * M * U ^ 3))) ^ 2 *
        regionEnergy A m μ w B := by
  classical
  have hAt : ∀ c, IsNetwork (A c)ᵀ := fun c => (hA c).transpose
  have hB2 : B₂.Finite := hB.subset fun b hb => h2 ⟨b, hb, fun i => by simp⟩
  set T := hB.toFinset with hT
  have hreg : regionEnergy A m μ w B = chargeEnergy A w T + μ * chargeMass m w T := by
    have : regionEnergy A m μ w B =
        ∑ c ∈ T, (cellE A c w + μ * ∑ a, m (glue c a) * w (glue c a) ^ 2) := by
      unfold regionEnergy
      rw [tsum_subtype B fun c => cellE A c w + μ * ∑ a, m (glue c a) * w (glue c a) ^ 2,
        tsum_eq_sum (s := T) fun c hcT =>
          Set.indicator_of_notMem (fun h => hcT (hB.mem_toFinset.2 h)) _]
      exact Finset.sum_congr rfl fun c hcT => Set.indicator_of_mem (hB.mem_toFinset.1 hcT) _
    rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  set P : Finset (Vec d) := ((WalkW5.cellContacts n hB2.toFinset).filter
    (· ∉ innerContacts n B₂)).image fun y => y.point with hPdef
  set χ : Contact d n → ℝ := fun x => chargeCutoff P x.point with hχdef
  have hP : ∀ q ∈ P, ∃ y : Contact d n, y.point = q ∧ y ∈ contactsOf n B₂ ∧
      y ∉ innerContacts n B₂ := by
    intro q hq
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
    obtain ⟨c, hcB, a, ha⟩ := WalkW5.mem_cellContacts.1 hy1
    exact ⟨y, rfl, ⟨c, hB2.mem_toFinset.1 hcB, a, ha⟩, hy2⟩
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => chargeCutoff_nonneg _ _
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hχ0 x)]
    exact chargeCutoff_le_one _ _
  have hgeo : ∀ x, χ x ≠ 0 →
      x ∈ innerContacts n B ∧ x ∉ contactsOf n (latticeNbhd 1 B₁) :=
    fun x hx => mem_of_chargeCutoff_ne_zero h1 h2 hP hx
  have hsupp : ∀ x, χ x ≠ 0 → ∀ c a, glue c a = x → c ∈ T :=
    fun x hx c a ha => hB.mem_toFinset.2 ((hgeo x hx).1 c a ha)
  have hsolve : ∀ x, χ x ≠ 0 → (globalNet A).op w x = -(μ * m x * w x) :=
    fun x hx => eq_neg_of_add_eq_zero_left (hw x (hgeo x hx).1)
  set z := χ * w with hz
  have hzχ : ∀ x, χ x = 0 → z x = 0 := fun x hx => by rw [hz, Pi.mul_apply, hx, zero_mul]
  have hzfin : z.support.Finite := by
    refine (WalkW5.cellContacts n T).finite_toSet.subset fun x hx => ?_
    have h : χ x ≠ 0 := fun h => hx (hzχ x h)
    exact WalkW5.mk_mem_cellContacts (hsupp x h x.1 _ (W3.glue_posTerm x)) x.2
  have hout : ∀ (α : Contact d n → ℝ), ∀ c ∉ T, ∀ a, (α * z) (glue c a) = 0 := by
    intro α c hcT a
    have h : χ (glue c a) = 0 := by
      by_contra h
      exact hcT (hsupp _ h c a rfl)
    rw [Pi.mul_apply, hzχ _ h, mul_zero]
  have hzout : ∀ c ∉ T, ∀ a, z (glue c a) = 0 := fun c hcT a => by
    simpa using hout 1 c hcT a
  have hγ := WalkW5.hasSum_globalNet_gamma GlobalNetwork.proof hd hA hzout
  have h0 : ∀ x, χ x ≠ 0 → x ∉ contactsOf n B₂ \ innerContacts n B₂ →
      (globalNet fun c => (A c)ᵀ).op 𝔥 x = 0 := by
    intro x hx hx2
    by_cases hin : x ∈ innerContacts n B₂
    · exact heq.harmonic x hin (hgeo x hx).2
    refine le_antisymm (hnonpos x hin) (neg_nonpos.1 ?_)
    exact (le_max_right _ _).trans (hzero x hx2).le
  have hsq : ∀ x, z x ^ 2 * 𝔥 x * (globalNet fun c => (A c)ᵀ).op 𝔥 x = 0 := by
    intro x
    by_cases hx : χ x = 0
    · rw [hzχ x hx]
      ring
    by_cases hin : x ∈ innerContacts n B₂
    · rw [h0 x hx fun h => h.2 hin, mul_zero]
    · rw [heq.zero x hin, mul_zero, zero_mul]
  have hcharge : ∀ x, outerCharge A 𝔥 x * w x ^ 2 =
      -(z x ^ 2 * (globalNet fun c => (A c)ᵀ).op 𝔥 x) := by
    intro x
    by_cases hx : x ∈ contactsOf n B₂ \ innerContacts n B₂
    · have h3 : χ x = 1 := by
        refine chargeCutoff_eq_one (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨?_, hx.2⟩, rfl⟩)
        obtain ⟨c, hcB, a, ha⟩ := hx.1
        exact WalkW5.mem_cellContacts.2 ⟨c, hB2.mem_toFinset.2 hcB, a, ha⟩
      have h4 : z x = w x := by rw [hz, Pi.mul_apply, h3, one_mul]
      rw [outerCharge, max_eq_right (neg_nonneg.2 (hnonpos x hx.2)), h4]
      ring
    · rw [hzero x hx, zero_mul]
      by_cases h : χ x = 0
      · rw [hzχ x h]
        ring
      · rw [h0 x h hx, mul_zero, neg_zero]
  obtain ⟨hId1, hId2⟩ := charge_identities hd hA h01 hzfin hγ.summable hsq
  set X := ∑' x, z x ^ 2 * (globalNet fun c => (A c)ᵀ).gamma 𝔥 x with hXdef
  have hX0 : 0 ≤ X :=
    tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (WalkW5.rate_gamma_nonneg _ _)
  -- the energies of `𝔥 z` and `𝔥² z`, computed in the transposed network
  have hgam : ∀ (f : Contact d n → ℝ), (∀ c ∉ T, ∀ a, f (glue c a) = 0) →
      HasSum ((globalNet fun c => (A c)ᵀ).gamma f) (chargeEnergy A f T) := by
    intro f hf
    have := WalkW5.hasSum_globalNet_gamma GlobalNetwork.proof hd hAt hf
    simp only [energy_transpose] at this
    exact this
  have hXs : Summable fun x => z x ^ 2 * (globalNet fun c => (A c)ᵀ).gamma 𝔥 x :=
    summable_of_ne_finset_zero (s := hzfin.toFinset) fun x hx => by
      have : z x = 0 := by
        by_contra h
        exact hx (hzfin.mem_toFinset.2 h)
      rw [this, zero_pow two_ne_zero, zero_mul]
  have h𝔥 : ∀ x, |𝔥 x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(h01 x).1], (h01 x).2⟩
  have hG : ∀ α : Contact d n → ℝ, (∀ x, |α x| ≤ 1) →
      (∀ x y, (α x - α y) ^ 2 ≤ 4 * (𝔥 x - 𝔥 y) ^ 2) →
      chargeEnergy A (α * z) T ≤ 2 * chargeEnergy A z T + 8 * X := by
    intro α hα hdiff
    refine hasSum_le (fun x => ?_) (hgam _ (hout α))
      (((hgam z hzout).mul_left 2).add (hXs.hasSum.mul_left 8))
    exact gamma_mul_le_charge (WalkW5.isRegular_globalNet GlobalNetwork.proof hd hAt) hα hdiff x
  have h𝔥2 : ∀ x, |(𝔥 ^ 2) x| ≤ 1 := fun x => by
    rw [Pi.pow_apply, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h𝔥 x)
  have hG1 := hG 𝔥 h𝔥 fun x y => by nlinarith [sq_nonneg (𝔥 x - 𝔥 y)]
  have hG2 := hG (𝔥 ^ 2) h𝔥2 fun x y => by
    have h3 : (𝔥 x + 𝔥 y) ^ 2 ≤ 4 := by
      nlinarith [(h01 x).1, (h01 x).2, (h01 y).1, (h01 y).2]
    have e : (𝔥 x ^ 2 - 𝔥 y ^ 2) ^ 2 = (𝔥 x + 𝔥 y) ^ 2 * (𝔥 x - 𝔥 y) ^ 2 := by ring
    simp only [Pi.pow_apply]
    rw [e]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  -- the two pairings
  have hpair : ∀ α : Contact d n → ℝ, (∀ x, |α x| ≤ 1) →
      |∑' x, (α * z) x * (globalNet A).op z x| ≤
        (chargeEnergy A w T + μ * chargeMass m w T) +
          M * U ^ 2 * (2 * √((chargeEnergy A w T + μ * chargeMass m w T) *
            chargeEnergy A (α * z) T) + (chargeEnergy A w T + μ * chargeMass m w T)) := by
    intro α hα
    refine abs_pairing_le hd hA hm hμ hU ht hM hχ1 (fun x => ?_) hsupp hsolve
      (fun c hcT v f => hcomm c (hB.mem_toFinset.1 hcT) _ v f (hasLipBound_chargeCutoff P c))
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hα x)
  have hJ1 := hpair 𝔥 h𝔥
  have hJ2 := hpair (𝔥 ^ 2) h𝔥2
  have hE₀ : chargeEnergy A z T ≤
      (c₁ + 2 * M * U ^ 3) * (chargeEnergy A w T + μ * chargeMass m w T) :=
    chargeEnergy_cut_le hA hm hμ hU ht (zero_le_one.trans hc) hM fun c hcT v =>
      hprod c (hB.mem_toFinset.1 hcT) _ v (hasLipBound_chargeCutoff P c) fun a => hχ1 _
  -- the weighted terms are below the energy of `z`
  have hwt : ∀ α : Contact d n → ℝ, (∀ x, 0 ≤ α x ∧ α x ≤ 1) →
      ∑' x, α x * (globalNet A).gamma z x ≤ chargeEnergy A z T := by
    intro α hα
    have hle : ∀ x, α x * (globalNet A).gamma z x ≤ (globalNet A).gamma z x := fun x =>
      mul_le_of_le_one_left (WalkW5.rate_gamma_nonneg _ _) (hα x).2
    have hs : Summable fun x => α x * (globalNet A).gamma z x :=
      Summable.of_nonneg_of_le
        (fun x => mul_nonneg (hα x).1 (WalkW5.rate_gamma_nonneg _ _)) hle hγ.summable
    exact hasSum_le hle hs.hasSum hγ
  have h𝔥sq : ∀ x, 0 ≤ 𝔥 x ^ 2 ∧ 𝔥 x ^ 2 ≤ 1 := fun x =>
    ⟨sq_nonneg _, pow_le_one₀ (h01 x).1 (h01 x).2⟩
  have hbX : X ≤ chargeEnergy A z T + |∑' x, (𝔥 ^ 2 * z) x * (globalNet A).op z x| := by
    have h3 := hwt (fun x => 𝔥 x ^ 2) h𝔥sq
    have h4 := neg_le_abs (∑' x, (𝔥 ^ 2 * z) x * (globalNet A).op z x)
    simp only [Pi.mul_apply, Pi.pow_apply] at h4 ⊢
    linarith only [hId1, h3, h4]
  have hbI : ∑' x, outerCharge A 𝔥 x * w x ^ 2 ≤
      2 * chargeEnergy A z T + 2 * |∑' x, (𝔥 * z) x * (globalNet A).op z x| := by
    have h3 := hwt 𝔥 h01
    have h4 := neg_le_abs (∑' x, (𝔥 * z) x * (globalNet A).op z x)
    rw [tsum_congr hcharge, tsum_neg]
    simp only [Pi.mul_apply] at h4 ⊢
    linarith only [hId2, h3, h4]
  have hH0 : 0 ≤ chargeEnergy A w T + μ * chargeMass m w T :=
    add_nonneg (Finset.sum_nonneg fun c _ => (hA c).energy_nonneg _)
      (mul_nonneg hμ.le (chargeMass_nonneg hm w))
  have hK1 : 1 ≤ c₁ + 2 * M * U ^ 3 := hc.trans (le_add_of_nonneg_right (by positivity))
  rw [hreg]
  exact charge_absorb hH0 hX0 hK1 (by positivity) hE₀ hbX hbI hG1 hG2 hJ1 hJ2

end HDHC.ExtF

namespace HDHC

open ExtF in
/-- The square of a solution, integrated against the charge on the zero plate, is at most `Poly`
times its energy near the plates. -/
theorem ChargeBound.proof : ChargeBound.Stmt := by
  intro c₁ k₂ hc₁
  have hc0 : (0 : ℝ) ≤ c₁ := zero_le_one.trans hc₁
  refine ⟨3000 * c₁ ^ 4 + 10, 2, by positivity, ?_⟩
  intro n U κ₀ A H m hN hS B₁ B₂ B hB h1 h2 h μ hH hμ _ ht 𝔥 heq w hw
  have hA : ∀ z, IsNetwork (A z) := fun z => (hN.regular z).isNetwork
  have hi : ∀ z, IsIrreducible (A z) := fun z => (hN.regular z).isIrreducible
  have hU := hN.one_le_U
  have hB2 : B₂.Finite := hB.subset fun b hb => h2 ⟨b, hb, fun i => by simp⟩
  have h12 : contactsOf n (latticeNbhd 1 B₁) ⊆ innerContacts n B₂ := by
    rintro x ⟨c, ⟨b, hb, hcb⟩, a, ha⟩ c' a' ha'
    refine h1 ⟨b, hb, fun i => ?_⟩
    have h3 := abs_sub_le_one_of_near (c := c') (c' := c) (a := a') (a' := a)
      (by rw [ha, ha', sub_self, norm_zero]; norm_num) i
    have h4 := hcb i
    rw [abs_le] at h3 h4 ⊢
    push_cast at h4 ⊢
    omega
  have h01 := IsEquilibrium.mem_unit (by norm_num) hA hi hB2 h12 heq
  have hnonpos := IsEquilibrium.op_nonpos (by norm_num) hA hi hB2 h12 heq
  have hzero := IsEquilibrium.outerCharge_eq_zero (by norm_num) hA hi hB2 h12 heq
  have hreg0 : 0 ≤ regionEnergy A m μ w B :=
    tsum_nonneg fun z => add_nonneg ((hA _).energy_nonneg _)
      (mul_nonneg hμ.le (Finset.sum_nonneg fun a _ =>
        mul_nonneg (charge_mass_nonneg hS.area_le _) (sq_nonneg _)))
  have core : ∀ M : ℝ, 0 ≤ M → (∀ c ∈ B, c₁ * H c ^ c₁ ≤ M) →
      ∑' x, outerCharge A 𝔥 x * w x ^ 2 ≤
        6 * (c₁ + 2 * M * U ^ 3 + (1 + 6 * (M * U ^ 2) * (c₁ + 2 * M * U ^ 3))) ^ 2 *
          regionEnergy A m μ w B := by
    intro M hM hMH
    have hUn : (0 : ℝ) ≤ U := zero_le_one.trans hU
    refine charge_bound_core (by norm_num) hA hS.area_le hμ hU ht hc₁ hM hB h1 h2
      (fun c hcB ℓ v hℓ hℓ1 => ?_) (fun c hcB ℓ v f hℓ => ?_) heq h01 hnonpos hzero hw
    · have h3 := (hN.regular c).bounds.product ℓ v 1 1 zero_le_one hℓ hℓ1
      rw [one_pow, mul_one, mul_one] at h3
      refine h3.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hMH c hcB)
        (add_nonneg (mul_nonneg hUn ((hA c).energy_nonneg _)) (areaNormSq_charge_nonneg _))))
    · have h3 := (hN.regular c).bounds.comm ℓ v f 1 zero_le_one hℓ
      rw [mul_one] at h3
      exact h3.trans (mul_le_mul_of_nonneg_right (hMH c hcB) (by positivity))
  rcases B.eq_empty_or_nonempty with hBe | ⟨z₀, hz₀⟩
  · have h3 := core 0 le_rfl fun c hcB => by simp [hBe] at hcB
    have h4 : regionEnergy A m μ w B = 0 := by
      subst hBe
      simp [regionEnergy]
    rw [h4, mul_zero] at h3 ⊢
    exact h3
  have hh : 1 ≤ h := (hN.one_le_H z₀).trans (hH z₀ hz₀)
  set t := U * h with htdef
  have ht1 : 1 ≤ t := one_le_mul_of_one_le_of_one_le hU hh
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hUt : U ≤ t := le_mul_of_one_le_right (zero_le_one.trans hU) hh
  have hht : h ≤ t := le_mul_of_one_le_left (zero_le_one.trans hh) hU
  set y := t ^ c₁ with hydef
  have hy1 : 1 ≤ y := Real.one_le_rpow ht1 hc0
  have hM0 : 0 ≤ c₁ * h ^ c₁ := mul_nonneg hc0 (Real.rpow_nonneg (zero_le_one.trans hh) _)
  have h3 := core (c₁ * h ^ c₁) hM0 fun c hcB =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (zero_le_one.trans (hN.one_le_H c)) (hH c hcB) hc0) hc0
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hreg0)
  have hMy : c₁ * h ^ c₁ ≤ c₁ * y :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hh) hht hc0) hc0
  set M := c₁ * h ^ c₁
  have hUn : (0 : ℝ) ≤ U := zero_le_one.trans hU
  have hK : c₁ + 2 * M * U ^ 3 ≤ 3 * c₁ * y * t ^ 3 := by
    have h4 : M * U ^ 3 ≤ c₁ * y * t ^ 3 :=
      mul_le_mul hMy (pow_le_pow_left₀ hUn hUt 3) (by positivity) (by positivity)
    have h5 : c₁ ≤ c₁ * y * t ^ 3 :=
      (le_mul_of_one_le_right hc0 hy1).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1))
    linarith
  have hMU : M * U ^ 2 ≤ c₁ * y * t ^ 2 :=
    mul_le_mul hMy (pow_le_pow_left₀ hUn hUt 2) (by positivity) (by positivity)
  have hcy : 1 ≤ c₁ * y := one_le_mul_of_one_le_of_one_le hc₁ hy1
  have hQ : c₁ + 2 * M * U ^ 3 + (1 + 6 * (M * U ^ 2) * (c₁ + 2 * M * U ^ 3)) ≤
      22 * (c₁ * y) ^ 2 * t ^ 5 := by
    have h4 : (M * U ^ 2) * (c₁ + 2 * M * U ^ 3) ≤ (c₁ * y * t ^ 2) * (3 * c₁ * y * t ^ 3) :=
      mul_le_mul hMU hK (by positivity) (by positivity)
    have h5 : 3 * c₁ * y * t ^ 3 ≤ 3 * (c₁ * y) ^ 2 * t ^ 5 := by
      have h6 : c₁ * y ≤ (c₁ * y) ^ 2 := le_self_pow₀ hcy two_ne_zero
      have h7 : t ^ 3 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
      have h8 : c₁ * y * t ^ 3 ≤ (c₁ * y) ^ 2 * t ^ 5 :=
        mul_le_mul h6 h7 (by positivity) (by positivity)
      linarith
    have h9 : 1 ≤ (c₁ * y) ^ 2 * t ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcy) (one_le_pow₀ ht1)
    have e : (c₁ * y * t ^ 2) * (3 * c₁ * y * t ^ 3) = 3 * ((c₁ * y) ^ 2 * t ^ 5) := by ring
    linarith
  have hQ0 : 0 ≤ c₁ + 2 * M * U ^ 3 + (1 + 6 * (M * U ^ 2) * (c₁ + 2 * M * U ^ 3)) := by
    positivity
  have hpow : y ^ 4 * t ^ 10 ≤ t ^ (3000 * c₁ ^ 4 + 10) := by
    have e : y ^ 4 * t ^ 10 = t ^ (c₁ * (4 : ℕ) + (10 : ℕ)) := by
      rw [Real.rpow_add_natCast ht0.ne', Real.rpow_mul_natCast ht0.le]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
    have h4 : c₁ ≤ c₁ ^ 4 := le_self_pow₀ hc₁ (by norm_num)
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hQ0 hQ 2) (by norm_num)).trans ?_
  have e : 6 * (22 * (c₁ * y) ^ 2 * t ^ 5) ^ 2 = 2904 * c₁ ^ 4 * (y ^ 4 * t ^ 10) := by ring
  rw [e]
  refine mul_le_mul ?_ hpow (by positivity) (by positivity)
  have : 0 ≤ c₁ ^ 4 := by positivity
  linarith

end HDHC
