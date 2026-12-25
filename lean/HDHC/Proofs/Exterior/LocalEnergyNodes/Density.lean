module

public import HDHC.Statements.Exterior.LocalEnergyNodes
public import HDHC.Proofs.Exterior.LocalEnergyNodes.Frame
public import HDHC.Proofs.Exterior.LocalEnergyRobin
public import HDHC.Proofs.Exterior.CollarDecay.Network
import HDHC.Proofs.Exterior.CollarDecay
import HDHC.Proofs.Exterior.MaxWeightMoments
import HDHC.Proofs.Exterior.RobinBox
import HDHC.Proofs.Exterior.SlabBoxes
import HDHC.Proofs.Exterior.ThinScales
import HDHC.Proofs.Walk.AdjointObservation.Glue
import HDHC.Proofs.Walk.AdjointSolution.Energy
import HDHC.Proofs.Walk.AffineEnvironment.Shift
import HDHC.Proofs.Walk.WalkResolvent

/-!
# The density of the local bound of the energy for a network with nodes

The density at a cell is the sum of the entropy densities of two stopped problems in `𝖡₆(y)`, the
states stopped on the nodes of the collar `𝖡₄(y) \ 𝖡₃(y)`, plus on the cells of `𝖡₁(y)` the bound
of the decay behind the collar. It is measurable, depends on the cells of `𝖡₇(y)` only and is
covariant under integer shifts, and it bounds the energy of a solution in a cell of `𝖡₁(y)`.
So the local bound of the energy holds once the sum of the densities over `𝖡₁(y)` is tame.

Proof of E39 for `U < R`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF.LocalEnergyNodes

open CellA.Elimination HDHC.ExtF.CollarDecay
open scoped Classical

variable {n b N : ℕ} {S : Type} [MeasurableSpace S] {q : ThinConst} {D : ThinData n S}
  {T : S → RefinedMap 4 n b N}

/-- The networks with nodes of the cells of a sample, in the orientation of the setting. -/
noncomputable def nets (D : ThinData n S) (T : S → RefinedMap 4 n b N) (x : Sample 4 S) :
    (Fin 4 → ℤ) → RefinedMap 4 n b N :=
  fun z => cellNet D.side D.F.U (T (x z))

/-- The nodes of the collar `𝖡₄(y) \ 𝖡₃(y)`. -/
def InCollar (D : ThinData n S) (y : Vec 4) (z : Fin 4 → ℤ) (i : InnerNode 4 b N) : Prop :=
  z ∈ D.box 4 y ∧ z ∉ D.box 3 y ∧ i.depth ≤ nodeDepth (√D.F.U)

/-- The nodes of the cells of `B` with a property. -/
noncomputable def nodesOf (B : Finset (Fin 4 → ℤ)) (Q : (Fin 4 → ℤ) → InnerNode 4 b N → Prop) :
    Finset (B × InnerNode 4 b N) :=
  Finset.univ.filter fun s => Q s.1.1 s.2

theorem mem_nodesOf {B : Finset (Fin 4 → ℤ)} {Q : (Fin 4 → ℤ) → InnerNode 4 b N → Prop}
    {s : B × InnerNode 4 b N} : s ∈ nodesOf B Q ↔ Q s.1.1 s.2 := by
  simp [nodesOf]

/-- The sum of the entropy densities of the two stopped problems of `𝖡₆(y)`. -/
noncomputable def mainDens (D : ThinData n S) (T : S → RefinedMap 4 n b N) (y : Vec 4)
    (x : Sample 4 S) (z : Fin 4 → ℤ) : ℝ :=
  cellDens (boxSix D y) (nets D T x) (D.m x) D.t⁻¹ (nodesOf (boxSix D y) (InCollar D y))
    (exitMean D y) z

/-- The bound of the energy behind the collar, with the largest weight of `𝖡₆(y)`. -/
noncomputable def farBound (C : ℝ) (D : ThinData n S) (y : Vec 4) (x : Sample 4 S) : ℝ :=
  2 * (C * (maxOver D.env (boxSix D y) x + 1).toReal ^ C * D.F.U ^ (-(27 / 4) : ℝ))

/-- The density `J_y`. -/
noncomputable def density (C : ℝ) (D : ThinData n S) (T : S → RefinedMap 4 n b N) (y : Vec 4)
    (x : Sample 4 S) (z : Fin 4 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (mainDens D T y x z) +
    (D.box 1 y).indicator (fun _ => ENNReal.ofReal (farBound C D y x)) z

theorem measurable_nets (hT : ∀ i j, Measurable fun s => T s i j) (z : Fin 4 → ℤ)
    (i j : RefinedVertex 4 n b N) : Measurable fun x : Sample 4 S => nets D T x z i j := by
  unfold nets cellNet
  cases D.side
  · exact ((hT i j).comp (measurable_pi_apply z)).const_mul D.F.U⁻¹
  · exact ((hT j i).comp (measurable_pi_apply z)).const_mul D.F.U⁻¹

theorem measurable_density (h : IsThinSetting q D) (hT : ∀ i j, Measurable fun s => T s i j)
    (C : ℝ) (y : Vec 4) (z : Fin 4 → ℤ) : Measurable fun x => density C D T y x z := by
  have h1 : Measurable fun x => mainDens D T y x z :=
    measurable_cellDens (measurable_nets hT) (measurable_mass h) _ _
  have h2 : Measurable fun x => farBound C D y x := by
    have hmax : Measurable (maxOver D.env (boxSix D y)) :=
      X10.measurable_sup_weight_rpow _ (env_facts h).1.measurable_weight
    exact ((((hmax.add_const 1).ennreal_toReal.pow_const C).const_mul C).mul_const _).const_mul 2
  refine h1.ennreal_ofReal.add ?_
  by_cases hz : z ∈ D.box 1 y
  · simp only [Set.indicator_of_mem hz]
    exact h2.ennreal_ofReal
  · simp only [Set.indicator_of_notMem hz]
    exact measurable_const

/-- The density depends on the cells of `𝖡₇(y)` only. -/
theorem density_local (h : IsThinSetting q D) (hk : (q.s.k : ℝ) + 1 ≤ D.F.U ^ (9 / 20 : ℝ))
    (C : ℝ) (y : Vec 4) {x x' : Sample 4 S} (hx : ∀ z ∈ D.box 7 y, x z = x' z)
    (z : Fin 4 → ℤ) : density C D T y x z = density C D T y x' z := by
  have hU := h.level.massLevel.level.one_le
  have he := h.orthonormal
  have hk0 : (0 : ℝ) ≤ q.s.k := Nat.cast_nonneg _
  have h67 : ∀ w ∈ boxSix D y, x w = x' w := fun w hw =>
    hx w (ThinData.box_mono D (zero_le_one.trans hU) (j := 6) (j' := 7) (by norm_num) y
      (by rw [← coe_boxSix h y]; exact hw))
  have hm : ∀ c ∈ boxContacts n (boxSix D y), D.m x c = D.m x' c := by
    intro c hc
    have hc6 : c ∈ contactsOf n (latticeNbhd 0 (D.box 6 y)) := by
      rw [← Finset.mem_coe, coe_boxContacts, coe_boxSix h y] at hc
      obtain ⟨w, hw, a, rfl⟩ := hc
      exact ⟨w, ⟨w, hw, fun i => by simp⟩, a, rfl⟩
    have hin := ThinData.contactsOf_subset_innerContacts D he hU (j' := 13 / 2)
      (by push_cast; linarith only [hk, hk0]) y hc6
    have hc1 : c.1 ∈ D.box (13 / 2) y := hin c.1 (W3.posTerm c) (W3.glue_posTerm c)
    have hloc := (env_facts h).1.mass_local x x' c fun w hw => hx w ?_
    · rwa [(env_facts h).2.2] at hloc
    · refine ThinData.latticeNbhd_box_subset D he hU (j := 13 / 2) (ρ := q.s.k)
        (by linarith only [hk]) y ⟨c.1, hc1, fun i => ?_⟩
      have h1 := Finset.mem_Icc.1 hw
      have h2 := h1.1 i
      have h3 := h1.2 i
      simp only at h2 h3
      exact abs_le.2 ⟨by linarith only [h2], by linarith only [h3]⟩
  have h1 : mainDens D T y x z = mainDens D T y x' z :=
    cellDens_congr (fun w hw => congrArg (fun s => cellNet D.side D.F.U (T s)) (h67 w hw)) hm
      (fun _ _ => rfl) z
  have h2 : farBound C D y x = farBound C D y x' := by
    have : maxOver D.env (boxSix D y) x = maxOver D.env (boxSix D y) x' :=
      Finset.sup_congr rfl fun w hw => by rw [weights_env, weights_env, h67 w hw]
    rw [farBound, farBound, this]
  rw [density, density, h1, h2]

/-- The density is covariant under integer shifts. -/
theorem density_shift (h : IsThinSetting q D) (C : ℝ) (y : Vec 4) (k : Fin 4 → ℤ)
    (x : Sample 4 S) (z : Fin 4 → ℤ) :
    density C D T (y + intVec k) x (z + k) = density C D T y (shiftSample k x) z := by
  have hm : (fun c => D.m x (shiftContact k c)) = D.m (shiftSample k x) := by
    funext c
    have := (env_facts h).1.mass_shift k x c
    rw [(env_facts h).2.2] at this
    exact this.symm
  have hκ : (fun c => exitMean D (y + intVec k) (shiftContact k c)) = exitMean D y := by
    funext c
    rw [exitMean, exitMean, WalkW7.point_shiftContact, add_sub_add_right_eq_sub]
  have h1 : mainDens D T (y + intVec k) x (z + k) = mainDens D T y (shiftSample k x) z := by
    unfold mainDens
    rw [boxSix_add h y k]
    have hK : nodesOf ((boxSix D y).map (addRightEmbedding k))
          (InCollar (b := b) (N := N) D (y + intVec k)) =
        collarShift k (nodesOf (boxSix D y) (InCollar D y)) := by
      ext s
      obtain ⟨t, rfl⟩ := ((cellShift (boxSix D y) k).prodCongr (Equiv.refl _)).surjective s
      rw [mem_collarShift, mem_nodesOf, mem_nodesOf]
      change InCollar D (y + intVec k) (t.1.1 + k) t.2 ↔ InCollar D y t.1.1 t.2
      simp only [InCollar, ThinData.mem_box_add]
    rw [hK, cellDens_shift, hm, hκ]
    rfl
  have h2 : farBound C D (y + intVec k) x = farBound C D y (shiftSample k x) := by
    have : maxOver D.env (boxSix D (y + intVec k)) x =
        maxOver D.env (boxSix D y) (shiftSample k x) := by
      rw [boxSix_add h y k, maxOver, maxOver, Finset.sup_map]
      refine Finset.sup_congr rfl fun w _ => ?_
      rw [Function.comp_apply, weights_env, weights_env]
      rfl
    rw [farBound, farBound, this]
  rw [density, density, h1, h2]
  congr 1
  by_cases hz : z ∈ D.box 1 y
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((ThinData.mem_box_add D 1 y z k).2 hz)]
  · rw [Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (mt (ThinData.mem_box_add D 1 y z k).1 hz)]

/-- The energy of a solution with the datum about `x₀` in a cell of `𝖡₁(y)`. -/
theorem cellE_volt_le_density (h : IsThinSetting q D) (hR : (1 : ℝ) ≤ D.F.U ^ (9 / 20 : ℝ))
    {x₀ : Vec 4} {D' : ThinData n S} (hD' : D' = { D with x₀ := x₀ }) {x : Sample 4 S}
    (hnet : IsNetworkField D.F.U q.s.c D.env.rateBound (D.env.field x) (D.env.weights x))
    (hmass : ∀ c, contactArea 4 n ≤ D.m x c) (hdatum : ∀ c, |D'.datum c| ≤ D.datumBound)
    (hvolt : ∀ c, |D'.volt x c| ≤ D.datumBound) {y : Vec 4}
    (hy : ∀ c ∈ contactsOf n (D.box 6 y), |vecDot D.p (c.point - y)| ≤ D.datumBound)
    (hx₀ : |vecDot D.p (y - x₀)| ≤ D.datumBound)
    (hf : ∀ c ∈ contactsOf n (D.box 6 y),
      D'.datum c = vecDot D.p (y - x₀) + vecDot D.p (c.point - y))
    (hT : ∀ z, IsNetwork (nets D T x z) ∧ elim (nets D T x z) = D.env.field x z) {C : ℝ}
    (hcollar : ∀ (h' : ℝ), (∀ z ∈ D.box 6 y, D.V.weight (x z) ≤ h') →
      ∀ (w : Contact 4 n → ℝ) (wh : (Fin 4 → ℤ) → InnerNode 4 b N → ℝ),
        (∀ c, |w c| ≤ 1) → (∀ z i, |wh z i| ≤ 1) →
        (∀ z ∈ D.box 4 y, z ∉ D.box 3 y → ∀ i, i.depth ≤ nodeDepth (√D.F.U) → wh z i = 0) →
        (∀ z ∈ D.box 6 y, ∀ i,
          (z ∈ D.box 4 y → z ∉ D.box 3 y → nodeDepth (√D.F.U) < i.depth) →
          (nets D T x z *ᵥ Sum.elim (cellVolt w z) (wh z)) (Sum.inr i) = 0) →
        (∀ c ∈ innerContacts n (D.box 6 y),
          glueSum (fun z a => (nets D T x z *ᵥ Sum.elim (cellVolt w z) (wh z)) (Sum.inl a)) c +
            D.t⁻¹ * D.m x c * w c = 0) →
        ∑' z : D.box 3 y,
            energy (nets D T x z.1) (Sum.elim (cellVolt w z.1) (wh z.1)) ≤
          C * h' ^ C * D.F.U ^ (-(27 / 4) : ℝ))
    {z : Fin 4 → ℤ} (hz : z ∈ D.box 1 y) :
    ENNReal.ofReal (cellE (D.env.field x) z (D'.volt x)) ≤
      ENNReal.ofReal (D.datumBound ^ 2) * density C D T y x z := by
  have hU := h.level.massLevel.level.one_le
  have hU0 : 0 < D.F.U := one_pos.trans_le hU
  have ht : 0 < D.t := (Real.rpow_pos_of_pos hU0 _).trans_le h.le_time
  have hμ : 0 < D.t⁻¹ := inv_pos.2 ht
  have hB : 0 < D.datumBound := by
    unfold ThinData.datumBound
    exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hU0 _)) (Real.sqrt_pos.2 ht)
  set β := D.datumBound with hβ
  have hdiv : ∀ r : ℝ, |r| ≤ β → |r / β| ≤ 1 := fun r hr => by
    rw [abs_div, abs_of_pos hB]
    exact (div_le_one hB).2 hr
  have hm0 : ∀ c, 0 < D.m x c := fun c =>
    (AdjointObservation.contactArea_pos 4 n).trans_le (hmass c)
  have hadm := W3.isAdmissible_fieldWalk (by norm_num) hnet ht hmass
  have hop : ∀ c, (globalNet (D.env.field x)).op (D'.volt x) c +
      D.t⁻¹ * D.m x c * D'.volt x c = D.t⁻¹ * D.m x c * D'.datum c := by
    intro c
    have h1 := WalkW2.op_resolvent hadm D'.datum c
      ((WalkW2.lresolvent_abs_le hadm hdatum c).trans_lt ENNReal.ofReal_lt_top)
    have h2 : D'.volt x =
        (fieldWalk D.env.rateBound (D.env.field x) (D.m x) D.t).resolvent D'.datum := by
      have hwalk : fieldWalk D.env.rateBound (D.env.field x) (D.m x) D.t = D.env.walk D.t x := by
        rw [← (env_facts h).2.2]
        rfl
      subst hD'
      rw [hwalk]
      rfl
    rw [h2, ← one_div]
    exact h1
  set L := nets D T x with hLdef
  set B := boxSix D y with hBdef
  have hBc : (B : Set (Fin 4 → ℤ)) = D.box 6 y := coe_boxSix h y
  set K := nodesOf (b := b) (N := N) B (InCollar D y) with hKdef
  set κ := exitMean D y with hκdef
  have hκ : ∀ c, |κ c| ≤ 1 := fun c => abs_clip_one_le _
  set c₀ := vecDot D.p (y - x₀) / β with hc₀def
  have hc₀ : |c₀| ≤ 1 := hdiv _ hx₀
  set u : Contact 4 n → ℝ := fun c => β⁻¹ * D'.volt x c with hudef
  have hu : ∀ c, |u c| ≤ 1 := fun c => by
    rw [hudef]
    change |β⁻¹ * D'.volt x c| ≤ 1
    rw [mul_comm, ← div_eq_mul_inv]
    exact hdiv _ (hvolt c)
  have hL : ∀ w, IsNetwork (L w) := fun w => (hT w).1
  have hA : ∀ w, IsNetwork (D.env.field x w) := fun w => (hnet.regular w).isNetwork
  have hbox : ∀ c ∈ innerContacts n (B : Set (Fin 4 → ℤ)), c ∈ contactsOf n (D.box 6 y) := by
    intro c hc
    have := mem_boxContacts_of_inner hc
    rwa [← Finset.mem_coe, coe_boxContacts, hBc] at this
  have heq : ∀ c : Contact 4 n, c ∈ innerContacts n (B : Set (Fin 4 → ℤ)) →
      glueSum (fun w a => (L w *ᵥ extend (L w) (cellVolt u w)) (Sum.inl a)) c +
        D.t⁻¹ * D.m x c * (u c - (κ c + c₀)) = 0 := by
    intro c hc
    have h1 : (globalNet (D.env.field x)).op u c =
        glueSum (fun w a => (L w *ᵥ extend (L w) (cellVolt u w)) (Sum.inl a)) c := by
      rw [W3.op_globalNet hA]
      refine congrArg (fun F => glueSum F c) (funext fun w => funext fun a => ?_)
      rw [← (hT w).2, elim_mulVec, extend, mulVec_restrict (hL w),
        ite_eq_left (grounded_terminal a)]
    have h2 : u c - (κ c + c₀) = β⁻¹ * D'.volt x c - β⁻¹ * D'.datum c := by
      rw [hf c (hbox c hc), hκdef, exitMean, ← hβ, clip_one_eq (hdiv _ (hy c (hbox c hc))),
        hudef, hc₀def]
      ring
    rw [← h1, h2, hudef, AdjointSolution.op_const_mul]
    linear_combination β⁻¹ * hop c
  have hzB : z ∈ B := by
    rw [← Finset.mem_coe, hBc]
    exact ThinData.box_mono D hU0.le (by norm_num) y hz
  have hcont : ∀ a, vtx B ⟨z, hzB⟩ a ∈ (first B L (D.m x) D.t⁻¹ K).cont := by
    rintro (a | i)
    · change glue z a ∈ innerContacts n (B : Set (Fin 4 → ℤ))
      rw [hBc]
      exact ThinData.contactsOf_subset_innerContacts D h.orthonormal hU (j := 1) (ρ := 0)
        (by push_cast; linarith only [hR]) y ⟨z, ⟨z, hz, fun i => by simp⟩, a, rfl⟩
    · change (⟨z, hzB⟩, i) ∉ K
      rw [hKdef, mem_nodesOf]
      exact fun hc => hc.2.1 (ThinData.box_mono D hU0.le (by norm_num) y hz)
  have hE := energy_le (B := B) (L := L) (m := D.m x) (μ := D.t⁻¹) (K := K) (κ := κ) (u := u)
    (c := c₀) hL hm0 hμ hκ hu hc₀ ⟨z, hzB⟩ hcont
  set w := diffContact B L (D.m x) D.t⁻¹ K κ c₀ u with hwdef
  set wh := diffNode B L (D.m x) D.t⁻¹ K κ c₀ u with hwhdef
  have hdiff := abs_diff_le (B := B) (L := L) (m := D.m x) (μ := D.t⁻¹) (K := K) (κ := κ)
    (u := u) (c := c₀) hL hm0 hμ hκ heq hu
  -- the maximum of the weights
  obtain ⟨-, hh1, hhw⟩ := maxOver_facts D.env B x
  set h' := (maxOver D.env B x + 1).toReal with hh'
  have hfar : ∑' v : D.box 3 y, energy (L v.1) (Sum.elim (cellVolt w v.1) (wh v.1)) ≤
      C * h' ^ C * D.F.U ^ (-(27 / 4) : ℝ) := by
    refine hcollar h' (fun v hv => ?_) w wh (fun c => ?_) (fun v i => ?_) ?_ ?_ ?_
    · rw [← weights_env D x v]
      exact hhw v (by rw [← Finset.mem_coe, hBc]; exact hv)
    · rw [hwdef]
      unfold diffContact
      split
      · exact hdiff _
      · simp
    · rw [hwhdef]
      unfold diffNode
      split
      · exact hdiff _
      · simp
    · intro v hv4 hv3 i hi
      have hv : v ∈ B := by
        rw [← Finset.mem_coe, hBc]
        exact ThinData.box_mono D hU0.le (by norm_num) y hv4
      rw [hwhdef]
      refine (dite_eq_left hv).trans (diff_collar ?_)
      rw [hKdef, mem_nodesOf]
      exact ⟨hv4, hv3, hi⟩
    · intro v hv6 i hi
      have hv : v ∈ B := by rw [← Finset.mem_coe, hBc]; exact hv6
      refine diffNode_eqn hL hm0 hμ hκ heq ⟨v, hv⟩ i ?_
      rw [hKdef, mem_nodesOf]
      exact fun hc => (not_le.2 (hi hc.1 hc.2.1)) hc.2.2
    · intro c hc
      exact diffContact_eqn hL hm0 hμ hκ heq c (by rw [hBc]; exact hc)
  have hfin3 : Finite (D.box 3 y) := (ThinData.finite_box D h.orthonormal 3 y).to_subtype
  have hz3 : z ∈ D.box 3 y := ThinData.box_mono D hU0.le (by norm_num) y hz
  have hone : energy (L z) (Sum.elim (cellVolt w z) (wh z)) ≤
      C * h' ^ C * D.F.U ^ (-(27 / 4) : ℝ) :=
    (Summable.le_tsum (f := fun v : D.box 3 y =>
      energy (L v.1) (Sum.elim (cellVolt w v.1) (wh v.1))) Summable.of_finite ⟨z, hz3⟩
      fun v _ => (hL v.1).energy_nonneg _).trans hfar
  have hcell : cellE (D.env.field x) z u ≤ mainDens D T y x z + farBound C D y x := by
    have e : (fun a => diff B L (D.m x) D.t⁻¹ K κ c₀ u (vtx B ⟨z, hzB⟩ a)) =
        Sum.elim (cellVolt w z) (wh z) := (elim_diff ⟨z, hzB⟩).symm
    rw [e] at hE
    have e1 : cellE (D.env.field x) z u = energy (elim (L z)) (cellVolt u z) := by
      rw [cellE, (hT z).2]
    have e2 : mainDens D T y x z =
        8 * ∑ a, ((first B L (D.m x) D.t⁻¹ K).entropy (vtx B ⟨z, hzB⟩ a) +
          (second B L (D.m x) D.t⁻¹ K κ).entropy (vtx B ⟨z, hzB⟩ a)) := by
      unfold mainDens
      rw [cellDens, cellSum, cellSum, dite_eq_left hzB, dite_eq_left hzB,
        ← Finset.sum_add_distrib]
    rw [e1, e2]
    exact hE.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hone zero_le_two))
  have hscale : cellE (D.env.field x) z (D'.volt x) = β ^ 2 * cellE (D.env.field x) z u := by
    have : cellVolt (D'.volt x) z = β • cellVolt u z := by
      funext a
      simp only [hudef, cellVolt, Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hB.ne']
    rw [cellE, cellE, this, PriceN2.energy_smul_vec]
  rw [hscale, ENNReal.ofReal_mul (sq_nonneg β)]
  refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal hcell).trans ?_) _
  rw [density, Set.indicator_of_mem hz]
  exact ENNReal.ofReal_add_le

/-- The local bound of the energy for networks with nodes, once the sum of the densities over
`𝖡₁(y)` is tame. -/
theorem exists_hasLocalEnergy (q : ThinConst) (hq : q.IsValid) : ∃ C C₁ : ℝ, 0 ≤ C ∧ 0 ≤ C₁ ∧
    ∀ (prof : ℝ → ℝ → ℝ) (n : ℕ) (S : Type) [MeasurableSpace S] [StandardBorelSpace S]
      (D : ThinData n S), IsThinSetting q D → (2 * D.K) ^ C₁ ≤ D.F.U →
      ∀ (N : ℕ) (T : S → RefinedMap 4 n q.b N), (∀ i j, Measurable fun s => T s i j) →
      (∀ᵐ x ∂D.V.law, ∀ z,
        IsNodeNetwork (√D.F.U) (q.c₄ * D.V.weight (x z) ^ q.c₄) (T (x z)) (D.F.net (x z))) →
      (∀ y : Vec 4, HasLossProfile prof D.K D.F.U (fun x => ∑' z : D.box 1 y, density C D T y x z)
        (ENNReal.ofReal (D.F.U ^ (9 / 20 + 6 * Exterior.kap))) D.V.law) →
      HasLocalEnergy prof D := by
  obtain ⟨C, hC, hcd⟩ := CollarDecay.proof q hq
  obtain ⟨C₂, hC₂, hgeom⟩ := exists_geometry_of_box ThinScales.proof q hq
  obtain ⟨C₃, -, hsc⟩ := ThinScales.proof q hq
  have hk0 : (0 : ℝ) ≤ (q.s.k : ℝ) + 1 := by positivity
  set C₄ := 2 * ((q.s.k : ℝ) + 1) * (20 / 9) with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨C, C + C₂ + C₄, hC, by positivity, fun prof n S _ _ D h hlarge N T hTm hT htame => ?_⟩
  have h2K : 1 ≤ 2 * D.K := by linarith only [h.one_lt]
  have hpow : ∀ C', C' ≤ C + C₂ + C₄ → (2 * D.K) ^ C' ≤ D.F.U := fun C' hC' =>
    (Real.rpow_le_rpow_of_exponent_le h2K hC').trans hlarge
  have hk := le_rpow_of_large hk0 h.one_lt (hpow C₄ (by linarith only [hC, hC₂]))
  have hR : (1 : ℝ) ≤ D.F.U ^ (9 / 20 : ℝ) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg q.s.k)).trans hk
  have hU0 : 0 < D.F.U := one_pos.trans_le h.level.massLevel.level.one_le
  refine ⟨density C D T, measurable_density h hTm C,
    fun y x x' hx z => density_local h hk C y hx z, density_shift h C, htame, ?_⟩
  intro x₀ D'
  obtain ⟨hE, hlaw, hmass⟩ := env_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hdatum, hvolt⟩ := hsc n S D' (isThinSetting_point h x₀)
  have hnet := hE.isNetworkField
  have hsm := hE.isSpeedMass
  rw [hlaw] at hnet hsm
  rw [hmass] at hsm
  have hfar := hcd n S D h (hpow C (by linarith only [hC₂, hC₄0])) N T hT
  filter_upwards [hnet, hsm, hvolt, hT, hfar] with x h1 h2 h3 h4 h5 y hy z hz
  have hgood : ∀ w, IsNetwork (nets D T x w) ∧ elim (nets D T x w) = D.env.field x w := by
    intro w
    refine ⟨isNetwork_cellNet (h4 w) D.side hU0.le, ?_⟩
    have e : D.env.field x w = cellMapOf D.side ((√D.F.U)⁻¹ • D.F.net (x w)) := by
      unfold ThinData.env cellMapOf
      cases D.side <;> rfl
    rw [e]
    exact elim_cellNet (h4 w) D.side rfl hU0
  obtain ⟨g1, g2⟩ := hgeom n S D h (hpow C₂ (by linarith only [hC, hC₄0])) y
  obtain ⟨g3, g4⟩ := g2 x₀ hy
  exact cellE_volt_le_density h hR rfl h1 h2.area_le hdatum h3 g1 g3 g4 hgood
    (fun h' hh => h5 y h' hh) hz

end HDHC.ExtF.LocalEnergyNodes
