module

public import HDHC.Statements.Exterior.ThinScales
public import HDHC.Defs.Exterior.ThinBox
import HDHC.Proofs.Walk.Closing
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.WalkResolvent
import HDHC.Proofs.Closing.Walk

/-!
# The energies of the cells by the energy identity

For Proposition E41: for `u = R_t f` with a bounded datum the energies of any set of cells are at
most `‖f‖²_m / t`. This bounds the terms of `e_z` without the local energies, and it is all that is
needed if `U` is small.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.ExtF

variable {d n : ℕ}

/-- The energy identity: the cells of `s` have energy at most `B² Σ_{z ∈ T} Σ_{P_z} m / t`, if
the datum `f` is bounded by `B` and vanishes outside the cells of `T`. -/
theorem sum_ofReal_cellE_le (hd : 1 ≤ d) {U c κ₀ t : ℝ} {H : (Fin d → ℤ) → ℝ}
    {A : (Fin d → ℤ) → CellMap d n} {m : Contact d n → ℝ} (hA : IsNetworkField U c κ₀ A H)
    (ht : 0 < t) (hm : ∀ x, contactArea d n ≤ m x) {f : Contact d n → ℝ} {B : ℝ}
    (hf : ∀ x, |f x| ≤ B) (T : Finset (Fin d → ℤ)) (hT : ∀ x, f x ≠ 0 → x.1 ∈ T)
    (s : Finset (Fin d → ℤ)) :
    ∑ z ∈ s, ENNReal.ofReal (cellE A z ((fieldWalk κ₀ A m t).resolvent f)) ≤
      ENNReal.ofReal (t⁻¹ * B ^ 2 * ∑ z ∈ T, faceSum z m) := by
  set W := fieldWalk κ₀ A m t with hWd
  have hW : W.IsAdmissible := W3.isAdmissible_fieldWalk hd hA ht hm
  have hm0 : ∀ x, 0 < m x := fun x => (contactArea_pos d n).trans_le (hm x)
  set g : Contact d n → ℝ := fun x => m x * f x / t with hg
  set E : Finset (Contact d n) := T ×ˢ Finset.univ with hE
  have hgE : ∀ x, x ∉ E → g x = 0 := by
    intro x hx
    have h0 : f x = 0 := by
      by_contra h
      exact hx (Finset.mem_product.2 ⟨hT x h, Finset.mem_univ _⟩)
    rw [hg]; simp [h0]
  have hfin : g.support.Finite := E.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (hgE x h)
  have hw : (fun x => W.time * W.resolvent (fun y => g y / W.mass y) x) = W.resolvent f := by
    have h1 : (fun y => g y / W.mass y) = fun y => t⁻¹ * f y := by
      funext y
      change m y * f y / t / m y = t⁻¹ * f y
      have := (hm0 y).ne'
      field_simp
    have h2 : ∀ x, W.resolvent (fun y => t⁻¹ * f y) x = t⁻¹ * W.resolvent f x := by
      intro x
      unfold KilledWalk.resolvent KilledWalk.expect
      rw [← tsum_mul_left]
      exact tsum_congr fun l => by ring
    funext x
    rw [h1, h2]
    exact mul_inv_cancel_left₀ ht.ne' _
  have h := (AdjointSolution.proof _ _ W hW g hfin).2.2.2.2.2
  have hw' : ∀ x, W.time * W.resolvent (fun y => g y / W.mass y) x = W.resolvent f x :=
    fun x => congrFun hw x
  simp only [hw'] at h
  set u := W.resolvent f with hu
  have hub : ∀ x, |u x| ≤ B := fun x => WalkW2.abs_resolvent_le_of_bounded hW hf x
  have hsum : ∑' x, g x * u x ≤ t⁻¹ * B ^ 2 * ∑ z ∈ T, faceSum z m := by
    rw [tsum_eq_sum (s := E) fun x hx => by rw [hgE x hx, zero_mul]]
    have h1 : ∑ z ∈ T, faceSum z m = ∑ x ∈ E, m x := by
      rw [hE, Finset.sum_product]
      rfl
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h2 : f x * u x ≤ B ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, sq]
      exact mul_le_mul (hf x) (hub x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))
    have h3 : g x * u x = t⁻¹ * m x * (f x * u x) := by
      change m x * f x / t * u x = _
      rw [div_eq_inv_mul]; ring
    rw [h3, show t⁻¹ * B ^ 2 * m x = t⁻¹ * m x * B ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (inv_nonneg.2 ht.le) (hm0 x).le)
  have hnet : ∀ z, IsNetwork (A z) := fun z => (hA.regular z).isNetwork
  have hcell : ∀ z, W.net.cellEnergy z u = ENNReal.ofReal (cellE A z u) := fun z =>
    W3.cellEnergy_globalNet z (hnet z) u
  calc ∑ z ∈ s, ENNReal.ofReal (cellE A z u)
      = ∑ z ∈ s, W.net.cellEnergy z u := Finset.sum_congr rfl fun z _ => (hcell z).symm
    _ ≤ W.net.energySum u := ENNReal.sum_le_tsum _
    _ ≤ ENNReal.ofReal (∑' x, g x * u x) := h ▸ le_self_add
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

/-- The two terms of `e_z` with the datum. -/
theorem datumEnergy_le {t B : ℝ} (ht : 0 < t) {A : (Fin d → ℤ) → CellMap d n}
    {m u f : Contact d n → ℝ} {size : (Fin d → ℤ) → ℝ} {z : Fin d → ℤ} (hm : ∀ x, 0 ≤ m x)
    (hu : ∀ x, |u x| ≤ B) (hf : ∀ x, |f x| ≤ B) (hs0 : 0 ≤ size z) (hs : size z ≤ B) :
    datumEnergy t A m u f size z ≤
      cellE A z u + t⁻¹ * B ^ 2 * (1 + 2 * faceSum z m) := by
  have h1 : size z ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have h2 : faceSum z (fun x => m x * (u x ^ 2 + f x ^ 2)) ≤ 2 * B ^ 2 * faceSum z m := by
    unfold faceSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have h3 : u (z, p) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu _) 2
    have h4 : f (z, p) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _) 2
    rw [mul_comm (2 * B ^ 2)]
    exact mul_le_mul_of_nonneg_left (by linarith only [h3, h4]) (hm _)
  have ht0 : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  unfold datumEnergy
  have h5 := mul_le_mul_of_nonneg_left h1 ht0
  have h6 := mul_le_mul_of_nonneg_left h2 ht0
  linear_combination h5 + h6

variable {S : Type} [MeasurableSpace S]

/-- The facts on almost every sample that the estimates of the slabs use. -/
theorem ae_energy_bounds [StandardBorelSpace S] {q : ThinConst} {n : ℕ} (D : ThinData n S)
    (h : IsThinSetting q D) (ht : 0 < D.t) (hf : ∀ c : Contact 4 n, |D.datum c| ≤ D.datumBound)
    (hv : ∀ᵐ x ∂D.V.law, ∀ y, |D.volt x y| ≤ D.datumBound) :
    ∀ᵐ x ∂D.V.law,
      (∀ z, 0 ≤ faceSum z (D.m x)) ∧
      (∀ z h, WeightBound (fun z => D.V.weight (x z)) q.s.k z h →
        faceSum z (D.m x) ≤ q.s.c * h ^ q.s.c) ∧
      (∀ T s : Finset (Fin 4 → ℤ), (∀ c, D.datum c ≠ 0 → c.1 ∈ T) →
        ∑ z ∈ s, ENNReal.ofReal (cellE (D.env.field x) z (D.volt x)) ≤
          ENNReal.ofReal (4 * D.F.U ^ (4 * Exterior.tau) * ∑ z ∈ T, faceSum z (D.m x))) ∧
      ∀ k z, D.energy k x z ≤ cellE (D.env.field x) z (D.volt x) +
        4 * D.F.U ^ (4 * Exterior.tau) * (1 + 2 * faceSum z (D.m x)) := by
  have hm := h.level.massLevel
  have hU0 : 0 ≤ D.F.U := zero_le_one.trans hm.level.one_le
  have hE : D.env.IsEnvironment q.s D.K D.F.U ∧ D.env.law = D.V.law ∧ D.env.mass = D.m ∧
      D.env.weight = D.V.weight := by
    unfold ThinData.env
    cases D.side
    · exact ⟨hm.environment, rfl, rfl, rfl⟩
    · exact ⟨(EnvironmentTranspose.proof 4 n q.s S _ D.K D.F.U hm.environment).1, rfl, rfl, rfl⟩
  have h1 : ∀ᵐ x ∂D.V.law,
      IsNetworkField D.F.U q.s.c D.env.rateBound (D.env.field x) (D.env.weights x) ∧
        IsSpeedMass q.s.c q.s.k (D.env.field x) (D.env.weights x) (D.env.mass x) := by
    rw [← hE.2.1]
    filter_upwards [hE.1.isNetworkField, hE.1.isSpeedMass] with x h2 h3
    exact ⟨h2, h3⟩
  filter_upwards [h1, hv] with x hx hvx
  obtain ⟨hA, hM⟩ := hx
  have hmass : D.env.mass x = D.m x := by rw [hE.2.2.1]
  have hweight : D.env.weights x = fun z => D.V.weight (x z) := by
    funext z; rw [WalkEnv.weights, hE.2.2.2]
  have harea : ∀ c, contactArea 4 n ≤ D.m x c := hmass ▸ hM.area_le
  have hm0 : ∀ c, 0 ≤ D.m x c := fun c => (contactArea_pos 4 n).le.trans (harea c)
  have hfs : ∀ z, 0 ≤ faceSum z (D.m x) := fun z => Finset.sum_nonneg fun _ _ => hm0 _
  have hsq : D.t⁻¹ * D.datumBound ^ 2 = 4 * D.F.U ^ (4 * Exterior.tau) := by
    have h2 : (D.F.U ^ (2 * Exterior.tau)) ^ 2 = D.F.U ^ (4 * Exterior.tau) := by
      rw [← Real.rpow_mul_natCast hU0]; congr 1; push_cast; ring
    unfold ThinData.datumBound
    rw [mul_pow, mul_pow, h2, Real.sq_sqrt ht.le]
    field_simp
    ring
  refine ⟨hfs, fun z b hb => ?_, fun T s hT => ?_, fun k z => ?_⟩
  · rw [← hmass]
    exact hM.mass_le z b (hweight ▸ hb)
  · have h2 := sum_ofReal_cellE_le (by norm_num : 1 ≤ 4) hA ht hM.area_le hf T hT s
    have h3 : D.volt x = (fieldWalk D.env.rateBound (D.env.field x) (D.m x) D.t).resolvent
        D.datum := by
      rw [← hmass]; rfl
    rw [hsq, hmass] at h2
    rw [h3]
    exact h2
  · have hsize : 0 ≤ D.datumSize k z ∧ D.datumSize k z ≤ D.datumBound := by
      have h0 : 0 ≤ D.datumBound := by
        unfold ThinData.datumBound
        have := Real.rpow_nonneg hU0 (2 * Exterior.tau)
        positivity
      unfold ThinData.datumSize
      split_ifs
      · exact ⟨h0, le_rfl⟩
      · exact ⟨le_rfl, h0⟩
    refine (datumEnergy_le ht hm0 hvx hf hsize.1 hsize.2).trans_eq ?_
    rw [hsq]

end HDHC.ExtF

end
