module

public import HDHC.Proofs.CellFour.LayerMass
public import HDHC.Statements.CellFour.LayerSums

/-!
# (3.16): sums over the descendants in a layer

The descendants of one side are cubes of a grid, so their integrals add. The two sums are then
Hölder identities for the powers of the side, the Cauchy-Schwarz inequality, and (3.15).
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace HDHC

namespace CellC.LayerSums

variable {d : ℕ}

/-- The integrals over distinct cubes of one side inside `W` add to at most the integral over
`W`. -/
theorem sum_cubes_le {k : ℕ} {f : Vec d → ℝ}
    (hf : IntegrableOn f (unitCell (0 : Fin d → ℤ)).toSet)
    (h0 : ∀ᵐ x ∂volume.restrict (unitCell (0 : Fin d → ℤ)).toSet, 0 ≤ f x)
    {S : Finset (Fin d → ℕ)} (hS : S ⊆ CellC.LayerMass.grid d k) {W : Set (Vec d)}
    (hW : MeasurableSet W) (hWQ : W ⊆ (unitCell (0 : Fin d → ℤ)).toSet)
    (hsub : ∀ j ∈ S, (CellC.LayerMass.cube k j).toSet ⊆ W) :
    ∑ j ∈ S, ∫ x in (CellC.LayerMass.cube k j).toSet, f x ≤ ∫ x in W, f x := by
  have e1 : ∫ x in W, f x = ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, W.indicator f x := by
    rw [setIntegral_indicator hW, inter_eq_self_of_subset_right hWQ]
  rw [e1, CellC.LayerMass.integral_cell (k := k) (hf.indicator hW)]
  have e2 : ∑ j ∈ S, ∫ x in (CellC.LayerMass.cube k j).toSet, f x =
      ∑ j ∈ S, ∫ x in (CellC.LayerMass.cube k j).toSet, W.indicator f x :=
    Finset.sum_congr rfl fun j hj => setIntegral_congr_fun
      (by rw [← Cube.toBox_toSet]; exact (CellC.LayerMass.cube k j).toBox.measurableSet_toSet)
      fun x hx => (indicator_of_mem (hsub j hj hx) f).symm
  rw [e2]
  refine Finset.sum_le_sum_of_subset_of_nonneg hS fun j hj _ => ?_
  refine integral_nonneg_of_ae ?_
  refine (h0.filter_mono (ae_mono (Measure.restrict_mono
    (CellC.LayerMass.cube_subset hj) le_rfl))).mono fun x hx => ?_
  exact indicator_apply_nonneg fun _ => hx

/-- The square of a mean is at most the mean of the square. -/
theorem sq_average_le (Q : Cube d) (hQ : 0 < Q.side) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict Q.toSet)) :
    Q.side ^ d * volumeAverage Q.toSet f ^ 2 ≤ ∫ x in Q.toSet, f x ^ 2 := by
  have hvol : volume.real Q.toSet = Q.side ^ d := BoxPoincare.volume_real_cube hQ
  set m := volumeAverage Q.toSet f with hm
  have hs : 0 < Q.side ^ d := pow_pos hQ d
  have hint : ∫ x in Q.toSet, f x = Q.side ^ d * m := by
    rw [hm, volumeAverage, ← measureReal_def, hvol, mul_inv_cancel_left₀ hs.ne']
  have i1 : IntegrableOn (fun x => f x ^ 2) Q.toSet := hf.integrable_sq
  have i2 : IntegrableOn (fun x => 2 * m * f x) Q.toSet :=
    (hf.integrable one_le_two).const_mul _
  have hc : IntegrableOn (fun _ => m ^ 2) Q.toSet := integrable_const _
  have h : 0 ≤ ∫ x in Q.toSet, (f x - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have e : ∫ x in Q.toSet, (f x - m) ^ 2 =
      (∫ x in Q.toSet, f x ^ 2) - Q.side ^ d * m ^ 2 := by
    have e0 : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - 2 * m * f x) + m ^ 2 := by
      funext x; ring
    have i3 : IntegrableOn (fun x => f x ^ 2 - 2 * m * f x) Q.toSet := i1.sub i2
    rw [e0, integral_add i3 hc, integral_sub i1 i2, integral_const_mul, hint,
      setIntegral_const, smul_eq_mul, hvol]
    ring
  linarith

/-- The powers of the side in `s^{d-1} m_D`. -/
theorem side_identities (hd : 1 ≤ d) {s γ E : ℝ} (hs : 0 < s) (hE : 0 ≤ E) :
    s ^ (d - 1) * (s ^ (1 - (d + γ) / 2) * √E) = s ^ (-(γ / 2)) * (√E * √(s ^ d)) ∧
      s ^ (d - 1) * (s ^ (1 - (d + γ) / 2) * √E) ^ 2 = s ^ (1 - γ) * E := by
  have h1 : s ^ (d - 1) = s ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one]
  have h2 : √(s ^ d) = s ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    ring_nf
  constructor
  · have e : s ^ ((d : ℝ) - 1) * s ^ (1 - (d + γ) / 2) =
        s ^ (-(γ / 2)) * s ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      ring_nf
    rw [h1, h2]
    linear_combination √E * e
  · have e : s ^ ((d : ℝ) - 1) * (s ^ (1 - (d + γ) / 2) * s ^ (1 - (d + γ) / 2)) =
        s ^ (1 - γ) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      ring_nf
    rw [h1, mul_pow, Real.sq_sqrt hE]
    linear_combination E * e

end CellC.LayerSums

open CellC.LayerMass CellC.LayerSums

theorem LayerSums.proof_of (hL : LayerMass.Stmt) : LayerSums.Stmt := by
  intro d hd γ h0 h1
  obtain ⟨c, hc, hL⟩ := hL d hd γ h0 h1
  obtain ⟨c₂, -, hT⟩ := trace_bound hd h0 h1
  refine ⟨2 * c, by linarith, ?_⟩
  intro ρ H hρ hH a hBd n hn Λ hΛ m v M hv hM Z g hZ j k 𝒟 h𝒟
  set s := mesh k with hsdef
  set t := mesh j with htdef
  have hs : 0 < s := mesh_pos k
  have ht : 0 < t := mesh_pos j
  have hmass := hL ρ H hρ hH a hBd n hn Λ hΛ m v M hv hM Z g hZ j
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  set Q := (unitCell (0 : Fin d → ℤ)).toSet with hQ
  have hQbox : (unitCell (0 : Fin d → ℤ)).toBox.toSet = Q := Cube.toBox_toSet _
  set e : Fin m → Vec d → ℝ := fun i x =>
    vecDot ((Z i).grad x) (matVecMul (a.field x) ((Z i).grad x)) with he
  set q : Vec d → ℝ := fun x => ∑ i, e i x with hq
  have hei : ∀ i, IntegrableOn (e i) Q := fun i => integrable_energy a (Z i)
  have hqi : IntegrableOn q Q := integrable_finsetSum _ fun i _ => hei i
  have hq0 : ∀ᵐ x ∂volume.restrict Q, 0 ≤ q x := by
    have h : ∀ᵐ x ∂volume.restrict Q, ∀ i, 0 ≤ e i x :=
      ae_all_iff.2 fun i => ae_energy_nonneg a subset_rfl _
    exact h.mono fun x hx => Finset.sum_nonneg fun i _ => hx i
  -- the total energy
  set E := energy (ρ • Λ) v with hEdef
  have hsum : E = ∑ i, energy (ρ • Λ) (fun x => v x i) := energy_eq_sum_components _ _
  have hEq : ρ * ∫ x in Q, q x ≤ E := by
    rw [hsum, hq, integral_finsetSum _ fun i _ => hei i, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcomp : areaMean (fun x => v x i) = 0 := by rw [areaMean_component, hv]; rfl
    have h := (hT ρ H hρ hH a hBd n hn Λ hΛ _ hcomp (Z i) (g i) (hZ i)).2
    rwa [integral_box_eq (fun x =>
      vecDot ((Z i).grad x) (matVecMul (a.field x) ((Z i).grad x)))] at h
  have hρ0 : 0 ≤ ρ := by linarith
  have hE0 : 0 ≤ E := le_trans (mul_nonneg hρ0 (integral_nonneg_of_ae hq0)) hEq
  -- the cubes of the family
  classical
  set S := (grid d k).filter (fun i => cube k i ∈ 𝒟) with hSdef
  have hSg : S ⊆ grid d k := Finset.filter_subset _ _
  have h𝒟S : 𝒟 = S.image (cube k) := by
    ext D
    simp only [Finset.mem_image, hSdef, Finset.mem_filter]
    constructor
    · intro hD
      obtain ⟨i, hi, rfl⟩ := desc_of_side (h𝒟 D hD).1 (h𝒟 D hD).2.1
      exact ⟨i, ⟨hi, hD⟩, rfl⟩
    · rintro ⟨i, ⟨-, hi⟩, rfl⟩
      exact hi
  have hinj : Set.InjOn (cube (d := d) k) S := by
    intro i _ i' _ h
    funext p
    have hc := congrFun (congrArg Cube.center h) p
    simp only [cube, BoxPoincare.gridCube] at hc
    have h2 : mesh k * ((i p : ℝ) + 1 / 2) = mesh k * ((i' p : ℝ) + 1 / 2) := by linarith
    have h3 := mul_left_cancel₀ (mesh_pos k).ne' h2
    exact_mod_cast (add_right_cancel h3)
  have hsubS : ∀ i ∈ S, (cube k i).toSet ⊆ boundaryLayer d t := fun i hi =>
    (h𝒟 _ (Finset.mem_filter.1 hi).2).2.2
  set ED : (Fin d → ℕ) → ℝ := fun i => ρ * ∫ x in (cube k i).toSet, q x with hED
  have hED0 : ∀ i ∈ S, 0 ≤ ED i := fun i hi => mul_nonneg hρ0 (integral_nonneg_of_ae
    (hq0.filter_mono (ae_mono (Measure.restrict_mono (cube_subset (hSg hi)) le_rfl))))
  have hEDsum : ∑ i ∈ S, ED i ≤ E := by
    rw [hED, ← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ0) hEq
    exact sum_cubes_le hqi hq0 hSg
      (by rw [hQ, ← Cube.toBox_toSet]; exact (unitCell 0).toBox.measurableSet_toSet)
      subset_rfl fun i hi => cube_subset (hSg hi)
  have hsize : ∀ i, cubeSize γ ρ (cube k i) a.field Z = s ^ (1 - (d + γ) / 2) * √(ED i) :=
    fun i => rfl
  have hside : ∀ i : Fin d → ℕ, (cube k i).side = s := fun i => rfl
  rw [h𝒟S, Finset.sum_image hinj, Finset.sum_image hinj]
  simp only [hsize, hside]
  constructor
  swap
  · calc ∑ i ∈ S, s ^ (d - 1) * (s ^ (1 - (d + γ) / 2) * √(ED i)) ^ 2
        = ∑ i ∈ S, s ^ (1 - γ) * ED i := Finset.sum_congr rfl fun i hi =>
          (side_identities (by omega) hs (hED0 i hi)).2
      _ = s ^ (1 - γ) * ∑ i ∈ S, ED i := by rw [Finset.mul_sum]
      _ ≤ s ^ (1 - γ) * E := mul_le_mul_of_nonneg_left hEDsum (Real.rpow_nonneg hs.le _)
  -- the first sum
  set Zd : (Fin d → ℕ) → ℝ := fun i => ‖voltAverage (cube k i).toSet Z‖ with hZd
  set h : (Fin d → ℕ) → ℝ := fun i => s ^ d * (M + Zd i) ^ 2 with hh
  have hh0 : ∀ i, 0 ≤ h i := fun i => mul_nonneg (pow_nonneg hs.le _) (sq_nonneg _)
  set F : Vec d → ℝ := fun x => (M + ‖valueOf Z x‖) ^ 2 with hF
  have hZQ : ∀ p, MemLp (Z p).toFun 2 (volume.restrict Q) := fun p =>
    (Z p).memL2.mono_measure (by rw [hQbox])
  have hmem : MemLp (valueOf Z) 2 (volume.restrict Q) := memLp_piLp_iff.2 hZQ
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ, ← hQbox]
        exact (unitCell (0 : Fin d → ℤ)).toBox.volume_ne_top.lt_top⟩
  have hFi : IntegrableOn F Q := ((memLp_const M).add hmem.norm).integrable_sq
  have hhF : ∀ i ∈ S, h i ≤ 2 * ∫ x in (cube k i).toSet, F x := by
    intro i hi
    have hsub : (cube k i).toSet ⊆ Q := cube_subset (hSg hi)
    have hZm : ∀ p, MemLp (Z p).toFun 2 (volume.restrict (cube k i).toSet) := fun p =>
      (hZQ p).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hvol : volume.real (cube k i).toSet = s ^ d :=
      BoxPoincare.volume_real_cube (Q := cube k i) hs
    have : IsFiniteMeasure (volume.restrict (cube k i).toSet) :=
      BoxPoincare.isFiniteMeasure_restrict_cube _
    have hsqi : ∀ p, IntegrableOn (fun x => (Z p).toFun x ^ 2) (cube k i).toSet :=
      fun p => (hZm p).integrable_sq
    have hZ2 : s ^ d * Zd i ^ 2 ≤ ∫ x in (cube k i).toSet, ∑ p, (Z p).toFun x ^ 2 := by
      rw [hZd, integral_finsetSum _ fun p _ => hsqi p]
      simp only [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_average_le (cube k i) hs (hZm p)
    have hc : IntegrableOn (fun _ => M ^ 2) (cube k i).toSet := integrable_const _
    have hs2 : IntegrableOn (fun x => ∑ p, (Z p).toFun x ^ 2) (cube k i).toSet :=
      integrable_finsetSum _ fun p _ => hsqi p
    have hlow : s ^ d * M ^ 2 + ∫ x in (cube k i).toSet, ∑ p, (Z p).toFun x ^ 2 ≤
        ∫ x in (cube k i).toSet, F x := by
      have e1 : s ^ d * M ^ 2 = ∫ _ in (cube k i).toSet, M ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, hvol]
      rw [e1, ← integral_add hc hs2]
      refine integral_mono (hc.add hs2) (hFi.mono_set hsub) fun x => ?_
      have e2 : ‖valueOf Z x‖ ^ 2 = ∑ p, (Z p).toFun x ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun p _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
      simp only [hF, ← e2]
      nlinarith [mul_nonneg hM0 (norm_nonneg (valueOf Z x))]
    have h3 : h i ≤ 2 * (s ^ d * M ^ 2) + 2 * (s ^ d * Zd i ^ 2) := by
      have h4 : (M + Zd i) ^ 2 ≤ 2 * M ^ 2 + 2 * Zd i ^ 2 := by
        nlinarith [sq_nonneg (M - Zd i)]
      refine (mul_le_mul_of_nonneg_left h4 (pow_nonneg hs.le d)).trans (le_of_eq ?_)
      ring
    linarith
  have hhsum : ∑ i ∈ S, h i ≤ 2 * (c * H ^ 2 * t * M ^ 2) := by
    refine (Finset.sum_le_sum hhF).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hmass) (by norm_num)
    refine sum_cubes_le hFi (Filter.Eventually.of_forall fun _ => sq_nonneg _) hSg
      (measurableSet_layer t) (layer_subset t) hsubS
  have hterm : ∀ i ∈ S, s ^ (d - 1) * (s ^ (1 - (d + γ) / 2) * √(ED i)) * (M + Zd i) =
      s ^ (-(γ / 2)) * (√(ED i) * √(h i)) := by
    intro i hi
    have e : √(h i) = √(s ^ d) * (M + Zd i) := by
      rw [hh]
      dsimp only
      rw [Real.sqrt_mul (pow_nonneg hs.le d), Real.sqrt_sq (add_nonneg hM0 (norm_nonneg _))]
    rw [(side_identities (d := d) (γ := γ) (by omega) hs (hED0 i hi)).1, e]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcs : ∑ i ∈ S, √(ED i) * √(h i) ≤ √(∑ i ∈ S, ED i) * √(∑ i ∈ S, h i) := by
    have h5 := Real.sum_mul_le_sqrt_mul_sqrt S (fun i => √(ED i)) (fun i => √(h i))
    refine h5.trans (le_of_eq ?_)
    congr 2
    · exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hED0 i hi)
    · exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hh0 i)
  have hH0 : 0 ≤ H := by linarith
  have hroot : √(∑ i ∈ S, h i) ≤ 2 * c * H * √t * M := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hhsum.trans ?_
    have h6 : 2 * c ≤ (2 * c) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
    have h7 : 0 ≤ H ^ 2 * t * M ^ 2 := by positivity
    have h8 := mul_le_mul_of_nonneg_right (le_trans (by linarith : 2 * c ≤ 2 * c) h6) h7
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le]
    linear_combination h8
  calc s ^ (-(γ / 2)) * ∑ i ∈ S, √(ED i) * √(h i)
      ≤ s ^ (-(γ / 2)) * (√E * (2 * c * H * √t * M)) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (Real.rpow_nonneg hs.le _)
        exact mul_le_mul (Real.sqrt_le_sqrt hEDsum) hroot (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = 2 * c * H * s ^ (-(γ / 2)) * √t * M * √E := by ring

theorem LayerSums.proof : LayerSums.Stmt := LayerSums.proof_of LayerMass.proof

end HDHC
