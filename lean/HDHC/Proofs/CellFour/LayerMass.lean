module

public import HDHC.Proofs.CellFour.LayerMass.Cube
public import HDHC.Proofs.CellFour.LayerMass.Trace
public import HDHC.Statements.CellFour.LayerMass

/-!
# (3.15): the forward extension near the boundary

The cell is cut into the grid of cubes of side `t`. Only the cubes along the boundary meet the
layer. On each of them the distance to the mean is controlled by the trace Poincaré inequality, and
the mean by the trace of the solution on one face in the boundary of the cell. That trace is bounded
by the Robin mean inequality and the energy identity.
-/

@[expose] public section

open MeasureTheory Set Matrix

namespace HDHC

namespace CellC.LayerMass

variable {d : ℕ}

theorem integral_box_eq (f : Vec d → ℝ) :
    ∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet, f x =
      ∫ x in (unitCell (0 : Fin d → ℤ)).toSet, f x := by
  rw [Cube.toBox_toSet]

/-- A forward extension is a weak solution inside the cell. -/
theorem weak_of_forward {X : Type*} [Fintype X] {𝒦 : ContactSystem d X} {a : CoeffField d}
    {f : X → ℝ} {u : H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet} {g : Vec d → ℝ}
    (hu : IsForwardExtension (unitCell 0).toBox 𝒦 a f u g)
    (w : H10Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) :
    ∫ x in (unitCell (0 : Fin d → ℤ)).toBox.toSet,
      vecDot (matVecMul (a x) (u.grad x)) (w.grad x) = 0 := by
  have h := hu.weak w.toH1Function _ ((TraceZero.proof d _ cell_nondegenerate).1 w)
  simp only [zero_mul, integral_zero, mul_zero, Finset.sum_const_zero] at h
  rw [← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [vecDot]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem integrable_energy (a : CoeffSpace d)
    (u : H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) :
    IntegrableOn (fun x => vecDot (u.grad x) (matVecMul (a.field x) (u.grad x)))
      (unitCell (0 : Fin d → ℤ)).toSet := by
  have ha := RobinMean.ellipticOn_unitCell a (0 : Fin d → ℤ)
  have hg : MemLp u.grad 2 (volume.restrict (unitCell (0 : Fin d → ℤ)).toBox.toSet) :=
    memLp_pi_iff.2 u.gradMemL2
  rw [← Cube.toBox_toSet]
  exact integrable_vecDot hg (ha.memLp_flux hg).1

theorem ae_energy_nonneg (a : CoeffSpace d) {S : Set (Vec d)}
    (hS : S ⊆ (unitCell (0 : Fin d → ℤ)).toSet) (p : Vec d → Vec d) :
    ∀ᵐ x ∂volume.restrict S, 0 ≤ vecDot (p x) (matVecMul (a.field x) (p x)) := by
  obtain ⟨-, lam, Lam, hell⟩ := RobinMean.ellipticOn_unitCell a (0 : Fin d → ℤ)
  rw [Cube.toBox_toSet] at hell
  refine (hell.filter_mono (ae_mono (Measure.restrict_mono hS le_rfl))).mono fun x hx => ?_
  exact (mul_nonneg hx.1.le (vecNormSq_nonneg _)).trans (hx.2.2.1 (p x))

end CellC.LayerMass

open CellC.LayerMass

theorem LayerMass.proof : LayerMass.Stmt := by
  intro d hd γ h0 h1
  obtain ⟨c₁, hc₁, hC⟩ := cube_bound hd h0 h1
  obtain ⟨c₂, hc₂, hT⟩ := trace_bound hd h0 h1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨4 * d + 2 * c₁ + 8 * c₂, by linarith, ?_⟩
  intro ρ H hρ hH a hBd n hn Λ hΛ m v M hv hM Z g hZ k
  set t := mesh k with ht
  have htpos : 0 < t := mesh_pos k
  have ht1 : t ≤ 1 := by
    rw [ht]; unfold mesh; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcomp : ∀ i, areaMean (fun x => v x i) = 0 := fun i => by
    rw [areaMean_component, hv]; rfl
  have htr := fun i => hT ρ H hρ hH a hBd n hn Λ hΛ _ (hcomp i) (Z i) (g i) (hZ i)
  set E : Fin m → ℝ := fun i => energy (ρ • Λ) (fun x => v x i) with hE
  have hsum : energy (ρ • Λ) v = ∑ i, E i := energy_eq_sum_components _ _
  have hD0 : ∀ i (S : Set (Vec d)), S ⊆ (unitCell (0 : Fin d → ℤ)).toSet →
      0 ≤ ∫ x in S, vecDot ((Z i).grad x) (matVecMul (a.field x) ((Z i).grad x)) :=
    fun i S hS => integral_nonneg_of_ae (ae_energy_nonneg a hS _)
  have hE0 : ∀ i, 0 ≤ E i := fun i => by
    refine le_trans (mul_nonneg (by linarith) ?_) (htr i).2
    refine hD0 i _ ?_
    rw [Cube.toBox_toSet]
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hEM : ∑ i, E i ≤ M ^ 2 := hsum ▸ (Real.sqrt_le_iff.1 hM).2
  -- one component on the layer
  have hi : ∀ i, ∫ x in boundaryLayer d t, (Z i).toFun x ^ 2 ≤
      (c₁ + 4 * c₂) * H * t * E i := by
    intro i
    have hsq : IntegrableOn (fun x => (Z i).toFun x ^ 2) (unitCell (0 : Fin d → ℤ)).toSet := by
      rw [← Cube.toBox_toSet]; exact (Z i).memL2.integrable_sq
    have hface : ∀ j : Fin d → ℕ, ∃ p : Fin d × Bool,
        j ∈ bdry d k → j ∈ BoxPoincare.slabIdx (fun _ => 3 ^ k) p.1 p.2 := fun j => by
      by_cases hj : j ∈ bdry d k
      · obtain ⟨p, hp⟩ := exists_face hj
        exact ⟨p, fun _ => hp⟩
      · exact ⟨(⟨0, by omega⟩, false), fun h => absurd h hj⟩
    choose F hF using hface
    set De : (Fin d → ℕ) → ℝ := fun j => ∫ x in (cube k j).toSet,
      vecDot ((Z i).grad x) (matVecMul (a.field x) ((Z i).grad x)) with hDe
    set G : (Fin d → ℕ) → ℝ := fun j =>
      ∫ x, g i x ^ 2 ∂BoxPoincare.boxFace (cube k j).toBox (F j).1 (F j).2 with hG
    have h1' : ∀ j ∈ bdry d k, ∫ x in (cube k j).toSet, (Z i).toFun x ^ 2 ≤
        c₁ * ρ * H * t ^ (2 - γ) * De j + 4 * t * G j := fun j hj =>
      hC ρ H hρ hH a hBd (Z i) (g i) (hZ i).trace (weak_of_forward (hZ i)) k j
        (Finset.mem_filter.1 hj).1 _ _ (hF j hj)
    set D := ∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
      vecDot ((Z i).grad x) (matVecMul (a.field x) ((Z i).grad x)) with hD
    have h2 : ∑ j ∈ bdry d k, De j ≤ D := by
      rw [hD, integral_cell (k := k) (integrable_energy a (Z i))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j hj _ => hD0 i _ (cube_subset hj)
    have h3 : ∑ j ∈ bdry d k, G j ≤
        ∫ x, g i x ^ 2 ∂(unitCell (0 : Fin d → ℤ)).toBox.surface :=
      sum_face_le F hF (fun _ => sq_nonneg _) (hZ i).trace.memL2.integrable_sq
    have h4 : ρ * D ≤ E i := by
      have h := (htr i).2
      rwa [integral_box_eq (fun x =>
        vecDot ((Z i).grad x) (matVecMul (a.field x) ((Z i).grad x)))] at h
    have h5 : t ^ (2 - γ) ≤ t := by
      have h := Real.rpow_le_rpow_of_exponent_ge htpos ht1 (show (1 : ℝ) ≤ 2 - γ by linarith)
      rwa [Real.rpow_one] at h
    have hDnn : 0 ≤ D := hD0 i _ subset_rfl
    have hc10 : 0 ≤ c₁ := by linarith
    calc ∫ x in boundaryLayer d t, (Z i).toFun x ^ 2
        ≤ ∑ j ∈ bdry d k, ∫ x in (cube k j).toSet, (Z i).toFun x ^ 2 :=
          integral_layer_le hsq fun _ => sq_nonneg _
      _ ≤ ∑ j ∈ bdry d k, (c₁ * ρ * H * t ^ (2 - γ) * De j + 4 * t * G j) :=
          Finset.sum_le_sum h1'
      _ = c₁ * ρ * H * t ^ (2 - γ) * ∑ j ∈ bdry d k, De j + 4 * t * ∑ j ∈ bdry d k, G j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ c₁ * ρ * H * t ^ (2 - γ) * D + 4 * t * (c₂ * H * E i) := by
          have h6 : 0 ≤ c₁ * ρ * H * t ^ (2 - γ) := by
            have := Real.rpow_nonneg htpos.le (2 - γ)
            have : 0 ≤ ρ := by linarith
            have : 0 ≤ H := by linarith
            positivity
          exact add_le_add (mul_le_mul_of_nonneg_left h2 h6)
            (mul_le_mul_of_nonneg_left (h3.trans (htr i).1) (by positivity))
      _ = c₁ * H * t ^ (2 - γ) * (ρ * D) + 4 * t * (c₂ * H * E i) := by ring
      _ ≤ c₁ * H * t * E i + 4 * t * (c₂ * H * E i) := by
          have hH0 : 0 ≤ H := by linarith
          have h7 : c₁ * H * t ^ (2 - γ) ≤ c₁ * H * t :=
            mul_le_mul_of_nonneg_left h5 (mul_nonneg hc10 hH0)
          exact add_le_add (mul_le_mul h7 h4 (mul_nonneg (by linarith) hDnn)
            (mul_nonneg (mul_nonneg hc10 hH0) htpos.le)) le_rfl
      _ = (c₁ + 4 * c₂) * H * t * E i := by ring
  -- the layer
  have hfin : volume (boundaryLayer d t) ≠ ⊤ :=
    measure_ne_top_of_subset (layer_subset t)
      (by rw [← Cube.toBox_toSet]; exact (unitCell (0 : Fin d → ℤ)).toBox.volume_ne_top)
  have hsqL : ∀ i, IntegrableOn (fun x => (Z i).toFun x ^ 2) (boundaryLayer d t) := fun i => by
    have h : IntegrableOn (fun x => (Z i).toFun x ^ 2) (unitCell (0 : Fin d → ℤ)).toSet := by
      rw [← Cube.toBox_toSet]; exact (Z i).memL2.integrable_sq
    exact h.mono_set (layer_subset t)
  have hc : IntegrableOn (fun _ => 2 * M ^ 2) (boundaryLayer d t) := integrableOn_const hfin
  have hs : IntegrableOn (fun x => 2 * ∑ i, (Z i).toFun x ^ 2) (boundaryLayer d t) :=
    (integrable_finsetSum _ fun i _ => hsqL i).const_mul 2
  have hpt : ∫ x in boundaryLayer d t, (M + ‖valueOf Z x‖) ^ 2 ≤
      ∫ x in boundaryLayer d t, (2 * M ^ 2 + 2 * ∑ i, (Z i).toFun x ^ 2) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hc.add hs) (Filter.Eventually.of_forall fun x => ?_)
    have e : ‖valueOf Z x‖ ^ 2 = ∑ i, (Z i).toFun x ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    simp only [← e]
    nlinarith [sq_nonneg (M - ‖valueOf Z x‖)]
  have hvol : ∫ x in boundaryLayer d t, (2 * M ^ 2 + 2 * ∑ i, (Z i).toFun x ^ 2) =
      2 * M ^ 2 * (∫ _ in boundaryLayer d t, (1 : ℝ)) +
        2 * ∑ i, ∫ x in boundaryLayer d t, (Z i).toFun x ^ 2 := by
    have e : ∫ _ in boundaryLayer d t, 2 * M ^ 2 =
        2 * M ^ 2 * ∫ _ in boundaryLayer d t, (1 : ℝ) := by
      rw [← integral_const_mul]; simp only [mul_one]
    rw [integral_add hc hs, e, integral_const_mul, integral_finsetSum _ fun i _ => hsqL i]
  have hV := volume_layer_le (d := d) (by omega) k
  rw [← ht] at hV
  have hc40 : 0 ≤ c₁ + 4 * c₂ := by linarith
  have hH0 : 0 ≤ H := by linarith
  have h8 : ∑ i, ∫ x in boundaryLayer d t, (Z i).toFun x ^ 2 ≤
      (c₁ + 4 * c₂) * H * t * M ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hEM (mul_nonneg (mul_nonneg hc40 hH0) htpos.le)
  have h9 : 2 * M ^ 2 * (∫ _ in boundaryLayer d t, (1 : ℝ)) ≤ 2 * M ^ 2 * (2 * d * t) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  have hH2 : (1 : ℝ) ≤ H ^ 2 := one_le_pow₀ hH
  have hHH : H ≤ H ^ 2 := le_self_pow₀ hH two_ne_zero
  have htM : 0 ≤ t * M ^ 2 := mul_nonneg htpos.le (sq_nonneg _)
  have h10 : (d : ℝ) * (t * M ^ 2) ≤ d * H ^ 2 * (t * M ^ 2) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hH2) htM
  have h11 : (c₁ + 4 * c₂) * H * (t * M ^ 2) ≤ (c₁ + 4 * c₂) * H ^ 2 * (t * M ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHH hc40) htM
  refine hpt.trans (hvol.le.trans ?_)
  linear_combination h9 + 2 * h8 + 4 * h10 + 2 * h11

end HDHC
