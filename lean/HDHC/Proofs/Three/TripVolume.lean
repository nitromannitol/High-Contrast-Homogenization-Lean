module

public import HDHC.Statements.Three.TripVolume
public import HDHC.Proofs.Three.TripVolume.Cells
import HDHC.Proofs.Walk.AdjointObservation.Glue
import HDHC.Proofs.Walk.FluxVariance.Mass
import HDHC.Proofs.Walk.GlobalNetwork
import HDHC.Proofs.Walk.WalkTrips
import Mathlib.Data.Set.Card.Arithmetic

/-!
# `TripVolume.Stmt`: the number of cells near good trips

On good trips every cell of `D⁺` is within one ellipsoidal set of cells of the start of a trip. The
sum over the starts is the last clause of `WalkTrips.proof`.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace HDHC.H3

theorem tripExpect_mono {ι V : Type*} (W : KilledWalk ι V) (t₀ : ℝ) (x : V)
    {Φ Ψ : List (List (WalkStep ι V)) → ℝ≥0∞} (h : ∀ L, Φ L ≤ Ψ L) :
    W.tripExpect t₀ x Φ ≤ W.tripExpect t₀ x Ψ :=
  ENNReal.tsum_le_tsum fun _ =>
    mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun L => mul_le_mul' le_rfl (h L))

/-- The sum of `f` over terminals whose cells lie in a finite set. -/
theorem tsum_subtype_le_sum_cells {d n : ℕ} {P : Contact d n → Prop} {Z : Finset (Fin d → ℤ)}
    (hP : ∀ y, P y → y.1 ∈ Z) (f : Contact d n → ℝ≥0∞) :
    ∑' y : {y // P y}, f y ≤ ∑ z ∈ Z, ∑ a : FacePlace d n, f (z, a) := by
  classical
  rw [← Finset.sum_product' Z Finset.univ fun z a => f (z, a)]
  change ∑' y : ({y | P y} : Set (Contact d n)), f y ≤ _
  rw [tsum_subtype {y | P y} f]
  refine (ENNReal.tsum_le_tsum (g := fun y => if y ∈ Z ×ˢ Finset.univ then f y else 0)
    fun y => ?_).trans_eq ?_
  · by_cases hy : P y
    · have h : y ∈ Z ×ˢ (Finset.univ : Finset (FacePlace d n)) :=
        Finset.mem_product.2 ⟨hP y hy, Finset.mem_univ _⟩
      rw [ite_eq_left h]
      exact Set.indicator_le_self _ _ y
    · rw [Set.indicator_of_notMem (show y ∉ {y | P y} from hy)]
      exact zero_le
  · rw [tsum_eq_sum (s := Z ×ˢ Finset.univ) fun y hy => ite_eq_right hy]
    exact Finset.sum_congr rfl fun y hy => ite_eq_left hy

end HDHC.H3

namespace HDHC

open H3 in
/-- AC18b.2 and 3: the number of cells near good trips, and the sum over the starts. -/
theorem TripVolume.proof : TripVolume.Stmt := by
  intro d 𝔟 E₀ β e s c E M δ G ρ hd _ hE hβ hc hEE hM hδ hG
  obtain ⟨CL, hCL0, hCL⟩ := hE.two_levels e c 0 hβ.quarter_le hβ.le_half hc
  have hE0 : 0 ≤ E := (hE.nonneg _ _).trans hEE
  set c₀ : ℝ := 2 * (2 * ((ρ : ℝ) + 4 + d)) ^ d with hc₀
  set C : ℝ := max (c₀ + G * d) ((ρ : ℝ) + 4 + δ + G + CL + E + 5) with hC
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC0, fun n S _ _ V K hn hK F m κ₀ hm => ?_⟩
  intro r T t₀ near t ht _ Q hQ good N
  have hV := hm.cellEnv
  have hF := hm.level
  have hU : 1 ≤ F.U := hF.one_le
  obtain ⟨hr, hLpd, hLr⟩ := level_shape hd hE hβ hc hEE hn hK hV hF
  have hd1 : 1 ≤ d := by omega
  have hL1 := hasRadiusGE_one hd1 hLr
  have h2K : (2 : ℝ) ≤ 2 * K := by linarith
  have h2K1 : (1 : ℝ) ≤ 2 * K := by linarith
  have h2KU : 1 ≤ 2 * K * F.U := one_le_mul_of_one_le_of_one_le h2K1 hU
  have hTU : 2 * K * F.U ≤ T := by
    refine le_trans (le_of_eq (Real.rpow_one _).symm) ?_
    exact Real.rpow_le_rpow_of_exponent_le h2KU hM
  have hT1 : 1 ≤ T := h2KU.trans hTU
  have hUT : F.U ≤ T := le_trans (le_mul_of_one_le_left (by linarith) h2K1) hTU
  set τ : ℝ := T ^ δ with hτ
  have hτ1 : 1 ≤ τ := Real.one_le_rpow hT1 hδ.le
  have ht₀1 : 1 ≤ t₀ := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hr)
  have ht₀0 : 0 < t₀ := by linarith
  have htt : 1 ≤ t / t₀ := (one_le_div ht₀0).2 ht
  set nT : ℕ := tripNumber T δ t t₀ with hnT
  have hx : 1 ≤ τ * t / t₀ := by
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le hτ1 htt
  have hnT1 : 1 ≤ nT := Nat.le_floor (by rw [← hτ, Nat.cast_one]; linarith)
  have hnTle : (nT : ℝ) ≤ 2 * τ * (t / t₀) := by
    refine (Nat.floor_le (by rw [← hτ]; linarith)).trans ?_
    rw [← hτ, mul_assoc, ← mul_div_assoc τ]
    linarith
  set g : ℝ := (2 * K) ^ G with hg
  have hg1 : 1 ≤ g := Real.one_le_rpow h2K1 hG
  set lam : ℝ := 2 * τ + g + ρ + 1 with hlam
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hlam0 : 0 < lam := by positivity
  have hτg : 1 ≤ τ * g := one_le_mul_of_one_le_of_one_le hτ1 hg1
  have hlamle : lam ≤ ((ρ : ℝ) + 4) * (τ * g) := by
    have h1 : τ ≤ τ * g := le_mul_of_one_le_right (by linarith) hg1
    have h2 : g ≤ τ * g := le_mul_of_one_le_left (by linarith) hτ1
    have h3 := mul_le_mul_of_nonneg_left hτg (show (0 : ℝ) ≤ ρ + 1 by positivity)
    rw [hlam]
    linarith
  set L : Mat d := F.L β e E K with hL
  obtain ⟨hcen, hcard⟩ := ncard_centerCells_le hLpd hL1 hlam0
  -- the box and the ellipsoidal set around a visited cell
  set Qp : Set (Fin d → ℤ) := {w | ∃ z₂ ∈ cellsMeeting (ellipsoid 0 (g • L)),
    ∃ e' : Fin d → ℤ, (∀ i, |e' i| ≤ (ρ : ℤ)) ∧ w = z₂ + e'} with hQp
  have hsum : ∀ q ∈ Q, ∀ w ∈ Qp, q + w ∈ centerCells L lam := by
    rintro q hq w ⟨z₂, hz₂, e', he', rfl⟩
    have hq' : q ∈ cellsMeeting (ellipsoid 0 ((2 * τ) • L)) := by
      rw [← hQ]; exact Finset.mem_coe.2 hq
    rw [show q + (z₂ + e') = q + e' + z₂ by abel]
    exact add_mem_centerCells hd1 hLpd hLr (by positivity) (by positivity) hq' hz₂ he'
  have h0Q : (0 : Fin d → ℤ) ∈ Q := by
    rw [← Finset.mem_coe, hQ]
    exact zero_mem_cellsMeeting _
  have hQpfin : Qp.Finite := hcen.subset fun w hw => by simpa using hsum 0 h0Q w hw
  have hnear : ∀ (y : Contact d n) L', ∀ w ∈ near y L',
      ∃ z' ∈ WalkPath.visited Prod.fst y L'.flatten, w - z' ∈ Qp := by
    intro y L' w hw
    obtain ⟨v, hv, hmem⟩ := hw
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨z, ⟨z', hz', he'⟩, w₀, hw₀, heq⟩ := hmem
    refine ⟨z', hz', w - z, ?_, z - z', he', by abel⟩
    refine (mem_cellsMeeting_iff _ _).2 ⟨v, hv, w₀, hw₀, funext fun i => ?_⟩
    have h := congrFun heq i
    change (w i : ℝ) + v i = (z i : ℝ) + (((g • L) *ᵥ w₀) i) at h
    simp only [intVec, Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    linarith
  -- the number
  have hdet : L.det = r ^ d * F.A.det := by
    rw [hL, Level.L, Matrix.det_smul, Fintype.card_fin]
  have hdet0 : 0 < L.det := hLpd.det_pos
  have hH : F.visitVolume r t = L.det * (t / t₀) := by rw [hdet]; rfl
  have hcount : (nT : ℝ) * ((centerCells L lam).ncard : ℝ) ≤ N := by
    have h1 : lam + d ≤ ((ρ : ℝ) + 4 + d) * (τ * g) := by
      have h := mul_le_mul_of_nonneg_left hτg (Nat.cast_nonneg (α := ℝ) d)
      linarith
    have h2 : (2 * (lam + d)) ^ d ≤ (2 * ((ρ : ℝ) + 4 + d)) ^ d * (τ * g) ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 zero_le_two
    have h3 : (nT : ℝ) * ((centerCells L lam).ncard : ℝ) ≤
        (2 * τ * (t / t₀)) * ((2 * ((ρ : ℝ) + 4 + d)) ^ d * (τ * g) ^ d * L.det) :=
      mul_le_mul hnTle (hcard.trans (mul_le_mul_of_nonneg_right h2 hdet0.le)) (Nat.cast_nonneg _)
        (by positivity)
    refine h3.trans ?_
    have e1 : (2 * τ * (t / t₀)) * ((2 * ((ρ : ℝ) + 4 + d)) ^ d * (τ * g) ^ d * L.det) =
        (c₀ * g ^ d) * τ ^ (d + 1) * F.visitVolume r t := by
      rw [hH, hc₀]; ring
    have e2 : τ ^ (d + 1) = T ^ ((d + 1) * δ) := by
      rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]
      push_cast
      rfl
    have e3 : g ^ d = (2 * K) ^ (G * d) := by
      rw [hg, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have hH0 : 0 ≤ F.visitVolume r t := by
      rw [hH]; exact mul_nonneg hdet0.le (by linarith)
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (by linarith) _)) hH0
    rw [e3]
    refine (mul_le_mul_of_nonneg_right (W8.le_two_mul_rpow_self hc₀0 hK.le)
      (Real.rpow_nonneg (by linarith) _)).trans ?_
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le h2K1 (le_max_left _ _)
  refine ⟨fun y L' hgood => ?_, fun side => ?_⟩
  · have hsub : near y L' ⊆ ⋃ i ∈ Finset.range nT,
        (fun w => (WalkPath.tripStart y L' i).1 + w) '' centerCells L lam := by
      intro w hw
      obtain ⟨z', hz', hzw⟩ := hnear y L' w hw
      obtain ⟨i, hi, hq⟩ := visited_of_isGoodTrips h0Q hnT1 hgood hz'
      refine Set.mem_biUnion (Finset.mem_range.2 hi)
        ⟨_, hsum _ hq _ hzw, show _ = w by abel_nf⟩
    have hfin : (⋃ i ∈ Finset.range nT,
        (fun w => (WalkPath.tripStart y L' i).1 + w) '' centerCells L lam).Finite :=
      (Finset.range nT).finite_toSet.biUnion fun i _ => hcen.image _
    refine ⟨hfin.subset hsub, le_trans ?_ hcount⟩
    have h1 : (near y L').ncard ≤ nT * (centerCells L lam).ncard := by
      refine (Set.ncard_le_ncard hsub hfin).trans
        ((Finset.set_ncard_biUnion_le _ _).trans ?_)
      refine (Finset.sum_le_sum fun i _ => Set.ncard_image_le hcen).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact_mod_cast h1
  · obtain ⟨hEs, hlaw, hmass⟩ := isEnvironment_side hm.environment side
    rw [← hlaw]
    filter_upwards [hEs.isNetworkField, hEs.isSpeedMass] with x hfield hspeed
    intro z h hh
    set W := (F.sideEnv V m κ₀ side).walk t x with hW
    have hmx : (F.sideEnv V m κ₀ side).mass x = m x := by rw [hmass]
    rw [hmx] at hspeed
    have hm0 : ∀ y, 0 ≤ m x y := fun y =>
      (AdjointObservation.contactArea_pos d n).le.trans (hspeed.area_le y)
    have hadm : W.IsAdmissible := by
      rw [hW, WalkEnv.walk, hmx]
      exact AdjointObservation.isAdmissible_fieldWalk GlobalNetwork.proof hd1 hfield
        (lt_of_lt_of_le one_pos (ht₀1.trans ht)) hspeed.area_le
    have hWm : W.mass = m x := hmx
    have htr := (WalkTrips.proof (Fin d → ℤ) (Contact d n) (Fin d → ℤ) W hadm t₀ ht₀1 ht).2.2.2
      Prod.fst Q nT h0Q hnT1
    have h3 := htr.2.2 hQpfin.toFinset z
    rw [hWm] at h3
    have hle : ∀ y : Contact d n,
        W.tripExpect t₀ y ({L' | good y L' ∧ z ∈ near y L'}.indicator 1) ≤
          W.tripExpect t₀ y ({L' | WalkPath.IsGoodTrips Prod.fst nT Q y L' ∧
            ∃ z' ∈ WalkPath.visited Prod.fst y L'.flatten, z - z' ∈ hQpfin.toFinset}.indicator
              1) := fun y => by
      refine tripExpect_mono _ _ _ fun L' =>
        Set.indicator_le_indicator_of_subset (fun L'' hL'' => ?_) (fun _ => zero_le) L'
      obtain ⟨z', hz', hzz⟩ := hnear y L'' z hL''.2
      exact ⟨hL''.1, z', hz', hQpfin.mem_toFinset.2 hzz⟩
    refine (ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (hle y)).trans (h3.trans ?_)
    -- the masses of the cells of the starts
    have hfar : ∀ w ∈ centerCells L lam, z - w ∈ latticeBall z ((2 * K * T) ^ C) := by
      intro w hw
      refine (LongRecord.mem_latticeBall (Real.rpow_nonneg
        (mul_nonneg (by linarith) (by linarith)) _)).2 fun i => ?_
      have e : |(((z - w) i : ℤ) : ℝ) - (z i : ℝ)| = |(w i : ℝ)| := by
        rw [Pi.sub_apply, Int.cast_sub, sub_sub_cancel_left, abs_neg]
      rw [e]
      refine (abs_le_of_mem_centerCells hlam0.le hw i).trans ?_
      have hop : opNorm L ≤ (2 * K) ^ (CL + E) * F.U ^ (β + 1 / 2) :=
        (hCL β E hβ hEE n S V K hn hK hV F F hF rfl).2.2.2.2.2
      set P : ℝ := 2 * K * T with hP
      have h2KP : 2 * K ≤ P := le_mul_of_one_le_right (by linarith) hT1
      have hTP : T ≤ P := le_mul_of_one_le_left (by linarith) h2K1
      have hP1 : 1 ≤ P := h2K1.trans h2KP
      have hP0 : 0 < P := by linarith
      have h2 : (2 * K) ^ (G + (CL + E)) ≤ P ^ (G + (CL + E)) :=
        Real.rpow_le_rpow (by linarith) h2KP (by positivity)
      have h4 : F.U ^ (β + 1 / 2) ≤ P ^ (5 : ℝ) :=
        (Real.rpow_le_rpow (by linarith) (hUT.trans hTP) (by linarith [hβ.half_lt])).trans
          (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [hβ.le_four]))
      have h5 : (ρ : ℝ) + 4 ≤ P ^ ((ρ : ℝ) + 4) :=
        (W8.le_two_mul_rpow_self (by positivity) hK.le).trans
          (Real.rpow_le_rpow (by linarith) h2KP (by positivity))
      have h6 : τ ≤ P ^ δ := Real.rpow_le_rpow (by linarith) hTP hδ.le
      have h7 : lam * opNorm L ≤
          (((ρ : ℝ) + 4) * (τ * g)) * ((2 * K) ^ (CL + E) * F.U ^ (β + 1 / 2)) :=
        mul_le_mul hlamle hop (opNorm_nonneg _) (by positivity)
      have e2 : (((ρ : ℝ) + 4) * (τ * g)) * ((2 * K) ^ (CL + E) * F.U ^ (β + 1 / 2)) =
          ((ρ : ℝ) + 4) * τ * (2 * K) ^ (G + (CL + E)) * F.U ^ (β + 1 / 2) := by
        rw [Real.rpow_add (by linarith : (0 : ℝ) < 2 * K) G, hg]; ring
      refine h7.trans (e2.le.trans ?_)
      have h8 : ((ρ : ℝ) + 4) * τ * (2 * K) ^ (G + (CL + E)) * F.U ^ (β + 1 / 2) ≤
          P ^ ((ρ : ℝ) + 4) * P ^ δ * P ^ (G + (CL + E)) * P ^ (5 : ℝ) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul h5 h6 (by positivity) (by positivity)) h2
          (Real.rpow_nonneg (by linarith) _) (by positivity)) h4
          (Real.rpow_nonneg (by linarith) _) (by positivity)
      refine h8.trans ?_
      rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, ← Real.rpow_add hP0]
      refine Real.rpow_le_rpow_of_exponent_le hP1 (le_trans ?_ (le_max_right _ _))
      linarith
    have hh0 : 0 ≤ h := by
      refine le_trans (Finset.sum_nonneg fun a _ => hm0 (z, a)) (hh z ?_)
      refine (LongRecord.mem_latticeBall (Real.rpow_nonneg
        (mul_nonneg (by linarith) (by linarith)) _)).2 fun i => ?_
      rw [sub_self, abs_zero]
      exact Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _
    set Z : Finset (Fin d → ℤ) := hcen.toFinset.image fun w => z - w with hZ
    have hstarts : ∑' y : {y : Contact d n // ∃ a ∈ Q, ∃ b ∈ hQpfin.toFinset, y.1 = z - a - b},
        ENNReal.ofReal (m x y) ≤
          ENNReal.ofReal (((centerCells L lam).ncard : ℝ) * h) := by
      refine (tsum_subtype_le_sum_cells (Z := Z) (fun y hy => ?_)
        fun y => ENNReal.ofReal (m x y)).trans ?_
      · obtain ⟨a, ha, b, hb, e⟩ := hy
        refine Finset.mem_image.2
          ⟨a + b, hcen.mem_toFinset.2 (hsum a ha b (hQpfin.mem_toFinset.1 hb)), ?_⟩
        rw [e, sub_add_eq_sub_sub]
      have h1 : ∀ z' ∈ Z, ∑ a : FacePlace d n, ENNReal.ofReal (m x (z', a)) ≤
          ENNReal.ofReal h := fun z' hz' => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz'
        rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hm0 _]
        exact ENNReal.ofReal_le_ofReal (hh _ (hfar w (hcen.mem_toFinset.1 hw)))
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, Set.ncard_eq_toFinset_card _ hcen]
      exact mul_le_mul' (Nat.cast_le.2 Finset.card_image_le) le_rfl
    refine (mul_le_mul' le_rfl hstarts).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcount hh0)

end HDHC
