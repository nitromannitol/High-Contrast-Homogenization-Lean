module

public import HDHC.Proofs.CellFour.DescendantFlux
public import HDHC.Statements.CellFour.LayerFlux
public import HDHC.Statements.CellFour.DescendantFlux
public import HDHC.Proofs.CellFour.LayerSums
public import HDHC.Proofs.CellFour.LayerFlux.Level
import HDHC.Proofs.CellFour.LayerFlux.Cutoff
import HDHC.Defs.Network.Facts

/-!
# Proof of `LayerFlux.Stmt` from `DescendantFlux.Stmt`

For each `j` the test `v_j = u_j - u_{j-1}` satisfies `Frame` at the generation `b j` of its nodes,
with the cutoff `χ_j`. The two sums over `j` of powers of `h_j` and `r_j` are at most `1` by the
choice of `a`, `b`. The sums over one generation are `LayerSums.proof`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace HDHC

namespace CellC.LayerFlux

variable {d m : ℕ}

/-- The two ratios of the scales: `h_j / r_j ≤ 2^{-j}` and `2^j h_j^{1-γ} / r_j ≤ 2^{-j}`. -/
theorem scale_ratio (hd : 2 ≤ d) {γ : ℝ} {a₀ b : ℕ} (h : IsNodeScales d γ a₀ b) (j : ℕ) :
    mesh (b * j) / mesh (a₀ * j) ≤ (1 / 2) ^ j ∧
      2 ^ j * mesh (b * j) ^ (1 - γ) / mesh (a₀ * j) ≤ (1 / 2) ^ j := by
  have h3 : (2 : ℝ) * 3 ^ a₀ ≤ 3 ^ b := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h.separated
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  constructor
  · have e : mesh (b * j) / mesh (a₀ * j) = ((3 : ℝ) ^ a₀ / 3 ^ b) ^ j := by
      rw [mesh, mesh, inv_div_inv, pow_mul, pow_mul, div_pow]
    rw [e]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  · have hm : ∀ n : ℕ, mesh n = (3 : ℝ) ^ (-(n : ℝ)) := fun n => by
      rw [mesh, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have e : mesh (b * j) ^ (1 - γ) / mesh (a₀ * j) =
        (((3 : ℝ) ^ ((b : ℝ) * (1 - γ) - a₀))⁻¹) ^ j := by
      rw [hm, hm, ← Real.rpow_mul (by norm_num), ← Real.rpow_sub (by norm_num),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast (n := j),
        ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [mul_div_assoc, e, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    linarith [h.node]

theorem sum_half (N : ℕ) : ∑ j ∈ Finset.Icc 1 N, ((1 : ℝ) / 2) ^ j ≤ 1 := by
  have h : ∑ j ∈ Finset.Icc 1 N, ((1 : ℝ) / 2) ^ j = 1 - (1 / 2) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
  have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  linarith

/-- The test `u_{i+1} - u_i` at the generation of the nodes of depth `i + 1`. -/
theorem frame_layer {b N : ℕ} {β L M : ℝ}
    {Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet}
    {u : ℕ → Vec d → Volt m → Volt m} (hu : ∀ j ≤ N, IsSmoothMap (u j))
    (hU : IsLayeredTest (b := b) (N := N) β L M (fun p => voltAverage p.cube.toSet Z) u)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hβ : 0 ≤ β) {i : ℕ} (hi : i < N) {χ : Vec d → ℝ} {K : ℝ}
    (hχ : ContDiff ℝ ∞ χ)
    (hK : ∀ x, ‖iteratedFDeriv ℝ 1 χ x‖ + mesh (b * (i + 1)) * ‖iteratedFDeriv ℝ 2 χ x‖ ≤ K) :
    Frame Z (fun y c => u (i + 1) y c - u i y c) χ K M L (β * 2 ^ (i + 1)) (b * (i + 1)) := by
  have h1 := hU.isTest (i + 1) hi
  have h0 := hU.isTest i hi.le
  refine
    { smooth := (hu (i + 1) hi).sub (hu i hi.le)
      grad := ?_, lip := ?_, spatial := ?_, node := ?_
      cut := hχ, bound := hK, M_nonneg := hM, L_nonneg := hL
      q_nonneg := mul_nonneg hβ (by positivity) }
  · intro x hx
    obtain ⟨Φ₁, hΦ₁⟩ := h1.isGradient
    obtain ⟨Φ₀, hΦ₀⟩ := h0.isGradient
    refine ⟨fun c => Φ₁ x c - Φ₀ x c, fun c => ?_⟩
    change HasFDerivAt (fun c => Φ₁ x c - Φ₀ x c) _ c
    rw [map_sub]
    exact (hΦ₁ x hx c).hasFDerivAt.sub (hΦ₀ x hx c).hasFDerivAt
  · intro x hx c c'
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (h1.lipschitz x hx c c') (h0.lipschitz x hx c c')).trans_eq (by ring)
  · intro x hx y hy c
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans
      ((add_le_add (h1.spatial x hx y hy c) (h0.spatial x hx y hy c)).trans ?_)
    have he : 0 ≤ eucDist x y := Real.sqrt_nonneg _
    have hMc : 0 ≤ M + ‖c‖ := add_nonneg hM (norm_nonneg _)
    have h2 : β * 2 ^ i ≤ β * 2 ^ (i + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.le_succ i)) hβ
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 he) hMc
    linear_combination h3
  · intro l c
    let p : InnerNode d b N := ⟨⟨i, hi⟩, l⟩
    have hc : (C6.sub 0 (b * (i + 1)) l).center = p.point := by
      funext j
      simp [p, C6.sub, C6.base, InnerNode.point, InnerNode.depth]
    have hD : C6.sub 0 (b * (i + 1)) l = p.cube :=
      congrArg (fun x => (⟨x, mesh (b * (i + 1))⟩ : Cube d)) hc
    rw [hc, hD]
    exact hU.node p c

end CellC.LayerFlux

theorem LayerFlux.proof_of (hF : DescendantFlux.Stmt) : LayerFlux.Stmt := by
  intro d hd γ h0 h1 a₀ b hab
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hχ⟩ := CellC.LayerFlux.cutoff_bounds d
  obtain ⟨C, e, hC, he, hlev⟩ := CellC.LayerFlux.level hF LayerSums.proof d hd γ h0 h1
  refine ⟨max (C * (c₁ + c₂)) e, he.trans (le_max_right _ _), ?_⟩
  intro ρ H hρ hH a ha n N hn _ Λ hΛ m v M L β hv hM hL hβ Z g hZ u hu hU
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max (C * (c₁ + c₂)) e := ⟨_, rfl⟩
  rw [← hc]
  have hCc : C * (c₁ + c₂) ≤ c := hc ▸ le_max_left _ _
  have hec : e ≤ c := hc ▸ le_max_right _ _
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hM
  have hE : 0 ≤ energy (ρ • Λ) v := by
    rw [energy_smul]
    exact mul_nonneg hρ0.le ((Finset.sum_nonneg fun q _ =>
      CellC.LayerFlux.gradEnergy_onSub_nonneg a Z 0 q).trans
        (CellC.LayerFlux.sum_gradEnergy hΛ hZ 0))
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = energy (ρ • Λ) v := ⟨_, rfl⟩
  rw [← hEdef] at hE ⊢
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = L * E / ρ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = H ^ e * β * M * √E := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      |∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
        fluxDensity a.field (fun y b' => u j y b' - u (j - 1) y b') (layerCutoff a₀ j) Z x| ≤
      C * (c₁ + c₂) * (X + Y) * (1 / 2) ^ j := by
    intro j hj
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.1 hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    obtain ⟨hs, hD1, hD2⟩ := hχ a₀ (i + 1) hj1
    have hr := C6.mesh_pos (a₀ * (i + 1))
    have hh := C6.mesh_pos (b * (i + 1))
    have hab' : a₀ ≤ b := by
      have h2 : (3 : ℝ) ^ a₀ ≤ 3 ^ b := by
        refine le_trans (le_mul_of_one_le_left (by positivity) ?_) hab.separated
        have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
        linarith
      exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h2
    have hhr : mesh (b * (i + 1)) ≤ mesh (a₀ * (i + 1)) :=
      C6.mesh_le_mesh (Nat.mul_le_mul_right _ hab')
    have hK : ∀ x, ‖iteratedFDeriv ℝ 1 (layerCutoff a₀ (i + 1)) x‖ +
        mesh (b * (i + 1)) * ‖iteratedFDeriv ℝ 2 (layerCutoff (d := d) a₀ (i + 1)) x‖ ≤
        (c₁ + c₂) / mesh (a₀ * (i + 1)) := by
      intro x
      rw [add_div]
      refine add_le_add (hD1 x)
        ((mul_le_mul hhr (hD2 x) (norm_nonneg _) hr.le).trans_eq ?_)
      rw [pow_two, mul_div_assoc', mul_comm, mul_div_mul_right _ _ hr.ne']
    have hfr := CellC.LayerFlux.frame_layer hu hU hM0 hL hβ (show i < N by omega) hs hK
    refine (hlev ρ H hρ hH a ha n hn Λ hΛ m v M hv hM Z g hZ _ _ _ L _ _ hfr).trans ?_
    rw [← hEdef]
    obtain ⟨p1, p2⟩ := CellC.LayerFlux.scale_ratio hd hab (i + 1)
    have hC0 : 0 ≤ C := zero_le_one.trans hC
    have e1 : C * ((c₁ + c₂) / mesh (a₀ * (i + 1))) *
          (L * mesh (b * (i + 1)) * E / ρ +
            H ^ e * (β * 2 ^ (i + 1)) * mesh (b * (i + 1)) ^ (1 - γ) * M * √E) =
        C * (c₁ + c₂) * (X * (mesh (b * (i + 1)) / mesh (a₀ * (i + 1))) +
          Y * (2 ^ (i + 1) * mesh (b * (i + 1)) ^ (1 - γ) / mesh (a₀ * (i + 1)))) := by
      rw [hX, hY]; ring
    rw [e1, mul_assoc (C * (c₁ + c₂)), add_mul X]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left p1 hX0)
      (mul_le_mul_of_nonneg_left p2 hY0)) (mul_nonneg hC0 (add_nonneg hc₁ hc₂))
  have hC0 : 0 ≤ C * (c₁ + c₂) := mul_nonneg (zero_le_one.trans hC) (add_nonneg hc₁ hc₂)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (CellC.LayerFlux.sum_half N)
    (mul_nonneg hC0 (add_nonneg hX0 hY0))).trans ?_
  rw [mul_one]
  have hc0 : 0 ≤ c := hC0.trans hCc
  have hYc : Y ≤ H ^ c * β * M * √E := by
    rw [hY]
    have := Real.rpow_le_rpow_of_exponent_le hH hec
    gcongr
  have h2 := mul_le_mul hCc (add_le_add_right hYc X) (add_nonneg hX0 hY0) hc0
  refine h2.trans_eq ?_
  rw [hX]; ring

theorem LayerFlux.proof : LayerFlux.Stmt := LayerFlux.proof_of DescendantFlux.proof

end HDHC
