module

public import HDHC.Statements.CellFour.DescendantFlux
public import HDHC.Statements.CellFour.LayerSums
public import HDHC.Proofs.CellFour.LayerFlux.Frame
public import HDHC.Proofs.CellFour.LayerFlux.Arith
import HDHC.Defs.Network.Facts
import HDHC.Proofs.Cell.RobinMean

/-!
# The current of one test against one cutoff

For `LayerFlux.Stmt`: the generation of the nodes, the step from one generation to the next, and the
sum.
-/

@[expose] public section

open MeasureTheory Matrix Filter Topology
open scoped ContDiff

namespace HDHC.CellC.LayerFlux

variable {d m : ℕ}

/-- (3.12) for one field `a`, with the constant `c`. -/
def FluxBound (γ ρ H c : ℝ) (a : CoeffSpace d) : Prop :=
  ∀ D : Cube d, IsTriadicDescendant (unitCell 0) D →
    ∀ (m : ℕ) (u : Fin m → H1Function D.toBox.toSet), (∀ i, IsWeakSolution a.field (u i)) →
      ∀ (W : Volt m → Volt m) (Φ : Volt m → ℝ) (χ : Vec d → ℝ) (L B C₁ K : ℝ), 0 ≤ L → 0 ≤ B →
        0 ≤ C₁ → ContDiff ℝ (⊤ : ℕ∞) W → (∀ b, HasGradientAt Φ (W b) b) →
        (∀ b b', ‖W b - W b'‖ ≤ L * ‖b - b'‖) →
        (∀ b, ‖W b‖ ≤ B + C₁ * ‖b - voltAverage D.toSet u‖) → ContDiff ℝ (⊤ : ℕ∞) χ →
        (∀ x ∈ D.toBox.closedSet,
          ‖iteratedFDeriv ℝ 1 χ x‖ + D.side * ‖iteratedFDeriv ℝ 2 χ x‖ ≤ K) →
          |∫ x in D.toSet, fluxDensity a.field (fun _ => W) χ u x| ≤
            c * K * (D.side * L * gradEnergy D.toSet a.field u +
              H ^ c * D.side ^ (d - 1) * cubeSize γ ρ D a.field u *
                (B + C₁ * cubeSize γ ρ D a.field u))

/-- The properties of the solution: the equation on the cubes, the energies and (3.16). -/
structure Sums (γ ρ H cS : ℝ) (a : CoeffSpace d)
    (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) (M E : ℝ) : Prop where
  weak : ∀ (l : ℕ) (c : Fin d → Fin (3 ^ l)) (i : Fin m), IsWeakSolution a.field (onSub Z l c i)
  energy : ∀ l : ℕ, ∑ c : Fin d → Fin (3 ^ l),
    gradEnergy (C6.sub 0 l c).toSet a.field (onSub Z l c) ≤ E / ρ
  nonneg : 0 ≤ E
  sqrt_le : √E ≤ M
  first : ∀ l : ℕ, ∑ c : Fin d → Fin (3 ^ l), mesh l ^ (d - 1) *
      cubeSize γ ρ (C6.sub 0 l c) a.field Z * (M + ‖voltAverage (C6.sub 0 l c).toSet Z‖) ≤
    cS * H * mesh l ^ (-(γ / 2)) * M * √E
  second : ∀ l : ℕ, ∑ c : Fin d → Fin (3 ^ l), mesh l ^ (d - 1) *
      cubeSize γ ρ (C6.sub 0 l c) a.field Z ^ 2 ≤ mesh l ^ (1 - γ) * E

variable {γ ρ H cS cD : ℝ} {a : CoeffSpace d}
  {Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet} {M L q K E : ℝ}
  {W : Vec d → Volt m → Volt m} {χ : Vec d → ℝ} {k : ℕ}

theorem cubeSize_nonneg (γ ρ : ℝ) (a : CoeffField d)
    (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) (l : ℕ)
    (c : Fin d → Fin (3 ^ l)) : 0 ≤ cubeSize γ ρ (C6.sub 0 l c) a Z :=
  mul_nonneg (Real.rpow_nonneg (C6.mesh_pos l).le _) (Real.sqrt_nonneg _)

theorem gradEnergy_onSub_nonneg (a : CoeffSpace d)
    (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) (l : ℕ)
    (c : Fin d → Fin (3 ^ l)) : 0 ≤ gradEnergy (C6.sub 0 l c).toSet a.field (onSub Z l c) := by
  obtain ⟨-, lam, Lam, hb⟩ := RobinMean.ellipticOn_unitCell a 0
  refine integral_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset (sub_subset l c) hb).mono
    fun x hx => Finset.sum_nonneg fun i _ => ?_)
  exact le_trans (mul_nonneg hx.1.le (vecNormSq_nonneg _)) (hx.2.2.1 _)

/-- (3.12) on a cube of a generation below that of the nodes. -/
theorem flux_cube (hF : Frame Z W χ K M L q k) (hS : Sums γ ρ H cS a Z M E)
    (hD : FluxBound γ ρ H cD a) {l : ℕ} (hl : k ≤ l) (c : Fin d → Fin (3 ^ l))
    (V : Volt m → Volt m) (Φ : Volt m → ℝ) {L' B C₁ : ℝ} (hL' : 0 ≤ L') (hB : 0 ≤ B)
    (hC₁ : 0 ≤ C₁) (hVs : ContDiff ℝ ∞ V) (hVg : ∀ b, HasGradientAt Φ (V b) b)
    (hVl : ∀ b b', ‖V b - V b'‖ ≤ L' * ‖b - b'‖)
    (hVb : ∀ b, ‖V b‖ ≤ B + C₁ * ‖b - voltAverage (C6.sub 0 l c).toSet Z‖) :
    |∫ x in (C6.sub 0 l c).toSet, fluxDensity a.field (fun _ => V) χ Z x| ≤
      cD * K * (mesh l * L' * gradEnergy (C6.sub 0 l c).toSet a.field (onSub Z l c) +
        H ^ cD * mesh l ^ (d - 1) * cubeSize γ ρ (C6.sub 0 l c) a.field Z *
          (B + C₁ * cubeSize γ ρ (C6.sub 0 l c) a.field Z)) :=
  hD (C6.sub 0 l c) (C6.descendant_sub 0 l c) m (onSub Z l c) (fun i => hS.weak l c i) V Φ χ L' B
    C₁ K hL' hB hC₁ hVs hVg hVl hVb hF.cut fun x _ =>
      le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (show (C6.sub (0 : Fin d → ℤ) l c).side ≤ mesh k from C6.mesh_le_mesh hl)
        (norm_nonneg _)) _) (hF.bound x)

/-- The generation of the nodes. -/
theorem frozen_first (hF : Frame Z W χ K M L q k) (hS : Sums γ ρ H cS a Z M E)
    (hD : FluxBound γ ρ H cD a) (h0 : 0 ≤ γ) (h1 : γ < 1) (hρ : 0 < ρ) (hH : 1 ≤ H)
    (hcS : 1 ≤ cS) (hcD : 0 ≤ cD) :
    |frozen a.field χ Z W k| ≤ cD * (cS + 2) * K *
      (L * mesh k * E / ρ + H ^ cD * H * q * mesh k ^ (1 - γ) * M * √E) := by
  have hs := C6.mesh_pos k
  have hH0 : (0 : ℝ) < H := zero_lt_one.trans_le hH
  have hq := hF.q_nonneg
  have hM := hF.M_nonneg
  have hL := hF.L_nonneg
  have hK := hF.K_nonneg
  have hE := hS.nonneg
  have hbound : ∀ c : Fin d → Fin (3 ^ k),
      |∫ x in (C6.sub 0 k c).toSet,
        fluxDensity a.field (fun _ => W (C6.sub 0 k c).center) χ Z x| ≤
      cD * K * ((2 * L * mesh k) * gradEnergy (C6.sub 0 k c).toSet a.field (onSub Z k c) +
        H ^ cD * q * (mesh k * (mesh k ^ (d - 1) *
            cubeSize γ ρ (C6.sub 0 k c) a.field Z *
              (M + ‖voltAverage (C6.sub 0 k c).toSet Z‖)) +
          mesh k ^ (d - 1) * cubeSize γ ρ (C6.sub 0 k c) a.field Z ^ 2)) := by
    intro c
    obtain ⟨Φ, hΦ⟩ := hF.grad _ (center_cell k c)
    refine (flux_cube hF hS hD le_rfl c _ Φ (L' := 2 * L) (B := q * mesh k * M) (C₁ := q)
      (by positivity) (by positivity) hq (hF.smooth_at _) hΦ (hF.lip _ (center_cell k c))
      (fun b => (hF.node c b).trans_eq (by ring))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcD hK)
    have hcs := cubeSize_nonneg γ ρ a.field Z k c
    have h2 : 0 ≤ H ^ cD * mesh k ^ (d - 1) * cubeSize γ ρ (C6.sub 0 k c) a.field Z * q *
        mesh k * ‖voltAverage (C6.sub 0 k c).toSet Z‖ := by positivity
    linear_combination h2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun c _ => hbound c).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum,
    show ∀ X : ℝ, cD * (cS + 2) * K * X = cD * K * ((cS + 2) * X) from fun X => by ring]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcD hK)
  have hP := Real.rpow_nonneg hs.le (1 - γ)
  refine first_bound hL hs.le hE hρ.le (Real.rpow_nonneg hH0.le _) hH0.le hq hP hM
    (Real.sqrt_nonneg _) hcS (hS.energy k) ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (hS.first k) hs.le).trans ?_
    have hc0 : 0 ≤ cS := zero_le_one.trans hcS
    have h := mul_le_mul_of_nonneg_left (first_pow h0 h1 k)
      (show 0 ≤ cS * H * M * √E by positivity)
    linear_combination h
  · have hEM : E ≤ M * √E := le_of_eq_of_le (Real.mul_self_sqrt hE).symm
      (mul_le_mul_of_nonneg_right hS.sqrt_le (Real.sqrt_nonneg _))
    refine (hS.second k).trans ((mul_le_mul_of_nonneg_left hEM hP).trans ?_)
    have h' : 0 ≤ mesh k ^ (1 - γ) * M * √E := by positivity
    have h := mul_le_mul_of_nonneg_right hH h'
    linear_combination h

/-- The difference of two generations is a sum over the smaller cubes. -/
theorem frozen_sub [NeZero d] (hF : Frame Z W χ K M L q k) (l : ℕ) :
    frozen a.field χ Z W (l + 1) - frozen a.field χ Z W l =
      ∑ c : Fin d → Fin (3 ^ (l + 1)), ∫ x in (C6.sub 0 (l + 1) c).toSet,
        fluxDensity a.field (fun _ b => W (C6.sub 0 (l + 1) c).center b -
          W (C6.sub 0 l (parent l c)).center b) χ Z x := by
  have hell : IsEllipticOn (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field :=
    RobinMean.ellipticOn_unitCell a 0
  have hint : ∀ (c : Fin d → Fin (3 ^ (l + 1))), ∀ y ∈ closedCell d,
      IntegrableOn (fluxDensity a.field (fun _ => W y) χ Z) (C6.sub 0 (l + 1) c).toSet :=
    fun c y hy => (hF.integrable_fixed hell hy).mono_set (sub_subset _ c)
  have e : frozen a.field χ Z W l = ∑ c : Fin d → Fin (3 ^ (l + 1)),
      ∫ x in (C6.sub 0 (l + 1) c).toSet,
        fluxDensity a.field (fun _ => W (C6.sub 0 l (parent l c)).center) χ Z x := by
    rw [frozen, ← Finset.sum_fiberwise Finset.univ (parent l)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sum_children l p ((hF.integrable_fixed hell (center_cell l p)).mono_set (sub_subset l p))]
    exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2]
  rw [e, frozen, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_sub (hint c _ (center_cell _ c)) (hint c _ (center_cell l _))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact (fluxDensity_sub a.field (fun _ => W (C6.sub 0 (l + 1) c).center)
    (fun _ => W (C6.sub 0 l (parent l c)).center) χ Z x).symm

/-- The difference of the frozen tests on a smaller cube. -/
theorem flux_diff (hF : Frame Z W χ K M L q k) (hS : Sums γ ρ H cS a Z M E)
    (hD : FluxBound γ ρ H cD a) {l : ℕ} (hl : k ≤ l)
    (c : Fin d → Fin (3 ^ (l + 1))) :
    |∫ x in (C6.sub 0 (l + 1) c).toSet,
        fluxDensity a.field (fun _ b => W (C6.sub 0 (l + 1) c).center b -
          W (C6.sub 0 l (parent l c)).center b) χ Z x| ≤
      cD * K * ((4 * L * mesh (l + 1)) *
          gradEnergy (C6.sub 0 (l + 1) c).toSet a.field (onSub Z (l + 1) c) +
        H ^ cD * (6 * √d * q * mesh (l + 1)) * (mesh (l + 1) ^ (d - 1) *
            cubeSize γ ρ (C6.sub 0 (l + 1) c) a.field Z *
              (M + ‖voltAverage (C6.sub 0 (l + 1) c).toSet Z‖) +
          mesh (l + 1) ^ (d - 1) * cubeSize γ ρ (C6.sub 0 (l + 1) c) a.field Z ^ 2)) := by
  have hq := hF.q_nonneg
  have hM := hF.M_nonneg
  have hL := hF.L_nonneg
  have hs := C6.mesh_pos (l + 1)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 6 * √d * q * mesh (l + 1) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  rw [← hC₁]
  have hy := center_cell (l + 1) c
  have hz := center_cell l (parent l c)
  obtain ⟨Φ₁, hΦ₁⟩ := hF.grad _ hy
  obtain ⟨Φ₂, hΦ₂⟩ := hF.grad _ hz
  have hdist : eucDist (C6.sub (0 : Fin d → ℤ) (l + 1) c).center
      (C6.sub (0 : Fin d → ℤ) l (parent l c)).center ≤ √d * (3 * mesh (l + 1)) := by
    have h := eucDist_center_le (D := C6.sub 0 l (parent l c)) (C6.mesh_pos l).le
      (subset_parent l c (center_mem _ c))
    rw [C6.sub_side] at h
    rwa [C6.mesh_succ, mul_div_cancel₀ _ (three_ne_zero' ℝ)]
  have hVb : ∀ b, ‖W (C6.sub 0 (l + 1) c).center b - W (C6.sub 0 l (parent l c)).center b‖ ≤
      C₁ * (M + ‖voltAverage (C6.sub 0 (l + 1) c).toSet Z‖) +
        C₁ * ‖b - voltAverage (C6.sub 0 (l + 1) c).toSet Z‖ := by
    intro b
    refine (hF.spatial _ hy _ hz b).trans ?_
    have h1 : ‖b‖ ≤ ‖voltAverage (C6.sub 0 (l + 1) c).toSet Z‖ +
        ‖b - voltAverage (C6.sub 0 (l + 1) c).toSet Z‖ := norm_le_norm_add_norm_sub' _ _
    have h2 := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2 * q by positivity)
    refine (mul_le_mul h2 (add_le_add_right h1 M) (by positivity) (by positivity)).trans_eq ?_
    rw [hC₁]; ring
  have hVg : ∀ b, HasGradientAt (fun b => Φ₁ b - Φ₂ b)
      (W (C6.sub 0 (l + 1) c).center b - W (C6.sub 0 l (parent l c)).center b) b := by
    intro b
    change HasFDerivAt (fun b => Φ₁ b - Φ₂ b) _ b
    rw [map_sub]
    exact (hΦ₁ b).hasFDerivAt.sub (hΦ₂ b).hasFDerivAt
  have hVl : ∀ b b', ‖(W (C6.sub 0 (l + 1) c).center b - W (C6.sub 0 l (parent l c)).center b) -
      (W (C6.sub 0 (l + 1) c).center b' - W (C6.sub 0 l (parent l c)).center b')‖ ≤
      4 * L * ‖b - b'‖ := by
    intro b b'
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (hF.lip _ hy b b') (hF.lip _ hz b b')).trans_eq (by ring)
  refine (flux_cube hF hS hD (l := l + 1) (by omega) c _ _ (L' := 4 * L)
    (B := C₁ * (M + ‖voltAverage (C6.sub 0 (l + 1) c).toSet Z‖)) (C₁ := C₁) (by positivity)
    (by positivity) hC₁0 ((hF.smooth_at _).sub (hF.smooth_at _)) hVg hVl hVb).trans_eq (by ring)

/-- From one generation to the next. -/
theorem frozen_step [NeZero d] (hF : Frame Z W χ K M L q k) (hS : Sums γ ρ H cS a Z M E)
    (hD : FluxBound γ ρ H cD a) (h0 : 0 ≤ γ) (h1 : γ < 1) (hρ : 0 < ρ) (hH : 1 ≤ H)
    (hcS : 1 ≤ cS) (hcD : 0 ≤ cD) {A : ℝ} (hA4 : 4 ≤ A) (hA6 : 6 * √d * (cS + 1) ≤ A) (i : ℕ) :
    |frozen a.field χ Z W (k + i + 1) - frozen a.field χ Z W (k + i)| ≤
      cD * K * (A * (L * mesh k * E / ρ + H ^ cD * H * q * mesh k ^ (1 - γ) * M * √E) *
        (3 / 5) ^ (i + 1)) := by
  have hH0 : (0 : ℝ) < H := zero_lt_one.trans_le hH
  have hq := hF.q_nonneg
  have hM := hF.M_nonneg
  have hL := hF.L_nonneg
  have hK := hF.K_nonneg
  have hE := hS.nonneg
  have hs := C6.mesh_pos (k + i + 1)
  have hh := C6.mesh_pos k
  rw [frozen_sub hF]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun c _ => flux_diff hF hS hD (Nat.le_add_right k i) c).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hcD hK)
  have hHc := Real.rpow_nonneg hH0.le cD
  have hQ := Real.rpow_nonneg hs.le (1 - γ / 2)
  have hEM : E ≤ M * √E := le_of_eq_of_le (Real.mul_self_sqrt hE).symm
    (mul_le_mul_of_nonneg_right hS.sqrt_le (Real.sqrt_nonneg _))
  obtain ⟨p1, p2⟩ := step_pow h0 h1 (k + i + 1)
  obtain ⟨g1, g2⟩ := step_geometric h0 h1 k i
  have h := step_bound (G := ∑ c : Fin d → Fin (3 ^ (k + i + 1)),
      gradEnergy (C6.sub 0 (k + i + 1) c).toSet a.field (onSub Z (k + i + 1) c))
    (S1 := ∑ c : Fin d → Fin (3 ^ (k + i + 1)), mesh (k + i + 1) ^ (d - 1) *
      cubeSize γ ρ (C6.sub 0 (k + i + 1) c) a.field Z *
        (M + ‖voltAverage (C6.sub 0 (k + i + 1) c).toSet Z‖))
    (S2 := ∑ c : Fin d → Fin (3 ^ (k + i + 1)), mesh (k + i + 1) ^ (d - 1) *
      cubeSize γ ρ (C6.sub 0 (k + i + 1) c) a.field Z ^ 2)
    (s := mesh (k + i + 1)) (Q := mesh (k + i + 1) ^ (1 - γ / 2)) (t := (3 / 5) ^ (i + 1))
    (h := mesh k) (P := mesh k ^ (1 - γ)) (rd := √d) (A := A) (cS := cS) (H := H) (E := E)
    (M := M) (rE := √E) (L := L) (ρ := ρ) (Hc := H ^ cD) (q := q) hL hh.le hE hρ.le hHc hH0.le hq
    (Real.rpow_nonneg hh.le _) hM (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity) hs.le
    hcS hA4 hA6 (hS.energy _) ?_ ?_ g1 g2
  · exact le_of_eq_of_le (by ring) h
  · refine (mul_le_mul_of_nonneg_left (hS.first _) hs.le).trans_eq ?_
    rw [← p1]; ring
  · refine (mul_le_mul_of_nonneg_left ((hS.second _).trans
      (mul_le_mul_of_nonneg_left hEM (Real.rpow_nonneg hs.le (1 - γ)))) hs.le).trans ?_
    have hrE : 0 ≤ M * √E := by positivity
    have h3 := mul_le_mul_of_nonneg_right p2 hrE
    have h4 := mul_le_mul_of_nonneg_right hH (mul_nonneg hQ hrE)
    linear_combination h3 + h4

/-- The sum over the generations. -/
theorem flux_frame [NeZero d] (hF : Frame Z W χ K M L q k) (hS : Sums γ ρ H cS a Z M E)
    (hD : FluxBound γ ρ H cD a) (h0 : 0 ≤ γ) (h1 : γ < 1) (hρ : 0 < ρ) (hH : 1 ≤ H)
    (hcS : 1 ≤ cS) (hcD : 0 ≤ cD) {A : ℝ} (hA4 : 4 ≤ A) (hA6 : 6 * √d * (cS + 1) ≤ A) :
    |∫ x in (unitCell (0 : Fin d → ℤ)).toSet, fluxDensity a.field W χ Z x| ≤
      (cD * (cS + 2) + 3 / 2 * (cD * A)) * K *
        (L * mesh k * E / ρ + H ^ cD * H * q * mesh k ^ (1 - γ) * M * √E) := by
  have hell : IsEllipticOn (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field :=
    RobinMean.ellipticOn_unitCell a 0
  have hH0 : (0 : ℝ) < H := zero_lt_one.trans_le hH
  have hq := hF.q_nonneg
  have hM := hF.M_nonneg
  have hL := hF.L_nonneg
  have hK := hF.K_nonneg
  have hE := hS.nonneg
  have hh := C6.mesh_pos k
  have hfirst := frozen_first hF hS hD h0 h1 hρ hH hcS hcD
  have hstep := frozen_step hF hS hD h0 h1 hρ hH hcS hcD hA4 hA6
  obtain ⟨B, hclose⟩ := hF.close hell
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = L * mesh k * E / ρ +
      H ^ cD * H * q * mesh k ^ (1 - γ) * M * √E := ⟨_, rfl⟩
  rw [← hX] at hfirst hstep ⊢
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hfinal : ∀ N : ℕ, |∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
      fluxDensity a.field W χ Z x| ≤
      (cD * (cS + 2) + 3 / 2 * (cD * A)) * K * X + mesh (k + N) * B := by
    intro N
    obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = frozen a.field χ Z W := ⟨_, rfl⟩
    rw [← hT] at hfirst hstep
    have htel : |T (k + N) - T k| ≤ cD * K * (A * X) * (3 / 2) := by
      have e : T (k + N) - T k = ∑ i ∈ Finset.range N, (T (k + i + 1) - T (k + i)) :=
        (Finset.sum_range_sub (fun i => T (k + i)) N).symm
      rw [e]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ => (hstep i).trans_eq
          (show cD * K * (A * X * (3 / 5) ^ (i + 1)) = cD * K * (A * X) * (3 / 5) ^ (i + 1) by
            ring)).trans ?_)
      rw [← Finset.mul_sum]
      have hA0 : 0 ≤ A := by linarith
      exact mul_le_mul_of_nonneg_left (sum_geometric N) (by positivity)
    have h3 := hclose (k + N)
    rw [← hT] at h3
    have h1' := abs_sub_abs_le_abs_sub (∫ x in (unitCell (0 : Fin d → ℤ)).toSet,
      fluxDensity a.field W χ Z x) (T (k + N))
    have h2 := abs_sub_abs_le_abs_sub (T (k + N)) (T k)
    linear_combination h1' + h2 + h3 + htel + hfirst
  have hlim : Tendsto (fun N => (cD * (cS + 2) + 3 / 2 * (cD * A)) * K * X + mesh (k + N) * B)
      atTop (𝓝 ((cD * (cS + 2) + 3 / 2 * (cD * A)) * K * X + 0 * B)) := by
    refine tendsto_const_nhds.add (Tendsto.mul_const _ ?_)
    have h : Tendsto mesh atTop (𝓝 0) := by
      rw [show mesh = fun l => (3 : ℝ)⁻¹ ^ l from funext C6.mesh_eq_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact h.comp (tendsto_atTop_mono (fun N => Nat.le_add_left N k) tendsto_id)
  rw [zero_mul, add_zero] at hlim
  exact ge_of_tendsto' hlim hfinal

/-- The estimate of the current of one test, from (3.12) and (3.16). -/
theorem level (hD : DescendantFlux.Stmt) (hS : LayerSums.Stmt) (d : ℕ) (hd : 2 ≤ d) (γ : ℝ)
    (h0 : 0 ≤ γ) (h1 : γ < 1) : ∃ C e : ℝ, 1 ≤ C ∧ 1 ≤ e ∧ ∀ (ρ H : ℝ), 1 ≤ ρ → 1 ≤ H →
    ∀ a : CoeffSpace d, HasDescendantBound γ ρ H (unitCell 0) a →
    ∀ n : ℕ, 1 ≤ n → ∀ Λ : CellMap d n, IsCellRobinMap a.field 0 Λ →
    ∀ (m : ℕ) (v : Terminal d n → Volt m) (M : ℝ), areaMean v = 0 → √(energy (ρ • Λ) v) ≤ M →
    ∀ (Z : Fin m → H1Function (unitCell (0 : Fin d → ℤ)).toBox.toSet) (g : Fin m → Vec d → ℝ),
      (∀ i, IsForwardExtension (unitCell 0).toBox ((unitCell 0).contacts n (mesh n)⁻¹) a.field
        (fun x => v x i) (Z i) (g i)) →
    ∀ (W : Vec d → Volt m → Volt m) (χ : Vec d → ℝ) (K L q : ℝ) (k : ℕ),
      Frame Z W χ K M L q k →
      |∫ x in (unitCell (0 : Fin d → ℤ)).toSet, fluxDensity a.field W χ Z x| ≤
        C * K * (L * mesh k * energy (ρ • Λ) v / ρ +
          H ^ e * q * mesh k ^ (1 - γ) * M * √(energy (ρ • Λ) v)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨cD, hcD, hD⟩ := hD d hd γ h0 h1
  obtain ⟨cS, hcS, hS⟩ := hS d hd γ h0 h1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max 4 (6 * √d * (cS + 1)) := ⟨_, rfl⟩
  have hA4 : 4 ≤ A := hA ▸ le_max_left _ _
  have hA6 : 6 * √d * (cS + 1) ≤ A := hA ▸ le_max_right _ _
  have hcD0 : 0 ≤ cD := zero_le_one.trans hcD
  refine ⟨cD * (cS + 2) + 3 / 2 * (cD * A), cD + 1, ?_, by linarith, ?_⟩
  · have h2 : 1 ≤ cD * (cS + 2) := one_le_mul_of_one_le_of_one_le hcD (by linarith)
    have h3 : 0 ≤ cD * A := mul_nonneg hcD0 (by linarith)
    linarith
  intro ρ H hρ hH a ha n hn Λ hΛ m v M hv hM Z g hZ W χ K L q k hF
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hH0 : (0 : ℝ) < H := by linarith
  have hell : IsEllipticOn (unitCell (0 : Fin d → ℤ)).toBox.toSet a.field :=
    RobinMean.ellipticOn_unitCell a 0
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = energy (ρ • Λ) v := ⟨_, rfl⟩
  rw [← hEdef, Real.rpow_add_one hH0.ne']
  have hgr : ∀ l : ℕ, ∑ c : Fin d → Fin (3 ^ l),
      gradEnergy (C6.sub 0 l c).toSet a.field (onSub Z l c) ≤ E / ρ := by
    intro l
    refine (sum_gradEnergy hΛ hZ l).trans_eq ?_
    rw [hEdef, energy_smul, mul_div_cancel_left₀ _ hρ0.ne']
  have hE0 : 0 ≤ E := by
    have h := (Finset.sum_nonneg fun c _ => gradEnergy_onSub_nonneg a Z 0 c).trans (hgr 0)
    have := mul_nonneg h hρ0.le
    rwa [div_mul_cancel₀ _ hρ0.ne'] at this
  have hsums : ∀ l : ℕ,
      ∑ c : Fin d → Fin (3 ^ l), mesh l ^ (d - 1) *
          cubeSize γ ρ (C6.sub 0 l c) a.field Z *
            (M + ‖voltAverage (C6.sub 0 l c).toSet Z‖) ≤
        cS * H * mesh l ^ (-(γ / 2)) * M * √E ∧
      ∑ c : Fin d → Fin (3 ^ l), mesh l ^ (d - 1) *
          cubeSize γ ρ (C6.sub 0 l c) a.field Z ^ 2 ≤ mesh l ^ (1 - γ) * E := by
    intro l
    classical
    have h := hS ρ H hρ hH a ha n hn Λ hΛ m v M hv hM Z g hZ 0 l
      (Finset.univ.image (C6.sub 0 l)) (by
        intro D hD'
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hD'
        refine ⟨C6.descendant_sub 0 l c, rfl, fun x hx => ⟨sub_subset l c hx,
          ⟨0, by omega⟩, ?_⟩⟩
        rw [show mesh 0 = 1 by simp [mesh]]
        have := abs_nonneg (x ⟨0, by omega⟩)
        linarith)
    rw [Finset.sum_image (sub_injective l).injOn, Finset.sum_image (sub_injective l).injOn,
      show mesh 0 = 1 by simp [mesh], Real.sqrt_one, mul_one, ← hEdef] at h
    exact h
  have hSu : Sums γ ρ H cS a Z M E :=
    ⟨fun l c i => isWeakSolution_onSub hZ l c i, hgr, hE0, hEdef ▸ hM, fun l => (hsums l).1,
      fun l => (hsums l).2⟩
  exact flux_frame hF hSu (hD ρ H hρ hH a ha) h0 h1 hρ0 hH hcS hcD0 hA4 hA6

end HDHC.CellC.LayerFlux
