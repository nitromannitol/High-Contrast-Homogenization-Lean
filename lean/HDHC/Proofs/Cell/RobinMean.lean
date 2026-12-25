module

public import HDHC.Statements.Cell.RobinMean
public import HDHC.Statements.Cell.RobinEnergy
public import HDHC.Statements.Cell.TraceZero
public import HDHC.Statements.Cell.CellContacts
public import HDHC.Statements.Cell.TraceExists
import HDHC.Statements.Cell.CheckTools
import HDHC.Defs.Network.Facts
import HDHC.Proofs.Cell.BoxPoincare

/-!
# (3.3): the mean oscillation of a terminal voltage

Target: `HDHC.RobinMean.Stmt`, proved as `HDHC.RobinMean.proof_of` with the hypotheses
`TraceExists.Stmt`, `RobinEnergy.Stmt`, `TraceZero.Stmt` and `CellContacts.Stmt` (packets C1-C3);
(3.2) is `HDHC.BoxPoincare.proof_of`. The constant is `6 c` with the constant `c` of (3.2)
for one cube.
-/

public section

open MeasureTheory Matrix

namespace HDHC

namespace RobinMean

theorem ellipticOn_unitCell {d : ℕ} (a : CoeffSpace d) (z : Fin d → ℤ) :
    IsEllipticOn (unitCell z).toBox.toSet a.field := by
  constructor
  · intro i j
    have h : AEStronglyMeasurable (a.field) (volume : Measure (Vec d)) := a.1.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x => a.field x i j) (volume : Measure (Vec d)) :=
      (Continuous.comp_aestronglyMeasurable (g := fun A : Mat d => A i j)
        ((continuous_apply j).comp (continuous_apply i)) h)
    exact h2.restrict
  · obtain ⟨lam, Lam, -, -, h⟩ := a.2 (‖intVec z‖ + 1) (by positivity)
    refine ⟨lam, Lam, ?_⟩
    refine (ae_restrict_iff' (Box.measurableSet_toSet _)).2 ?_
    filter_upwards [h] with x hx hxO
    refine hx (mem_ball_zero_iff.2 ?_)
    have h3 : ‖x - intVec z‖ ≤ 1 / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
      have := hxO i
      simp only [Cube.toBox, unitCell] at this
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
      constructor <;> linarith [this.1, this.2]
    calc ‖x‖ = ‖(x - intVec z) + intVec z‖ := by rw [sub_add_cancel]
      _ ≤ 1 / 2 + ‖intVec z‖ := (norm_add_le _ _).trans (by gcongr)
      _ < _ := by linarith

private theorem isCellUnion_self {d : ℕ} (Q : Cube d) (hQ : Q.side = mesh 0) :
    IsCellUnion Q (mesh 0) 1 Q.toBox :=
  ⟨{Q}, by simp, by simp [IsTriadicDescendant.refl, hQ], by simp⟩

/-- the area mean minimizes the area norm -/
private theorem areaNormSq_mean_le {d n : ℕ} (hd : 1 ≤ d) (v : Terminal d n → ℝ) (m : ℝ) :
    areaNormSq (fun x => v x - areaMean v) ≤ ∑ x, contactArea d n * (v x - m) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ x, contactArea d n * v x = 2 * d * areaMean v := by
    simp only [areaMean, smul_eq_mul]; field_simp
  have h2 := sum_contactArea d n
  have e : ∀ t : ℝ, ∑ x, contactArea d n * (v x - t) ^ 2 =
      ∑ x, contactArea d n * v x ^ 2 - 2 * t * (2 * d * areaMean v) + t ^ 2 * (2 * d) := by
    intro t
    rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e1 : areaNormSq (fun x => v x - areaMean v) =
      ∑ x, contactArea d n * (v x - areaMean v) ^ 2 := by
    simp only [areaNormSq, Real.norm_eq_abs, sq_abs]
  rw [e1, e, e]
  nlinarith [sq_nonneg (m - areaMean v)]

end RobinMean

open RobinMean in
/-- (3.3), from the existence of traces, the energy of the Robin map, the zero trace of `H¹₀` and
the contacts of a cube. -/
theorem RobinMean.proof_of (hT : TraceExists.Stmt) (hE : RobinEnergy.Stmt)
    (hZ : TraceZero.Stmt) (hC : CellContacts.Stmt) : RobinMean.Stmt := by
  have hB : BoxPoincare.Stmt := BoxPoincare.proof_of hT
  intro d hd γ h0 h1
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, hc, hB⟩ := hB d hd γ h0 h1 1 le_rfl
  refine ⟨6 * c, by linarith, ?_⟩
  intro ρ H hρ hH z a hBd n hn Λ hΛ v
  set O := (unitCell z).toBox with hOdef
  have hO : O.IsNondegenerate := fun i => by simp [O, Cube.toBox, unitCell]; linarith
  have ha := ellipticOn_unitCell a z
  have hεpos := mesh_pos n
  obtain ⟨hV, hA⟩ := hC d (unitCell z) (by norm_num [unitCell]) n (mesh n)⁻¹ (inv_pos.2 hεpos)
  obtain ⟨u, g, hu, -⟩ := hΛ v
  obtain ⟨-, hen, -⟩ := hE d O hO a.field ha _ _ hV Λ hΛ v u g hu
  set D := ∫ y in O.toSet, vecDot (u.grad y) (matVecMul (a.field y) (u.grad y)) with hD
  have hgrad : MemLp u.grad 2 (volume.restrict O.toSet) := memLp_pi_iff.2 u.gradMemL2
  have hflux := (ha.memLp_flux hgrad).1
  have hpair : IsCompatiblePair O.toSet
      (fun x => (u.grad x, matVecMul (a.field x) (u.grad x))) := by
    refine ⟨⟨u, Filter.EventuallyEq.rfl⟩, hflux, fun w => ?_⟩
    have h2 := hu.weak w.toH1Function _ ((hZ d O hO).1 w)
    simp only [zero_mul, integral_zero, mul_zero, Finset.sum_const_zero] at h2
    rw [← h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [vecDot]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
  set m := volumeAverage O.toSet u.toFun
  have hP := hB ρ H hρ hH z a hBd 0 O hO (isCellUnion_self _ (by simp [unitCell, mesh])) u g _
    hu.trace hpair m (Or.inl rfl)
  have hEn : ∫ x in O.toSet, pairEnergy (a.field x) (u.grad x, matVecMul (a.field x) (u.grad x))
      = 2 * D := by
    rw [hD, ← integral_const_mul]
    obtain ⟨-, lam, Lam, hell⟩ := id ha
    refine integral_congr_ae (hell.mono fun x hx => ?_)
    have := pairEnergy_exchange hx (θ := 1) (by norm_num) (u.grad x) 0
    have e0 : matVecMul (a.field x)ᵀ 0 = 0 := by funext i; simp [matVecMul]
    rw [one_smul, one_smul, add_zero, e0, sub_zero] at this
    have e1 : vecDot (0 : Vec d) (matVecMul (a.field x) 0) = 0 := by simp [vecDot]
    show pairEnergy _ _ = 2 * _
    rw [this, e1]; ring
  have hD0 : 0 ≤ D := by
    obtain ⟨-, lam, Lam, hell⟩ := id ha
    refine integral_nonneg_of_ae (hell.mono fun x hx => ?_)
    refine le_trans ?_ (hx.2.2.1 (u.grad x))
    exact mul_nonneg hx.1.le (vecNormSq_nonneg _)
  rw [hEn] at hP
  simp only [mesh, pow_zero, inv_one, Real.one_rpow, mul_one, one_mul] at hP
  have hu0 : 0 ≤ ∫ x in O.toSet, (u.toFun x - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  -- squares
  set T := ∑ x, ∫ y in (unitCell z).square x, (v x - g y) ^ 2 ∂O.surface with hT
  have hen' : energy Λ v = D + (mesh n)⁻¹ * T := by
    rw [hen, hT, Finset.mul_sum]; rfl
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun x _ => integral_nonneg fun _ => sq_nonneg _
  have hgm : MemLp (fun y => g y - m) 2 O.surface := hu.trace.memL2.sub (memLp_const m)
  have hsplit : ∫ y, (g y - m) ^ 2 ∂O.surface =
      ∑ x, ∫ y in (unitCell z).square x, (g y - m) ^ 2 ∂O.surface :=
    hV.integral_eq_sum (F := fun y => (g y - m) ^ 2) hgm.integrable_sq
  have hsum : ∑ x, contactArea d n * (v x - m) ^ 2 ≤
      2 * T + 2 * ∫ y, (g y - m) ^ 2 ∂O.surface := by
    rw [hsplit, hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hvx : MemLp (fun y => v x - g y) 2 O.surface := (memLp_const (v x)).sub hu.trace.memL2
    have i1 := (hvx.integrable_sq).integrableOn (s := (unitCell z).square x)
    have i2 := (hgm.integrable_sq).integrableOn (s := (unitCell z).square x)
    have e1 : contactArea d n * (v x - m) ^ 2 =
        ∫ _ in (unitCell z).square x, (v x - m) ^ 2 ∂O.surface := by
      rw [setIntegral_const, smul_eq_mul, hA x]; simp [unitCell]
    rw [e1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono (integrable_const _) ((i1.const_mul 2).add (i2.const_mul 2)) fun y => ?_
    simp only []
    nlinarith [sq_nonneg ((v x - g y) - (g y - m))]
  have hmesh : mesh n ≤ 1 := by
    unfold mesh; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hTle : T ≤ energy Λ v := by
    have : T ≤ (mesh n)⁻¹ * T := le_mul_of_one_le_left hT0 ((one_le_inv₀ hεpos).2 hmesh)
    linarith
  have hS0 : 0 ≤ energy Λ v := hT0.trans hTle
  have hDle : D ≤ energy Λ v := by
    have : 0 ≤ (mesh n)⁻¹ * T := by positivity
    linarith
  refine (areaNormSq_mean_le (by omega) v m).trans (hsum.trans ?_)
  rw [energy_smul]
  have h7 : ∫ y, (g y - m) ^ 2 ∂O.surface ≤ c * ρ * H * (2 * energy Λ v) := by
    refine le_trans (by linarith) (hP.trans ?_)
    gcongr
  have h8 : T ≤ c * ρ * H * energy Λ v := by
    refine hTle.trans (le_mul_of_one_le_left hS0 ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hρ) hH
  calc _ ≤ 2 * (c * ρ * H * energy Λ v) + 2 * (c * ρ * H * (2 * energy Λ v)) := by gcongr
    _ = 6 * c * H * (ρ * energy Λ v) := by ring

end HDHC
