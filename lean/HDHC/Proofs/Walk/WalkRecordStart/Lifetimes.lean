module

public import HDHC.Defs.Walk.SanityChain
public import HDHC.Defs.Walk.Stopping
public import HDHC.Proofs.Walk.WalkRecordStart.Run

/-!
# Cutting one path into lifetimes

Helpers for `WalkRecordStart.Stmt`. The lengths of all lifetimes are drawn first (`lengthsWeight`),
then one path of the total length, which is cut into lifetimes (`cutAt`). The stopped lifetimes
`WalkPath.exitCutTrips` are a function of the lengths and of the stopped path.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace HDHC.WalkRecordStart

variable {ι V : Type*}

/-- Cut a list into pieces of the given lengths. -/
def cutAt {A : Type*} : List ℕ → List A → List (List A)
  | [], _ => []
  | N :: Ns, l => l.take N :: cutAt Ns (l.drop N)

theorem cutAt_map_length_flatten {A : Type*} (L : List (List A)) :
    cutAt (L.map List.length) L.flatten = L := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [cutAt, ih]

theorem flatten_cutAt {A : Type*} (Ns : List ℕ) (l : List A) (h : l.length = Ns.sum) :
    (cutAt Ns l).flatten = l ∧ (cutAt Ns l).map List.length = Ns := by
  induction Ns generalizing l with
  | nil => simp_all [cutAt]
  | cons N Ns ih =>
    rw [List.sum_cons] at h
    obtain ⟨h1, h2⟩ := ih (l.drop N) (by rw [List.length_drop]; omega)
    simp only [cutAt, List.flatten_cons, List.map_cons, h1, h2, List.take_append_drop,
      List.length_take, true_and]
    rw [Nat.min_eq_left (by omega)]

/-- The probability of the lengths of the lifetimes, each geometric with parameter `θ`. -/
noncomputable def lengthsWeight (θ : ℝ) : List ℕ → ℝ≥0∞
  | [] => 1
  | N :: Ns => ENNReal.ofReal (1 - θ) * ENNReal.ofReal θ ^ N * lengthsWeight θ Ns

/-- With the number of lifetimes drawn with `ρ`, these weights have total one. -/
theorem tsum_lengthsWeight {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) {ρ : ℕ → ℝ≥0∞}
    (hρ : ∑' q, ρ q = 1) : ∑' Ns : List ℕ, ρ Ns.length * lengthsWeight θ Ns = 1 := by
  have hg : ∑' N : ℕ, ENNReal.ofReal (1 - θ) * ENNReal.ofReal θ ^ N = 1 := by
    have h2 : ENNReal.ofReal (1 - θ) = 1 - ENNReal.ofReal θ := by
      rw [ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← h2]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
  have hq : ∀ q : ℕ, ∑' Ns : List ℕ, (if Ns.length = q then lengthsWeight θ Ns else 0) = 1 := by
    intro q
    induction q with
    | zero => rw [tsum_eq_single [] fun l hl => by simp [hl]]; simp [lengthsWeight]
    | succ q ih =>
      rw [tsum_list]
      simp only [List.length_nil, List.length_cons, Nat.add_right_cancel_iff, lengthsWeight,
        ← mul_ite_zero, ENNReal.tsum_mul_left, ih, mul_one, hg]
      simp
  calc _ = ∑' Ns : List ℕ, ∑' q, ρ q * (if Ns.length = q then lengthsWeight θ Ns else 0) := by
        refine tsum_congr fun Ns => ?_
        rw [tsum_eq_single Ns.length fun q hq => by simp [Ne.symm hq]]; simp
    _ = 1 := by
        rw [ENNReal.tsum_comm]; simp only [ENNReal.tsum_mul_left, hq, mul_one, hρ]

theorem pathWeight_eq_stepsWeight (w : KilledWalk ι V) (x : V) (l : List (WalkStep ι V)) :
    w.pathWeight x l = ENNReal.ofReal (1 - w.theta) * ENNReal.ofReal w.theta ^ l.length *
      stepsWeight w x l := by
  induction l generalizing x with
  | nil => simp [KilledWalk.pathWeight, stepsWeight]
  | cons s l ih => rw [KilledWalk.pathWeight, ih, stepsWeight, List.length_cons]; ring

theorem stepsWeight_append (w : KilledWalk ι V) (x : V) (l l' : List (WalkStep ι V)) :
    stepsWeight w x (l ++ l') = stepsWeight w x l * stepsWeight w (WalkPath.endpoint x l) l' := by
  induction l generalizing x with
  | nil => simp [stepsWeight, WalkPath.endpoint]
  | cons s l ih =>
    rw [List.cons_append, stepsWeight, ih, stepsWeight, WalkPath.endpoint, mul_assoc]

theorem lifetimesWeight_eq_mul (w : KilledWalk ι V) (x : V) (L : List (List (WalkStep ι V))) :
    w.lifetimesWeight L.length x L =
      lengthsWeight w.theta (L.map List.length) * stepsWeight w x L.flatten := by
  induction L generalizing x with
  | nil => simp [KilledWalk.lifetimesWeight, lengthsWeight, stepsWeight]
  | cons l L ih =>
    rw [List.length_cons, KilledWalk.lifetimesWeight, ih, pathWeight_eq_stepsWeight, List.map_cons,
      lengthsWeight, List.flatten_cons, stepsWeight_append]
    ring

/-! ## The stopped lifetimes -/

variable {D : Set V}

theorem exitCut_exitCut (x : V) (l : List (WalkStep ι V)) :
    WalkPath.exitCut D x (WalkPath.exitCut D x l) = WalkPath.exitCut D x l := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    by_cases hx : x ∈ D
    · simp only [WalkPath.exitCut, hx, ite_true, ih]
    · simp [WalkPath.exitCut, hx]

theorem length_exitCut_le (x : V) (l : List (WalkStep ι V)) :
    (WalkPath.exitCut D x l).length ≤ l.length := by
  induction l generalizing x with
  | nil => simp [WalkPath.exitCut]
  | cons s l ih =>
    by_cases hx : x ∈ D
    · simpa [WalkPath.exitCut, hx] using ih s.2
    · simp [WalkPath.exitCut, hx]

theorem endpoint_mem (x : V) (l : List (WalkStep ι V)) :
    WalkPath.endpoint x l ∈ WalkPath.positions x l := by
  induction l generalizing x with
  | nil => simp [WalkPath.endpoint, WalkPath.positions]
  | cons s l ih => exact List.mem_cons_of_mem _ (ih s.2)

/-- The stopped lifetimes are a function of the lengths of all lifetimes and of the stopped path:
the lifetimes after the exit need not be simulated. -/
theorem exitCutTrips_cutAt (Ns : List ℕ) (x : V) (l : List (WalkStep ι V))
    (h : l.length = Ns.sum) :
    WalkPath.exitCutTrips D x (cutAt Ns (WalkPath.exitCut D x l)) =
      WalkPath.exitCutTrips D x (cutAt Ns l) := by
  induction Ns generalizing x l with
  | nil => rfl
  | cons N Ns ih =>
    rw [List.sum_cons] at h
    obtain ⟨l₁, l₂, rfl, h1⟩ : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.length = N :=
      ⟨l.take N, l.drop N, (List.take_append_drop N l).symm, by rw [List.length_take]; omega⟩
    have h2 : l₂.length = Ns.sum := by rw [List.length_append] at h; omega
    subst h1
    by_cases hD : ∀ y ∈ WalkPath.positions x l₁, y ∈ D
    · rw [WalkPath.exitCut_append_of_forall _ hD]
      simp only [cutAt, List.take_left', List.drop_left']
      rw [WalkPath.exitCutTrips, WalkPath.exitCutTrips, ite_eq_left hD, ite_eq_left hD, ih _ _ h2]
    · have hD' : ∃ y ∈ WalkPath.positions x l₁, y ∉ D := by simpa using hD
      rw [WalkPath.exitCut_append_of_exists _ hD']
      have h3 : ¬ ∀ y ∈ WalkPath.positions x (WalkPath.exitCut D x l₁), y ∈ D := fun h =>
        WalkPath.endpoint_exitCut_notMem_iff.2 hD' (h _ (endpoint_mem _ _))
      simp only [cutAt, List.take_left']
      rw [List.take_of_length_le (length_exitCut_le x l₁), WalkPath.exitCutTrips,
        WalkPath.exitCutTrips, ite_eq_right hD, ite_eq_right h3, exitCut_exitCut]

end HDHC.WalkRecordStart
