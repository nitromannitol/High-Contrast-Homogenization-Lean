module

public import HDHC.Statements.Walk.GlobalNetwork
public import HDHC.Defs.Walk.Observation
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sums over terminals against sums over cells

Helpers for `AdjointObservation` and `CorrectionPrice`: the pairing of `Σ_{C ∋ x} F_C(x)` with a
function on the terminals is the sum over the cells of the pairings, for finitely many cells; and
the walks of a network field and of its transpose are admissible. The second part uses the statement
`GlobalNetwork`.
-/

public section

open Matrix
open scoped ENNReal NNReal

namespace HDHC

namespace AdjointObservation

variable {d n : ℕ}

theorem mem_contactCells_of_glue {z : Fin d → ℤ} {a : Terminal d n} {x : Contact d n}
    (h : glue z a = x) : z ∈ contactCells x := by
  subst h
  simp only [contactCells, glue, Finset.mem_insert, Finset.mem_singleton]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (sub_add_cancel _ _).symm

/-- A voltage of finite support vanishes on all but finitely many cells. -/
theorem exists_cellVolt_eq_zero {y : Contact d n → ℝ} (hy : y.support.Finite) :
    ∃ s : Finset (Fin d → ℤ), ∀ z ∉ s, cellVolt y z = 0 := by
  classical
  refine ⟨hy.toFinset.biUnion contactCells, fun z hz => funext fun a => ?_⟩
  by_contra h
  exact hz (Finset.mem_biUnion.2 ⟨glue z a, hy.mem_toFinset.2 h, mem_contactCells_of_glue rfl⟩)

variable {F : (Fin d → ℤ) → Terminal d n → ℝ} {s : Finset (Fin d → ℤ)}

theorem glueSum_eq_sum (hF : ∀ z ∉ s, F z = 0) (x : Contact d n) :
    glueSum F x = ∑ z ∈ s, ∑ a, if glue z a = x then F z a else 0 :=
  tsum_eq_sum fun z hz => Finset.sum_eq_zero fun a _ => by simp [hF z hz]

theorem finite_support_glueSum (hF : ∀ z ∉ s, F z = 0) : (glueSum F).support.Finite := by
  classical
  refine (s.biUnion fun z => Finset.univ.image (glue (n := n) z)).finite_toSet.subset
    fun x hx => ?_
  rw [Function.mem_support, glueSum_eq_sum hF] at hx
  obtain ⟨z, hz, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at ha with hza
  · exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_image.2 ⟨a, Finset.mem_univ _, hza⟩⟩
  · exact absurd rfl ha

theorem hasSum_glueSum_mul (hF : ∀ z ∉ s, F z = 0) (v : Contact d n → ℝ) :
    HasSum (fun x => glueSum F x * v x) (∑ z ∈ s, F z ⬝ᵥ cellVolt v z) := by
  classical
  have h : HasSum (fun x => ∑ z ∈ s, ∑ a, if x = glue z a then F z a * v (glue z a) else 0)
      (∑ z ∈ s, ∑ a, F z a * v (glue z a)) :=
    hasSum_sum fun z _ => hasSum_sum fun a _ => hasSum_ite_eq _ _
  refine h.congr_fun fun x => ?_
  rw [glueSum_eq_sum hF, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hx : x = glue z a
  · subst hx; simp
  · rw [ite_eq_right hx, ite_eq_right (Ne.symm hx), zero_mul]

theorem tsum_dotProduct_eq (hF : ∀ z ∉ s, F z = 0) (v : Contact d n → ℝ) :
    ∑' z, F z ⬝ᵥ cellVolt v z = ∑ z ∈ s, F z ⬝ᵥ cellVolt v z :=
  tsum_eq_sum fun z hz => by rw [hF z hz, zero_dotProduct]

/-! ## The two walks of a field -/

theorem isAdmissible_transpose {ι V : Type*} {W : KilledWalk ι V} (hW : W.IsAdmissible) :
    W.transpose.IsAdmissible where
  regular :=
    { finite_out := hW.regular.finite_in
      finite_in := hW.regular.finite_out
      rate_self := hW.regular.rate_self
      balance := fun x => (hW.regular.balance x).symm }
  mass_pos := hW.mass_pos
  clock_pos := hW.clock_pos
  time_pos := hW.time_pos
  rate_le x := (hW.regular.balance x).symm.trans_le (hW.rate_le x)

theorem contactArea_pos (d n : ℕ) : 0 < contactArea d n := by
  unfold contactArea mesh
  positivity

variable {U c κ₀ t : ℝ} {A : (Fin d → ℤ) → CellMap d n} {H : (Fin d → ℤ) → ℝ}
  {m : Contact d n → ℝ}

theorem isNetwork_field (hA : IsNetworkField U c κ₀ A H) (z : Fin d → ℤ) : IsNetwork (A z) :=
  (hA.regular z).isNetwork

theorem fieldWalk_transpose (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    (hA : IsNetworkField U c κ₀ A H) :
    fieldWalk κ₀ (fun z => (A z)ᵀ) m t = (fieldWalk κ₀ A m t).transpose := by
  rw [fieldWalk, fieldWalk, KilledWalk.transpose,
    (hG d n hd A (isNetwork_field hA)).2.1]

theorem isAdmissible_fieldWalk (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    (hA : IsNetworkField U c κ₀ A H) (ht : 0 < t) (hm : ∀ x, contactArea d n ≤ m x) :
    (fieldWalk κ₀ A m t).IsAdmissible :=
  ((hG d n hd A (isNetwork_field hA)).2.2.2.2.2.2 U c κ₀ t H m hA ht hm).1

theorem isAdmissible_fieldWalk_transpose (hG : GlobalNetwork.Stmt) (hd : 1 ≤ d)
    (hA : IsNetworkField U c κ₀ A H) (ht : 0 < t) (hm : ∀ x, contactArea d n ≤ m x) :
    (fieldWalk κ₀ (fun z => (A z)ᵀ) m t).IsAdmissible := by
  rw [fieldWalk_transpose hG hd hA]
  exact isAdmissible_transpose (isAdmissible_fieldWalk hG hd hA ht hm)

end AdjointObservation

end HDHC
