import Target
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases

namespace PfoertnerChecks

def squareSumCheck (lo t : Nat) : Bool :=
  (List.range (t.sqrt+1)).any fun x =>
    let y := (t-x^2).sqrt
    decide (lo ≤ x ∧ lo ≤ y ∧ t = x^2+y^2)

theorem squareSumCheck_complete {lo t : Nat} (h : pfoertnerSquareSum lo t) :
    squareSumCheck lo t = true := by
  obtain ⟨x, y, hx, hy, relation⟩ := h
  unfold squareSumCheck
  apply List.any_eq_true.mpr
  refine ⟨x, List.mem_range.mpr ?_, ?_⟩
  · have le : x ≤ t.sqrt := Nat.le_sqrt.mpr (by rw [relation, pow_two]; omega)
    omega
  · have remaining : (t-x^2).sqrt = y := by
      rw [relation, Nat.add_sub_cancel_left, Nat.sqrt_eq']
    change decide (lo ≤ x ∧ lo ≤ (t-x^2).sqrt ∧ t = x^2+(t-x^2).sqrt^2) = true
    rw [remaining, decide_eq_true_eq]
    exact ⟨hx, hy, relation⟩

theorem progression_from_pairs {lo n a d : Nat} (table : Fin n → Nat × Nat) (hd : 0 < d)
    (checked : ∀ i : Fin n, lo ≤ (table i).1 ∧ lo ≤ (table i).2 ∧
      a+i.val*d = (table i).1^2+(table i).2^2) : pfoertnerProgression lo n a d := by
  refine ⟨hd, fun i hi => ?_⟩
  let pair := table ⟨i,hi⟩
  exact ⟨pair.1, pair.2, checked ⟨i,hi⟩⟩

end PfoertnerChecks
