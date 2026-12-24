import SquareBitBounds
import Attainment00
import Attainment01
import Attainment02

namespace PfoertnerChecks


theorem endpoint_weaken {lo hi n m : Nat} (bound : lo ≤ hi)
    (h : pfoertnerEnd hi n m) : pfoertnerEnd lo n m := by
  obtain ⟨a,d,h,t⟩ := h
  refine ⟨a,d,⟨h.1,?_⟩,t⟩
  intro i hi'
  obtain ⟨x,y,hx,hy,he⟩ := h.2 i hi'
  exact ⟨x,y,bound.trans hx,bound.trans hy,he⟩

theorem step_div_twelve {lo n a d : Nat} (length : 6 ≤ n)
    (h : pfoertnerProgression lo n a d) : 12 ∣ d :=
  (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd
    (step_div_four (by omega) h) (step_div_three length h)

theorem step_div_eightyFour {lo n a d : Nat} (length : 14 ≤ n)
    (h : pfoertnerProgression lo n a d) : 84 ∣ d :=
  (by decide : Nat.Coprime 12 7).mul_dvd_of_dvd_of_dvd
    (step_div_twelve (by omega) h) (step_div_seven length h)

theorem minimum1 : pfoertnerMinimum 0 1 0 :=
  ⟨endpoint1, fun _ _ => Nat.zero_le _⟩

theorem minimum2 : pfoertnerMinimum 0 2 1 :=
  exclude_smaller_by_masks (step := 1) (by decide) (by decide) (by decide)
    (fun _ _ _ => one_dvd _) (by decide +kernel) endpoint2

theorem minimum3 : pfoertnerMinimum 0 3 2 :=
  exclude_smaller_by_masks (step := 1) (by decide) (by decide) (by decide)
    (fun _ _ _ => one_dvd _) (by decide +kernel) endpoint3

theorem minimum4 : pfoertnerMinimum 0 4 13 :=
  exclude_smaller_by_masks (step := 4) (by decide) (by decide) (by decide)
    (fun _ _ h => step_div_four (by decide) h) (by decide +kernel) endpoint4

theorem minimum6 : pfoertnerMinimum 0 6 61 :=
  exclude_smaller_by_masks (step := 12) (by decide) (by decide) (by decide)
    (fun _ _ h => step_div_twelve (by decide) h) (by decide +kernel) endpoint6

theorem minimum12 : pfoertnerMinimum 0 12 961 :=
  exclude_smaller_by_masks (step := 12) (by decide) (by decide) (by decide)
    (fun _ _ h => step_div_twelve (by decide) h) (by decide +kernel) endpoint12

theorem minimum13 : pfoertnerMinimum 0 13 2225 :=
  exclude_smaller_by_masks (step := 12) (by decide) (by decide) (by decide)
    (fun _ _ h => step_div_twelve (by decide) h) (by decide +kernel)
    (endpoint_weaken (by decide) endpoint13)

theorem minimum_from_prefix {lo n₀ n m₀ m s : Nat}
    (positive : 1 ≤ n₀) (length : n₀ ≤ n) (old : pfoertnerMinimum lo n₀ m₀)
    (step : ∀ a d, pfoertnerProgression lo n a d → s ≤ d)
    (attained : pfoertnerEnd lo n m) (total : m = m₀+(n-n₀)*s) :
    pfoertnerMinimum lo n m := by
  refine ⟨attained, ?_⟩
  intro t h
  obtain ⟨a,d,prog,rfl⟩ := h
  have prefixProg : pfoertnerProgression lo n₀ a d :=
    ⟨prog.1, fun i hi => prog.2 i (lt_of_lt_of_le hi length)⟩
  have lower := old.2 _ ⟨a,d,prefixProg,rfl⟩
  have bound := Nat.mul_le_mul_left (n-n₀) (step a d prog)
  have diff : n-1 = (n₀-1)+(n-n₀) := by omega
  rw [total, diff, Nat.add_mul, ← Nat.add_assoc]
  omega


end PfoertnerChecks
