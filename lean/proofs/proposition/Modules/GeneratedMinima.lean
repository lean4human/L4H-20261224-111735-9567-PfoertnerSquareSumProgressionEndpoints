import FiniteMinima
import GeneratedSquareMasks
import Attainment03
import Attainment04

namespace PfoertnerChecks

theorem step_div_nineTwentyFour {lo n a d : Nat} (length : 22 ≤ n)
    (h : pfoertnerProgression lo n a d) : 924 ∣ d :=
  (by decide : Nat.Coprime 84 11).mul_dvd_of_dvd_of_dvd
    (step_div_eightyFour (by omega) h) (step_div_eleven length h)

theorem minimum_of_generated_check {lo roots n bound step : Nat} (length : 2 ≤ n)
    (covered : bound ≤ roots^2) (positive : 0 < step)
    (divides : ∀ a d, pfoertnerProgression lo n a d → step ∣ d)
    (checked : noSmallerGenerated roots bound n step = true)
    (attains : pfoertnerEnd lo n bound) : pfoertnerMinimum lo n bound := by
  refine ⟨attains, ?_⟩
  intro t e
  by_contra! less
  obtain ⟨a,d,valid,rfl⟩ := e
  obtain ⟨j,rfl⟩ := divides a d valid
  cases j with
  | zero => exact (Nat.not_lt_zero _) valid.1
  | succ j =>
    have dBound : step*(j+1) ≤ (bound-1)/(n-1) := (Nat.le_div_iff_mul_le (by omega : 0 < n-1)).mpr
      (by rw [Nat.mul_comm]; omega)
    have jBound : j < (bound-1)/(n-1)/step := by
      have le := (Nat.le_div_iff_mul_le positive).mpr (by simpa [Nat.mul_comm] using dBound)
      omega
    have hit := progressionMaskFast_has_start (generatedMask roots bound) (step*(j+1)) a 6 n
      (by omega) (by
        intro i hi
        apply generatedMask_complete covered _ (valid.2 i hi)
        exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i ≤ n-1)) _) less)
    have zero := List.all_eq_true.mp checked j (List.mem_range.mpr jBound)
    have equality : progressionMaskFast (generatedMask roots bound) (step*(j+1)) 6 n = 0 :=
      beq_iff_eq.mp zero
    rw [equality] at hit
    simp at hit

theorem minimum22 : pfoertnerMinimum 0 22 71633 :=
  minimum_of_generated_check (step := 924) (roots := 268) (by decide) (by decide)
    (by decide) (fun _ _ h => step_div_nineTwentyFour (by decide) h)
    (by decide +kernel) (endpoint_weaken (by decide) endpoint22)

theorem minimum23 : pfoertnerMinimum 0 23 479581 :=
  minimum_of_generated_check (step := 924) (roots := 693) (by decide) (by decide)
    (by decide) (fun _ _ h => step_div_nineTwentyFour (by decide) h)
    (by decide +kernel) (endpoint_weaken (by decide) endpoint23)

theorem minimum24 : pfoertnerMinimum 0 24 664445 :=
  minimum_of_generated_check (step := 924) (roots := 816) (by decide) (by decide)
    (by decide) (fun _ _ h => step_div_nineTwentyFour (by decide) h)
    (by decide +kernel) (endpoint_weaken (by decide) endpoint24)

theorem minimum25 : pfoertnerMinimum 0 25 685697 :=
  minimum_of_generated_check (step := 924) (roots := 829) (by decide) (by decide)
    (by decide) (fun _ _ h => step_div_nineTwentyFour (by decide) h)
    (by decide +kernel) (endpoint_weaken (by decide) endpoint25)

theorem minimum26 : pfoertnerMinimum 0 26 1141625 :=
  minimum_of_generated_check (step := 924) (roots := 1069) (by decide) (by decide)
    (by decide) (fun _ _ h => step_div_nineTwentyFour (by decide) h)
    (by decide +kernel) (endpoint_weaken (by decide) endpoint26)

theorem minimum27 : pfoertnerMinimum 0 27 1184129 :=
  minimum_of_generated_check (step := 924) (roots := 1089) (by decide) (by decide)
    (by decide) (fun _ _ h => step_div_nineTwentyFour (by decide) h)
    (by decide +kernel) (endpoint_weaken (by decide) endpoint27)

end PfoertnerChecks
