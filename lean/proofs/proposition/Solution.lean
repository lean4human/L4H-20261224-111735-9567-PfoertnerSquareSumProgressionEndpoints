import Target
import Attainment01
import CompleteEndpoints

theorem wishpool_solution : wishpool_target_prop :=
  ⟨PfoertnerChecks.allEndpoints, progression12, rfl,
    squareSum1045_false⟩
