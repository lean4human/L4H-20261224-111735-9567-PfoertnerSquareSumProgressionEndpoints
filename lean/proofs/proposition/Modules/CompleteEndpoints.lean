import LaneMinimumPrinciples
import AllLaterLaneRanges

namespace PfoertnerChecks

theorem minimum28 : pfoertnerMinimum 0 28 4281133 :=
  minimum_of_lane_checks (by decide : (28,4281133) ∈ laterEndpoints) allLaterLanes
    (endpoint_weaken (by decide) endpoint28)

theorem minimum29 : pfoertnerMinimum 0 29 4344889 :=
  minimum_of_lane_checks (by decide : (29,4344889) ∈ laterEndpoints) allLaterLanes
    (endpoint_weaken (by decide) endpoint29)

theorem minimum30 : pfoertnerMinimum 0 30 4408645 :=
  minimum_of_lane_checks (by decide : (30,4408645) ∈ laterEndpoints) allLaterLanes
    (endpoint_weaken (by decide) endpoint30)

theorem minimum31 : pfoertnerMinimum 0 31 25371361 :=
  minimum_of_lane_checks (by decide : (31,25371361) ∈ laterEndpoints) allLaterLanes
    (endpoint_weaken (by decide) endpoint31)

theorem minimum32 : pfoertnerMinimum 0 32 26143825 :=
  minimum_of_lane_checks (by decide : (32,26143825) ∈ laterEndpoints) allLaterLanes
    (endpoint_weaken (by decide) endpoint32)

theorem minimum33 : pfoertnerMinimum 0 33 33344305 :=
  minimum_of_lane_checks (by decide : (33,33344305) ∈ laterEndpoints) allLaterLanes
    (endpoint_weaken (by decide) endpoint33)

theorem allEndpoints (n : Nat) (start : 1 ≤ n) (stop : n ≤ 33) :
    ∃ m, pfoertnerEndpoints[n-1]? = some m ∧ pfoertnerMinimum 0 n m := by
  by_cases first : n ≤ 21
  · exact endpoints_minimal_through21 n start first
  · interval_cases n
    · exact ⟨71633, rfl, minimum22⟩
    · exact ⟨479581, rfl, minimum23⟩
    · exact ⟨664445, rfl, minimum24⟩
    · exact ⟨685697, rfl, minimum25⟩
    · exact ⟨1141625, rfl, minimum26⟩
    · exact ⟨1184129, rfl, minimum27⟩
    · exact ⟨4281133, rfl, minimum28⟩
    · exact ⟨4344889, rfl, minimum29⟩
    · exact ⟨4408645, rfl, minimum30⟩
    · exact ⟨25371361, rfl, minimum31⟩
    · exact ⟨26143825, rfl, minimum32⟩
    · exact ⟨33344305, rfl, minimum33⟩

end PfoertnerChecks
