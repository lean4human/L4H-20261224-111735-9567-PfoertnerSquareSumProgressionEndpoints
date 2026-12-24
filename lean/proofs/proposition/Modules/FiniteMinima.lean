import FiniteMinimumBase
import Attainment03

namespace PfoertnerChecks

theorem step_lower {p d : Nat} (hd : 0 < d) (h : p ∣ d) : p ≤ d := Nat.le_of_dvd hd h

theorem minimum5 : pfoertnerMinimum 0 5 17 :=
  minimum_from_prefix (s := 4) (by decide) (by decide) minimum4
    (fun _ _ h => step_lower h.1 (step_div_four (by decide) h)) endpoint5 rfl

theorem minimum7 : pfoertnerMinimum 0 7 73 :=
  minimum_from_prefix (s := 12) (by decide) (by decide) minimum6
    (fun _ _ h => step_lower h.1 (step_div_twelve (by decide) h)) endpoint7 rfl

theorem minimum8 : pfoertnerMinimum 0 8 85 :=
  minimum_from_prefix (s := 12) (by decide) (by decide) minimum6
    (fun _ _ h => step_lower h.1 (step_div_twelve (by decide) h)) endpoint8 rfl

theorem minimum9 : pfoertnerMinimum 0 9 97 :=
  minimum_from_prefix (s := 12) (by decide) (by decide) minimum6
    (fun _ _ h => step_lower h.1 (step_div_twelve (by decide) h)) endpoint9 rfl

theorem minimum10 : pfoertnerMinimum 0 10 109 :=
  minimum_from_prefix (s := 12) (by decide) (by decide) minimum6
    (fun _ _ h => step_lower h.1 (step_div_twelve (by decide) h)) endpoint10 rfl

theorem minimum11 : pfoertnerMinimum 0 11 121 :=
  minimum_from_prefix (s := 12) (by decide) (by decide) minimum6
    (fun _ _ h => step_lower h.1 (step_div_twelve (by decide) h)) endpoint11 rfl

theorem minimum14 : pfoertnerMinimum 0 14 2309 :=
  minimum_from_prefix (s := 84) (by decide) (by decide) minimum13
    (fun _ _ h => step_lower h.1 (step_div_eightyFour (by decide) h)) (endpoint_weaken (by decide) endpoint14) rfl

theorem minimum15 : pfoertnerMinimum 0 15 2393 :=
  minimum_from_prefix (s := 84) (by decide) (by decide) minimum13
    (fun _ _ h => step_lower h.1 (step_div_eightyFour (by decide) h)) (endpoint_weaken (by decide) endpoint15) rfl

theorem minimum16 : pfoertnerMinimum 0 16 2477 :=
  minimum_from_prefix (s := 84) (by decide) (by decide) minimum13
    (fun _ _ h => step_lower h.1 (step_div_eightyFour (by decide) h)) (endpoint_weaken (by decide) endpoint16) rfl

theorem minimum17 : pfoertnerMinimum 0 17 2561 :=
  minimum_from_prefix (s := 84) (by decide) (by decide) minimum13
    (fun _ _ h => step_lower h.1 (step_div_eightyFour (by decide) h)) (endpoint_weaken (by decide) endpoint17) rfl

theorem minimum18 : pfoertnerMinimum 0 18 2645 :=
  minimum_from_prefix (s := 84) (by decide) (by decide) minimum13
    (fun _ _ h => step_lower h.1 (step_div_eightyFour (by decide) h)) (endpoint_weaken (by decide) endpoint18) rfl

theorem minimum19 : pfoertnerMinimum 0 19 2729 :=
  minimum_from_prefix (s := 84) (by decide) (by decide) minimum13
    (fun _ _ h => step_lower h.1 (step_div_eightyFour (by decide) h)) (endpoint_weaken (by decide) endpoint19) rfl

theorem minimum20 : pfoertnerMinimum 0 20 2813 :=
  minimum_from_prefix (s := 84) (by decide) (by decide) minimum13
    (fun _ _ h => step_lower h.1 (step_div_eightyFour (by decide) h)) (endpoint_weaken (by decide) endpoint20) rfl

theorem minimum21 : pfoertnerMinimum 0 21 2897 :=
  minimum_from_prefix (s := 84) (by decide) (by decide) minimum13
    (fun _ _ h => step_lower h.1 (step_div_eightyFour (by decide) h)) (endpoint_weaken (by decide) endpoint21) rfl

theorem endpoints_minimal_through21 (n : Nat) (positive : 1 ≤ n) (bounded : n ≤ 21) :
    ∃ m, pfoertnerEndpoints[n-1]? = some m ∧ pfoertnerMinimum 0 n m := by
  interval_cases n
  · exact ⟨0, rfl, minimum1⟩
  · exact ⟨1, rfl, minimum2⟩
  · exact ⟨2, rfl, minimum3⟩
  · exact ⟨13, rfl, minimum4⟩
  · exact ⟨17, rfl, minimum5⟩
  · exact ⟨61, rfl, minimum6⟩
  · exact ⟨73, rfl, minimum7⟩
  · exact ⟨85, rfl, minimum8⟩
  · exact ⟨97, rfl, minimum9⟩
  · exact ⟨109, rfl, minimum10⟩
  · exact ⟨121, rfl, minimum11⟩
  · exact ⟨961, rfl, minimum12⟩
  · exact ⟨2225, rfl, minimum13⟩
  · exact ⟨2309, rfl, minimum14⟩
  · exact ⟨2393, rfl, minimum15⟩
  · exact ⟨2477, rfl, minimum16⟩
  · exact ⟨2561, rfl, minimum17⟩
  · exact ⟨2645, rfl, minimum18⟩
  · exact ⟨2729, rfl, minimum19⟩
  · exact ⟨2813, rfl, minimum20⟩
  · exact ⟨2897, rfl, minimum21⟩

theorem equal_minima_through21 (n : Nat) (start : 13 ≤ n) (stop : n ≤ 21) :
    ∃ m, pfoertnerMinimum 0 n m ∧ pfoertnerMinimum 1 n m := by
  interval_cases n
  · exact ⟨2225, minimum13, endpoint13,
      fun t ht => minimum13.2 t (endpoint_weaken (by decide) ht)⟩
  · exact ⟨2309, minimum14, endpoint14,
      fun t ht => minimum14.2 t (endpoint_weaken (by decide) ht)⟩
  · exact ⟨2393, minimum15, endpoint15,
      fun t ht => minimum15.2 t (endpoint_weaken (by decide) ht)⟩
  · exact ⟨2477, minimum16, endpoint16,
      fun t ht => minimum16.2 t (endpoint_weaken (by decide) ht)⟩
  · exact ⟨2561, minimum17, endpoint17,
      fun t ht => minimum17.2 t (endpoint_weaken (by decide) ht)⟩
  · exact ⟨2645, minimum18, endpoint18,
      fun t ht => minimum18.2 t (endpoint_weaken (by decide) ht)⟩
  · exact ⟨2729, minimum19, endpoint19,
      fun t ht => minimum19.2 t (endpoint_weaken (by decide) ht)⟩
  · exact ⟨2813, minimum20, endpoint20,
      fun t ht => minimum20.2 t (endpoint_weaken (by decide) ht)⟩
  · exact ⟨2897, minimum21, endpoint21,
      fun t ht => minimum21.2 t (endpoint_weaken (by decide) ht)⟩


end PfoertnerChecks
