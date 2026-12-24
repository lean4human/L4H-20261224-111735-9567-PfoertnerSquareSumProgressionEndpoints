import LaneMasks

namespace PfoertnerChecks

def primitiveLane (r : Nat) : Bool :=
  ((r%4 == 1) || (r%4 == 2)) && (r%3 != 0) && (r%7 != 0) && (r%11 != 0)

def laterEndpoints : List (Nat × Nat) :=
  [(28,4281133),(29,4344889),(30,4408645),(31,25371361),(32,26143825),(33,33344305)]

def laneCheck (mask r j : Nat) : Bool :=
  let d := j+1
  let firstHits := progressionMaskFast mask d 5 28
  if firstHits = 0 then true else
    laterEndpoints.all (fun (n,bound) =>
      let startsBelow := ((bound+923-r)/924)-(n-1)*d
      let suffix := progressionMaskFast mask d 3 (n-27)
      ((firstHits &&& (suffix >>> (27*d))) &&& ((1 <<< startsBelow)-1)) == 0)

def laterMask (r : Nat) : Nat :=
  sumLaneMask 13 r &&& ((1 <<< ((33344305+923-r)/924))-1)

def scanLaterLane (r : Nat) : Bool :=
  (List.range 1337).all (laneCheck (laterMask r) r)

def scanLaneRange (offset count : Nat) : Bool :=
  (List.range count).all fun i => !primitiveLane (offset+i) || scanLaterLane (offset+i)

theorem checked_lane_of_range {r offset count : Nat} (checked : scanLaneRange offset count = true)
    (lo : offset ≤ r) (hi : r < offset+count) (primitive : primitiveLane r = true) :
    scanLaterLane r = true := by
  have h := List.all_eq_true.mp checked (r-offset) (List.mem_range.mpr (by omega))
  simpa [show offset+(r-offset)=r by omega, primitive] using h

theorem join_lane_ranges {offset a b : Nat} (left : scanLaneRange offset a = true)
    (right : scanLaneRange (offset+a) b = true) :
    scanLaneRange offset (a+b) = true := by
  unfold scanLaneRange
  apply List.all_eq_true.mpr
  intro i hi
  have lt := List.mem_range.mp hi
  by_cases first : i < a
  · exact List.all_eq_true.mp left i (List.mem_range.mpr first)
  · have tail := List.all_eq_true.mp right (i-a) (List.mem_range.mpr (by omega))
    simpa [show offset+a+(i-a)=offset+i by omega] using tail

end PfoertnerChecks
