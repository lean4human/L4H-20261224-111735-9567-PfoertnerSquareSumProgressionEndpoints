import SquareProgressionChecks
import Mathlib.Data.Fintype.Basic

open PfoertnerChecks

theorem progression1 : pfoertnerProgression 0 1 0 1 := by
  let pairs : Array (Nat × Nat) := ([(0, 0)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 1 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint1 : pfoertnerEnd 0 1 0 := ⟨0, 1, progression1, rfl⟩

theorem progression2 : pfoertnerProgression 0 2 0 1 := by
  let pairs : Array (Nat × Nat) := ([(0, 0), (0, 1)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 2 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint2 : pfoertnerEnd 0 2 1 := ⟨0, 1, progression2, rfl⟩

theorem progression3 : pfoertnerProgression 0 3 0 1 := by
  let pairs : Array (Nat × Nat) := ([(0, 0), (0, 1), (1, 1)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 3 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint3 : pfoertnerEnd 0 3 2 := ⟨0, 1, progression3, rfl⟩

theorem progression4 : pfoertnerProgression 0 4 1 4 := by
  let pairs : Array (Nat × Nat) := ([(0, 1), (1, 2), (0, 3), (2, 3)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 4 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint4 : pfoertnerEnd 0 4 13 := ⟨1, 4, progression4, rfl⟩

theorem progression5 : pfoertnerProgression 0 5 1 4 := by
  let pairs : Array (Nat × Nat) := ([(0, 1), (1, 2), (0, 3), (2, 3), (1, 4)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 5 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint5 : pfoertnerEnd 0 5 17 := ⟨1, 4, progression5, rfl⟩

theorem progression6 : pfoertnerProgression 0 6 1 12 := by
  let pairs : Array (Nat × Nat) := ([(0, 1), (2, 3), (0, 5), (1, 6), (0, 7), (5, 6)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 6 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint6 : pfoertnerEnd 0 6 61 := ⟨1, 12, progression6, rfl⟩
