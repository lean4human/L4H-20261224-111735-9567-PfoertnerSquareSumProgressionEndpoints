import SquareProgressionChecks
import Mathlib.Data.Fintype.Basic

open PfoertnerChecks

theorem progression7 : pfoertnerProgression 0 7 1 12 := by
  let pairs : Array (Nat × Nat) := ([(0, 1), (2, 3), (0, 5), (1, 6), (0, 7), (5, 6), (3, 8)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 7 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint7 : pfoertnerEnd 0 7 73 := ⟨1, 12, progression7, rfl⟩

theorem progression8 : pfoertnerProgression 0 8 1 12 := by
  let pairs : Array (Nat × Nat) := ([(0, 1), (2, 3), (0, 5), (1, 6), (0, 7), (5, 6), (3, 8), (2, 9)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 8 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint8 : pfoertnerEnd 0 8 85 := ⟨1, 12, progression8, rfl⟩

theorem progression9 : pfoertnerProgression 0 9 1 12 := by
  let pairs : Array (Nat × Nat) := ([(0, 1), (2, 3), (0, 5), (1, 6), (0, 7), (5, 6), (3, 8), (2, 9), (4, 9)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 9 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint9 : pfoertnerEnd 0 9 97 := ⟨1, 12, progression9, rfl⟩

theorem progression10 : pfoertnerProgression 0 10 1 12 := by
  let pairs : Array (Nat × Nat) := ([(0, 1), (2, 3), (0, 5), (1, 6), (0, 7), (5, 6), (3, 8), (2, 9), (4, 9), (3, 10)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 10 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint10 : pfoertnerEnd 0 10 109 := ⟨1, 12, progression10, rfl⟩

theorem progression11 : pfoertnerProgression 0 11 1 12 := by
  let pairs : Array (Nat × Nat) := ([(0, 1), (2, 3), (0, 5), (1, 6), (0, 7), (5, 6), (3, 8), (2, 9), (4, 9), (3, 10), (0, 11)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 11 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint11 : pfoertnerEnd 0 11 121 := ⟨1, 12, progression11, rfl⟩

theorem progression12 : pfoertnerProgression 0 12 37 84 := by
  let pairs : Array (Nat × Nat) := ([(1, 6), (0, 11), (3, 14), (0, 17), (7, 18), (4, 21), (10, 21), (0, 25), (15, 22), (3, 28), (6, 29), (0, 31)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 12 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint12 : pfoertnerEnd 0 12 961 := ⟨37, 84, progression12, rfl⟩

theorem squareSum1045_false : ¬pfoertnerSquareSum 0 1045 := by
  intro contrary
  have check := squareSumCheck_complete contrary
  have no : squareSumCheck 0 1045 = false := by decide +kernel
  rw [no] at check
  contradiction
