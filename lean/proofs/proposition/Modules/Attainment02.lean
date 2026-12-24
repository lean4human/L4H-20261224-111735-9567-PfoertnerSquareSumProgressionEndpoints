import SquareProgressionChecks
import Mathlib.Data.Fintype.Basic

open PfoertnerChecks

theorem progression13 : pfoertnerProgression 1 13 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 13 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint13 : pfoertnerEnd 1 13 2225 := ⟨1217, 84, progression13, rfl⟩

theorem progression14 : pfoertnerProgression 1 14 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47), (10, 47)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 14 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint14 : pfoertnerEnd 1 14 2309 := ⟨1217, 84, progression14, rfl⟩

theorem progression15 : pfoertnerProgression 1 15 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47), (10, 47), (32, 37)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 15 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint15 : pfoertnerEnd 1 15 2393 := ⟨1217, 84, progression15, rfl⟩

theorem progression16 : pfoertnerProgression 1 16 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47), (10, 47), (32, 37), (19, 46)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 16 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint16 : pfoertnerEnd 1 16 2477 := ⟨1217, 84, progression16, rfl⟩

theorem progression17 : pfoertnerProgression 1 17 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47), (10, 47), (32, 37), (19, 46), (25, 44)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 17 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint17 : pfoertnerEnd 1 17 2561 := ⟨1217, 84, progression17, rfl⟩

theorem progression18 : pfoertnerProgression 1 18 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47), (10, 47), (32, 37), (19, 46), (25, 44), (23, 46)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 18 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint18 : pfoertnerEnd 1 18 2645 := ⟨1217, 84, progression18, rfl⟩
