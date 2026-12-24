import SquareProgressionChecks
import Mathlib.Data.Fintype.Basic

open PfoertnerChecks

theorem progression19 : pfoertnerProgression 1 19 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47), (10, 47), (32, 37), (19, 46), (25, 44), (23, 46), (5, 52)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 19 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint19 : pfoertnerEnd 1 19 2729 := ⟨1217, 84, progression19, rfl⟩

theorem progression20 : pfoertnerProgression 1 20 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47), (10, 47), (32, 37), (19, 46), (25, 44), (23, 46), (5, 52), (2, 53)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 20 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint20 : pfoertnerEnd 1 20 2813 := ⟨1217, 84, progression20, rfl⟩

theorem progression21 : pfoertnerProgression 1 21 1217 84 := by
  let pairs : Array (Nat × Nat) := ([(16, 31), (25, 26), (4, 37), (5, 38), (23, 32), (26, 31), (11, 40), (19, 38), (17, 40), (23, 38), (11, 44), (5, 46), (4, 47), (10, 47), (32, 37), (19, 46), (25, 44), (23, 46), (5, 52), (2, 53), (31, 44)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 21 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint21 : pfoertnerEnd 1 21 2897 := ⟨1217, 84, progression21, rfl⟩

theorem progression22 : pfoertnerProgression 1 22 13421 2772 := by
  let pairs : Array (Nat × Nat) := ([(14, 115), (8, 127), (14, 137), (91, 116), (22, 155), (41, 160), (98, 143), (8, 181), (109, 154), (55, 188), (71, 190), (52, 203), (74, 203), (76, 209), (50, 223), (155, 176), (157, 182), (104, 223), (154, 199), (133, 220), (94, 245), (148, 223)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 22 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint22 : pfoertnerEnd 1 22 71633 := ⟨13421, 2772, progression22, rfl⟩

theorem progression23 : pfoertnerProgression 1 23 12037 21252 := by
  let pairs : Array (Nat × Nat) := ([(74, 81), (117, 140), (150, 179), (63, 268), (18, 311), (224, 261), (110, 357), (40, 399), (63, 422), (51, 448), (291, 374), (28, 495), (105, 506), (312, 437), (107, 546), (84, 569), (63, 590), (235, 564), (38, 627), (33, 644), (126, 649), (52, 675), (59, 690)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 23 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint23 : pfoertnerEnd 1 23 479581 := ⟨12037, 21252, progression23, rfl⟩

theorem progression24 : pfoertnerProgression 1 24 175649 21252 := by
  let pairs : Array (Nat × Nat) := ([(100, 407), (190, 401), (8, 467), (146, 467), (121, 496), (170, 503), (85, 544), (187, 538), (76, 583), (401, 454), (355, 512), (190, 611), (247, 608), (55, 670), (316, 611), (85, 698), (55, 716), (223, 698), (316, 677), (454, 611), (8, 775), (146, 775), (467, 652), (43, 814)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 24 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint24 : pfoertnerEnd 1 24 664445 := ⟨175649, 21252, progression24, rfl⟩
