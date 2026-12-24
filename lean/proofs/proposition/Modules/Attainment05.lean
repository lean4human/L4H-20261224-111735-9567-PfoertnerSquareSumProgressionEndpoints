import SquareProgressionChecks
import Mathlib.Data.Fintype.Basic

open PfoertnerChecks

theorem progression31 : pfoertnerProgression 1 31 2197441 772464 := by
  let pairs : Array (Nat × Nat) := ([(100, 1479), (264, 1703), (945, 1688), (233, 2112), (831, 2144), (985, 2256), (649, 2532), (1640, 2217), (1913, 2172), (71, 3024), (1080, 2959), (924, 3137), (1945, 2772), (1127, 3312), (1876, 3081), (1545, 3376), (852, 3719), (2760, 2777), (2532, 3113), (1001, 3984), (364, 4185), (496, 4263), (335, 4368), (33, 4468), (2169, 4004), (2304, 4025), (112, 4719), (2305, 4212), (2448, 4223), (3444, 3569), (1860, 4681)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 31 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint31 : pfoertnerEnd 1 31 25371361 := ⟨2197441, 772464, progression31, rfl⟩

theorem progression32 : pfoertnerProgression 1 32 2197441 772464 := by
  let pairs : Array (Nat × Nat) := ([(100, 1479), (264, 1703), (945, 1688), (233, 2112), (831, 2144), (985, 2256), (649, 2532), (1640, 2217), (1913, 2172), (71, 3024), (1080, 2959), (924, 3137), (1945, 2772), (1127, 3312), (1876, 3081), (1545, 3376), (852, 3719), (2760, 2777), (2532, 3113), (1001, 3984), (364, 4185), (496, 4263), (335, 4368), (33, 4468), (2169, 4004), (2304, 4025), (112, 4719), (2305, 4212), (2448, 4223), (3444, 3569), (1860, 4681), (516, 5087)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 32 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint32 : pfoertnerEnd 1 32 26143825 := ⟨2197441, 772464, progression32, rfl⟩

theorem progression33 : pfoertnerProgression 1 33 6940081 825132 := by
  let pairs : Array (Nat × Nat) := ([(1041, 2420), (362, 2763), (131, 2928), (946, 2919), (1353, 2900), (1750, 2829), (1252, 3213), (1233, 3346), (1076, 3519), (2485, 2862), (2576, 2925), (23, 4002), (84, 4103), (691, 4146), (923, 4200), (2015, 3906), (7, 4488), (581, 4542), (604, 4629), (758, 4695), (2345, 4236), (1027, 4818), (2091, 4552), (1274, 4929), (343, 5160), (2059, 4830), (77, 5328), (1198, 5271), (156, 5479), (1395, 5378), (2595, 4996), (1087, 5598), (1692, 5521)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 33 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint33 : pfoertnerEnd 1 33 33344305 := ⟨6940081, 825132, progression33, rfl⟩
