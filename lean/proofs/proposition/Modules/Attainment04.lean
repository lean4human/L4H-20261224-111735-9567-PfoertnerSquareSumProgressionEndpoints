import SquareProgressionChecks
import Mathlib.Data.Fintype.Basic

open PfoertnerChecks

theorem progression25 : pfoertnerProgression 1 25 175649 21252 := by
  let pairs : Array (Nat × Nat) := ([(100, 407), (190, 401), (8, 467), (146, 467), (121, 496), (170, 503), (85, 544), (187, 538), (76, 583), (401, 454), (355, 512), (190, 611), (247, 608), (55, 670), (316, 611), (85, 698), (55, 716), (223, 698), (316, 677), (454, 611), (8, 775), (146, 775), (467, 652), (43, 814), (289, 776)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 25 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint25 : pfoertnerEnd 1 25 685697 := ⟨175649, 21252, progression25, rfl⟩

theorem progression26 : pfoertnerProgression 1 26 79025 42504 := by
  let pairs : Array (Nat × Nat) := ([(8, 281), (77, 340), (148, 377), (56, 451), (55, 496), (32, 539), (143, 560), (28, 613), (199, 616), (280, 619), (217, 676), (188, 715), (28, 767), (539, 584), (41, 820), (133, 836), (308, 815), (77, 892), (71, 916), (176, 925), (151, 952), (547, 820), (8, 1007), (704, 749), (140, 1039), (56, 1067)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 26 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint26 : pfoertnerEnd 1 26 1141625 := ⟨79025, 42504, progression26, rfl⟩

theorem progression27 : pfoertnerProgression 1 27 79025 42504 := by
  let pairs : Array (Nat × Nat) := ([(8, 281), (77, 340), (148, 377), (56, 451), (55, 496), (32, 539), (143, 560), (28, 613), (199, 616), (280, 619), (217, 676), (188, 715), (28, 767), (539, 584), (41, 820), (133, 836), (308, 815), (77, 892), (71, 916), (176, 925), (151, 952), (547, 820), (8, 1007), (704, 749), (140, 1039), (56, 1067), (473, 980)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 27 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint27 : pfoertnerEnd 1 27 1184129 := ⟨79025, 42504, progression27, rfl⟩

theorem progression28 : pfoertnerProgression 1 28 2559721 63756 := by
  let pairs : Array (Nat × Nat) := ([(1011, 1240), (186, 1609), (668, 1497), (45, 1658), (389, 1632), (74, 1695), (1044, 1361), (507, 1658), (925, 1488), (25, 1770), (216, 1775), (246, 1789), (272, 1803), (718, 1695), (87, 1856), (619, 1770), (531, 1816), (722, 1767), (1145, 1548), (186, 1933), (965, 1704), (1086, 1649), (232, 1977), (78, 2005), (349, 1992), (711, 1910), (304, 2031), (738, 1933)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 28 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint28 : pfoertnerEnd 1 28 4281133 := ⟨2559721, 63756, progression28, rfl⟩

theorem progression29 : pfoertnerProgression 1 29 2559721 63756 := by
  let pairs : Array (Nat × Nat) := ([(1011, 1240), (186, 1609), (668, 1497), (45, 1658), (389, 1632), (74, 1695), (1044, 1361), (507, 1658), (925, 1488), (25, 1770), (216, 1775), (246, 1789), (272, 1803), (718, 1695), (87, 1856), (619, 1770), (531, 1816), (722, 1767), (1145, 1548), (186, 1933), (965, 1704), (1086, 1649), (232, 1977), (78, 2005), (349, 1992), (711, 1910), (304, 2031), (738, 1933), (780, 1933)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 29 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint29 : pfoertnerEnd 1 29 4344889 := ⟨2559721, 63756, progression29, rfl⟩

theorem progression30 : pfoertnerProgression 1 30 2559721 63756 := by
  let pairs : Array (Nat × Nat) := ([(1011, 1240), (186, 1609), (668, 1497), (45, 1658), (389, 1632), (74, 1695), (1044, 1361), (507, 1658), (925, 1488), (25, 1770), (216, 1775), (246, 1789), (272, 1803), (718, 1695), (87, 1856), (619, 1770), (531, 1816), (722, 1767), (1145, 1548), (186, 1933), (965, 1704), (1086, 1649), (232, 1977), (78, 2005), (349, 1992), (711, 1910), (304, 2031), (738, 1933), (780, 1933), (106, 2097)] : List (Nat × Nat)).toArray
  exact progression_from_pairs (fun i : Fin 30 => pairs.getD i.val (0, 0))
    (by decide) (by decide +kernel)

theorem endpoint30 : pfoertnerEnd 1 30 4408645 := ⟨2559721, 63756, progression30, rfl⟩
