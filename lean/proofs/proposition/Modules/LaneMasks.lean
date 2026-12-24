import GeneratedSquareMasks

namespace PfoertnerChecks

def rootOffsets : Nat → List Nat
  | 0 => [0]
  | 1 => [1, 43, 155, 197, 265, 307, 419, 461]
  | 4 => [2, 68, 86, 152, 310, 376, 394, 460]
  | 9 => [3, 129, 333, 459]
  | 16 => [4, 136, 158, 172, 290, 304, 326, 458]
  | 25 => [5, 61, 149, 215, 247, 313, 401, 457]
  | 36 => [6, 204, 258, 456]
  | 37 => [31, 53, 101, 185, 277, 361, 409, 431]
  | 49 => [7, 161, 301, 455]
  | 60 => [114, 180, 282, 348]
  | 64 => [8, 118, 146, 190, 272, 316, 344, 454]
  | 81 => [9, 75, 387, 453]
  | 88 => [44, 110, 352, 418]
  | 93 => [81, 213, 249, 381]
  | 100 => [10, 32, 122, 164, 298, 340, 430, 452]
  | 121 => [11, 143, 319, 451]
  | 133 => [133, 175, 287, 329]
  | 141 => [69, 195, 267, 393]
  | 144 => [12, 54, 408, 450]
  | 148 => [62, 92, 106, 202, 260, 356, 370, 400]
  | 165 => [33, 429]
  | 168 => [126, 336]
  | 169 => [13, 97, 167, 211, 251, 295, 365, 449]
  | 177 => [45, 87, 375, 417]
  | 196 => [14, 140, 322, 448]
  | 225 => [15, 183, 279, 447]
  | 232 => [34, 76, 188, 230, 232, 274, 386, 428]
  | 240 => [102, 228, 234, 360]
  | 253 => [55, 209, 253, 407]
  | 256 => [16, 82, 170, 226, 236, 292, 380, 446]
  | 268 => [46, 130, 178, 200, 262, 284, 332, 416]
  | 273 => [63, 399]
  | 280 => [70, 224, 238, 392]
  | 289 => [17, 115, 137, 193, 269, 325, 347, 445]
  | 301 => [35, 119, 343, 427]
  | 309 => [111, 153, 309, 351]
  | 312 => [156, 222, 240, 306]
  | 324 => [18, 150, 312, 444]
  | 333 => [93, 159, 303, 369]
  | 345 => [123, 207, 255, 339]
  | 352 => [88, 220, 242, 374]
  | 357 => [147, 315]
  | 361 => [19, 47, 107, 173, 289, 355, 415, 443]
  | 364 => [56, 98, 364, 406]
  | 372 => [36, 162, 300, 426]
  | 385 => [77, 385]
  | 396 => [198, 264]
  | 400 => [20, 64, 134, 218, 244, 328, 398, 442]
  | 408 => [144, 186, 276, 318]
  | 421 => [71, 83, 127, 181, 281, 335, 379, 391]
  | 429 => [165, 297]
  | 441 => [21, 441]
  | 445 => [37, 103, 191, 205, 257, 271, 359, 425]
  | 456 => [48, 216, 246, 414]
  | 477 => [57, 141, 321, 405]
  | 484 => [22, 176, 286, 440]
  | 504 => [168, 294]
  | 520 => [38, 94, 116, 214, 248, 346, 368, 424]
  | 529 => [23, 65, 89, 131, 331, 373, 397, 439]
  | 532 => [112, 196, 266, 350]
  | 540 => [78, 120, 342, 384]
  | 553 => [49, 203, 259, 413]
  | 561 => [99, 363]
  | 564 => [72, 138, 324, 390]
  | 576 => [24, 108, 354, 438]
  | 588 => [84, 378]
  | 592 => [58, 124, 184, 212, 250, 278, 338, 404]
  | 597 => [39, 171, 291, 423]
  | 609 => [189, 273]
  | 616 => [154, 308]
  | 625 => [25, 151, 157, 179, 283, 305, 311, 437]
  | 652 => [50, 104, 148, 160, 302, 314, 358, 412]
  | 660 => [66, 396]
  | 669 => [135, 201, 261, 327]
  | 672 => [210, 252]
  | 676 => [26, 40, 128, 194, 268, 334, 422, 436]
  | 693 => [231]
  | 697 => [79, 145, 163, 229, 233, 299, 317, 383]
  | 708 => [90, 174, 288, 372]
  | 709 => [59, 73, 95, 227, 235, 367, 389, 403]
  | 729 => [27, 225, 237, 435]
  | 753 => [51, 117, 345, 411]
  | 757 => [41, 85, 113, 223, 239, 349, 377, 421]
  | 760 => [100, 142, 166, 208, 254, 296, 320, 362]
  | 781 => [121, 187, 275, 341]
  | 784 => [28, 182, 280, 434]
  | 792 => [132, 330]
  | 793 => [67, 109, 199, 221, 241, 263, 353, 395]
  | 828 => [60, 192, 270, 402]
  | 837 => [177, 219, 243, 285]
  | 840 => [42, 420]
  | 841 => [29, 125, 139, 169, 293, 323, 337, 433]
  | 856 => [52, 74, 80, 206, 256, 382, 388, 410]
  | 861 => [105, 357]
  | 889 => [91, 217, 245, 371]
  | 900 => [30, 96, 366, 432]
  | _ => []

private theorem rootOffset_mem : ∀ x : Fin 462, x.val ∈ rootOffsets ((x.val*x.val)%924) := by
  decide +kernel

private theorem square_period (x k : Nat) :
    ((x+462*k)*(x+462*k))%924 = (x*x)%924 := by
  rw [show (x+462*k)*(x+462*k) = x*x+924*(x*k+231*k*k) by ring]
  omega

def squareLaneMask (blocks r : Nat) : Nat :=
  (rootOffsets r).foldl (fun total offset =>
    total ||| (List.range blocks).foldl (fun mask k =>
      let y := offset+462*k
      mask ||| (1 <<< ((y*y)/924))) 0) 0

private theorem squareLaneMask_has (blocks offset k : Nat)
    (ho : offset < 462) (hk : k < blocks) :
    let y := offset+462*k
    (squareLaneMask blocks ((offset*offset)%924)).testBit ((y*y)/924) = true := by
  intro y
  unfold squareLaneMask
  apply fold_mask_testBit
  refine Or.inr ⟨offset, rootOffset_mem ⟨offset,ho⟩, ?_⟩
  apply fold_mask_testBit
  exact Or.inr ⟨k, List.mem_range.mpr hk, by simp [y]⟩

def sumLaneMask (blocks r : Nat) : Nat :=
  (List.range 462).foldl (fun total offset =>
    let rx := (offset*offset)%924
    let ry := (r+924-rx)%924
    let other := squareLaneMask blocks ry
    total ||| if other = 0 then 0 else
      (List.range blocks).foldl (fun mask k =>
        let x := offset+462*k
        mask ||| (other <<< ((x*x)/924+(rx+ry)/924))) 0) 0

theorem sumLaneMask_complete {lo t blocks : Nat} (rootBound : t < (462*blocks)^2)
    (h : pfoertnerSquareSum lo t) :
    (sumLaneMask blocks (t%924)).testBit (t/924) = true := by
  obtain ⟨x,y,_,_,rfl⟩ := h
  have hx : x < 462*blocks :=
    lt_of_not_ge fun h => not_le_of_gt rootBound
      ((Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _))
  have hy : y < 462*blocks :=
    lt_of_not_ge fun h => not_le_of_gt rootBound
      ((Nat.pow_le_pow_left h 2).trans (Nat.le_add_left _ _))
  have rxEq := square_period (x%462) (x/462)
  rw [show x%462+462*(x/462)=x by omega] at rxEq
  have ryEq := square_period (y%462) (y/462)
  rw [show y%462+462*(y/462)=y by omega] at ryEq
  have other := squareLaneMask_has blocks (y%462) (y/462) (by omega) (by omega)
  dsimp only at other
  rw [show y%462+462*(y/462)=y by omega, ← ryEq] at other
  have yResidue : ((x^2+y^2)%924+924-(x%462*(x%462))%924)%924 = (y*y)%924 := by
    rw [← rxEq, pow_two, pow_two, Nat.add_mod]
    omega
  unfold sumLaneMask
  apply fold_mask_testBit
  refine Or.inr ⟨x%462, List.mem_range.mpr (by omega), ?_⟩
  change (if squareLaneMask blocks (((x^2+y^2)%924+924-(x%462*(x%462))%924)%924) = 0 then 0 else
      (List.range blocks).foldl (fun mask k =>
        let u := x%462+462*k
        mask ||| (squareLaneMask blocks (((x^2+y^2)%924+924-(x%462*(x%462))%924)%924) <<<
          ((u*u)/924+((x%462*(x%462))%924+((x^2+y^2)%924+924-(x%462*(x%462))%924)%924)/924))) 0
      ).testBit ((x^2+y^2)/924) = true
  rw [yResidue, ← rxEq]
  have notEmpty : squareLaneMask blocks ((y*y)%924) ≠ 0 := by
    intro zero
    simp [zero] at other
  simp only [notEmpty, ite_false]
  apply fold_mask_testBit
  refine Or.inr ⟨x/462, List.mem_range.mpr (by omega), ?_⟩
  rw [show x%462+462*(x/462)=x by omega]
  rw [Nat.testBit_shiftLeft]
  rw [pow_two, pow_two]
  have quotient : (x*x+y*y)/924 = (x*x)/924+((x*x)%924+(y*y)%924)/924+(y*y)/924 := by
    omega
  simp [quotient, other]

end PfoertnerChecks
