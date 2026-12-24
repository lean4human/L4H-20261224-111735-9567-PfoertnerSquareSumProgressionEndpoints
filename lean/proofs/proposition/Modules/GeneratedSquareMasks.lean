import SquareBitBounds

namespace PfoertnerChecks

theorem fold_mask_testBit {α : Type} (part : α → Nat) (items : List α) (initial bit : Nat)
    (hit : initial.testBit bit = true ∨ ∃ item ∈ items, (part item).testBit bit = true) :
    (items.foldl (fun mask item => mask ||| part item) initial).testBit bit = true := by
  induction items generalizing initial with
  | nil => simpa using hit
  | cons head tail ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases hit with old | ⟨item, membership, value⟩
    · exact Or.inl (by simp [Nat.testBit_or, old])
    · rcases List.mem_cons.mp membership with rfl | later
      · exact Or.inl (by simp [Nat.testBit_or, value])
      · exact Or.inr ⟨item, later, value⟩

def rootBits (roots : Nat) : Nat :=
  (List.range roots).foldl (fun mask x => mask ||| (1 <<< (x*x))) 0

def sumBits (roots : Nat) : Nat :=
  let squares := rootBits roots
  (List.range roots).foldl (fun mask x => mask ||| (squares <<< (x*x))) 0

theorem sumBits_complete {lo t roots : Nat} (rootBound : t < roots^2)
    (h : pfoertnerSquareSum lo t) : (sumBits roots).testBit t = true := by
  obtain ⟨x,y,_,_,rfl⟩ := h
  have hx : x < roots :=
    lt_of_not_ge fun h => not_le_of_gt rootBound
      ((Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _))
  have hy : y < roots :=
    lt_of_not_ge fun h => not_le_of_gt rootBound
      ((Nat.pow_le_pow_left h 2).trans (Nat.le_add_left _ _))
  unfold sumBits
  apply fold_mask_testBit
  refine Or.inr ⟨x, List.mem_range.mpr hx, ?_⟩
  simp only [Nat.testBit_shiftLeft, pow_two, Nat.le_add_right, Nat.add_sub_cancel_left,
    Bool.true_and, decide_true]
  unfold rootBits
  apply fold_mask_testBit
  refine Or.inr ⟨y, List.mem_range.mpr hy, ?_⟩
  simp

def generatedMask (roots bound : Nat) : Nat := sumBits roots &&& ((1 <<< bound)-1)

theorem generatedMask_complete {lo roots bound t : Nat} (covered : bound ≤ roots^2)
    (bounded : t < bound) (h : pfoertnerSquareSum lo t) : (generatedMask roots bound).testBit t = true := by
  simp only [generatedMask, Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨sumBits_complete (bounded.trans_le covered) h, bounded⟩

def progressionMaskFast (mask d : Nat) : Nat → Nat → Nat
  | 0, _ => mask
  | level+1, n =>
    if n ≤ 1 then mask else
      let h := n/2
      let half := progressionMaskFast mask d level h
      let even := half &&& (half >>> (h*d))
      if n % 2 = 0 then even else even &&& (mask >>> ((2*h)*d))

theorem progressionMaskFast_has_start (mask d a level n : Nat) (hn : 0 < n)
    (terms : ∀ i < n, mask.testBit (a+i*d) = true) :
    (progressionMaskFast mask d level n).testBit a = true := by
  induction level generalizing n a with
  | zero => simpa [progressionMaskFast] using terms 0 hn
  | succ level ih =>
    simp only [progressionMaskFast]
    split
    · simpa using terms 0 hn
    · rename_i hLarge
      have first := ih a (n/2) (by omega) (fun i hi => terms i (by omega))
      have second := ih (n/2*d+a) (n/2) (by omega) (by
        intro i hi
        have term := terms (n/2+i) (by omega)
        rwa [Nat.add_mul, show a+(n/2*d+i*d)=n/2*d+a+i*d by omega] at term)
      split
      · simp [Nat.testBit_and, Nat.testBit_shiftRight, first, second]
      · have last := terms (2*(n/2)) (by omega)
        rw [Nat.add_comm a] at last
        simp [Nat.testBit_and, Nat.testBit_shiftRight, first, second, last]

def noSmallerGenerated (roots bound n step : Nat) : Bool :=
  let mask := generatedMask roots bound
  (List.range ((bound-1)/(n-1)/step)).all (fun j =>
    progressionMaskFast mask (step*(j+1)) 6 n == 0)

end PfoertnerChecks
