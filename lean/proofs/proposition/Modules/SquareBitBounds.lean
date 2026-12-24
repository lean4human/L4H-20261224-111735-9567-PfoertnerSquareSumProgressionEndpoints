import SquareProgressionChecks
import ProgressionResidues

namespace PfoertnerChecks


def squareMask3000 : Nat := 0x222516022523002416213024130521020426212436070626122132020504162634022502132136042023020434221522162727002404132432012226112134200426160415032406320436022726110422213126010737022422122016072024122526203504152232030426122532060603130424232526142616022126220034070522132516021424022427032526300112042527102032233406072234022424132436002706020530223522172416012520332506042626100036031026142531022126322414032626030516201026070633022524102516022627122426032520152137020406302432072704122434221522132626012006330536062023132414233404162306022526032034070726130532222406142635012426122136042325032436023422130717022424332426070522102536201526162612032106332534022627122416213126060537022522330436072624112536023426152237030526322536062707132436233526172737

private theorem squaresPresent (x : Fin 55) :
    ∀ y : Fin 55, x.val^2+y.val^2 < 3000 →
      squareMask3000.testBit (x.val^2+y.val^2) = true := by
  fin_cases x <;> decide +kernel

theorem squareMask3000_complete {lo t : Nat} (bounded : t < 3000)
    (h : pfoertnerSquareSum lo t) : squareMask3000.testBit t = true := by
  obtain ⟨x,y,_,_,rfl⟩ := h
  have xBound : x < 55 := by
    have square : x^2 < 55^2 := by omega
    exact lt_of_not_ge fun h => (not_le_of_gt square) (Nat.pow_le_pow_left h _)
  have yBound : y < 55 := by
    have square : y^2 < 55^2 := by omega
    exact lt_of_not_ge fun h => (not_le_of_gt square) (Nat.pow_le_pow_left h _)
  exact squaresPresent ⟨x,xBound⟩ ⟨y,yBound⟩ bounded

def clipMask (bound : Nat) : Nat := squareMask3000 &&& (2^bound-1)

def progressionMask (mask d : Nat) : Nat → Nat
  | 0 => mask
  | k+1 => mask &&& (progressionMask mask d k >>> d)

theorem progressionMask_has_start (mask d a k : Nat)
    (terms : ∀ i ≤ k, mask.testBit (a+i*d) = true) :
    (progressionMask mask d k).testBit a = true := by
  induction k generalizing a with
  | zero => simpa [progressionMask] using terms 0 (by decide)
  | succ k ih =>
    rw [progressionMask, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    constructor
    · simpa using terms 0 (by omega)
    · apply ih
      intro i hi
      have step := terms (i+1) (by omega)
      rwa [Nat.add_mul, one_mul, show a+(i*d+d)=d+a+i*d by omega] at step

theorem exclude_smaller_by_masks {lo n m step : Nat} (hn : 2 ≤ n) (hm : m ≤ 3000)
    (stepPos : 0 < step) (divides : ∀ a d, pfoertnerProgression lo n a d → step ∣ d)
    (checked : ∀ j : Fin (m/(n-1)/step+1), 0 < j.val →
      progressionMask (clipMask m) (step*j.val) (n-1) = 0)
    (attains : pfoertnerEnd lo n m) : pfoertnerMinimum lo n m := by
  refine ⟨attains, ?_⟩
  intro smaller existsEnd
  by_contra! lt
  obtain ⟨a,d,valid,rfl⟩ := existsEnd
  obtain ⟨j,rfl⟩ := divides a d valid
  have dBound : step*j ≤ m/(n-1) := (Nat.le_div_iff_mul_le (by omega : 0 < n-1)).mpr
    (by rw [Nat.mul_comm]; omega)
  have jBound : j < m/(n-1)/step+1 := by
    have le := (Nat.le_div_iff_mul_le stepPos).mpr (by simpa [Nat.mul_comm] using dBound)
    omega
  have jPos : 0 < j := by
    apply Nat.pos_of_ne_zero
    intro hzero
    simpa [hzero] using valid.1
  have hit := progressionMask_has_start (clipMask m) (step*j) a (n-1) (by
    intro i hi
    have tBound : a+i*(step*j) < m :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) lt
    simp only [clipMask, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨squareMask3000_complete (by omega) (valid.2 i (by omega)), tBound⟩)
  have zero := checked ⟨j,jBound⟩ jPos
  rw [zero] at hit
  simp at hit

end PfoertnerChecks
