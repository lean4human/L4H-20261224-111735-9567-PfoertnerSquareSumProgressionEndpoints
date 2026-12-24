import Target
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

namespace PfoertnerChecks

def squareResidueEight (m : Nat) : Prop :=
  m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5

private theorem squareResidueEight_fin :
    ∀ x y : Fin 8, squareResidueEight ((x.val^2+y.val^2)%8) := by
  unfold squareResidueEight
  decide +kernel

theorem squareSum_mod_eight {lo t : Nat} (hs : pfoertnerSquareSum lo t) :
    squareResidueEight (t%8) := by
  obtain ⟨x, y, _, _, relation⟩ := hs
  rw [relation, Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, ← Nat.add_mod]
  exact squareResidueEight_fin ⟨x%8, Nat.mod_lt _ (by decide)⟩ ⟨y%8, Nat.mod_lt _ (by decide)⟩

private theorem step_eight_fin :
    ∀ a d : Fin 8,
      (∀ k : Fin 4, squareResidueEight ((a.val+k.val*d.val)%8)) →
        4 ∣ d.val := by
  unfold squareResidueEight
  decide +kernel

private theorem term_mod {a i d p : Nat} :
    (a+i*d)%p = (a%p+i*(d%p))%p := by
  nth_rw 1 [Nat.add_mod]
  have right : (i*d)%p = (i*(d%p))%p := by
    rw [Nat.mul_mod i d, Nat.mul_mod i (d%p), Nat.mod_mod]
  rw [right, Nat.add_mod (a%p) (i*(d%p)), Nat.mod_mod]

theorem step_div_four {lo n a d : Nat} (hn : 4 ≤ n) (h : pfoertnerProgression lo n a d) :
    4 ∣ d := by
  have bound := step_eight_fin ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨d%8, Nat.mod_lt _ (by decide)⟩
    (fun i => by
      have step := squareSum_mod_eight (h.2 i.val (by have := i.isLt; omega))
      rwa [term_mod] at step)
  change 4 ∣ d%8 at bound
  omega

def squareZeroCondition (p : Nat) : Prop :=
  ∀ x y : Fin p, p ∣ x.val^2+y.val^2 → x.val=0 ∧ y.val=0

def zeroHitCondition (p : Nat) : Prop :=
  ∀ a d : Fin p, d.val ≠ 0 → ∃ k : Fin p, p ∣ a.val+k.val*d.val

private theorem squareSum_div_square {lo t p : Nat} (positive : 0 < p)
    (zero : squareZeroCondition p) (h : pfoertnerSquareSum lo t) (divides : p ∣ t) :
    p^2 ∣ t := by
  obtain ⟨x,y,_,_,rfl⟩ := h
  have residues : (x^2+y^2)%p = ((x%p)^2+(y%p)^2)%p := by
    rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, ← Nat.add_mod]
  have hp : p ∣ (x%p)^2 + (y%p)^2 := Nat.dvd_of_mod_eq_zero
    (residues.symm.trans (Nat.mod_eq_zero_of_dvd divides))
  obtain ⟨xx,yy⟩ := zero ⟨x%p, Nat.mod_lt _ positive⟩ ⟨y%p, Nat.mod_lt _ positive⟩ hp
  obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero xx
  obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero yy
  exact ⟨u^2+v^2, by ring⟩

theorem step_div_of_square_and_hit {lo n a d p : Nat} (positive : 0 < p)
    (square : squareZeroCondition p) (hit : zeroHitCondition p) (length : 2*p ≤ n)
    (h : pfoertnerProgression lo n a d) :
    p ∣ d := by
  by_contra missing
  have residue : d%p ≠ 0 := fun h => missing (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨k,hk⟩ := hit ⟨a%p, Nat.mod_lt _ positive⟩ ⟨d%p, Nat.mod_lt _ positive⟩ residue
  have first : p ∣ a+k.val*d := by
    apply Nat.dvd_of_mod_eq_zero
    rw [term_mod]
    exact Nat.mod_eq_zero_of_dvd hk
  have second : p ∣ a+(k.val+p)*d := by
    rw [Nat.add_mul, ← Nat.add_assoc]
    exact Nat.dvd_add first (dvd_mul_right p d)
  have powerFirst := squareSum_div_square positive square (h.2 k.val (by have := k.isLt; omega)) first
  have powerSecond := squareSum_div_square positive square
    (h.2 (k.val+p) (by have := k.isLt; omega)) second
  rw [Nat.add_mul, ← Nat.add_assoc] at powerSecond
  have multiple := (Nat.dvd_add_iff_right powerFirst).mpr powerSecond
  rw [pow_two] at multiple
  exact missing (Nat.dvd_of_mul_dvd_mul_left positive multiple)

theorem step_div_three {lo n a d : Nat} (length : 6 ≤ n) (h : pfoertnerProgression lo n a d) :
    3 ∣ d := by
  apply step_div_of_square_and_hit (p := 3) (by decide) _ _ length h
  · unfold squareZeroCondition
    decide +kernel
  · unfold zeroHitCondition
    decide +kernel

theorem step_div_seven {lo n a d : Nat} (length : 14 ≤ n) (h : pfoertnerProgression lo n a d) :
    7 ∣ d := by
  apply step_div_of_square_and_hit (p := 7) (by decide) _ _ length h
  · unfold squareZeroCondition
    decide +kernel
  · unfold zeroHitCondition
    decide +kernel

theorem step_div_eleven {lo n a d : Nat} (length : 22 ≤ n) (h : pfoertnerProgression lo n a d) :
    11 ∣ d := by
  apply step_div_of_square_and_hit (p := 11) (by decide) _ _ length h
  · unfold squareZeroCondition
    decide +kernel
  · unfold zeroHitCondition
    decide +kernel

end PfoertnerChecks
