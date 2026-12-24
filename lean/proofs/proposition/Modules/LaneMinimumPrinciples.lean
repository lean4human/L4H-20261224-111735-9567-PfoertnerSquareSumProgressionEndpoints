import LaneScan
import GeneratedMinima
import Attainment05

namespace PfoertnerChecks

private theorem divide_even_coordinates {t : Nat} (h : pfoertnerSquareSum 0 t) (ht : 4 ∣ t) :
    ∃ u, t = 2*2*u ∧ pfoertnerSquareSum 0 u := by
  obtain ⟨x,y,_,_,rfl⟩ := h
  have residues : (x^2+y^2)%4 = ((x%4)^2+(y%4)^2)%4 := by
    rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, ← Nat.add_mod]
  have restricted : ∀ i j : Fin 4, (i.val^2+j.val^2)%4 = 0 →
      i.val%2 = 0 ∧ j.val%2 = 0 := by decide +kernel
  have reduced := restricted ⟨x%4,Nat.mod_lt _ (by decide)⟩ ⟨y%4,Nat.mod_lt _ (by decide)⟩
    (residues.symm.trans (Nat.mod_eq_zero_of_dvd ht))
  change (x%4)%2=0 ∧ (y%4)%2=0 at reduced
  have xe : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
  have ye : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u,rfl⟩ := xe
  obtain ⟨v,rfl⟩ := ye
  exact ⟨u^2+v^2, by ring, u,v,Nat.zero_le _,Nat.zero_le _,rfl⟩

private theorem divide_square_coordinates {p t : Nat} (positive : 0 < p)
    (zero : squareZeroCondition p) (h : pfoertnerSquareSum 0 t) (divides : p ∣ t) :
    ∃ u, t = p*p*u ∧ pfoertnerSquareSum 0 u := by
  obtain ⟨x,y,_,_,rfl⟩ := h
  have residues : (x^2+y^2)%p = ((x%p)^2+(y%p)^2)%p := by
    rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, ← Nat.add_mod]
  have hp : p ∣ (x%p)^2+(y%p)^2 := Nat.dvd_of_mod_eq_zero
    (residues.symm.trans (Nat.mod_eq_zero_of_dvd divides))
  obtain ⟨xx,yy⟩ := zero ⟨x%p,Nat.mod_lt _ positive⟩ ⟨y%p,Nat.mod_lt _ positive⟩ hp
  obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero xx
  obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero yy
  exact ⟨u^2+v^2, by ring, u,v,Nat.zero_le _,Nat.zero_le _,rfl⟩

private theorem smaller_progression {k p n a d : Nat} (length : 2 ≤ n) (factor : 1 < p)
    (valid : pfoertnerProgression 0 n a d)
    (common : k ∣ a) (step : k ∣ d)
    (divide : ∀ t, pfoertnerSquareSum 0 t → k ∣ t →
      ∃ u, t = p*p*u ∧ pfoertnerSquareSum 0 u) :
    ∃ t < a+(n-1)*d, pfoertnerEnd 0 n t := by
  have term_divide : ∀ i < n, ∃ b, a+i*d = p*p*b ∧ pfoertnerSquareSum 0 b :=
    fun i hi => divide _ (valid.2 i hi) (Nat.dvd_add common (dvd_mul_of_dvd_right step i))
  obtain ⟨a', aEq, _⟩ := term_divide 0 (by omega)
  obtain ⟨b', bEq, _⟩ := term_divide 1 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at aEq
  simp only [Nat.one_mul] at bEq
  have stepSquare : p*p ∣ d :=
    (Nat.dvd_add_iff_right (show p*p ∣ a from ⟨a', aEq⟩)).mpr ⟨b', bEq⟩
  obtain ⟨d', dEq⟩ := stepSquare
  have stepPos : 0 < d' := by
    by_contra! h
    have h' := valid.1
    simp [show d'=0 by omega, dEq] at h'
  have termEquation (i : Nat) : a+i*d = p*p*(a'+i*d') := by rw [aEq,dEq]; ring
  refine ⟨a'+(n-1)*d', ?_, a',d',⟨stepPos, ?_⟩,rfl⟩
  · rw [termEquation]
    have lengthPos : 0 < n-1 := by omega
    have lastPos : 0 < a'+(n-1)*d' := by positivity
    have factorLarge : 1 < p*p := by nlinarith
    exact lt_mul_of_one_lt_left lastPos factorLarge
  · intro i hi
    obtain ⟨b,bEq,hb⟩ := term_divide i hi
    have same := (termEquation i).symm.trans bEq
    exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p*p) same) ▸ hb

private theorem least_has_primitive_lane {n a d : Nat} (length : 22 ≤ n)
    (valid : pfoertnerProgression 0 n a d)
    (least : ∀ t < a+(n-1)*d, ¬ pfoertnerEnd 0 n t) :
    primitiveLane (a%924) = true := by
  have forbid {k p : Nat} (large : 1 < p) (step : k ∣ d)
      (divide : ∀ t, pfoertnerSquareSum 0 t → k ∣ t →
        ∃ u, t = p*p*u ∧ pfoertnerSquareSum 0 u) :
      ¬ k ∣ a := by
    intro first
    obtain ⟨t, small, ht⟩ := smaller_progression (by omega) large valid first step divide
    exact least t small ht
  have oddOrTwo : a%4 = 1 ∨ a%4 = 2 := by
    have notFour := forbid (k := 4) (p := 2) (by decide) (step_div_four (by omega) valid)
      (fun _ => divide_even_coordinates)
    have first := squareSum_mod_eight (valid.2 0 (by omega))
    simp only [Nat.zero_mul, Nat.add_zero, squareResidueEight] at first
    omega
  have nd3 := forbid (k := 3) (p := 3) (by decide) (step_div_three (by omega) valid)
    (fun _ => divide_square_coordinates (by decide)
      (by unfold squareZeroCondition; decide +kernel))
  have nd7 := forbid (k := 7) (p := 7) (by decide) (step_div_seven (by omega) valid)
    (fun _ => divide_square_coordinates (by decide)
      (by unfold squareZeroCondition; decide +kernel))
  have nd11 := forbid (k := 11) (p := 11) (by decide) (step_div_eleven length valid)
    (fun _ => divide_square_coordinates (by decide)
      (by unfold squareZeroCondition; decide +kernel))
  simp only [primitiveLane, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩

theorem minimum_of_lane_checks {n bound : Nat} (row : (n,bound) ∈ laterEndpoints)
    (checked : ∀ r < 924, primitiveLane r = true → scanLaterLane r = true)
    (attains : pfoertnerEnd 0 n bound) : pfoertnerMinimum 0 n bound := by
  classical
  have ranges : 28 ≤ n ∧ n ≤ 33 ∧ bound ≤ 33344305 := by
    simp only [laterEndpoints, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
    omega
  have length : 22 ≤ n := by omega
  refine ⟨attains, ?_⟩
  intro t ht
  by_contra! less
  let existsEnd : ∃ s, pfoertnerEnd 0 n s := ⟨t,ht⟩
  have low := (Nat.find_min' existsEnd ht).trans_lt less
  have least : ∀ m < Nat.find existsEnd, ¬ pfoertnerEnd 0 n m := fun _ => Nat.find_min existsEnd
  obtain ⟨a,d,valid,endEq⟩ := Nat.find_spec existsEnd
  rw [endEq] at low
  have primitive := least_has_primitive_lane length valid (by simpa only [← endEq] using least)
  have scan := checked (a%924) (by omega) primitive
  obtain ⟨j,rfl⟩ := step_div_nineTwentyFour length valid
  cases j with
  | zero => exact (Nat.not_lt_zero _) valid.1
  | succ j =>
    let d := j+1
    have prefixBound := Nat.mul_le_mul_right (924*d) (by omega : 27 ≤ n-1)
    have jBound : j < 1337 := by dsimp [d] at prefixBound; omega
    let mask := laterMask (a%924)
    have terms : ∀ i < n, mask.testBit (a/924+i*d) = true := by
      intro i hi
      let u := a+i*(924*d)
      have term : pfoertnerSquareSum 0 u := valid.2 i hi
      have uBound : u < bound := lt_of_le_of_lt
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : i ≤ n-1)) _) low
      have rewriteTerm : u = a+924*(i*d) := by dsimp [u]; ring
      have residueEq : u%924 = a%924 := by omega
      have quotientEq : u/924 = a/924+i*d := by omega
      have covered : bound ≤ (462*13)^2 := ranges.2.2.trans (by decide)
      have squareBit := sumLaneMask_complete (uBound.trans_le covered) term
      rw [residueEq, quotientEq] at squareBit
      simp only [mask, laterMask, Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨squareBit, by omega⟩
    let firstHits := progressionMaskFast mask d 5 28
    have prefixHit : firstHits.testBit (a/924) = true :=
      progressionMaskFast_has_start _ _ _ _ _ (by decide) (fun i hi => terms i (by omega))
    have nonempty : firstHits ≠ 0 := by intro eq; simp [eq] at prefixHit
    have check := List.all_eq_true.mp scan j (List.mem_range.mpr jBound)
    simp only [laneCheck] at check
    change (if firstHits = 0 then true else _) = true at check
    simp only [nonempty, ite_false] at check
    have theirRow := List.all_eq_true.mp check (n,bound) row
    dsimp only at theirRow
    have zero := beq_iff_eq.mp theirRow
    have suffixHit : (progressionMaskFast mask d 3 (n-27)).testBit (27*d+a/924) = true :=
      progressionMaskFast_has_start _ _ _ _ _ (by omega) (by
        intro i hi
        have hit := terms (27+i) (by omega)
        rwa [Nat.add_mul, show a/924+(27*d+i*d)=27*d+a/924+i*d by omega] at hit)
    have startBelow : a/924 < (bound+923-a%924)/924-(n-1)*d := by
      have eq : a+(n-1)*(924*d) = a%924 + 924*(a/924+(n-1)*d) := by
        calc
          _ = (a%924+924*(a/924))+(n-1)*(924*d) := by rw [Nat.mod_add_div]
          _ = _ := by ring
      rw [eq] at low
      omega
    have nonzeroBit : ((firstHits &&& (progressionMaskFast mask d 3 (n-27) >>> (27*d))) &&&
        ((1 <<< ((bound+923-a%924)/924-(n-1)*d))-1)).testBit (a/924) = true := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨prefixHit, suffixHit⟩, startBelow⟩
    change _ = 0 at zero
    rw [zero] at nonzeroBit
    simp at nonzeroBit

end PfoertnerChecks
