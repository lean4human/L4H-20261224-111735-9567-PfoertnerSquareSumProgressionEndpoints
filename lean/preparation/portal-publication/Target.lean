import Mathlib.Data.Nat.Basic

def pfoertnerSquareSum (lo t : ℕ) : Prop :=
  ∃ x y : ℕ, lo ≤ x ∧ lo ≤ y ∧ t = x ^ 2 + y ^ 2

def pfoertnerProgression (lo n a d : ℕ) : Prop :=
  0 < d ∧ ∀ i : ℕ, i < n → pfoertnerSquareSum lo (a + i * d)

def pfoertnerEnd (lo n m : ℕ) : Prop :=
  ∃ a d : ℕ, pfoertnerProgression lo n a d ∧ m = a + (n - 1) * d

def pfoertnerMinimum (lo n m : ℕ) : Prop :=
  pfoertnerEnd lo n m ∧ ∀ t : ℕ, pfoertnerEnd lo n t → m ≤ t

def pfoertnerEndpoints : List ℕ :=
  [0,1,2,13,17,61,73,85,97,109,121,961,2225,2309,2393,2477,2561,2645,
   2729,2813,2897,71633,479581,664445,685697,1141625,1184129,4281133,
   4344889,4408645,25371361,26143825,33344305]

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 33 →
    ∃ m : ℕ, pfoertnerEndpoints[n - 1]? = some m ∧ pfoertnerMinimum 0 n m) ∧
  pfoertnerProgression 0 12 37 84 ∧ 37 + 11 * 84 = (961 : ℕ) ∧
  ¬ pfoertnerSquareSum 0 1045
