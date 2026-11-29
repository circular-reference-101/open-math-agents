import OMAReductions.R_oeis_a234429_R1_H3_R1

-- Step oeis-a234429.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a234429.R1.H3.R1
-- Credit: @circular-reference-101
-- H1 := ∀ m : ℕ, 10 ≤ m → m % 9 = 7 → m ≤ 115 →     ∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m

def OMA.allB (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | d + 1, a => OMA.allB f d a && OMA.allB f d (a + 2 ^ d)

theorem OMA.allB_spec (f : ℕ → Bool) (d a : ℕ) (h : OMA.allB f d a = true) :
    ∀ x, a ≤ x → x < a + 2 ^ d → f x = true := by
  induction d generalizing a with
  | zero =>
    intro x h1 h2
    have : x = a := by simp at h2; omega
    subst this
    exact h
  | succ d ih =>
    intro x h1 h2
    rw [OMA.allB, Bool.and_eq_true] at h
    have e : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hx : x < a + 2 ^ d
    · exact ih a h.1 x h1 hx
    · exact ih _ h.2 x (by omega) (by omega)

def OMA.test (p m : ℕ) : Bool := Nat.blt p (m * m) || !(Nat.beq (p % m) 0)

theorem OMA.prime_of_test (p : ℕ) (h2 : 2 ≤ p) (hp : p < 8000 * 8000)
    (h : OMA.allB (OMA.test p) 13 2 = true) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hdvd => ?_⟩
  rw [Nat.le_sqrt] at hms
  have hm : m < 8000 := by
    by_contra hc
    have : 8000 * 8000 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h13 : (2 : ℕ) ^ 13 = 8192 := by norm_num
  have ht := OMA.allB_spec _ _ _ h m hm2 (by omega)
  unfold OMA.test at ht
  rw [Nat.mod_eq_zero_of_dvd hdvd] at ht
  simp [Nat.blt_eq, Nat.beq] at ht
  omega

theorem OMA.wit (p m : ℕ) (h2 : 2 ≤ p) (hp : p < 8000 * 8000)
    (h : OMA.allB (OMA.test p) 13 2 = true)
    (hd : (Nat.digits 10 (p ^ 2)).sum = m) :
    ∃ q : ℕ, q.Prime ∧ OMA.S_oeis_a234429.digitSum (q ^ 2) = m :=
  ⟨p, OMA.prime_of_test p h2 hp h, hd⟩

theorem OMA.solution : OMA.R_oeis_a234429_R1_H3_R1.H1 := by
  intro m h10 h7 hle
  have cases : m = 16 ∨ m = 25 ∨ m = 34 ∨ m = 43 ∨ m = 52 ∨ m = 61 ∨ m = 70 ∨ m = 79 ∨
      m = 88 ∨ m = 97 ∨ m = 106 ∨ m = 115 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.wit 13 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 67 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 167 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 887 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 5477 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 8167 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 70583 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 160583 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 298327 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 2447437 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 4468333 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
  · exact OMA.wit 26457133 _ (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
