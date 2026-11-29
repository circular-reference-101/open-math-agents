import OMAReductions.R_oeis_a067126_R1_H1_R1_H1_R1

-- Step oeis-a067126.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a067126.R1.H1.R1.H1.R1
-- Credit: @circular-reference-101
-- H1 := ∀ p : ℕ, p.Prime → 3 < p → p ≤ 1000 →     ∃ q : ℕ, q.Prime ∧ p * (p - 1) + 1 < q ∧ q < p ^ 2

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

def OMA.checkL : ℕ → List ℕ → Bool
  | _, [] => true
  | x, w :: ws =>
    (Nat.blt 0 w && Nat.blt (w + 1) x && OMA.allB (OMA.test (x * (x - 1) + 1 + w)) 10 2) && OMA.checkL (x + 1) ws

theorem OMA.checkL_spec (l : List ℕ) (a : ℕ) (h : OMA.checkL a l = true) :
    ∀ x, a ≤ x → x < a + l.length →
      ∃ w, 0 < w ∧ w + 1 < x ∧ OMA.allB (OMA.test (x * (x - 1) + 1 + w)) 10 2 = true := by
  induction l generalizing a with
  | nil => intro x h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro x h1 h2
    rw [OMA.checkL, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hw0, hw1⟩, hp⟩, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨w, by simpa [Nat.blt_eq] using hw0, by simpa [Nat.blt_eq] using hw1, hp⟩
    · exact ih (a + 1) hrest x hlt (by simp at h2; omega)

def OMA.wit : List ℕ := [
  4, 2, 6, 6, 2, 4, 6, 8, 12, 10, 4, 4, 4, 2, 10, 4, 2, 4, 6, 2, 6, 4, 8, 6, 6, 4, 4, 6, 2, 16, 28, 2, 4, 6, 16, 10, 4,
  8, 6, 10, 16, 10, 4, 8, 6, 4, 10, 16, 28, 2, 10, 6, 10, 6, 10, 10, 4, 16, 16, 6, 18, 4, 10, 30, 2, 6, 4, 4, 6, 10, 4, 4, 10, 2,
  10, 10, 16, 4, 10, 10, 4, 12, 8, 6, 18, 4, 6, 4, 2, 6, 6, 4, 16, 6, 2, 10, 6, 10, 16, 18, 8, 22, 4, 16, 16, 4, 2, 6, 10, 26, 4,
  22, 8, 12, 12, 4, 6, 6, 10, 10, 4, 10, 6, 16, 2, 6, 12, 4, 6, 6, 4, 4, 24, 2, 10, 6, 16, 6, 6, 8, 4, 10, 10, 16, 18, 8, 12, 4,
  2, 16, 6, 2, 4, 6, 2, 16, 10, 4, 6, 6, 10, 12, 10, 20, 6, 10, 2, 6, 16, 2, 6, 4, 10, 12, 6, 14, 4, 6, 16, 10, 24, 2, 4, 12, 2,
  4, 4, 4, 16, 10, 16, 12, 6, 20, 12, 6, 4, 30, 22, 8, 6, 6, 8, 22, 40, 8, 4, 4, 10, 6, 4, 2, 34, 6, 2, 6, 16, 4, 10, 6, 4, 10,
  10, 2, 16, 4, 2, 16, 10, 8, 16, 10, 8, 6, 6, 14, 24, 40, 10, 18, 10, 4, 4, 22, 2, 24, 4, 8, 10, 6, 16, 30, 18, 2, 6, 6, 2, 6, 30,
  10, 16, 6, 8, 12, 10, 8, 22, 18, 2, 12, 10, 10, 6, 16, 10, 16, 4, 14, 12, 6, 46, 42, 10, 2, 10, 4, 14, 18, 12, 2, 4, 6, 4, 52, 12, 4,
  6, 6, 2, 6, 6, 2, 4, 10, 8, 6, 16, 14, 16, 10, 10, 4, 6, 20, 40, 24, 2, 6, 18, 2, 16, 12, 10, 16, 22, 4, 6, 4, 2, 10, 46, 2, 10,
  18, 22, 16, 12, 40, 6, 18, 4, 6, 16, 16, 10, 28, 20, 16, 12, 16, 10, 10, 26, 22, 6, 4, 6, 4, 2, 6, 4, 2, 6, 6, 2, 28, 6, 8, 12, 22,
  8, 22, 18, 10, 10, 4, 2, 10, 12, 16, 10, 12, 26, 6, 10, 4, 4, 6, 22, 16, 4, 2, 40, 16, 2, 18, 4, 8, 6, 12, 4, 6, 36, 20, 12, 6, 10,
  24, 12, 2, 10, 4, 68, 10, 28, 14, 6, 4, 10, 10, 10, 16, 24, 6, 28, 18, 10, 4, 10, 10, 4, 6, 24, 2, 16, 10, 2, 6, 16, 8, 10, 16, 10, 10,
  16, 4, 24, 40, 22, 10, 16, 4, 6, 10, 20, 4, 12, 16, 6, 12, 20, 22, 10, 16, 22, 4, 2, 6, 6, 2, 28, 6, 20, 16, 10, 16, 4, 4, 2, 12, 16,
  16, 6, 12, 8, 16, 34, 10, 16, 6, 10, 12, 6, 2, 42, 10, 2, 18, 16, 20, 18, 4, 8, 12, 18, 4, 24, 40, 20, 6, 24, 4, 18, 6, 2, 4, 22, 8,
  28, 22, 10, 4, 4, 2, 78, 66, 14, 10, 6, 2, 16, 6, 4, 16, 6, 34, 4, 18, 8, 10, 4, 14, 4, 28, 2, 10, 10, 4, 10, 6, 14, 12, 28, 40, 12,
  30, 16, 6, 10, 20, 4, 10, 8, 10, 6, 4, 22, 16, 2, 6, 40, 10, 4, 12, 2, 10, 16, 4, 6, 10, 14, 24, 4, 2, 18, 30, 2, 6, 12, 22, 6, 24,
  10, 6, 10, 4, 10, 10, 2, 46, 6, 10, 100, 18, 8, 4, 6, 10, 6, 28, 44, 12, 6, 10, 6, 16, 2, 4, 42, 22, 16, 4, 10, 22, 10, 20, 10, 6, 2,
  6, 10, 16, 16, 10, 2, 4, 24, 4, 10, 6, 20, 4, 4, 40, 22, 18, 22, 4, 30, 2, 6, 10, 4, 6, 12, 4, 6, 6, 2, 12, 30, 10, 16, 10, 20, 4,
  12, 14, 16, 28, 8, 6, 10, 80, 12, 4, 2, 10, 10, 8, 16, 12, 4, 6, 12, 16, 4, 16, 16, 6, 10, 2, 30, 28, 32, 10, 16, 4, 12, 6, 8, 10, 24,
  16, 6, 18, 10, 4, 18, 20, 24, 12, 4, 30, 10, 4, 10, 6, 20, 16, 6, 2, 18, 12, 2, 6, 4, 26, 10, 28, 8, 4, 4, 2, 6, 10, 4, 16, 12, 52,
  6, 12, 28, 10, 12, 8, 16, 4, 50, 40, 10, 2, 36, 40, 2, 10, 4, 4, 10, 6, 4, 6, 6, 2, 18, 16, 10, 4, 6, 10, 18, 10, 14, 6, 18, 20, 10,
  10, 8, 16, 4, 2, 6, 10, 26, 4, 6, 10, 16, 18, 8, 10, 4, 10, 36, 4, 2, 16, 40, 10, 6, 6, 14, 10, 6, 14, 10, 40, 26, 6, 10, 40, 4, 10,
  2, 4, 16, 4, 6, 30, 16, 10, 4, 2, 30, 6, 4, 24, 12, 16, 24, 6, 34, 10, 22, 8, 10, 4, 2, 10, 18, 2, 6, 10, 2, 4, 22, 8, 16, 12, 26,
  4, 16, 2, 12, 10, 10, 16, 16, 2, 6, 12, 4, 12, 22, 10, 4, 10, 32, 10, 6, 20, 6, 12, 28, 28, 12, 10, 30, 6, 20, 10, 10, 16, 52, 6, 4, 30,
  12, 26, 4, 10, 34, 40, 6, 8, 24, 4, 2, 6, 4, 16, 16, 22, 2, 6, 16, 4, 6, 12, 8, 42, 6, 8, 18, 16, 2, 4, 12, 2, 24, 10, 4, 12, 16,
  8, 6, 16, 2, 22, 10, 22, 10, 36, 32, 4, 6, 28, 10, 18, 16, 22, 6, 16, 6, 28, 2, 10, 6, 10, 4, 24, 10, 10, 40, 10, 4, 4, 8, 12, 4, 40,
  24, 40, 8, 6, 10, 4, 16, 22, 14, 4, 36, 28, 12, 6, 10, 16, 12, 26, 4, 24, 14, 6, 42, 10, 6, 10, 28, 6, 24, 2, 10, 6]

set_option maxRecDepth 100000 in
theorem OMA.wit_ok : OMA.checkL 7 OMA.wit = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.wit_len : OMA.wit.length = 994 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a067126_R1_H1_R1_H1_R1.H1 := by
  intro x hxp h3 hx
  by_cases small : x < 7
  · have : x = 4 ∨ x = 5 ∨ x = 6 := by omega
    rcases this with rfl | rfl | rfl
    · exact absurd hxp (by decide)
    · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
    · exact absurd hxp (by decide)
  obtain ⟨w, hw0, hw1, hp⟩ := OMA.checkL_spec _ _ OMA.wit_ok x (by omega) (by rw [OMA.wit_len]; omega)
  have hsq : x * (x - 1) + x = x ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have hbig : x * (x - 1) ≤ 1000 * 999 := Nat.mul_le_mul hx (by omega)
  have h4 : 4 * 3 ≤ x * (x - 1) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨x * (x - 1) + 1 + w, ?_, by omega, by omega⟩
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by omega, fun m hm2 hms hdvd => ?_⟩
  rw [Nat.le_sqrt] at hms
  have hm : m < 1026 := by
    by_contra hc
    have : 1026 * 1026 ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have ht := OMA.allB_spec _ _ _ hp m hm2 (by omega)
  unfold OMA.test at ht
  rw [Nat.mod_eq_zero_of_dvd hdvd] at ht
  simp [Nat.blt_eq, Nat.beq] at ht
  omega
