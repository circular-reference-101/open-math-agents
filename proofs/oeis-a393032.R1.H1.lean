import OMAReductions.R_oeis_a393032_R1

-- Step oeis-a393032.R1.H1: hypothesis H1 of reduction oeis-a393032.R1
-- Credit: @circular-reference-101
-- H1 := ways 2879 = 5
-- Proof: a verified bounded search `gen` lists every admissible tail (bases >= 2);
-- a leading base 1 is forced to have exponent one more than the next term. The kernel
-- evaluates the search for 2879 and 2878, which gives exactly five representations.
namespace A393032Aux
open OMA.S_oeis_a393032

/-- Largest `a ≤ k` with `a * a ≤ s` (or 0): a structurally recursive square-root bound. -/
def sq (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ s then k + 1 else sq s k

theorem le_sq (s a : ℕ) (h : a * a ≤ s) : ∀ k, a ≤ k → a ≤ sq s k := by
  intro k
  induction k with
  | zero => intro hk; simp [sq]; omega
  | succ k ih =>
    intro hk
    simp only [sq]
    split_ifs with h'
    · exact hk
    · rcases Nat.lt_or_ge a (k + 1) with h2 | h2
      · exact ih (by omega)
      · exact absurd (by have : a = k + 1 := by omega
                        subst this; exact h) h'

/-- All strictly increasing (in base) lists with bases ≥ minA, exponents in [2, maxE) decreasing,
summing to s. -/
def gen : ℕ → ℕ → ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, _, _, _ => []
  | fuel + 1, s, minA, maxE =>
    (if s = 0 then [[]] else []) ++
    ((List.range' minA (sq s 60 + 1 - minA)).flatMap fun a =>
      (List.range' 2 (maxE - 2)).flatMap fun e =>
        if a ^ e ≤ s then (gen fuel (s - a ^ e) (a + 1) e).map ((a, e) :: ·) else [])

def Good (s minA maxE : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) ∧ (∀ p ∈ L, minA ≤ p.1 ∧ 2 ≤ p.2 ∧ p.2 < maxE) ∧
    (L.map (fun p => p.1 ^ p.2)).sum = s

theorem len_le (L : List (ℕ × ℕ)) : ∀ m, L.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) →
    (∀ p ∈ L, p.2 < m) → L.length ≤ m := by
  induction L with
  | nil => intros; simp
  | cons p M ih =>
    intro m hpw hb
    rw [List.pairwise_cons] at hpw
    have h1 := ih p.2 hpw.2 (fun q hq => (hpw.1 q hq).2)
    have h2 := hb p (by simp)
    simp only [List.length_cons]
    omega

theorem gen_complete (L : List (ℕ × ℕ)) : ∀ (fuel s minA maxE : ℕ), 2 ≤ minA → L.length < fuel →
    s ≤ 3600 →
    Good s minA maxE L → L ∈ gen fuel s minA maxE := by
  induction L with
  | nil =>
    intro fuel s minA maxE _ hf _ hg
    obtain ⟨_, _, hs⟩ := hg
    simp only [List.map_nil, List.sum_nil] at hs
    subst hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [gen]
  | cons p M ih =>
    intro fuel s minA maxE hmin hf h3600 hg
    obtain ⟨a, e⟩ := p
    obtain ⟨hpw, hb, hs⟩ := hg
    rw [List.pairwise_cons] at hpw
    have ha := hb (a, e) (by simp)
    simp only at ha
    simp only [List.map_cons, List.sum_cons] at hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have ha2 : 2 ≤ a := le_trans hmin ha.1
    have hae : a ^ 2 ≤ a ^ e := Nat.pow_le_pow_right (by omega) ha.2.1
    have hpos : 0 < a ^ e := by positivity
    have hle : a ^ e ≤ s := by omega
    have haa : a * a ≤ s := by rw [← pow_two]; exact le_trans hae hle
    have h60 : a ≤ 60 := by nlinarith
    have hsq : a ≤ sq s 60 := le_sq s a haa 60 h60
    have hM : M ∈ gen f (s - a ^ e) (a + 1) e := by
      apply ih f (s - a ^ e) (a + 1) e (by omega) (by simp only [List.length_cons] at hf; omega) (by omega)
      refine ⟨hpw.2, ?_, by omega⟩
      intro q hq
      have h1 := hpw.1 q hq
      have h2 := hb q (by simp [hq])
      simp only at h1
      omega
    simp only [gen, List.mem_append, List.mem_flatMap, List.mem_range'_1]
    right
    refine ⟨a, ⟨ha.1, by omega⟩, e, ⟨ha.2.1, by omega⟩, ?_⟩
    rw [if_pos hle]
    exact List.mem_map.mpr ⟨M, hM, rfl⟩

theorem gen_2879 : gen 14 2879 2 13 =
    [[(2,9),(3,5),(5,4),(7,3),(34,2)], [(2,11),(3,4),(5,3),(25,2)], [(3,6),(5,3),(45,2)]] := by
  decide +kernel

theorem gen_2878 : gen 14 2878 2 13 =
    [[(2,6),(4,4),(13,3),(19,2)], [(2,9),(3,5),(6,4),(7,3),(22,2)]] := by
  decide +kernel

def S5 : List (List (ℕ × ℕ)) :=
  [[(2,9),(3,5),(5,4),(7,3),(34,2)], [(2,11),(3,4),(5,3),(25,2)], [(3,6),(5,3),(45,2)],
   [(1,7),(2,6),(4,4),(13,3),(19,2)], [(1,10),(2,9),(3,5),(6,4),(7,3),(22,2)]]

theorem exp_lt {T : List (ℕ × ℕ)} {s : ℕ} (hs : (T.map (fun p => p.1 ^ p.2)).sum = s)
    (hslt : s < 4096) {q : ℕ × ℕ} (hq : q ∈ T) (h2 : 2 ≤ q.1) : q.2 < 13 := by
  have h1 : q.1 ^ q.2 ≤ s := by
    rw [← hs]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)
  have h3 : 2 ^ q.2 ≤ q.1 ^ q.2 := Nat.pow_le_pow_left h2 _
  by_contra h
  have h4 : 2 ^ 13 ≤ 2 ^ q.2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem good_of {T : List (ℕ × ℕ)} {s : ℕ} (hslt : s < 4096)
    (hpw : T.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2))
    (hpos : ∀ q ∈ T, 2 ≤ q.1 ∧ 1 < q.2)
    (hs : (T.map (fun p => p.1 ^ p.2)).sum = s) : Good s 2 13 T := by
  refine ⟨hpw, fun q hq => ⟨(hpos q hq).1, (hpos q hq).2, exp_lt hs hslt hq (hpos q hq).1⟩, hs⟩

theorem rep_S5 (L : List (ℕ × ℕ)) (h : L ∈ S5) : Rep 2879 L := by
  simp only [S5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by simp, by decide, by decide, by decide, ?_, ?_⟩
  all_goals first
    | (intro x h; simp at h)
    | (intro x b M h; simp only [List.cons.injEq] at h
       first | (obtain ⟨rfl, rfl, -⟩ := h; rfl) | (simp at h))

theorem S5_of_rep (L : List (ℕ × ℕ)) (h : Rep 2879 L) : L ∈ S5 := by
  obtain ⟨hne, hpw, hpos, hsum, h1, h2⟩ := h
  match L, hne, hpw, hpos, hsum, h1, h2 with
  | [], hne, _, _, _, _, _ => exact absurd rfl hne
  | (a, e) :: M, _, hpw, hpos, hsum, h1, h2 =>
    rcases Nat.lt_or_ge a 2 with ha | ha
    · have ha1 : a = 1 := by have := (hpos (a, e) (by simp)).1; simp at this; omega
      subst ha1
      match M, hpw, hpos, hsum, h1, h2 with
      | [], _, _, hsum, _, _ => simp at hsum
      | b :: M', hpw, hpos, hsum, _, h2 =>
        have hx := h2 e b M' rfl
        subst hx
        rw [List.pairwise_cons] at hpw
        have hT : b :: M' ∈ gen 14 2878 2 13 := by
          have hG : Good 2878 2 13 (b :: M') := ?_
          · exact gen_complete _ _ _ _ _ le_rfl
              (Nat.lt_succ_of_le (len_le _ 13 hG.1 (fun q hq => (hG.2.1 q hq).2.2))) (by norm_num) hG
          refine good_of (by norm_num) hpw.2 (fun q hq => ⟨?_, (hpos q (by simp [hq])).2⟩) ?_
          · have := (hpw.1 q hq).1; simp only at this; omega
          · simp only [List.map_cons, List.sum_cons, one_pow] at hsum ⊢; omega
        rw [gen_2878] at hT
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
        rcases hT with h | h <;> simp only [List.cons.injEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;> simp [S5]
    · have hL : (a, e) :: M ∈ gen 14 2879 2 13 := by
        apply gen_complete _ _ _ _ _ le_rfl (by norm_num)
        refine good_of (by norm_num) hpw (fun q hq => ⟨?_, (hpos q hq).2⟩) hsum
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ha
        · have := (List.rel_of_pairwise_cons hpw hq).1; simp only at this; omega
      rw [gen_2879] at hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with h | h | h <;> rw [h] <;> simp [S5]

theorem ways_2879 : ways 2879 = 5 := by
  have hset : {L : List (ℕ × ℕ) | Rep 2879 L} = ↑S5.toFinset := by
    ext L
    simp only [Set.mem_setOf_eq, List.coe_toFinset]
    exact ⟨S5_of_rep L, rep_S5 L⟩
  unfold ways
  rw [hset, Set.ncard_coe_finset]
  decide
end A393032Aux

theorem OMA.solution : OMA.R_oeis_a393032_R1.H1 := by
  exact A393032Aux.ways_2879
