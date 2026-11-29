import OMAReductions.R_Erdos155_erdos_155_R2

-- Step Erdos155.erdos_155.R2.H1: hypothesis H1 of reduction Erdos155.erdos_155.R2
-- Credit: @circular-reference-101
-- H1 := (∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →       ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (N + k) →         2 ≤ (A.filter (fun x => N < x)).card →         (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d) →         ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧           (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → a = c ∨ a = d) ∧           A.card ≤ B.card + 1) →   ∀ k ≥ 1, ∀ᶠ N in atTop, Erdos155.F (N + k) ≤ Erdos155.F N + 1

theorem OMA.solution : OMA.R_Erdos155_erdos_155_R2.H1 := by
  intro h k hk
  obtain ⟨N₀, hN₀⟩ := h k hk
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
  have toWeak : ∀ A : Finset ℕ, IsSidon (A : Set ℕ) →
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d := by
    intro A hA a ha b hb c hc d hd e
    rcases hA a ha c hc b hb d hd e with h1 | h1
    · exact Or.inl h1.1
    · exact Or.inr h1.1
  have ofWeak : ∀ A : Finset ℕ,
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d) →
      IsSidon (A : Set ℕ) := by
    intro A hA i₁ h1 j₁ h2 i₂ h3 j₂ h4 e
    rcases hA i₁ h1 i₂ h3 j₁ h2 j₂ h4 e with h5 | h5
    · exact Or.inl ⟨h5, by omega⟩
    · exact Or.inr ⟨h5, by omega⟩
  have le_F : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) →
      B.card ≤ Erdos155.F N := by
    intro B hB hS
    unfold Erdos155.F Finset.maxSidonSubsetCard
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hB, hS⟩)
  show Erdos155.F (N + k) ≤ Erdos155.F N + 1
  conv_lhs => unfold Erdos155.F Finset.maxSidonSubsetCard
  refine Finset.sup_le fun A hA => ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨hsub, hS⟩ := hA
  by_cases h2 : 2 ≤ (A.filter (fun x => N < x)).card
  · obtain ⟨B, hB, hBS, hcard⟩ := hN₀ N hN A hsub h2 (toWeak A hS)
    have := le_F B hB (ofWeak B hBS)
    omega
  · have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => N < x)
    have hlow : A.filter (fun x => ¬ N < x) ⊆ Finset.Icc 1 N := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have := Finset.mem_Icc.1 (hsub hx.1)
      exact Finset.mem_Icc.2 ⟨this.1, by omega⟩
    have hlowS : IsSidon ((A.filter (fun x => ¬ N < x) : Finset ℕ) : Set ℕ) := by
      apply ofWeak
      intro a ha b hb c hc d hd e
      exact toWeak A hS a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1
        c (Finset.mem_filter.1 hc).1 d (Finset.mem_filter.1 hd).1 e
    have := le_F _ hlow hlowS
    omega
