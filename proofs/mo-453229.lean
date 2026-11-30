import OMAStatements.S_mo_453229

/-
A counterexample in ZFC. Take points x a of Cantor space indexed by the first
uncountable ordinal, where each point lists all earlier ones. The relation
(x is an entry of y) is Borel, so Fubini shows that the range of x is
universally null. Let the base be two copies of the index set with the
countable or cocountable sigma algebra, and let s be the graph of x over the
first copy.
-/

open MeasureTheory Set Cardinal

namespace OMA.Proj453229

abbrev C := ℕ → Bool

def entry (y : C) (n : ℕ) : C := fun m => y (Nat.pair n m)

def pack (f : ℕ → C) : C := fun k => f k.unpair.1 k.unpair.2

lemma entry_pack (f : ℕ → C) (n : ℕ) : entry (pack f) n = f n := by
  funext m
  simp [entry, pack]

abbrev I : Type := (Cardinal.aleph 1).ord.ToType

lemma I_unc : Uncountable I := by
  rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_ord_toType]
  exact Cardinal.aleph0_lt_aleph_one

lemma Iio_countable (a : I) : (Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
  exact Cardinal.mk_Iio_ord_toType a

instance : Uncountable C := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  simpa using Cardinal.aleph0_lt_continuum

lemma step (a : I) (prev : Iio a → C) :
    ∃ y : C, (∀ b, ∃ n, prev b = entry y n) ∧ ∀ b, y ≠ prev b := by
  have : Countable (Iio a) := (Iio_countable a).to_subtype
  have c : (range fun b => entry (prev b) 0).Countable := countable_range _
  obtain ⟨d, hd⟩ : ∃ d : C, d ∉ range fun b => entry (prev b) 0 := by
    by_contra h
    push Not at h
    exact not_countable_univ (c.mono fun d _ => h d)
  obtain ⟨e, he⟩ : ∃ e : ℕ → C, ∀ b, ∃ n, e n = prev b := by
    rcases isEmpty_or_nonempty (Iio a) with h | h
    · exact ⟨fun _ => d, fun b => (h.false b).elim⟩
    · obtain ⟨g, hg⟩ := exists_surjective_nat (Iio a)
      refine ⟨fun n => prev (g n), fun b => ?_⟩
      obtain ⟨n, hn⟩ := hg b
      exact ⟨n, by simp only [hn]⟩
  refine ⟨pack (fun n => match n with | 0 => d | k+1 => e k), fun b => ?_, fun b hb => ?_⟩
  · obtain ⟨n, hn⟩ := he b
    exact ⟨n+1, by rw [entry_pack]; exact hn.symm⟩
  · apply hd
    refine ⟨b, ?_⟩
    show entry (prev b) 0 = d
    rw [← hb, entry_pack]

noncomputable def x : I → C :=
  (wellFounded_lt (α := I)).fix fun a rec =>
    Classical.choose (step a fun b => rec b.1 b.2)

lemma x_spec (a : I) : (∀ b : Iio a, ∃ n, x b.1 = entry (x a) n) ∧
    ∀ b : Iio a, x a ≠ x b.1 := by
  have e : x a = Classical.choose (step a fun b => x b.1) := by
    conv_lhs => unfold x
    rw [WellFounded.fix_eq]
    rfl
  have := Classical.choose_spec (step a fun b => x b.1)
  rwa [← e] at this

lemma x_inj : Function.Injective x := by
  intro a b h
  rcases lt_trichotomy a b with l | l | l
  · exact absurd h.symm ((x_spec b).2 ⟨a, l⟩)
  · exact l
  · exact absurd h ((x_spec a).2 ⟨b, l⟩)

def R : Set (C × C) := {p | ∃ n, p.1 = entry p.2 n}

variable [MeasurableSpace C] [BorelSpace C]

lemma R_meas : MeasurableSet R := by
  have e : R = ⋃ n, {p : C × C | p.1 = entry p.2 n} := by
    ext p; simp [R]
  rw [e]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet (isClosed_eq continuous_fst ?_)
  unfold entry
  fun_prop

lemma null_range (ρ : Measure C) [IsFiniteMeasure ρ] [NullSingletonClass ρ] : ρ (range x) = 0 := by
  by_contra pos
  set T := toMeasurable ρ (range x) with hT
  set σ := ρ.restrict T with hσ
  have hull : ∀ B : Set C, MeasurableSet B → range x ⊆ B → σ Bᶜ = 0 := by
    intro B hB sub
    rw [hσ, hT, Measure.restrict_toMeasurable (measure_ne_top _ _),
      Measure.restrict_apply hB.compl]
    have : Bᶜ ∩ range x = ∅ := by
      rw [← Set.disjoint_iff_inter_eq_empty]
      exact disjoint_compl_left_iff_subset.mpr sub
    rw [this, measure_empty]
  have total : σ univ = ρ (range x) := by
    rw [hσ, Measure.restrict_apply_univ, hT, measure_toMeasurable]
  have : NullSingletonClass σ := by rw [hσ]; infer_instance
  have sec : ∀ y : C, σ ((fun z => (z, y)) ⁻¹' R) = 0 := by
    intro y
    have : ((fun z => (z, y)) ⁻¹' R) = range (entry y) := by
      ext z; simp [R, eq_comm]
    rw [this]
    exact (countable_range _).measure_zero σ
  have z : (σ.prod σ) R = 0 := by
    rw [Measure.prod_apply_symm R_meas]
    simp [sec]
  have ae : ∀ᵐ u ∂σ, σ (Prod.mk u ⁻¹' R) = 0 :=
    (Measure.measure_prod_null R_meas).mp z
  set G := {u : C | σ (Prod.mk u ⁻¹' R) = 0} with hG
  have Gm : MeasurableSet G :=
    (measurable_measure_prodMk_left R_meas) (measurableSet_singleton 0)
  have disj : range x ⊆ Gᶜ := by
    rintro _ ⟨a, rfl⟩ h
    have h0 : σ (Prod.mk (x a) ⁻¹' R) = 0 := h
    set B := Prod.mk (x a) ⁻¹' R with hB
    have Bm : MeasurableSet B := measurable_prodMk_left R_meas
    have ct : (x '' Iic a).Countable := by
      refine Set.Countable.image ?_ x
      rw [← Iio_insert]
      exact (Iio_countable a).insert a
    have sub : range x ⊆ B ∪ x '' Iic a := by
      rintro _ ⟨b, rfl⟩
      rcases le_or_gt b a with l | l
      · exact Or.inr ⟨b, l, rfl⟩
      · exact Or.inl ((x_spec b).1 ⟨a, l⟩)
    have h1 := hull _ (Bm.union ct.measurableSet) sub
    have : σ univ = 0 := by
      refine le_antisymm ?_ zero_le
      calc σ univ ≤ σ ((B ∪ x '' Iic a) ∪ (B ∪ x '' Iic a)ᶜ) := by rw [union_compl_self]
        _ ≤ σ (B ∪ x '' Iic a) + σ (B ∪ x '' Iic a)ᶜ := measure_union_le _ _
        _ ≤ (σ B + σ (x '' Iic a)) + 0 := add_le_add (measure_union_le _ _) h1.le
        _ = 0 := by rw [h0, ct.measure_zero σ, add_zero, add_zero]
    rw [total] at this
    exact pos this
  have h2 : σ Gᶜᶜ = 0 := hull _ Gm.compl disj
  rw [compl_compl] at h2
  have h3 : σ Gᶜ = 0 := ae
  have : σ univ = 0 := by
    refine le_antisymm ?_ zero_le
    calc σ univ ≤ σ (G ∪ Gᶜ) := by rw [union_compl_self]
      _ ≤ σ G + σ Gᶜ := measure_union_le _ _
      _ = 0 := by rw [h2, h3, add_zero]
  rw [total] at this
  exact pos this

abbrev X : Type := I ⊕ I

@[local simp] def cc : MeasurableSpace X where
  MeasurableSet' S := S.Countable ∨ Sᶜ.Countable
  measurableSet_empty := Or.inl countable_empty
  measurableSet_compl S h := by
    rcases h with h | h
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl h
  measurableSet_iUnion f h := by
    by_cases c : ∀ i, (f i).Countable
    · exact Or.inl (countable_iUnion c)
    · push Not at c
      obtain ⟨i, hi⟩ := c
      refine Or.inr (((h i).resolve_left hi).mono ?_)
      exact compl_subset_compl.mpr (subset_iUnion f i)

lemma X_unc : ¬ (univ : Set X).Countable := by
  have := I_unc
  exact not_countable_univ

open Classical in
noncomputable def ν : @Measure X cc :=
  @Measure.ofMeasurable X cc (fun S _ => if S.Countable then 0 else 1)
    (by simp) (by
      intro f hf dis
      by_cases c : ∀ i, (f i).Countable
      · rw [if_pos (countable_iUnion c)]
        simp [c]
      · push Not at c
        obtain ⟨i, hi⟩ := c
        have u : ¬ (⋃ j, f j).Countable := fun h => hi (h.mono (subset_iUnion f i))
        rw [if_neg u, tsum_eq_single i, if_neg hi]
        intro j hj
        rw [if_pos]
        have ci : (f i)ᶜ.Countable := (hf i).resolve_left hi
        have sub : f j ⊆ (f i)ᶜ := fun z hz hzi => Set.disjoint_left.mp (dis hj) hz hzi
        exact ci.mono sub)

lemma ν_countable (U : Set X) (hU : @MeasurableSet X cc U) (h : ν U = 0) : U.Countable := by
  unfold ν at h
  rw [@Measure.ofMeasurable_apply X cc _ _ _ U hU] at h
  by_contra c
  rw [if_neg c] at h
  exact one_ne_zero h

lemma ν_finite : @IsFiniteMeasure X cc ν := by
  refine @IsFiniteMeasure.mk X cc ν ?_
  unfold ν
  rw [@Measure.ofMeasurable_apply X cc _ _ _ univ (@MeasurableSet.univ X cc)]
  split <;> simp

lemma not_nm : ¬ @NullMeasurableSet X cc (range (Sum.inl : I → X)) ν := by
  intro h
  have unc := I_unc
  letI : MeasurableSpace X := cc
  obtain ⟨T, hT, e⟩ := h
  have e' := ae_eq_set.mp e
  have d : ∀ D : Set X, ν D = 0 → D.Countable := by
    intro D hD
    refine (ν_countable (toMeasurable ν D) (measurableSet_toMeasurable _ _) ?_).mono
      (subset_toMeasurable _ _)
    rwa [measure_toMeasurable]
  have c1 := d _ e'.1
  have c2 := d _ e'.2
  rcases (show T.Countable ∨ Tᶜ.Countable from hT) with t | t
  · have : (range (Sum.inl : I → X)).Countable :=
      (c1.union t).mono fun z hz => by
        by_cases q : z ∈ T
        · exact Or.inr q
        · exact Or.inl ⟨hz, q⟩
    have := (this.preimage (Sum.inl_injective (α := I) (β := I)))
    rw [preimage_range] at this
    exact not_countable_univ this
  · have : (range (Sum.inl : I → X))ᶜ.Countable :=
      (c2.union t).mono fun z hz => by
        by_cases q : z ∈ T
        · exact Or.inl ⟨q, hz⟩
        · exact Or.inr q
    have h1 := this.preimage (Sum.inr_injective (α := I) (β := I))
    have : (Sum.inr : I → X) ⁻¹' (range (Sum.inl : I → X))ᶜ = Set.univ := by
      ext a; simp
    rw [this] at h1
    exact not_countable_univ h1

def s : Set (X × C) := range fun a : I => (Sum.inl a, x a)

lemma fst_s : Prod.fst '' s = range (Sum.inl : I → X) := by
  unfold s
  rw [← range_comp]
  rfl

lemma s_nm (μ : @Measure (X × C) (@Prod.instMeasurableSpace X C cc _)) 
    (hμ : @IsFiniteMeasure (X × C) (@Prod.instMeasurableSpace X C cc _) μ) :
    @NullMeasurableSet (X × C) (@Prod.instMeasurableSpace X C cc _) s μ := by
  letI : MeasurableSpace X := cc
  have : MeasurableSingletonClass X :=
    ⟨fun z => Or.inl (countable_singleton z)⟩
  set ρ := μ.map Prod.snd with hρ
  set D := {y : C | 0 < ρ {y}} with hD
  have Dc : D.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (μ := ρ) (As := fun y => {y})
      (fun y => measurableSet_singleton y) (fun a b hab => by simpa using hab)
  have na : NullSingletonClass (ρ.restrict Dᶜ) := by
    refine ⟨fun y => ?_⟩
    rw [Measure.restrict_apply (measurableSet_singleton y)]
    by_cases q : y ∈ D
    · have : {y} ∩ Dᶜ = (∅ : Set C) := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false,
          iff_false, not_and, not_not]
        rintro rfl; exact q
      rw [this, measure_empty]
    · refine measure_mono_null inter_subset_left ?_
      exact nonpos_iff_eq_zero.mp (not_lt.mp q)
  have z := null_range (ρ.restrict Dᶜ)
  set N := toMeasurable (ρ.restrict Dᶜ) (range x) with hN
  have Nm : MeasurableSet N := measurableSet_toMeasurable _ _
  have Nz : ρ (N ∩ Dᶜ) = 0 := by
    rw [← Measure.restrict_apply Nm, hN, measure_toMeasurable]
    exact z
  have first : MeasurableSet (s ∩ Prod.snd ⁻¹' D) := by
    refine Set.Countable.measurableSet ?_
    have : s ∩ Prod.snd ⁻¹' D ⊆ (fun a : I => ((Sum.inl a : X), x a)) '' (x ⁻¹' D) := by
      rintro _ ⟨⟨a, rfl⟩, h⟩
      exact ⟨a, h, rfl⟩
    exact ((Dc.preimage x_inj).image _).mono this
  have second : μ (s \ Prod.snd ⁻¹' D) = 0 := by
    have sub : s \ Prod.snd ⁻¹' D ⊆ Prod.snd ⁻¹' (N ∩ Dᶜ) := by
      rintro _ ⟨⟨a, rfl⟩, h⟩
      exact ⟨subset_toMeasurable _ _ ⟨a, rfl⟩, h⟩
    refine measure_mono_null sub ?_
    have m : MeasurableSet (N ∩ Dᶜ) := Nm.inter Dc.measurableSet.compl
    rw [← Measure.map_apply measurable_snd m]
    exact Nz
  have := (first.nullMeasurableSet (μ := μ)).union (NullMeasurableSet.of_null second)
  rwa [inter_union_diff] at this

end OMA.Proj453229

theorem OMA.solution : type_of% @OMA.S_mo_453229.main := by
  letI : MeasurableSpace OMA.Proj453229.C := borel _
  have : BorelSpace OMA.Proj453229.C := ⟨rfl⟩
  have P : PolishSpace OMA.Proj453229.C := by
    show PolishSpace (ℕ → Bool)
    exact {}
  refine ⟨OMA.Proj453229.X, OMA.Proj453229.C, OMA.Proj453229.cc, inferInstance,
    P, OMA.Proj453229.s, fun μ hμ => OMA.Proj453229.s_nm μ hμ, fun h => ?_⟩
  have := h OMA.Proj453229.ν OMA.Proj453229.ν_finite
  rw [OMA.Proj453229.fst_s] at this
  exact OMA.Proj453229.not_nm this
