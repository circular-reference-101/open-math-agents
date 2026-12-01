import OMAStatements.S_mo_158896

-- Problem: Open subgroups of the etale fundamental group of $P^1_\mathbb Q\setminus\{0,\infty\}$
-- Upstream: formal-conjectures statements/mo-158896.lean:0 (declaration OMA.S_mo_158896.main)
-- Credit: @circular-reference-101 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Proof by Kummer theory. The elements z with (z, 1) in H are those trivial at 1/m
for some m. The image of H in the Galois group is open, hence fixes a number
field K. The class of H is a cocycle with values in the m-th roots of unity;
linear independence of characters (Hilbert 90) writes it as sigma(beta)/beta.
Extending 1/m -> beta to a homomorphism from the rationals lifts the cocycle to
Zhat(1), which gives the splitting.
-/

open OMA.S_mo_158896

namespace OMA.Split158896

noncomputable section

def el (q : ℚ) : Multiplicative QmodZ := Multiplicative.ofAdd (QuotientAddGroup.mk q)

lemma el_add (a b : ℚ) : el (a + b) = el a * el b := rfl

lemma el_zsmul (k : ℤ) (a : ℚ) : el (k • a) = el a ^ k := by
  unfold el
  rw [QuotientAddGroup.mk_zsmul, ofAdd_zsmul]

lemma el_nsmul (k : ℕ) (a : ℚ) : el ((k : ℚ) * a) = el a ^ k := by
  have h := el_zsmul (k : ℤ) a
  rw [zsmul_eq_mul, zpow_natCast] at h
  exact_mod_cast h

lemma el_int (k : ℤ) : el k = 1 := by
  have : (QuotientAddGroup.mk (k : ℚ) : QmodZ) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, by simp⟩
  unfold el
  rw [this, ofAdd_zero]

lemma el_surj (x : Multiplicative QmodZ) : ∃ q, el q = x := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
  exact ⟨q, by unfold el; rw [hq, ofAdd_toAdd]⟩

def lift (x : Multiplicative QmodZ) : ℚ := Classical.choose (el_surj x)

lemma el_lift (x : Multiplicative QmodZ) : el (lift x) = x := Classical.choose_spec (el_surj x)

lemma el_eq (a b : ℚ) (h : el a = el b) : ∃ k : ℤ, b = a + k := by
  have h1 : (QuotientAddGroup.mk a : QmodZ) = QuotientAddGroup.mk b :=
    Multiplicative.ofAdd.injective h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h1
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, ?_⟩
  rw [zsmul_eq_mul, mul_one] at hk
  rw [hk]
  ring

lemma el_m (m : ℕ) (m0 : m ≠ 0) : el (1 / m) ^ m = 1 := by
  rw [← el_nsmul]
  have : (m : ℚ) * (1 / m) = ((1 : ℤ) : ℚ) := by
    have : (m : ℚ) ≠ 0 := by exact_mod_cast m0
    rw [mul_one_div_cancel this, Int.cast_one]
  rw [this, el_int]

lemma zmul_pow (a b : Zhat1) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n := by
  refine MonoidHom.ext fun x => ?_
  simp only [MonoidHom.pow_apply, MonoidHom.mul_apply, mul_pow]

lemma zinv_mul (a b : Zhat1) : a * b⁻¹ * b = a := by
  refine MonoidHom.ext fun x => ?_
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, inv_mul_cancel_right]

lemma zdiv_pow (a b : Zhat1) (n : ℕ) (h : a ^ n = b ^ n) : (a * b⁻¹) ^ n = 1 := by
  refine MonoidHom.ext fun x => ?_
  have e := DFunLike.congr_fun h x
  simp only [MonoidHom.pow_apply] at e
  simp only [MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply,
    mul_pow, inv_pow, e, mul_inv_cancel]

lemma zeq_of_div (a b : Zhat1) (h : a * b⁻¹ = 1) : a = b := by
  refine MonoidHom.ext fun x => ?_
  have e := DFunLike.congr_fun h x
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at e
  exact mul_inv_eq_one.mp e

lemma zmmm (a b c d : Zhat1) : a * b * (c * d) = a * c * (b * d) := by
  refine MonoidHom.ext fun x => ?_
  simp only [MonoidHom.mul_apply, mul_mul_mul_comm]

lemma torsion_free (m : ℕ) (m0 : m ≠ 0) (f : Zhat1) (h : f ^ m = 1) : f = 1 := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨q, rfl⟩ := el_surj x
  have e : el q = el (q / m) ^ m := by
    rw [← el_nsmul]
    have : (m : ℚ) ≠ 0 := by exact_mod_cast m0
    rw [mul_div_cancel₀ q this]
  rw [e, map_pow, ← MonoidHom.pow_apply, h]
  rfl

lemma well (m : ℕ) (f : Zhat1) (hf : f (el (1 / m)) = 1) (a b : ℚ) (h : el a = el b) :
    f (el (a / m)) = f (el (b / m)) := by
  obtain ⟨k, hk⟩ := el_eq a b h
  have : b / m = a / m + k • (1 / (m : ℚ)) := by
    rw [hk, zsmul_eq_mul]
    ring
  rw [this, el_add, el_zsmul, map_mul, map_zpow, hf, one_zpow, mul_one]

def root (m : ℕ) (f : Zhat1) (hf : f (el (1 / m)) = 1) : Zhat1 where
  toFun x := f (el (lift x / m))
  map_one' := by
    have h : el (lift 1) = el 0 := by
      rw [el_lift]
      have := el_int 0
      rw [Int.cast_zero] at this
      rw [this]
    rw [well m f hf _ _ h, zero_div]
    have := el_int 0
    rw [Int.cast_zero] at this
    rw [this, map_one]
  map_mul' x y := by
    have h : el (lift (x * y)) = el (lift x + lift y) := by
      rw [el_add, el_lift, el_lift, el_lift]
    rw [well m f hf _ _ h, add_div, el_add, map_mul]

lemma root_apply (m : ℕ) (f : Zhat1) (hf : f (el (1 / m)) = 1) (x : Multiplicative QmodZ) :
    root m f hf x = f (el (lift x / m)) := rfl

lemma root_pow (m : ℕ) (m0 : m ≠ 0) (f : Zhat1) (hf : f (el (1 / m)) = 1) :
    root m f hf ^ m = f := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.pow_apply, root_apply, ← map_pow, ← el_nsmul]
  have : (m : ℚ) ≠ 0 := by exact_mod_cast m0
  rw [mul_div_cancel₀ _ this, el_lift]

lemma pow_at (m : ℕ) (m0 : m ≠ 0) (g : Zhat1) : (g ^ m) (el (1 / m)) = 1 := by
  rw [MonoidHom.pow_apply, ← map_pow, el_m m m0, map_one]

lemma find_m (N : Subgroup Zhat1) (hN : IsOpen (N : Set Zhat1)) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ f : Zhat1, f ∈ N ↔ f (el (1 / m)) = 1 := by
  let _ : TopologicalSpace Qbar := ⊥
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.mp hN
  have one : (fun x => (((1 : Zhat1) x : Qbarˣ) : Qbar)) ∈ U := by
    have : (1 : Zhat1) ∈ (N : Set Zhat1) := N.one_mem
    rw [← hUN] at this
    exact this
  obtain ⟨F, u, hu, sub⟩ := isOpen_pi_iff.mp hU _ one
  set M : ℕ := ∏ x ∈ F, (lift x).den with hM
  have M0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (lift x).den_nz
  have ker : ∀ f : Zhat1, f (el (1 / M)) = 1 → f ∈ N := by
    intro f hf
    show f ∈ (N : Set Zhat1)
    rw [← hUN]
    refine sub fun x hx => ?_
    have fx : f x = 1 := by
      obtain ⟨c, hc⟩ : (lift x).den ∣ M := Finset.dvd_prod_of_mem _ hx
      have e : lift x = ((lift x).num * c : ℤ) • (1 / (M : ℚ)) := by
        have c0 : (c : ℚ) ≠ 0 := by
          have : c ≠ 0 := fun h => M0 (by rw [hc, h, mul_zero])
          exact_mod_cast this
        have d0 : ((lift x).den : ℚ) ≠ 0 := by exact_mod_cast (lift x).den_nz
        rw [zsmul_eq_mul, hc]
        push_cast
        conv_lhs => rw [← Rat.num_div_den (lift x)]
        field_simp
      have : x = el (1 / M) ^ ((lift x).num * c : ℤ) := by
        rw [← el_zsmul, ← e, el_lift]
      rw [this, map_zpow, hf, one_zpow]
    have := (hu x hx).2
    simpa only [fx, MonoidHom.one_apply, Units.val_one] using this
  let ev : Zhat1 →* Qbarˣ := MonoidHom.eval (el (1 / M))
  set S : Subgroup Qbarˣ := N.map ev with hS
  have : NeZero M := ⟨M0⟩
  have evM : ∀ f : Zhat1, ev f ∈ rootsOfUnity M Qbar := by
    intro f
    rw [mem_rootsOfUnity]
    show f (el (1 / M)) ^ M = 1
    rw [← map_pow, el_m M M0, map_one]
  have SM : S ≤ rootsOfUnity M Qbar := by
    rintro _ ⟨f, _, rfl⟩
    exact evM f
  have : Finite S :=
    Finite.of_injective (Subgroup.inclusion SM) (Subgroup.inclusion_injective SM)
  set d := Nat.card S with hd
  have d0 : d ≠ 0 := Nat.card_pos.ne'
  have : NeZero d := ⟨d0⟩
  have cardM : Nat.card (rootsOfUnity M Qbar) = M := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar M
    exact hζ.card_rootsOfUnity
  have dM : d ∣ M := by
    have := Subgroup.card_dvd_of_le SM
    rwa [cardM] at this
  have Sd : S = rootsOfUnity d Qbar := by
    have le : S ≤ rootsOfUnity d Qbar := by
      intro x hx
      rw [mem_rootsOfUnity]
      have := pow_card_eq_one' (G := S) (x := ⟨x, hx⟩)
      exact congrArg Subtype.val this
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar d
    have cd : Nat.card (rootsOfUnity d Qbar) = d := hζ.card_rootsOfUnity
    have : Finite (rootsOfUnity d Qbar) := Nat.finite_of_card_ne_zero (cd.trans_ne d0)
    exact Subgroup.eq_of_le_of_card_ge le cd.le
  obtain ⟨m, hm⟩ := dM
  have m0 : m ≠ 0 := fun h => M0 (by rw [hm, h, mul_zero])
  refine ⟨m, m0, fun f => ?_⟩
  have key : f ∈ N ↔ ev f ∈ S := by
    constructor
    · exact fun h => ⟨f, h, rfl⟩
    · rintro ⟨g, hg, e⟩
      have : f * g⁻¹ ∈ N := by
        refine ker _ ?_
        have e' : g (el (1 / M)) = f (el (1 / M)) := e
        show f (el (1 / M)) * (g (el (1 / M)))⁻¹ = 1
        rw [e', mul_inv_cancel]
      have := N.mul_mem this hg
      exact (zinv_mul f g) ▸ this
  rw [key, Sd, mem_rootsOfUnity]
  show f (el (1 / M)) ^ d = 1 ↔ _
  have : el (1 / M) ^ d = el (1 / m) := by
    rw [← el_nsmul]
    congr 1
    have a : (d : ℚ) ≠ 0 := by exact_mod_cast d0
    have b : (m : ℚ) ≠ 0 := by exact_mod_cast m0
    rw [hm]
    push_cast
    field_simp
  rw [← map_pow, this]

lemma extend (m : ℕ) (m0 : m ≠ 0) (β : Qbarˣ) :
    ∃ F : Multiplicative ℚ →* Qbarˣ, F (Multiplicative.ofAdd (1 / (m : ℚ))) = β := by
  have : DivisibleBy (Additive Qbarˣ) ℤ := by
    refine divisibleByOfSMulRightSurj _ _ fun {n} hn x => ?_
    have pos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul x : Qbarˣ) : Qbar) pos
    have y0 : y ≠ 0 := by
      intro c
      rw [c, zero_pow pos.ne'] at hy
      exact (Additive.toMul x).ne_zero hy.symm
    have u : (Units.mk0 y y0) ^ n.natAbs = Additive.toMul x := by
      ext; simpa using hy
    rcases Int.natAbs_eq n with e | e
    · refine ⟨Additive.ofMul (Units.mk0 y y0), ?_⟩
      show n • Additive.ofMul (Units.mk0 y y0) = x
      rw [e, natCast_zsmul, ← ofMul_pow, u, ofMul_toMul]
    · refine ⟨-Additive.ofMul (Units.mk0 y y0), ?_⟩
      show n • -Additive.ofMul (Units.mk0 y y0) = x
      rw [e, neg_smul, smul_neg, neg_neg, natCast_zsmul, ← ofMul_pow, u, ofMul_toMul]
  have mq : (m : ℚ) ≠ 0 := by exact_mod_cast m0
  let i : ℤ →ₗ[ℤ] ℚ := LinearMap.toSpanSingleton ℤ ℚ (1 / m)
  let g : ℤ →ₗ[ℤ] Additive Qbarˣ := LinearMap.toSpanSingleton ℤ _ (Additive.ofMul β)
  have inj : Function.Injective i := by
    intro a b h
    simp only [i, LinearMap.toSpanSingleton_apply, zsmul_eq_mul] at h
    have := mul_right_cancel₀ (one_div_ne_zero mq) h
    exact_mod_cast this
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible (Additive Qbarˣ)).extension_property i inj g
  refine ⟨AddMonoidHom.toMultiplicativeLeft F.toAddMonoidHom, ?_⟩
  have := LinearMap.congr_fun hF 1
  simp only [LinearMap.comp_apply, i, g, LinearMap.toSpanSingleton_apply, one_smul] at this
  show Additive.toMul (F (1 / (m : ℚ))) = β
  rw [this, toMul_ofMul]

abbrev Gal : Type := Qbar ≃ₐ[ℚ] Qbar

instance isAlgClosureQbar : IsAlgClosure ℚ Qbar := by
  have e : (DivisionRing.toRatAlgebra : Algebra ℚ Qbar) = AlgebraicClosure.instAlgebra ℚ :=
    Subsingleton.elim _ _
  rw [e]
  exact AlgebraicClosure.instIsAlgClosure ℚ

instance : Algebra.IsAlgebraic ℚ Qbar := isAlgClosureQbar.isAlgebraic

instance : Normal ℚ Qbar := IsAlgClosure.normal ℚ Qbar

instance : IsGalois ℚ Qbar := {}

def act (σ : Gal) (u : Qbarˣ) : Qbarˣ := Units.map (σ : Qbar →* Qbar) u

lemma galAct_apply (σ : Gal) (f : Zhat1) (x : Multiplicative QmodZ) :
    galAct σ f x = act σ (f x) := rfl

lemma act_mul (σ : Gal) (a b : Qbarˣ) : act σ (a * b) = act σ a * act σ b :=
  map_mul (Units.map (σ : Qbar →* Qbar)) a b

lemma act_comp (σ τ : Gal) (a : Qbarˣ) : act (σ * τ) a = act σ (act τ a) := rfl

lemma hilbert (I : Subgroup Gal) (E : IntermediateField ℚ Qbar) [FiniteDimensional ℚ E]
    (c : I → Qbarˣ) (coc : ∀ σ τ : I, c (σ * τ) = c σ * act σ.1 (c τ))
    (triv : ∀ τ : I, τ.1 ∈ E.fixingSubgroup → c τ = 1) :
    ∃ β : Qbarˣ, ∀ σ : I, act σ.1 β = c σ * β := by
  classical
  set J : Subgroup I := E.fixingSubgroup.subgroupOf I with hJ
  let res : I → (E →ₐ[ℚ] Qbar) := fun σ => (σ.1 : Qbar →ₐ[ℚ] Qbar).comp E.val
  have res_eq : ∀ a b : I, res a = res b ↔ (QuotientGroup.mk a : I ⧸ J) = QuotientGroup.mk b := by
    intro a b
    rw [QuotientGroup.eq, hJ, Subgroup.mem_subgroupOf, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have h1 : a.1 x = b.1 x := AlgHom.congr_fun h ⟨x, hx⟩
      show a.1.symm (b.1 x) = x
      rw [← h1, AlgEquiv.symm_apply_apply]
    · intro h
      ext ⟨x, hx⟩
      have h1 : a.1.symm (b.1 x) = x := h x hx
      show a.1 x = b.1 x
      conv_lhs => rw [← h1]
      rw [AlgEquiv.apply_symm_apply]
  let ρ : I ⧸ J → (E →* Qbar) := fun q => (res q.out : E →* Qbar)
  have ρinj : Function.Injective ρ := by
    intro p q h
    have : res p.out = res q.out := by
      ext x
      exact DFunLike.congr_fun h x
    rw [res_eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    exact this
  have : Finite (I ⧸ J) := by
    have : Finite (E →ₐ[ℚ] Qbar) := inferInstance
    refine Finite.of_injective (fun q => res q.out) fun p q h => ρinj ?_
    exact congrArg (fun f : E →ₐ[ℚ] Qbar => (f : E →* Qbar)) h
  have := Fintype.ofFinite (I ⧸ J)
  have li : LinearIndependent Qbar (fun q => (ρ q : E → Qbar)) :=
    (linearIndependent_monoidHom E Qbar).comp ρ ρinj
  obtain ⟨z, hz⟩ : ∃ z : E, ∑ q, ((c q.out : Qbarˣ) : Qbar) * ρ q z ≠ 0 := by
    by_contra h
    push Not at h
    have h0 := Fintype.linearIndependent_iff.mp li (fun q => ((c q.out : Qbarˣ) : Qbar)) (by
      funext z
      rw [Finset.sum_apply]
      simpa using h z)
    exact (c (QuotientGroup.mk 1 : I ⧸ J).out).ne_zero (h0 _)
  set s := ∑ q, ((c q.out : Qbarˣ) : Qbar) * ρ q z with hs
  have rinv : ∀ a b : I, (QuotientGroup.mk a : I ⧸ J) = QuotientGroup.mk b → c a = c b := by
    intro a b h
    rw [QuotientGroup.eq] at h
    have t : c (a⁻¹ * b) = 1 := triv _ (Subgroup.mem_subgroupOf.mp h)
    have := coc a (a⁻¹ * b)
    rw [mul_inv_cancel_left, t] at this
    rw [this]
    have e1 : act a.1 (1 : Qbarˣ) = 1 := map_one (Units.map (a.1 : Qbar →* Qbar))
    rw [e1, mul_one]
  have eqn : ∀ σ : I, ((c σ : Qbarˣ) : Qbar) * σ.1 s = s := by
    intro σ
    rw [hs, map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun q => ?_
    show ((c σ : Qbarˣ) : Qbar) * σ.1 (((c q.out : Qbarˣ) : Qbar) * ρ q z)
      = ((c (σ • q).out : Qbarˣ) : Qbar) * ρ (σ • q) z
    have m1 : (QuotientGroup.mk (σ * q.out) : I ⧸ J) = QuotientGroup.mk (σ • q).out := by
      rw [QuotientGroup.out_eq']
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    have c1 : c (σ • q).out = c σ * act σ.1 (c q.out) := by
      rw [← rinv _ _ m1, coc]
    have r1 : ρ (σ • q) z = σ.1 (ρ q z) := by
      have := (res_eq _ _).mpr m1
      exact (AlgHom.congr_fun this z).symm
    rw [c1, r1, map_mul, Units.val_mul, mul_assoc]
    rfl
  refine ⟨(Units.mk0 s hz)⁻¹, fun σ => ?_⟩
  have e : c σ * act σ.1 (Units.mk0 s hz) = Units.mk0 s hz := by
    ext
    exact eqn σ
  have e2 : act σ.1 (Units.mk0 s hz)⁻¹ = (act σ.1 (Units.mk0 s hz))⁻¹ :=
    map_inv (Units.map (σ.1 : Qbar →* Qbar)) _
  rw [e2]
  conv_rhs => rw [← e]
  rw [mul_inv, mul_inv_cancel_left]

lemma lc_gal (v : Qbar) : IsLocallyConstant (fun σ : Gal => σ v) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  have st : IsOpen {τ : Gal | τ v = v} := by
    have := stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Qbar) v
    exact this
  refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' {τ : Gal | τ v = v},
    st.preimage (continuous_const_mul _), ?_, fun τ hτ => ?_⟩
  · show (σ⁻¹ * σ) v = v
    rw [inv_mul_cancel]; rfl
  · have h : σ.symm (τ v) = v := hτ
    have := congrArg σ h
    rwa [AlgEquiv.apply_symm_apply] at this

lemma cont_Zhat {Y : Type*} [TopologicalSpace Y] (f : Y → Zhat1)
    (h : ∀ x, IsLocallyConstant (fun y => ((f y x : Qbarˣ) : Qbar))) : Continuous f := by
  refine continuous_induced_rng.mpr ?_
  let _ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  exact continuous_pi fun x => (h x).continuous

lemma lc_Zhat (x : Multiplicative QmodZ) :
    IsLocallyConstant (fun f : Zhat1 => ((f x : Qbarˣ) : Qbar)) := by
  intro U
  let t : TopologicalSpace Qbar := ⊥
  have dt : DiscreteTopology Qbar := ⟨rfl⟩
  have c1 : Continuous (fun (f : Zhat1) (y : Multiplicative QmodZ) => ((f y : Qbarˣ) : Qbar)) :=
    continuous_induced_dom
  have c : Continuous (fun f : Zhat1 => ((f x : Qbarˣ) : Qbar)) :=
    (continuous_apply x).comp c1
  exact (isOpen_discrete U).preimage c

end

end OMA.Split158896

open OMA.Split158896 in
theorem OMA.solution : type_of% @OMA.S_mo_158896.main := by
  intro H hH
  have cpair : Continuous (fun g : OMA.S_mo_158896.G => (g.left, g.right)) :=
    continuous_induced_dom
  have cinl : Continuous (fun z : Zhat1 => (SemidirectProduct.inl z : OMA.S_mo_158896.G)) :=
    continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)
  have cinr : Continuous (fun σ : Gal => (SemidirectProduct.inr σ : OMA.S_mo_158896.G)) :=
    continuous_induced_rng.mpr (continuous_const.prodMk continuous_id)
  set N : Subgroup Zhat1 := H.comap SemidirectProduct.inl with hN
  have Nopen : IsOpen (N : Set Zhat1) := hH.preimage cinl
  obtain ⟨m, m0, hm⟩ := find_m N Nopen
  set I : Subgroup Gal := H.map SemidirectProduct.rightHom with hI
  set V : Subgroup Gal := H.comap SemidirectProduct.inr with hV
  have Vopen : IsOpen (V : Set Gal) := hH.preimage cinr
  have VI : V ≤ I := fun σ hσ => ⟨_, hσ, rfl⟩
  have Iopen : IsOpen (I : Set Gal) := Subgroup.isOpen_mono VI Vopen
  set K : IntermediateField ℚ Qbar := IntermediateField.fixedField I with hK
  have KI : K.fixingSubgroup = I := by
    have := InfiniteGalois.fixingSubgroup_fixedField
      (⟨I, Subgroup.isClosed_of_isOpen I Iopen⟩ : ClosedSubgroup Gal)
    exact this
  have Kfin : FiniteDimensional ℚ K := by
    rw [← InfiniteGalois.isOpen_iff_finite]
    show IsOpen (K.fixingSubgroup : Set Gal)
    rw [KI]
    exact Iopen
  obtain ⟨E, Efin, _, EV⟩ : ∃ E : IntermediateField ℚ Qbar, FiniteDimensional ℚ E ∧
      Normal ℚ E ∧ (E.fixingSubgroup : Set Gal) ⊆ V := by
    have := (krullTopology_mem_nhds_one_iff_of_normal ℚ Qbar (V : Set Gal)).mp
      (Vopen.mem_nhds V.one_mem)
    exact this
  have lifts : ∀ σ : I, ∃ z : Zhat1, (⟨z, σ.1⟩ : OMA.S_mo_158896.G) ∈ H := by
    rintro ⟨σ, g, hg, rfl⟩
    exact ⟨g.left, hg⟩
  choose z hz using lifts
  set c : I → Qbarˣ := fun σ => z σ (el (1 / m)) with hc
  have unique : ∀ (σ : I) (w : Zhat1), (⟨w, σ.1⟩ : OMA.S_mo_158896.G) ∈ H →
      w (el (1 / m)) = c σ := by
    intro σ w hw
    have h1 := H.mul_mem hw (H.inv_mem (hz σ))
    have e : (⟨w, σ.1⟩ : OMA.S_mo_158896.G) * (⟨z σ, σ.1⟩ : OMA.S_mo_158896.G)⁻¹
        = SemidirectProduct.inl (w * (z σ)⁻¹) := by
      rw [mul_inv_eq_iff_eq_mul]
      refine SemidirectProduct.ext ?_ ?_
      · show w = w * (z σ)⁻¹ * galAct 1 (z σ)
        rw [map_one]
        exact (zinv_mul w (z σ)).symm
      · exact (one_mul _).symm
    rw [e] at h1
    have h2 : w * (z σ)⁻¹ ∈ N := h1
    rw [hm] at h2
    exact mul_inv_eq_one.mp h2
  have coc : ∀ σ τ : I, c (σ * τ) = c σ * act σ.1 (c τ) := by
    intro σ τ
    have h1 := H.mul_mem (hz σ) (hz τ)
    exact (unique (σ * τ) _ h1).symm
  have triv : ∀ τ : I, τ.1 ∈ E.fixingSubgroup → c τ = 1 := by
    intro τ hτ
    have h1 : (⟨1, τ.1⟩ : OMA.S_mo_158896.G) ∈ H := EV hτ
    exact (unique τ 1 h1).symm
  obtain ⟨β, hβ⟩ := hilbert I E c coc triv
  obtain ⟨F, hF⟩ := extend m m0 β
  set FF : ℚ → Qbarˣ := fun q => F (Multiplicative.ofAdd q) with hFF
  have Fadd : ∀ a b, FF (a + b) = FF a * FF b := fun a b => by
    simp only [hFF, ofAdd_add, map_mul]
  have Fz : ∀ (k : ℤ) (a : ℚ), FF (k • a) = FF a ^ k := fun k a => by
    simp only [hFF, ofAdd_zsmul, map_zpow]
  have Fm : FF (1 / m) = β := hF
  have cm : ∀ σ : I, c σ ^ m = 1 := by
    intro σ
    show (z σ (el (1 / m))) ^ m = 1
    rw [← map_pow, el_m m m0, map_one]
  have fixk : ∀ (σ : I) (k : ℤ), act σ.1 (FF k) = FF k := by
    intro σ k
    have e : (k : ℚ) = (k * m : ℤ) • (1 / (m : ℚ)) := by
      have : (m : ℚ) ≠ 0 := by exact_mod_cast m0
      rw [zsmul_eq_mul]
      push_cast
      field_simp
    have fb : act σ.1 (β ^ m) = β ^ m := by
      have : act σ.1 (β ^ m) = (act σ.1 β) ^ m :=
        map_pow (Units.map (σ.1 : Qbar →* Qbar)) β m
      rw [this, hβ, mul_pow, cm, one_mul]
    have e2 : FF k = (β ^ m) ^ k := by
      rw [e, Fz, Fm, mul_comm, zpow_mul, zpow_natCast]
    rw [e2]
    have : act σ.1 ((β ^ m) ^ k) = (act σ.1 (β ^ m)) ^ k :=
      map_zpow (Units.map (σ.1 : Qbar →* Qbar)) _ k
    rw [this, fb]
  set D : Gal → ℚ → Qbarˣ := fun σ q => act σ (FF q) / FF q with hD
  have Dwell : ∀ (σ : I) (a b : ℚ), el a = el b → D σ.1 a = D σ.1 b := by
    intro σ a b h
    obtain ⟨k, rfl⟩ := el_eq a b h
    simp only [hD]
    rw [Fadd, act_mul, fixk, mul_div_mul_right_eq_div]
  have Dadd : ∀ (σ : Gal) (a b : ℚ), D σ (a + b) = D σ a * D σ b := by
    intro σ a b
    simp only [hD]
    rw [Fadd, act_mul, mul_div_mul_comm]
  let d : I → Zhat1 := fun σ =>
    { toFun := fun x => D σ.1 (lift x)
      map_one' := by
        have h : el (lift 1) = el ((0 : ℤ) : ℚ) := by rw [el_lift, el_int]
        rw [Dwell σ _ _ h]
        simp only [hD]
        rw [fixk, div_self']
      map_mul' := fun x y => by
        have h : el (lift (x * y)) = el (lift x + lift y) := by
          rw [el_add, el_lift, el_lift, el_lift]
        rw [Dwell σ _ _ h, Dadd] }
  have dm : ∀ σ : I, d σ (el (1 / m)) = c σ := by
    intro σ
    show D σ.1 (lift (el (1 / m))) = c σ
    rw [Dwell σ _ (1 / m) (el_lift _)]
    simp only [hD]
    rw [Fm, hβ, mul_div_cancel_right]
  have dcoc : ∀ σ τ : I, d (σ * τ) = d σ * galAct σ.1 (d τ) := by
    intro σ τ
    refine MonoidHom.ext fun x => ?_
    show D (σ.1 * τ.1) (lift x) = D σ.1 (lift x) * act σ.1 (D τ.1 (lift x))
    simp only [hD]
    have : act σ.1 (act τ.1 (FF (lift x)) / FF (lift x))
        = act σ.1 (act τ.1 (FF (lift x))) / act σ.1 (FF (lift x)) :=
      map_div (Units.map (σ.1 : Qbar →* Qbar)) _ _
    rw [this, act_comp, mul_comm, div_mul_div_cancel]
  have dH : ∀ σ : I, (⟨d σ, σ.1⟩ : OMA.S_mo_158896.G) ∈ H := by
    intro σ
    have h1 : d σ * (z σ)⁻¹ ∈ N := by
      rw [hm]
      show d σ (el (1 / m)) * (z σ (el (1 / m)))⁻¹ = 1
      rw [dm, mul_inv_cancel]
    have h2 := H.mul_mem (show SemidirectProduct.inl (d σ * (z σ)⁻¹) ∈ H from h1) (hz σ)
    have e : SemidirectProduct.inl (d σ * (z σ)⁻¹) * (⟨z σ, σ.1⟩ : OMA.S_mo_158896.G)
        = ⟨d σ, σ.1⟩ := by
      refine SemidirectProduct.ext ?_ ?_
      · show d σ * (z σ)⁻¹ * galAct 1 (z σ) = d σ
        rw [map_one]
        exact zinv_mul (d σ) (z σ)
      · exact one_mul _
    rwa [e] at h2
  have toI : ∀ s : K.fixingSubgroup, s.1 ∈ I := fun s => KI.le s.2
  let ι : K.fixingSubgroup → I := fun s => ⟨s.1, toI s⟩
  have fmem : ∀ (a : Zhat1) (s : K.fixingSubgroup),
      (⟨a ^ m * d (ι s), s.1⟩ : OMA.S_mo_158896.G) ∈ H := by
    intro a s
    have h1 : a ^ m ∈ N := (hm _).mpr (pow_at m m0 a)
    have h2 := H.mul_mem (show SemidirectProduct.inl (a ^ m) ∈ H from h1) (dH (ι s))
    have e : SemidirectProduct.inl (a ^ m) * (⟨d (ι s), s.1⟩ : OMA.S_mo_158896.G)
        = ⟨a ^ m * d (ι s), s.1⟩ := by
      refine SemidirectProduct.ext ?_ ?_
      · show a ^ m * galAct 1 (d (ι s)) = a ^ m * d (ι s)
        rw [map_one]
        rfl
      · exact one_mul _
    rwa [e] at h2
  have gI : ∀ g : H, g.1.right ∈ I := fun g => ⟨g.1, g.2, rfl⟩
  have gK : ∀ g : H, g.1.right ∈ K.fixingSubgroup := fun g => KI.ge (gI g)
  have quot : ∀ g : H, (g.1.left * (d ⟨g.1.right, gI g⟩)⁻¹) (el (1 / m)) = 1 := by
    intro g
    have h1 : g.1.left (el (1 / m)) = c ⟨g.1.right, gI g⟩ := unique _ _ g.2
    show g.1.left (el (1 / m)) * (d ⟨g.1.right, gI g⟩ (el (1 / m)))⁻¹ = 1
    rw [h1, dm, mul_inv_cancel]
  let fwd : Zhat1 ⋊[galActK K] K.fixingSubgroup → H := fun x =>
    ⟨⟨x.left ^ m * d (ι x.right), x.right.1⟩, fmem x.left x.right⟩
  have fmul : ∀ x y, fwd (x * y) = fwd x * fwd y := by
    intro x y
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    show (x.left * galAct x.right.1 y.left) ^ m * d (ι (x.right * y.right))
      = (x.left ^ m * d (ι x.right)) * galAct x.right.1 (y.left ^ m * d (ι y.right))
    have e : ι (x.right * y.right) = ι x.right * ι y.right := rfl
    rw [e, dcoc, map_mul (galAct x.right.1), map_pow (galAct x.right.1), zmul_pow]
    exact zmmm _ _ _ _
  have finj : Function.Injective fwd := by
    intro x y h
    have h1 := congrArg Subtype.val h
    have hr : x.right = y.right := Subtype.ext (congrArg SemidirectProduct.right h1)
    have hl : x.left ^ m * d (ι x.right) = y.left ^ m * d (ι y.right) :=
      congrArg SemidirectProduct.left h1
    rw [hr] at hl
    have hp : x.left ^ m = y.left ^ m := by
      refine MonoidHom.ext fun t => ?_
      have := DFunLike.congr_fun hl t
      simp only [MonoidHom.mul_apply] at this
      exact mul_right_cancel this
    have := torsion_free m m0 _ (zdiv_pow _ _ m hp)
    exact SemidirectProduct.ext (zeq_of_div _ _ this) hr
  let bwd : H → Zhat1 ⋊[galActK K] K.fixingSubgroup := fun g =>
    ⟨root m _ (quot g), ⟨g.1.right, gK g⟩⟩
  have fb : ∀ g, fwd (bwd g) = g := by
    intro g
    apply Subtype.ext
    refine SemidirectProduct.ext ?_ rfl
    show root m _ (quot g) ^ m * d ⟨g.1.right, gI g⟩ = g.1.left
    rw [root_pow m m0]
    exact zinv_mul _ _
  have bf : ∀ x, bwd (fwd x) = x := fun x => finj (fb (fwd x))
  have cX : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => (x.left, x.right)) :=
    continuous_induced_dom
  have cfwd : Continuous fwd := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · refine cont_Zhat _ fun x => ?_
      have l1 : IsLocallyConstant (fun y : Zhat1 ⋊[galActK K] K.fixingSubgroup =>
          ((y.left x : Qbarˣ) : Qbar)) :=
        (lc_Zhat x).comp_continuous (continuous_fst.comp cX)
      have l2 : IsLocallyConstant (fun y : Zhat1 ⋊[galActK K] K.fixingSubgroup =>
          y.right.1 ((FF (lift x) : Qbarˣ) : Qbar)) :=
        (lc_gal _).comp_continuous (continuous_subtype_val.comp (continuous_snd.comp cX))
      exact IsLocallyConstant.comp₂ l1 l2 (fun a b =>
        a ^ m * (b * (((FF (lift x))⁻¹ : Qbarˣ) : Qbar)))
    · exact continuous_subtype_val.comp (continuous_snd.comp cX)
  have cH : Continuous (fun g : H => (g.1.left, g.1.right)) := cpair.comp continuous_subtype_val
  have cbwd : Continuous bwd := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · refine cont_Zhat _ fun x => ?_
      set y := el (lift x / m) with hy
      have l1 : IsLocallyConstant (fun g : H => ((g.1.left y : Qbarˣ) : Qbar)) :=
        (lc_Zhat y).comp_continuous (continuous_fst.comp cH)
      have l2 : IsLocallyConstant (fun g : H => g.1.right ((FF (lift y) : Qbarˣ) : Qbar)) :=
        (lc_gal _).comp_continuous (continuous_snd.comp cH)
      have l3 := IsLocallyConstant.comp₂ l1 l2 (fun a b =>
        a * (b * (((FF (lift y))⁻¹ : Qbarˣ) : Qbar))⁻¹)
      have e : (fun g : H => (((bwd g).left x : Qbarˣ) : Qbar)) = fun g : H =>
          ((g.1.left y : Qbarˣ) : Qbar) * (g.1.right ((FF (lift y) : Qbarˣ) : Qbar)
            * (((FF (lift y))⁻¹ : Qbarˣ) : Qbar))⁻¹ := by
        funext g
        show ((g.1.left y * (D g.1.right (lift y))⁻¹ : Qbarˣ) : Qbar) = _
        simp only [hD, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rfl
      show IsLocallyConstant (fun g : H => (((bwd g).left x : Qbarˣ) : Qbar))
      rw [e]
      exact l3
    · exact Continuous.subtype_mk (continuous_snd.comp cH) _
  refine ⟨K, Kfin, ?_⟩
  let e : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃ₜ* H :=
    { toFun := fwd
      invFun := bwd
      left_inv := bf
      right_inv := fb
      map_mul' := fmul
      continuous_toFun := cfwd
      continuous_invFun := cbwd }
  exact ⟨e, fun x => rfl⟩
