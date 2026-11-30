import OMAStatements.S_mo_511864

/-
Disproof. Let K be the powerset semiring of the group of order two (union as
addition, pointwise product), written as two membership bits. We glue two local
charts over a pseudocircle: R consists of quadruples (c, d, v1, v2) of elements
of K with c, d below v1 and v2. The module M is the same with the condition on d
twisted by the nontrivial group element in the first coordinate. Then M tensor M
is isomorphic to R, but M is not isomorphic to R. R is finite, hence semi-local.
-/

namespace OMA.Pic511864

structure K where
  e : Bool
  g : Bool
  deriving DecidableEq

instance : Fintype K :=
  ⟨{⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩},
    fun x => by
      cases x with
      | mk a b => cases a <;> cases b <;> decide⟩

instance : Zero K := ⟨⟨false, false⟩⟩
instance : One K := ⟨⟨true, false⟩⟩
instance : Add K := ⟨fun x y => ⟨x.e || y.e, x.g || y.g⟩⟩
instance : Mul K := ⟨fun x y => ⟨x.e && y.e || x.g && y.g, x.e && y.g || x.g && y.e⟩⟩

instance : CommSemiring K where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  nsmul := nsmulRec

def s : K := ⟨false, true⟩

abbrev P := K × K × K × K

lemma add_le (a b v w : K) : a + v = v → b + w = w → (a + b) + (v + w) = v + w := by
  intro h1 h2
  rw [add_add_add_comm, h1, h2]

lemma mul_le : ∀ a b v w : K, a + v = v → b + w = w → a * b + v * w = v * w := by decide

lemma mul_le_tw : ∀ a b v w : K, a + v = v → b + s * w = s * w →
    a * b + s * (v * w) = s * (v * w) := by decide

lemma mul_tw_tw : ∀ a b v w : K, a + s * v = s * v → b + s * w = s * w →
    a * b + v * w = v * w := by decide

def Rs : Subsemiring P where
  carrier := {x | x.1 + x.2.2.1 = x.2.2.1 ∧ x.1 + x.2.2.2 = x.2.2.2 ∧
    x.2.1 + x.2.2.1 = x.2.2.1 ∧ x.2.1 + x.2.2.2 = x.2.2.2}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact zero_add _
  one_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> show (1 : K) + 1 = 1 <;> decide
  add_mem' := by
    rintro x y ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    exact ⟨add_le _ _ _ _ a a', add_le _ _ _ _ b b', add_le _ _ _ _ c c', add_le _ _ _ _ d d'⟩
  mul_mem' := by
    rintro x y ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    exact ⟨mul_le _ _ _ _ a a', mul_le _ _ _ _ b b', mul_le _ _ _ _ c c', mul_le _ _ _ _ d d'⟩

abbrev R := Rs

def Ms : Submodule R P where
  carrier := {x | x.1 + x.2.2.1 = x.2.2.1 ∧ x.1 + x.2.2.2 = x.2.2.2 ∧
    x.2.1 + s * x.2.2.1 = s * x.2.2.1 ∧ x.2.1 + x.2.2.2 = x.2.2.2}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact zero_add _
    · exact zero_add _
    · exact zero_add _
    · exact zero_add _
  add_mem' := by
    rintro x y ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩
    refine ⟨add_le _ _ _ _ a a', add_le _ _ _ _ b b', ?_, add_le _ _ _ _ d d'⟩
    show (x.2.1 + y.2.1) + s * (x.2.2.1 + y.2.2.1) = s * (x.2.2.1 + y.2.2.1)
    rw [mul_add]
    exact add_le _ _ _ _ c c'
  smul_mem' := by
    rintro ⟨r, a, b, c, d⟩ x ⟨a', b', c', d'⟩
    exact ⟨mul_le _ _ _ _ a a', mul_le _ _ _ _ b b', mul_le_tw _ _ _ _ c c', mul_le _ _ _ _ d d'⟩

abbrev M := Ms

def pr (m n : M) : R :=
  ⟨m.1 * n.1, by
    obtain ⟨a, b, c, d⟩ := m.2
    obtain ⟨a', b', c', d'⟩ := n.2
    exact ⟨mul_le _ _ _ _ a a', mul_le _ _ _ _ b b', mul_tw_tw _ _ _ _ c c', mul_le _ _ _ _ d d'⟩⟩

def prL : M →ₗ[R] M →ₗ[R] R :=
  LinearMap.mk₂ R pr
    (fun a b c => by
      apply Subtype.ext
      show (a.1 + b.1) * c.1 = a.1 * c.1 + b.1 * c.1
      rw [add_mul])
    (fun r a b => by
      apply Subtype.ext
      show (r.1 * a.1) * b.1 = r.1 * (a.1 * b.1)
      rw [mul_assoc])
    (fun a b c => by
      apply Subtype.ext
      show a.1 * (b.1 + c.1) = a.1 * b.1 + a.1 * c.1
      rw [mul_add])
    (fun r a b => by
      apply Subtype.ext
      show a.1 * (r.1 * b.1) = r.1 * (a.1 * b.1)
      rw [mul_left_comm])

def S' : M := ⟨(1, 0, 1, 1), by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> decide⟩

def T' : M := ⟨(0, 1, s, 1), by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> decide⟩

lemma one_eq : pr S' S' + pr T' T' = 1 := by
  apply Subtype.ext
  show ((1, 0, 1, 1) : P) * (1, 0, 1, 1) + (0, 1, s, 1) * (0, 1, s, 1) = 1
  decide

lemma swap (a b c : M) : pr a b • c = pr c b • a := by
  apply Subtype.ext
  show (a.1 * b.1) * c.1 = (c.1 * b.1) * a.1
  ring

lemma swap2 (a b c : M) : pr a b • c = pr b c • a := by
  apply Subtype.ext
  show (a.1 * b.1) * c.1 = (b.1 * c.1) * a.1
  ring

open TensorProduct in
lemma key (m n a : M) : pr m n • (a ⊗ₜ[R] a) = m ⊗ₜ[R] (pr a a • n) := by
  rw [smul_tmul', swap2 m n a, ← smul_tmul', ← tmul_smul, swap2 n a a]

open TensorProduct in
noncomputable def equiv : M ⊗[R] M ≃ₗ[R] R :=
  LinearEquiv.ofLinearMap (TensorProduct.lift prL)
    (LinearMap.toSpanSingleton R (M ⊗[R] M) (S' ⊗ₜ S' + T' ⊗ₜ T'))
    (by
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul, map_add,
        TensorProduct.lift.tmul, LinearMap.id_apply]
      exact one_eq)
    (by
      apply TensorProduct.ext'
      intro m n
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        TensorProduct.lift.tmul, LinearMap.id_apply]
      show pr m n • (S' ⊗ₜ[R] S' + T' ⊗ₜ[R] T') = m ⊗ₜ[R] n
      rw [smul_add, key, key, ← tmul_add, ← add_smul, one_eq, one_smul])

lemma no_gen : ∀ a v w : K, a + v = v → a + w = w →
    ∀ r q : K, r * a = 1 → q * v = 1 → ∀ q' : K, q' * w = 1 →
    ∀ b r' : K, b + s * v = s * v → b + w = w → r' * b = 1 → False := by decide

theorem not_free : ¬ Nonempty (M ≃ₗ[R] R) := by
  rintro ⟨f⟩
  have gen : ∀ m : M, ∃ r : R, r • f.symm 1 = m := by
    intro m
    refine ⟨f m, ?_⟩
    rw [← map_smul, smul_eq_mul, mul_one, f.symm_apply_apply]
  obtain ⟨r, hr⟩ := gen S'
  obtain ⟨q, hq⟩ := gen T'
  have h1 : r.1 * (f.symm 1).1 = (1, 0, 1, 1) := congrArg Subtype.val hr
  have h2 : q.1 * (f.symm 1).1 = (0, 1, s, 1) := congrArg Subtype.val hq
  obtain ⟨a, b, c, d⟩ := (f.symm 1).2
  exact no_gen _ _ _ a b r.1.1 r.1.2.2.1 (congrArg (fun x : P => x.1) h1)
    (congrArg (fun x : P => x.2.2.1) h1) r.1.2.2.2 (congrArg (fun x : P => x.2.2.2) h1)
    _ q.1.2.1 c d (congrArg (fun x : P => x.2.1) h2)

end OMA.Pic511864

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511864.main) := by
  intro h
  have hs : Subsingleton (CommRing.Pic OMA.Pic511864.R) :=
    h OMA.Pic511864.R inferInstance
  have : Module.Invertible OMA.Pic511864.R OMA.Pic511864.M :=
    Module.Invertible.left OMA.Pic511864.equiv
  exact OMA.Pic511864.not_free
    (CommRing.Pic.mk_eq_one_iff.mp (Subsingleton.elim _ _))
