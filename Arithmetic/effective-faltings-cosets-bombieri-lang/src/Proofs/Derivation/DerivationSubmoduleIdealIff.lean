module
public import Proofs.NumberField.NumberFieldValuationDerivation2

public section

noncomputable section

namespace aux_sym_5167.AuxNs416

namespace AuxNs4615

variable {R : Type} [CommRing R] (I : Ideal R) (d : Derivation ℤ R R)

theorem submodule_iff_lem_10 (n : ℕ) (a : R) :
    a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem aux_mem_lem_613 (n : ℕ) : ∀ a ∈ I ^ (n + 1), d a ∈ I ^ n := by
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hx) ?_
      rw [pow_succ, mul_comm y]
      exact Ideal.mul_mem_mul (ih x hx) hy
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

theorem submodule_eq_lem_43 {n : ℕ} {a b : R}
    (h : (Submodule.Quotient.mk a : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (d a) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (d b) := by
  rw [Submodule.Quotient.eq, submodule_iff_lem_10] at h ⊢
  rw [← map_sub]
  exact aux_mem_lem_613 I d n _ h

def auxDef_1247 {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) : R :=
  (Submodule.Quotient.mk_surjective _ q).choose

theorem submodule_eq_lem_16 {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) :
    Submodule.Quotient.mk (auxDef_1247 I q) = q :=
  (Submodule.Quotient.mk_surjective _ q).choose_spec

def aux_sym_217 (x : AdicCompletion I R) (n : ℕ) : R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  Submodule.Quotient.mk (d (auxDef_1247 I (x.val (n + 1))))

theorem aux_lem_25330 (x : AdicCompletion I R) (n : ℕ) (a : R) (ha : Submodule.Quotient.mk a = x.val (n + 1)) :
    aux_sym_217 I d x n = Submodule.Quotient.mk (d a) :=
  submodule_eq_lem_43 I d ((submodule_eq_lem_16 I _).trans ha.symm)

theorem aux_eq_lem_11119 (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (aux_sym_217 I d x n) = aux_sym_217 I d x m := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [aux_lem_25330 I d x n a ha, aux_lem_25330 I d x m a ?_]
  · rfl
  · rw [← x.2 (Nat.succ_le_succ hmn), ← ha]
    rfl

def aux_sym_383 (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨aux_sym_217 I d x, fun hmn => aux_eq_lem_11119 I d x hmn⟩

theorem submodule_eq_lem_55 (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : Submodule.Quotient.mk a = x.val (n + 1)) : x.val n = Submodule.Quotient.mk a := by
  rw [← x.2 (Nat.le_succ n), ← ha]
  rfl

theorem aux_eq_lem_6161 (x y : AdicCompletion I R) : aux_sym_383 I d (x + y) = aux_sym_383 I d x + aux_sym_383 I d y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show aux_sym_217 I d (x + y) n = aux_sym_217 I d x n + aux_sym_217 I d y n
  rw [aux_lem_25330 I d (x + y) n (a + b) ?_, aux_lem_25330 I d x n a ha, aux_lem_25330 I d y n b hb, map_add,
    Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_add, ha, hb]
  rfl

theorem aux_eq_lem_6842 (x y : AdicCompletion I R) :
    aux_sym_383 I d (x * y) = x • aux_sym_383 I d y + y • aux_sym_383 I d x := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show aux_sym_217 I d (x * y) n = x.val n * aux_sym_217 I d y n + y.val n * aux_sym_217 I d x n
  rw [aux_lem_25330 I d (x * y) n (a * b) ?_, aux_lem_25330 I d x n a ha, aux_lem_25330 I d y n b hb,
    submodule_eq_lem_55 I x n a ha, submodule_eq_lem_55 I y n b hb, Derivation.leibniz]
  · rfl
  · rw [AdicCompletion.val_mul, ← ha, ← hb]
    rfl

def derivation_aux_2 : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk' (AddMonoidHom.mk' (aux_sym_383 I d) (aux_eq_lem_6161 I d)).toIntLinearMap (aux_eq_lem_6842 I d)

theorem alg_hom_eq_lem_317 (a : R) :
    derivation_aux_2 I d (algebraMap R _ a) = algebraMap R _ (d a) := by
  refine AdicCompletion.ext fun n => ?_
  show aux_sym_217 I d (algebraMap R _ a) n = _
  rw [aux_lem_25330 I d _ n a rfl]
  rfl

end AuxNs4615

theorem aux_lem_5672 : AuxNs4615 := by
  intro R _ I d
  exact ⟨AuxNs4615.derivation_aux_2 I d, AuxNs4615.alg_hom_eq_lem_317 I d⟩

end aux_sym_5167.AuxNs416
