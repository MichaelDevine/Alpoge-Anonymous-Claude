module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680

public section

noncomputable section

namespace Arithmetic2.CompleteVarieties

namespace MatrixLinearNs1838

variable {R : Type} [CommRing R] (I : Ideal R) (d : Derivation ℤ R R)

theorem submodule_iff_lem_118 (n : ℕ) (a : R) :
    a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem ideal_submodule_abs_mem_lem (n : ℕ) : ∀ a ∈ I ^ (n + 1), d a ∈ I ^ n := by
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

theorem submodule_eq_lem_316 {n : ℕ} {a b : R}
    (h : (Submodule.Quotient.mk a : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (d a) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (d b) := by
  rw [Submodule.Quotient.eq, submodule_iff_lem_118] at h ⊢
  rw [← map_sub]
  exact ideal_submodule_abs_mem_lem I d n _ h

def IsZmodLtPred {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) : R :=
  (Submodule.Quotient.mk_surjective _ q).choose

theorem submodule_eq_lem_152 {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) :
    Submodule.Quotient.mk (IsZmodLtPred I q) = q :=
  (Submodule.Quotient.mk_surjective _ q).choose_spec

def artinGaloisDef_40 (x : AdicCompletion I R) (n : ℕ) : R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  Submodule.Quotient.mk (d (IsZmodLtPred I (x.val (n + 1))))

theorem zmod_eq_lem_874 (x : AdicCompletion I R) (n : ℕ) (a : R) (ha : Submodule.Quotient.mk a = x.val (n + 1)) :
    artinGaloisDef_40 I d x n = Submodule.Quotient.mk (d a) :=
  submodule_eq_lem_316 I d ((submodule_eq_lem_152 I _).trans ha.symm)

theorem matrix_linear_eq_lem_9430 (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (artinGaloisDef_40 I d x n) = artinGaloisDef_40 I d x m := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [zmod_eq_lem_874 I d x n a ha, zmod_eq_lem_874 I d x m a ?_]
  · rfl
  · rw [← x.2 (Nat.succ_le_succ hmn), ← ha]
    rfl

def extend_2 (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨artinGaloisDef_40 I d x, fun hmn => matrix_linear_eq_lem_9430 I d x hmn⟩

theorem submodule_eq_lem_408 (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : Submodule.Quotient.mk a = x.val (n + 1)) : x.val n = Submodule.Quotient.mk a := by
  rw [← x.2 (Nat.le_succ n), ← ha]
  rfl

theorem matrix_linear_eq_lem_5194 (x y : AdicCompletion I R) : extend_2 I d (x + y) = extend_2 I d x + extend_2 I d y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show artinGaloisDef_40 I d (x + y) n = artinGaloisDef_40 I d x n + artinGaloisDef_40 I d y n
  rw [zmod_eq_lem_874 I d (x + y) n (a + b) ?_, zmod_eq_lem_874 I d x n a ha, zmod_eq_lem_874 I d y n b hb, map_add,
    Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_add, ha, hb]
  rfl

theorem matrix_linear_eq_lem_5802 (x y : AdicCompletion I R) :
    extend_2 I d (x * y) = x • extend_2 I d y + y • extend_2 I d x := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show artinGaloisDef_40 I d (x * y) n = x.val n * artinGaloisDef_40 I d y n + y.val n * artinGaloisDef_40 I d x n
  rw [zmod_eq_lem_874 I d (x * y) n (a * b) ?_, zmod_eq_lem_874 I d x n a ha, zmod_eq_lem_874 I d y n b hb,
    submodule_eq_lem_408 I x n a ha, submodule_eq_lem_408 I y n b hb, Derivation.leibniz]
  · rfl
  · rw [AdicCompletion.val_mul, ← ha, ← hb]
    rfl

def matrixLinearDef_750 : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk' (AddMonoidHom.mk' (extend_2 I d) (matrix_linear_eq_lem_5194 I d)).toIntLinearMap (matrix_linear_eq_lem_5802 I d)

theorem matrix_linear_eq_lem_10864 (a : R) :
    matrixLinearDef_750 I d (algebraMap R _ a) = algebraMap R _ (d a) := by
  refine AdicCompletion.ext fun n => ?_
  show artinGaloisDef_40 I d (algebraMap R _ a) n = _
  rw [zmod_eq_lem_874 I d _ n a rfl]
  rfl

end MatrixLinearNs1838

theorem matrix_linear_eq_lem_2374 : MatrixLinearNs1838 := by
  intro R _ I d
  exact ⟨MatrixLinearNs1838.matrixLinearDef_750 I d, MatrixLinearNs1838.matrix_linear_eq_lem_10864 I d⟩

end Arithmetic2.CompleteVarieties
