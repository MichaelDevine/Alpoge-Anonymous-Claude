module
public import Proofs.CoreArithmetic.FieldToF
public import Mathlib
public import Proofs.CoreArithmetic.FieldMatrixMatrix236

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

section General
variable {R O : Type} [CommRing R] [CommRing O] [Algebra R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) {m n n' p : Type}

theorem matrix_linear_prop_lem_726 (t u : Matrix m n O) : matrixDef_8 b (t + u) = matrixDef_8 b t + matrixDef_8 b u := by
  ext p q
  simp [matrixDef_8, add_mul]

theorem matrix_linear_prop_lem_2382 [Fintype n] (t : Matrix m n O) (u : Matrix n p O) : matrixDef_8 b (t * u) = matrixDef_8 b t * matrixDef_8 b u := by
  ext ⟨k, a⟩ ⟨j, c⟩
  simp only [matrixDef_8, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  conv_lhs => rw [← b.sum_repr (u i j * b c)]
  rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem polynomial_rings_le_lem_974 [DecidableEq m] : matrixDef_8 b (1 : Matrix m m O) = 1 := by
  ext ⟨k, a⟩ ⟨i, c⟩
  simp only [matrixDef_8, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : k = i
  · subst h
    by_cases h2 : a = c
    · subst h2
      simp
    · simp [h2, Module.Basis.repr_self, Finsupp.single_apply, Ne.symm h2]
  · simp [h]

end General

section Integers
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type}

theorem inj_prop_of_matrix_lem_14 [Fintype n] {t : Matrix m n (𝓞 L)} (ht : Function.Injective t.mulVec) :
    Function.Injective (matrixDef_8 ω t).mulVec := by
  have key : ∀ (x : n × D → ℤ) (p : m × D),
      (matrixDef_8 ω t).mulVec x p = ω.repr (t.mulVec (fun i => ∑ c, x (i, c) • ω c) p.1) p.2 := by
    intro x p
    simp only [Matrix.mulVec, dotProduct, matrixDef_8, Fintype.sum_prod_type]
    rw [map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  intro v w hvw
  have hV : (fun i => ∑ c, v (i, c) • ω c) = (fun i => ∑ c, w (i, c) • ω c) := by
    apply ht
    funext k
    apply ω.repr.injective
    ext a
    have h := congrFun hvw (k, a)
    rwa [key, key] at h
  funext ⟨i, c⟩
  have e : ∀ x : n × D → ℤ, ω.repr (∑ c', x (i, c') • ω c') c = x (i, c) := by
    intro x
    have hx := ω.repr_sum_self (fun c' => x (i, c'))
    first
    | exact congrFun hx c
    | exact DFunLike.congr_fun hx c
  rw [← e v, ← e w]
  exact congrArg (fun V => ω.repr (V i) c) hV

variable (b : Module.Basis D ℚ L) (hb : ∀ j, b j = (ω j : L))
include hb

theorem sum_eq_of_matrix_lem_196 (t : Matrix m n (𝓞 L)) : matrixDef_8 b (toF t) = (matrixDef_8 ω t).map (Int.cast : ℤ → ℚ) := by
  have h1 : ∀ x : 𝓞 L, (x : L) = ∑ e, ((ω.repr x e : ℤ) : ℚ) • b e := by
    intro x
    conv_lhs => rw [← ω.sum_repr x]
    simp [hb, Int.cast_smul_eq_zsmul]
  ext ⟨k, a⟩ ⟨i, c⟩
  have h2 : algebraMap (𝓞 L) L (t k i) * b c = ((t k i * ω c : 𝓞 L) : L) := by
    rw [hb]
    simp
  simp only [matrixDef_8, toF, Matrix.map_apply]
  rw [h2, h1, b.repr_sum_self]

end Integers

end AnalyticZeroFree.Field
