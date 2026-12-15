import Proofs.LinearRecurrence.MatrixLinearNs440MatrixIff46

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs440
open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

section ring
variable {R : Type} [CommRing R]

def subsetEqualIndicator (x : n × n → R) : Matrix n n R := Matrix.of fun i j => x (i, j)
def MatrixLinearNs98 (v : Matrix (n × n) (n × n) R) : Matrix n n R →ₗ[R] Matrix n n R where
  toFun Y := subsetEqualIndicator (v *ᵥ fun q => Y q.1 q.2)
  map_add' Y Z := congrArg subsetEqualIndicator (Matrix.mulVec_add v (fun q => Y q.1 q.2) fun q => Z q.1 q.2)
  map_smul' a Y := congrArg subsetEqualIndicator (Matrix.mulVec_smul v a fun q => Y q.1 q.2)

omit [DecidableEq n] in
theorem core_arithmetic_prop_of_matrix_sum_lem_2 (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) (i j : n) :
    MatrixLinearNs98 v Y i j = ∑ q : n × n, v (i, j) q * Y q.1 q.2 := rfl
omit [DecidableEq n] in
theorem matrix_eq_lem_1130 (v : Matrix (n × n) (n × n) R) (x : n × n → R) : MatrixLinearNs98 v (subsetEqualIndicator x) = subsetEqualIndicator (v *ᵥ x) := rfl
omit [DecidableEq n] in
theorem matrix_eq_lem_1302 (v w : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : MatrixLinearNs98 (v * w) Y = MatrixLinearNs98 v (MatrixLinearNs98 w Y) :=
  congrArg subsetEqualIndicator (Matrix.mulVec_mulVec _ v w).symm
theorem matrix_eq_lem_1120 (Y : Matrix n n R) : MatrixLinearNs98 (1 : Matrix (n × n) (n × n) R) Y = Y :=
  congrArg subsetEqualIndicator (Matrix.one_mulVec _)
omit [DecidableEq n] in
theorem matrix_eq_lem_2844 (v w : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : MatrixLinearNs98 (v - w) Y = MatrixLinearNs98 v Y - MatrixLinearNs98 w Y :=
  congrArg subsetEqualIndicator (Matrix.sub_mulVec v w _)
omit [DecidableEq n] in
theorem artin_galois_eq_of_mvpoly_poly_lem_38 (a : R) (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) : MatrixLinearNs98 (a • v) Y = a • MatrixLinearNs98 v Y :=
  congrArg subsetEqualIndicator (Matrix.smul_mulVec a v _)
omit [DecidableEq n] in
theorem mvpoly_poly_submodule_eq_zero_lem_2 (Y : Matrix n n R) : MatrixLinearNs98 (0 : Matrix (n × n) (n × n) R) Y = 0 :=
  congrArg subsetEqualIndicator (Matrix.zero_mulVec _)
theorem core_arithmetic_eq_of_matrix_lem_488 (v : Matrix (n × n) (n × n) R) (p q : n × n) :
    MatrixLinearNs98 v (single q.1 q.2 1) p.1 p.2 = v p q := by
  rw [core_arithmetic_prop_of_matrix_sum_lem_2, Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [Matrix.single_apply_of_ne, mul_zero]
    rintro ⟨h1, h2⟩
    exact hb (Prod.ext h1.symm h2.symm)
  · simp
theorem matrix_eq_lem_2554 {v w : Matrix (n × n) (n × n) R} (h : ∀ Y, MatrixLinearNs98 v Y = MatrixLinearNs98 w Y) : v = w := by
  ext p q
  rw [← core_arithmetic_eq_of_matrix_lem_488 v, ← core_arithmetic_eq_of_matrix_lem_488 w, h]
omit [DecidableEq n] in
theorem core_arithmetic_eq_of_matrix_lem_574 {S : Type} [CommRing S] (f : R →+* S) (v : Matrix (n × n) (n × n) R) (Y : Matrix n n R) :
    (MatrixLinearNs98 v Y).map f = MatrixLinearNs98 (v.map f) (Y.map f) := by
  ext i j
  simp only [Matrix.map_apply, core_arithmetic_prop_of_matrix_sum_lem_2, map_sum, map_mul]

def primeDef_224 (A B : Matrix n n R) : Matrix (n × n) (n × n) R := Matrix.of fun p q => A p.1 q.1 * B q.2 p.2
omit [DecidableEq n] in
theorem matrix_eq_lem_2134 (A B Y : Matrix n n R) : MatrixLinearNs98 (primeDef_224 A B) Y = A * Y * B := by
  ext i j
  simp only [core_arithmetic_prop_of_matrix_sum_lem_2, primeDef_224, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
def ad (A : Matrix n n R) : Matrix (n × n) (n × n) R := primeDef_224 A 1 - primeDef_224 1 A
theorem matrix_eq_lem_2324 (A Y : Matrix n n R) : MatrixLinearNs98 (ad A) Y = A * Y - Y * A := by
  rw [ad, matrix_eq_lem_2844, matrix_eq_lem_2134, matrix_eq_lem_2134, Matrix.mul_one, Matrix.one_mul]
omit [Fintype n] in
theorem matrix_linear_eq_lem_7480 (A B : Matrix n n R) : ad (A + B) = ad A + ad B := by
  ext p q
  simp only [ad, primeDef_224, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  ring
omit [Fintype n] in
theorem matrix_linear_eq_zero_lem_1314 (a : R) (A : Matrix n n R) : ad (a • A) = a • ad A := by
  ext p q
  simp only [ad, primeDef_224, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  ring
omit [Fintype n] in
theorem matrix_sum_eq_lem_132 {S : Type} [CommRing S] (f : R →+* S) (A : Matrix n n R) : (ad A).map f = ad (A.map f) := by
  ext p q
  simp only [ad, primeDef_224, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, Matrix.one_apply,
    apply_ite f, map_one, map_zero]

theorem matrix_eq_of_sum_lem_4 (x : Matrix n n R) : x = ∑ q : n × n, x q.1 q.2 • single q.1 q.2 (1 : R) := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single x

theorem core_arithmetic_eq_of_matrix_lem_706 (K : Matrix n n R →ₗ[R] Matrix n n R →ₗ[R] R) (T : Matrix (n × n) (n × n) R)
    (hT : ∀ p q, T p q = K (single q.1 q.2 1) (single p.2 p.1 1)) (x y : Matrix n n R) :
    (MatrixLinearNs98 T x * y).trace = K x y := by
  have h1 : ∀ i j, MatrixLinearNs98 T x i j = K x (single j i 1) := by
    intro i j
    conv_rhs => rw [matrix_eq_of_sum_lem_4 x]
    simp only [core_arithmetic_prop_of_matrix_sum_lem_2, hT, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  conv_rhs => rw [matrix_eq_of_sum_lem_4 y]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, h1, map_sum, map_smul, smul_eq_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq n] in
theorem matrix_eq_lem_2782 (x u z : Matrix n n R) : ((x * u - u * x) * z).trace = (x * (u * z - z * u)).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm u (x * z), Matrix.mul_assoc]
end ring

structure MatrixLinearNs92 (st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ) (b : n × n → Matrix n n ℝ) : Prop where
  mul : ∀ x y, st (x * y) = st y * st x
  inv : ∀ x, st (st x) = x
  sym : ∀ x y, (x * st y).trace = (y * st x).trace
  nn : ∀ x, 0 ≤ (x * st x).trace
  det_deriv_eq_zero_lem : ∀ x, (x * st x).trace = 0 → x = 0
  cs : ∀ x y, (x * st y).trace ^ 2 ≤ (x * st x).trace * (y * st y).trace
  sub : ∀ x y, (x * y * st (x * y)).trace ≤ (x * st x).trace * (y * st y).trace
  one : ∀ p, (b p * st (b p)).trace = 1
  tr : ∀ v : Matrix (n × n) (n × n) ℝ, v.trace = ∑ p, (MatrixLinearNs98 v (b p) * st (b p)).trace
  span : ∀ v : Matrix (n × n) (n × n) ℝ, (∀ p, MatrixLinearNs98 v (b p) = 0) → v = 0

omit [DecidableEq n] in
theorem matrix_eq_of_sum_lem_14 (x y : Matrix n n ℝ) : (x * yᵀ).trace = ∑ p : n × n, x p.1 p.2 * y p.1 p.2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]

theorem matrix_exists_lem_218 (x : Matrix n n ℝ) (p : n × n) : (x * (single p.1 p.2 (1 : ℝ))ᵀ).trace = x p.1 p.2 := by
  rw [Matrix.transpose_single, Matrix.trace_mul_single]
  simp

theorem matrix_eq_lem_16 (P P' : Matrix n n ℝ) (h1 : P * P' = 1) (h2 : P' * P = 1) :
    ∃ st b, MatrixLinearNs92 st b ∧ ∀ x : Matrix n n ℝ, Pᵀ * P * st x = xᵀ * (Pᵀ * P) := by
  have c1 : ∀ x : Matrix n n ℝ, P * (P' * x) = x := fun x => by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have c2 : ∀ x : Matrix n n ℝ, P' * (P * x) = x := fun x => by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have matrix_linear_eq_lem_12938 : ∀ x : Matrix n n ℝ, Pᵀ * (P'ᵀ * x) = x := fun x => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, h2, Matrix.transpose_one, Matrix.one_mul]
  let st : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun x => P' * ((P * (x * P'))ᵀ * P)
      map_add' := fun x y => by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]
      map_smul' := fun a x => by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, RingHom.id_apply] }
  have hst : ∀ x, st x = P' * ((P * (x * P'))ᵀ * P) := fun _ => rfl
  have ht : ∀ x y, (x * st y).trace = (P * (x * P') * (P * (y * P'))ᵀ).trace := by
    intro x y
    rw [hst, Matrix.mul_assoc P, Matrix.trace_mul_comm P]
    simp only [Matrix.mul_assoc]
  have hb : ∀ x : Matrix n n ℝ, P * (P' * (x * P) * P') = x := fun x => by
    simp only [Matrix.mul_assoc, c1, h1, Matrix.mul_one]
  have hm : ∀ x y : Matrix n n ℝ, P * (x * y * P') = P * (x * P') * (P * (y * P')) := fun x y => by
    simp only [Matrix.mul_assoc, c2]
  refine ⟨st, fun p => P' * (single p.1 p.2 1 * P), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    rw [hst, hst, hst, hm, Matrix.transpose_mul (P * (x * P'))]
    simp only [Matrix.mul_assoc, c1]
  · intro x
    rw [hst, hst x, hb, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
  · intro x y
    rw [ht, ht, matrix_eq_of_sum_lem_14, matrix_eq_of_sum_lem_14]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro x
    rw [ht, matrix_eq_of_sum_lem_14]
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · intro x hx
    rw [ht, matrix_eq_of_sum_lem_14, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _] at hx
    have h3 : P * (x * P') = 0 := by
      ext i j
      exact mul_self_eq_zero.1 (hx (i, j) (Finset.mem_univ _))
    have h4 : x = P' * (P * (x * P')) * P := by simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    rw [h4, h3, Matrix.mul_zero, Matrix.zero_mul]
  · intro x y
    rw [ht, ht, ht, matrix_eq_of_sum_lem_14, matrix_eq_of_sum_lem_14, matrix_eq_of_sum_lem_14]
    simp only [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · intro x y
    rw [ht, ht, ht, hm, matrix_eq_of_sum_lem_14, matrix_eq_of_sum_lem_14, matrix_eq_of_sum_lem_14]
    generalize P * (x * P') = A
    generalize P * (y * P') = B
    simp only [← sq, Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · intro p
    rw [ht, hb, matrix_exists_lem_218, Matrix.single_apply_same]
  · intro v
    have h3 : primeDef_224 P' P * primeDef_224 P P' = 1 := matrix_eq_lem_2554 fun Y => by
      rw [matrix_eq_lem_1302, matrix_eq_lem_2134, matrix_eq_lem_2134, matrix_eq_lem_1120]
      simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    have h4 : v.trace = (primeDef_224 P P' * (v * primeDef_224 P' P)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h3, Matrix.mul_one]
    rw [h4, Matrix.trace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ht, hb, matrix_exists_lem_218, Matrix.diag_apply, ← core_arithmetic_eq_of_matrix_lem_488 (primeDef_224 P P' * (v * primeDef_224 P' P)), matrix_eq_lem_1302, matrix_eq_lem_1302, matrix_eq_lem_2134, matrix_eq_lem_2134]
    simp only [Matrix.mul_assoc]
  · intro v core_arithmetic_eq_lem_15176
    have h3 : v * primeDef_224 P' P = 0 := by
      ext p q
      rw [← core_arithmetic_eq_of_matrix_lem_488 (v * primeDef_224 P' P), matrix_eq_lem_1302, matrix_eq_lem_2134, Matrix.mul_assoc, core_arithmetic_eq_lem_15176 q]
      rfl
    refine matrix_eq_lem_2554 fun Y => ?_
    have h4 : Y = MatrixLinearNs98 (primeDef_224 P' P) (P * (Y * P')) := by
      rw [matrix_eq_lem_2134]
      simp only [Matrix.mul_assoc, c2, h2, Matrix.mul_one]
    rw [mvpoly_poly_submodule_eq_zero_lem_2, h4, ← matrix_eq_lem_1302, h3, mvpoly_poly_submodule_eq_zero_lem_2]
  · intro x
    rw [hst]
    simp only [Matrix.mul_assoc, c1, Matrix.transpose_mul, matrix_linear_eq_lem_12938]

end MatrixLinearNs2372.MatrixLinearNs440
