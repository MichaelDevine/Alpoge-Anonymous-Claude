import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearNs1928
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs2200
open Matrix NumberField
open L (MatrixLinearNs2814 matrix_eq_lem_1910 matrix_linear_eq_lem_12614 matrix_linear_eq_lem_290 matrix_eq_zero_lem_248 matrix_linear_eq_lem_11984)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)

section
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L₁ : MatrixMatrixSumStruct m} {K K' : Type} [Field K] [Field K'] {v : Val K} {r s : ℝ} {ι κ μ : Type}
theorem matrix_eq_lem_776 [Fintype κ] [DecidableEq κ] {A B : Matrix ι κ K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.ext fun i j => by simpa using congrFun (h (Pi.single j 1)) i
section
variable {F : Type} [FunLike F K K'] [RingHomClass F K K'] (f : F)
theorem complex_analytic_eq_of_matrix_lem_20 [Fintype κ] (A : Matrix ι κ K) (B : Matrix κ μ K) : (A * B).map f = A.map f * B.map f :=
  Matrix.ext fun i j => by simp [mul_apply, map_sum]
theorem matrix_eq_lem_2548 [Fintype κ] (A : Matrix ι κ K) (x : κ → K) : f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum]
theorem matrixSumMatrixDef_20 (A B : Matrix ι κ K) : (A - B).map f = A.map f - B.map f := Matrix.ext fun i j => by simp
theorem matrix_sum_mem_lem_10 [DecidableEq κ] : (1 : Matrix κ κ K).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem matrixLinearDef_806 (t : Finset μ) (A : μ → Matrix ι κ K) : (∑ i ∈ t, A i).map f = ∑ i ∈ t, (A i).map f :=
  Matrix.ext fun i j => by simp [Matrix.sum_apply, map_sum]
theorem matrix_linear_eq_of_matrix_lem_6 [Fintype κ] (A : Matrix κ κ K) : f A.trace = (A.map f).trace := by simp [trace, map_sum]
theorem matrix_sum_eq_lem_132 (x : IsPolynomialRingsEqPred490 n K) : (ad L K x).map f = ad L K' (f ∘ x) := Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, map_sum]
end
theorem sum_eq_zero_lem_2 [Fintype κ] (f : K →+* K') {A : Matrix ι κ K} {C : Matrix μ κ K} (h : ∀ y, A *ᵥ y = 0 → C *ᵥ y = 0) {y : κ → K'}
    (a : A.map f *ᵥ y = 0) : C.map f *ᵥ y = 0 := by
  let _ := f.toAlgebra
  have e : ∀ (φ : K' →ₗ[K] K) (x : κ → K), φ ((f ∘ x) ⬝ᵥ y) = x ⬝ᵥ (φ ∘ y) := fun φ x => by
    rw [dotProduct, map_sum]; exact Finset.sum_congr rfl fun j _ => φ.map_smul (x j) (y j)
  exact funext fun i => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => (e φ (C i)).trans
    (congrFun (h (φ ∘ y) (funext fun k => (e φ (A k)).symm.trans ((congrArg φ (congrFun a k)).trans φ.map_zero))) i)
variable {h y : IsPolynomialRingsEqPred490 n K} {i j : ℤ}
theorem coeff_iff_lem_68 : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by simp [wt, Module.End.mem_eigenspace_iff]
theorem submodule_le_lem_150 (l : j ≤ i) (a : y ∈ wt L h j) : y ∈ lo L h i := le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j l a
theorem abelian_heights_eq_lem_6 (V : Submodule K (IsPolynomialRingsEqPred490 n K)) (a : ∀ j ≤ i, ∀ y ∈ wt L h j, y ∈ V) : lo L h i ≤ V := iSup₂_le a
theorem matrix_mem_of_submodule_lem_4 {c : ℕ} (z : MatrixLinearNs2588 L c h) (V : Submodule K (IsPolynomialRingsEqPred490 n K)) (a : ∀ j, ∀ y ∈ wt L h j, y ∈ V) (y : IsPolynomialRingsEqPred490 n K) : y ∈ V :=
  (z.ge.trans (iSup₂_le fun j _ => a j)) trivial
theorem matrix_linear_le_lem_996 {h₁ : IsPolynomialRingsEqPred490 m K} {M : Matrix (Fin m) (Fin n) K} (e : M * ad L K h = ad L₁ K h₁ * M) (a : y ∈ lo L h i) :
    M *ᵥ y ∈ lo L₁ h₁ i := abelian_heights_eq_lem_6 ((lo L₁ h₁ i).comap M.mulVecLin) (fun j l y b => submodule_le_lem_150 l (coeff_iff_lem_68.2 (by
  rw [mulVecLin_apply, mulVec_mulVec, ← e, ← mulVec_mulVec, coeff_iff_lem_68.1 b, mulVec_smul]))) a
theorem submodule_mem_lem_378 (f : K →+* K') (a : y ∈ lo L h i) : f ∘ y ∈ lo L (f ∘ h) i := by
  let V : Submodule K (IsPolynomialRingsEqPred490 n K) := ⟨⟨⟨{y | f ∘ y ∈ lo L (f ∘ h) i}, fun {x y} a b =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_add (x k) (y k))).mpr (add_mem a b)⟩,
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_zero)).mpr (zero_mem _)⟩, fun c x a =>
    (congrArg (· ∈ lo L (f ∘ h) i) (funext fun k => f.map_mul c (x k))).mpr (Submodule.smul_mem _ (f c) a)⟩
  refine abelian_heights_eq_lem_6 V (fun j l y b => submodule_le_lem_150 l (coeff_iff_lem_68.2 ?_)) a
  rw [← matrix_sum_eq_lem_132, ← matrix_eq_lem_2548, coeff_iff_lem_68.1 b]; exact funext fun k => by simp
theorem cont_eq_lem_42 {z : CoreArithmeticNs1920 n K} (hz : z ∈ cen L K) (a : IsPolynomialRingsEqPred490 n K) : ad L K (z *ᵥ a) = z * ad L K a := matrix_eq_lem_776 fun y => by
  rw [matrix_eq_lem_1910, mulVec_mulVec, ← hz, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 a, mulVec_neg]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_762 (σ : K ≃+* K) {z : CoreArithmeticNs1920 n K} (hz : z ∈ cen L K) : z.map σ ∈ cen L K := fun x => by
  rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← matrix_sum_eq_lem_132, ← complex_analytic_eq_of_matrix_lem_20, ← complex_analytic_eq_of_matrix_lem_20, hz]
theorem spec {c : ℕ} (z : MatrixLinearNs2588 L c h) {a : K} (m : a ∈ spectrum K (ad L K h)) : ∃ i : ℤ, a = i := by
  by_contra! e
  refine m (mulVec_surjective_iff_isUnit.1 (matrix_mem_of_submodule_lem_4 z (LinearMap.range (mulVecLin _)) fun j y b => ⟨(a - j)⁻¹ • y, ?_⟩))
  rw [mulVecLin_apply, mulVec_smul, sub_mulVec, coeff_iff_lem_68.1 b, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, ← sub_smul,
    inv_smul_smul₀ (sub_ne_zero.2 (e j))]

structure MatrixLinearNs904 (L : MatrixMatrixSumStruct n) (L₁ : MatrixMatrixSumStruct m) (J : Matrix (Fin m) (Fin n) K) (J' : Matrix (Fin n) (Fin m) K) (ε : CoreArithmeticNs1920 n K) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ cen L₁ K
  e : ε ∈ cen L K
  f : ∀ a, ad L₁ K (J *ᵥ a) = J * ad L K a * J'
variable {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {ε : CoreArithmeticNs1920 n K} (p : MatrixLinearNs904 L L₁ J J' ε)
include p
theorem MatrixLinearNs904.matrix_linear_eq_lem_748 (y : IsPolynomialRingsEqPred490 m K) : J * ad L K (J' *ᵥ y) = ad L₁ K y * J := by
  have := congrArg (· * J) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, cont_eq_lem_42 p.d, p.d y] at this
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, p.a, p.b, Matrix.mul_assoc, p.a, Matrix.mul_assoc, ← p.e, ← Matrix.mul_assoc, p.b,
    eq_comm] at this
theorem MatrixLinearNs904.matrix_linear_eq_lem_12790 (y : IsPolynomialRingsEqPred490 m K) : J' * ad L₁ K y = ad L K (J' *ᵥ y) * J' := by
  have := congrArg (J' * ·) (p.f (J' *ᵥ y))
  simp only [mulVec_mulVec, cont_eq_lem_42 p.d, ← Matrix.mul_assoc, p.a, p.c] at this
  rwa [p.e, Matrix.mul_assoc, p.c] at this
theorem MatrixLinearNs904.matrix_linear_mem_lem_2370 : Jᵀ * matrix_linear_mem_lem_2370 L₁ K = matrix_linear_mem_lem_2370 L K * J' := matrix_eq_lem_776 fun y => funext fun k => by
  have : ∀ a, a ⬝ᵥ (Jᵀ * PureShimura.matrix_linear_mem_lem_2370 L₁ K) *ᵥ y = a ⬝ᵥ (PureShimura.matrix_linear_mem_lem_2370 L K * J') *ᵥ y := fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, p.f, Matrix.mul_assoc, p.matrix_linear_eq_lem_12790,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, p.a, ← p.e, ← cont_eq_lem_42 p.e, mulVec_mulVec, p.c]
  simpa using this (Pi.single k 1)
theorem MatrixLinearNs904.map (σ : K ≃+* K) : MatrixLinearNs904 L L₁ (J.map σ) (J'.map σ) (ε.map σ) :=
  ⟨by rw [← complex_analytic_eq_of_matrix_lem_20, p.a], by rw [← complex_analytic_eq_of_matrix_lem_20, p.b], by rw [← complex_analytic_eq_of_matrix_lem_20, p.c], complex_analytic_eq_of_matrix_lem_20 σ J J' ▸ polynomial_rings_eq_of_mvpoly_poly_lem_762 σ p.d, polynomial_rings_eq_of_mvpoly_poly_lem_762 σ p.e, fun x => by
    rw [show x = σ ∘ σ.symm ∘ x from funext fun k => by simp, ← matrix_eq_lem_2548, ← matrix_sum_eq_lem_132, ← matrix_sum_eq_lem_132, ← complex_analytic_eq_of_matrix_lem_20, ← complex_analytic_eq_of_matrix_lem_20, p.f]⟩
omit p

variable {T : Submodule K (IsPolynomialRingsEqPred490 n K)} (R : MatrixLinearNs932 L T) {a : IsPolynomialRingsEqPred490 n K} (k : Fin R.m)
theorem submodule_matrix_mem_lem_16 (y : IsPolynomialRingsEqPred490 n K) : ∃ c : K, c • R.z k = R.π k *ᵥ y := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
theorem sum_eq_of_matrix_lem_110 {A B : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A *ᵥ a = B *ᵥ a) (q : ∀ k, A *ᵥ R.z k = B *ᵥ R.z k) : A = B :=
  matrix_eq_lem_776 fun y => by
    rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_add, p _ (R.dec y).1, mulVec_sum, mulVec_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => let ⟨c, e⟩ := submodule_matrix_mem_lem_16 R k y; by rw [← e, mulVec_smul, mulVec_smul, q])
theorem sum_eq_lem_418 (m : a ∈ T) : ad L K a * R.π k = R.α k a • R.π k := matrix_eq_lem_776 fun y => by
  obtain ⟨c, e⟩ := submodule_matrix_mem_lem_16 R k y
  rw [← mulVec_mulVec, smul_mulVec, ← e, mulVec_smul, ((R.norm_le_of_matrix_abs_lem_2 a m).2 k).1, smul_comm]
theorem matrix_linear_eq_lem_562 (m : a ∈ T) : R.π k * ad L K a = R.α k a • R.π k := sum_eq_of_matrix_lem_110 R
  (fun b q => by rw [← mulVec_mulVec, smul_mulVec, (R.norm_le_of_matrix_abs_lem_2 a m).1 b q, (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.2 b q, mulVec_zero, smul_zero]) fun j => by
    rw [← mulVec_mulVec, smul_mulVec, ((R.norm_le_of_matrix_abs_lem_2 a m).2 j).1, mulVec_smul]
    obtain rfl | e := eq_or_ne k j
    exacts [rfl, by rw [(R.matrix_linear_iff_of_submodule_lem_24 j).2.2.1 k e, smul_zero, smul_zero]]
theorem matrix_linear_eq_lem_222 : R.π k * R.π k = R.π k := matrix_eq_lem_776 fun y => by
  obtain ⟨c, e⟩ := submodule_matrix_mem_lem_16 R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, (R.matrix_linear_iff_of_submodule_lem_24 k).2.1]
theorem sum_mem_lem_1964 (y : IsPolynomialRingsEqPred490 n K) : (1 - ∑ k, R.π k) *ᵥ y ∈ T := by
  rw [sub_mulVec, one_mulVec, sum_mulVec]; exact (R.dec y).1
theorem sum_eq_zero_lem_58 (m : a ∈ T) : (1 - ∑ k, R.π k) *ᵥ a = a := by
  rw [sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_zero fun k _ => (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.2 a m, sub_zero]
theorem sum_eq_zero_lem_142 : (1 - ∑ k, R.π k) * R.π k = 0 := matrix_eq_lem_776 fun y => by
  obtain ⟨c, e⟩ := submodule_matrix_mem_lem_16 R k y
  rw [← mulVec_mulVec, ← e, mulVec_smul, sub_mulVec, one_mulVec, sum_mulVec, Finset.sum_eq_single k
    (fun j _ q => (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.1 j q) (by simp), (R.matrix_linear_iff_of_submodule_lem_24 k).2.1, sub_self, smul_zero, zero_mulVec]
theorem matrix_linear_eq_zero_lem_728 (m : a ∈ T) (b : y ∈ wt L a i) (e : R.α k a ≠ i) : R.π k *ᵥ y = 0 := by
  have := congrArg (· *ᵥ y) (matrix_linear_eq_lem_562 R k m)
  simp only [← mulVec_mulVec, coeff_iff_lem_68.1 b, mulVec_smul, smul_mulVec] at this
  exact (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 this.symm))).resolve_left (sub_ne_zero.2 e)
theorem polynomial_rings_le_of_abs_lem_8 {c : ℕ} (m : a ∈ T) (z : MatrixLinearNs2588 L c a) : ∃ i : ℤ, R.α k a = i := by
  by_contra! e
  exact (R.matrix_linear_iff_of_submodule_lem_24 k).1 ((R.matrix_linear_iff_of_submodule_lem_24 k).2.1.symm.trans (matrix_mem_of_submodule_lem_4 z (LinearMap.ker (R.π k).mulVecLin) (fun j y b => matrix_linear_eq_zero_lem_728 R k m b (e j)) _))
theorem matrix_linear_eq_zero_lem_1518 : R.matrix_linear_eq_lem_8260 (R.matrix_linear_eq_lem_8260 k) = k := R.inj _ _ fun a m => by rw [((R.norm_le_of_matrix_abs_lem_2 a m).2 (R.matrix_linear_eq_lem_8260 k)).2, ((R.norm_le_of_matrix_abs_lem_2 a m).2 k).2, neg_neg]
variable [CharZero K]
theorem matrix_eq_zero_lem_144 (m : a ∈ T) (z : R.z k ∈ lo L (-a) (-1)) (b : y ∈ lo L a 0) : R.π k *ᵥ y = 0 :=
  abelian_heights_eq_lem_6 (LinearMap.ker (R.π k).mulVecLin) (fun i l y b => matrix_linear_eq_zero_lem_728 R k m b fun e => (R.matrix_linear_iff_of_submodule_lem_24 k).1 ((R.matrix_linear_iff_of_submodule_lem_24 k).2.1.symm.trans
    (abelian_heights_eq_lem_6 (LinearMap.ker (R.π k).mulVecLin) (fun j l' y b => matrix_linear_eq_zero_lem_728 R k (neg_mem m) b fun e' => by
      rw [map_neg, e] at e'; norm_cast at e'; omega) z))) b
theorem matrix_linear_eq_zero_of_det_lem {A : Matrix ι (Fin n) K} (p : ∀ a ∈ T, A * ad L K a = R.α k a • A) : A = A * R.π k := by
  have q : ∀ a ∈ T, ∀ y, A *ᵥ ad L K a *ᵥ y = R.α k a • A *ᵥ y := fun a m y => by rw [mulVec_mulVec, p a m, smul_mulVec]
  refine sum_eq_of_matrix_lem_110 R (fun b m => ?_) fun j => ?_
  · have := q _ (R.co k).1 b
    rw [(R.norm_le_of_matrix_abs_lem_2 _ (R.co k).1).1 b m, ((R.co k).2.2 k).1, (R.co k).2.1, mulVec_zero, eq_comm, smul_eq_zero] at this
    rw [← mulVec_mulVec, (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.2 b m, mulVec_zero, this.resolve_left (by norm_num)]
  · obtain rfl | e := eq_or_ne k j
    · rw [← mulVec_mulVec, (R.matrix_linear_iff_of_submodule_lem_24 k).2.1]
    · obtain ⟨a, m, w⟩ : ∃ a ∈ T, R.α j a - R.α k a ≠ 0 := by
        by_contra! w
        exact e (R.inj _ _ fun a m => (sub_eq_zero.1 (w a m)).symm)
      have := q a m (R.z j)
      rw [((R.norm_le_of_matrix_abs_lem_2 a m).2 j).1, mulVec_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
      rw [← mulVec_mulVec, (R.matrix_linear_iff_of_submodule_lem_24 j).2.2.1 k e, mulVec_zero, this.resolve_left w]
theorem matrix_linear_eq_lem_332 : (R.π (R.matrix_linear_eq_lem_8260 k))ᵀ * matrix_linear_mem_lem_2370 L K = matrix_linear_mem_lem_2370 L K * R.π k := by
  have p : ∀ k, (R.π (R.matrix_linear_eq_lem_8260 k))ᵀ * matrix_linear_mem_lem_2370 L K = (R.π (R.matrix_linear_eq_lem_8260 k))ᵀ * matrix_linear_mem_lem_2370 L K * R.π k := fun k => matrix_linear_eq_zero_of_det_lem R k fun a m => by
    rw [Matrix.mul_assoc, ← neg_neg (matrix_linear_mem_lem_2370 L K * _), ← matrix_linear_eq_lem_290, mul_neg, ← Matrix.mul_assoc, ← transpose_mul, sum_eq_lem_418 R _ m,
      ((R.norm_le_of_matrix_abs_lem_2 a m).2 k).2, transpose_smul, smul_mul_assoc, neg_smul, neg_neg]
  have := congrArg transpose (p (R.matrix_linear_eq_lem_8260 k))
  simp only [matrix_linear_eq_zero_lem_1518, transpose_mul, transpose_transpose, matrix_eq_zero_lem_248] at this
  rw [this, p k, Matrix.mul_assoc]
theorem matrix_mem_lem_110 (z : ε ∈ cen L K) : R.π k * ε * R.π k = R.π k * ε := (matrix_linear_eq_zero_of_det_lem R k fun a m => by
  rw [Matrix.mul_assoc, z, ← Matrix.mul_assoc, matrix_linear_eq_lem_562 R k m, smul_mul_assoc]).symm
include R in
theorem matrix_linear_mem_lem_1748 (z : ε ∈ cen L K) (m : a ∈ T) : ε *ᵥ a ∈ T := by
  have := (R.dec (ε *ᵥ a)).1
  rwa [Finset.sum_eq_zero fun k _ => by
    rw [mulVec_mulVec, ← matrix_mem_lem_110 R k z, ← mulVec_mulVec, (R.matrix_linear_iff_of_submodule_lem_24 k).2.2.2 a m, mulVec_zero], sub_zero] at this

omit [CharZero K]
theorem matrix_le_lem_144 {x : ι → K} (a : ConvexMeasureSitesNs v r x) (l : r ≤ s) : ConvexMeasureSitesNs v s x := fun i => (a i).trans l
theorem core_arithmetic_le_of_log_lem_8 {A : Matrix ι κ K} (a : MatrixLinearNs2280 v r A) (l : r ≤ s) : MatrixLinearNs2280 v s A := fun i j => (a i j).trans l
theorem sum_le_lem_866 {x y : ι → K} (a : ConvexMeasureSitesNs v r x) (b : ConvexMeasureSitesNs v r y) : ConvexMeasureSitesNs v r (x - y) := by
  rw [sub_eq_add_neg]; exact ConvexMeasureSitesNs.add a fun i => by simpa using b i
theorem matrix_sum_le_lem_2 [Fintype ι] {π : ι → CoreArithmeticNs1920 n K} (l : 1 ≤ r) (a : ∀ i, MatrixLinearNs2280 v r (π i)) : MatrixLinearNs2280 v r (1 - ∑ i, π i) := fun i =>
  sum_le_lem_866 (core_arithmetic_le_of_log_lem_8 mvpoly_poly_matrix_le_lem_16 l i) fun j => by
    rw [Matrix.sum_apply]; exact sum_le_lem_10 _ (one_pos.le.trans l) fun k _ => a k i j
theorem norm_le_lem_310 {A : CoreArithmeticNs1920 n K} (a : MatrixLinearNs2280 v r A) (l : 0 ≤ r) : v.ν A.trace ≤ r := sum_le_lem_10 _ l fun i _ => a i i
end
theorem norm_integral_eq_of_measurable_lem (l : CoreArithmeticInjNs2) {N : ℕ} (h : 0 < N) : ‖(N : ℚ_[l])‖ = ((l.1 : ℝ) ^ N.factorization l)⁻¹ := by
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 h.ne'), Padic.valuation_natCast, Nat.factorization_def _ l.2,
    _root_.zpow_neg, zpow_natCast]
theorem sum_le_lem_8 (l : CoreArithmeticInjNs2) : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.one_le
variable {ι κ : Type} {l : ℕ} [Fact l.Prime] (v : CoreArithmeticNs226 l) (σ : ℂ ≃+* ℂ)
theorem matrix_norm_eq_lem_2 (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem matrix_linear_eq_of_matrix_lem_1138 {r : ℝ} {A : Matrix ι κ ℚ_[l]} (a : MatrixLinearNs2280 (polynomialRingsDef_1212 l) r A) : MatrixLinearNs2280 v.toVal r (A.map v.κ) := fun i j => (v.nm _).trans_le (a i j)
theorem matrix_eq_lem_396 {n : ℕ} (g : MatrixLinearNs1452 n) : (convexMeasureDef_662 l g).1.map v.κ = polynomial_rings_eq_of_matrix_lem_166 g.1 := Matrix.ext fun i j => map_ratCast v.κ _
theorem matrix_eq_lem_348 (A : Matrix ι κ ℚ) : (polynomial_rings_eq_of_matrix_lem_166 A).map σ = polynomial_rings_eq_of_matrix_lem_166 A := Matrix.ext fun i j => map_ratCast σ _
theorem matrix_lt_lem_150 {F : AlgClosureLoc10} {A : Matrix ι κ ℂ} (a : IsMatrixMemPred6 F A) (e : CoreArithmeticNs3388 F σ (.refl ℂ)) : A.map σ = A := Matrix.ext fun i j => e _ (a i j)
theorem matrix_linear_le_of_matrix_lem_40 (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) (w : Val ℂ) {q q₁ : ℕ} {A : Matrix ι κ ℂ} (a : PolynomialRingsNs1866 q A) (d : q ∣ q₁) (p : 0 < q₁) :
    MatrixLinearNs2280 w (w.ν q₁)⁻¹ (A.map σ) := fun i j => by
  obtain ⟨k, rfl⟩ := d
  have := (artin_galois_eq_lem_918 2).2.1 w _ (((a i j).nsmul k).map σ.toRingHom.toIntAlgHom)
  rw [inv_eq_one_div, le_div_iff₀ (w.ν.pos (Nat.cast_ne_zero.2 p.ne')), ← map_mul]
  convert this using 2
  simp; ring
theorem artin_galois_iff_lem_156 {n : ℕ} {U : MatrixLinearNs1520 n} {a : IsPolynomialRingsEqPred490 n ℂ} (h : a ∈ core_arithmetic_le_lem U) : σ ∘ a ∈ core_arithmetic_le_lem U :=
  L.convex_measure_iff_lem_52.2 fun φ => L.convex_measure_iff_lem_52.1 h (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)
theorem sum_eq_lem_696 {D D₁ : PolynomialRingsNs280} {F : AlgClosureLoc10} {ε : CoreArithmeticNs1920 D.n ℂ} {q : ℕ} (b : MatrixLinearNs2072 D D₁ F ε q) (z : ε ∈ cen D.L ℂ) : MatrixLinearNs904 D.L D₁.L b.J b.J' ε :=
  ⟨b.combinatoricsGraphDef_306.1, b.combinatoricsGraphDef_306.2.1, b.combinatoricsGraphDef_306.2.2.1, b.combinatoricsGraphDef_306.2.2.2.2.1, z, b.combinatoricsGraphDef_306.2.2.2.2.2.2⟩
theorem sum_eq_lem_2490 {D : PolynomialRingsNs280} {x : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {δ : CoreArithmeticNs1920 D.n ℚ} {R : MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)} {F : AlgClosureLoc10} {q : ℕ} (r : ArtinGaloisNs2632 x δ R F q) :
    (1 - ∑ k, R.π k).map σ = 1 - ∑ k, R.π k := by
  have : (1 - ∑ k, R.π k) * (1 - ∑ k, R.π k).map σ = (1 - ∑ k, R.π k).map σ := matrix_eq_lem_776 fun y => by
    rw [show y = σ ∘ σ.symm ∘ y from funext fun k => by simp, ← mulVec_mulVec, ← matrix_eq_lem_2548, sum_eq_zero_lem_58 R (artin_galois_iff_lem_156 σ (sum_mem_lem_1964 R _))]
  rw [← this, matrixSumMatrixDef_20, matrix_sum_mem_lem_10, matrixLinearDef_806, mul_sub, mul_one, Finset.mul_sum, sub_eq_self]
  exact Finset.sum_eq_zero fun k _ => let ⟨j, e⟩ := (r.pr k).2.2.2.2.2 σ; by rw [e, sum_eq_zero_lem_142]
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs2200
