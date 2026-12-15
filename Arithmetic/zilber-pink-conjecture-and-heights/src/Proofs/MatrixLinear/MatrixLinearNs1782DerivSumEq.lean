import Proofs.MatrixLinear.GTau2
import Proofs.ArtinGalois.TensorLiouvilleNs180Ext

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs1782
open Matrix Polynomial PureShimura.CombinatoricsGraphNs1064.G Function
open NormedSpace (exp)
section
variable {R : Type} [Ring R] [Algebra ℝ R] {G : Submodule ℝ R} (matrix_linear_le_of_matrix_lem_2 : ∀ x ∈ G, ∀ y ∈ G, x * y - y * x ∈ G)
include matrix_linear_le_of_matrix_lem_2
theorem deriv_sum_eq_of_coeff_lem {x : R} (h : x ∈ G) (n : ℕ) : ∀ M ∈ G ^ n, x * M - M * x ∈ G ^ n := by
  induction n with
  | zero =>
    intro M u
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero G ▸ u)
    rw [Algebra.commutes, sub_self]; exact zero_mem _
  | succ n i =>
    rw [pow_succ]
    refine fun M u => Submodule.mul_induction_on u (fun P p Q q => ?_) fun a b p q => ?_
    · rw [show x * (P * Q) - P * Q * x = (x * P - P * x) * Q + P * (x * Q - Q * x) by noncomm_ring]
      exact add_mem (Submodule.mul_mem_mul (i P p) q) (Submodule.mul_mem_mul p (matrix_linear_le_of_matrix_lem_2 x h Q q))
    · rw [show x * (a + b) - (a + b) * x = (x * a - a * x) + (x * b - b * x) by noncomm_ring]; exact add_mem p q
theorem card_mem_lem_2 (f : R →+ ℂ) (J : R) (wt : ∀ Q, Commute Q J → f Q = 0) (dec : ∀ x ∈ G, ∃ x₁ ∈ G, ∃ k ∈ G, ∃ x₀ ∈ G, ∃ c d : ℂ,
    x = x₁ + k + x₀ ∧ Commute k J ∧ (∀ M, f (x₁ * M) = c * f M) ∧ ∀ M, f (M * x₀) = d * f M) (n : ℕ) : ∀ M ∈ G ^ n, f M = 0 := by
  have key : ∀ i j, (∀ n < i + j, ∀ M ∈ G ^ n, f M = 0) → ∀ P ∈ G ^ i, ∀ Q ∈ G ^ j, Commute Q J → f (P * Q) = 0 := fun i => by
    induction i with
    | zero =>
      intro j _ P u Q _ c
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (pow_zero G ▸ u)
      exact wt _ (.mul_left (Algebra.commutes r J) c)
    | succ i h =>
      intro j z P u Q q c
      have z' : ∀ A ∈ G ^ i, ∀ B ∈ G ^ j, f (A * B) = 0 := fun A a B b =>
        z (i + j) (by omega) _ (pow_add G i j ▸ Submodule.mul_mem_mul a b)
      refine Submodule.mul_induction_on (C := fun P => f (P * Q) = 0) (pow_succ G i ▸ u) (fun P p x a => ?_) fun a b p q => by
        rw [add_mul, map_add, p, q, add_zero]
      obtain ⟨x₁, a1, k, a2, x₀, a3, c', d, rfl, e, l, r⟩ := dec x a
      rw [show P * (x₁ + k + x₀) * Q = x₁ * (P * Q) - (x₁ * P - P * x₁) * Q + P * (k * Q) + P * Q * x₀ + P * (x₀ * Q - Q * x₀) by
        noncomm_ring, map_add, map_add, map_add, map_sub, l, r, z' P p Q q, z' _ (deriv_sum_eq_of_coeff_lem matrix_linear_le_of_matrix_lem_2 a1 i P p) Q q, z' P p _ (deriv_sum_eq_of_coeff_lem matrix_linear_le_of_matrix_lem_2 a3 j Q q),
        h (j + 1) (fun n w => z n (by omega)) P p _ (pow_succ' G j ▸ Submodule.mul_mem_mul a2 q) (e.mul_left c)]
      simp
  induction n using Nat.strong_induction_on with
  | _ n h => exact fun M u => mul_one M ▸ key n 0 h M u 1 (pow_zero G ▸ Submodule.mem_one.2 ⟨1, map_one _⟩) (.one_left _)
end
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def matrixLinearDef_28 (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => tau_2 (update (fun _ => 1) l x), fun x y => by ext; simp only [prod_mem_of_matrix_lem_12, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [prod_mem_of_matrix_lem_12, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg tau_2 (update_eq_self l _)).trans abelian_heights_eq_zero_lem_150) fun x y => .symm ((witt_subspace_eq_of_matrix_lem_78 _ _).trans (congrArg tau_2 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem core_arithmetic_eq_lem_13532 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (matrixLinearDef_28 l x) (matrixLinearDef_28 l' y) :=
  (witt_subspace_eq_of_matrix_lem_78 _ _).trans (.trans (congrArg tau_2 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (witt_subspace_eq_of_matrix_lem_78 _ _).symm)
theorem sum_eq_of_matrix_lem_240 (x y : Matrix ι ι ℂ) : matrixDef_424 κ (x * y - y * x) = matrixDef_424 κ x * matrixDef_424 κ y - matrixDef_424 κ y * matrixDef_424 κ x := by
  change ∑ l, matrixLinearDef_28 l _ = (∑ l, matrixLinearDef_28 l x) * (∑ l, matrixLinearDef_28 l y) - (∑ l, matrixLinearDef_28 l y) * ∑ l, matrixLinearDef_28 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, matrixLinearDef_28 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (core_arithmetic_eq_lem_13532 h.symm x y),
    map_sub, map_mul, map_mul]
theorem sum_mem_of_matrix_lem_8 (x : Matrix ι ι ℂ) : exp (matrixDef_424 κ x) = rho κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, matrixLinearDef_28 l x) = tau_2 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, ite_false]; exact abelian_heights_eq_zero_lem_150.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => core_arithmetic_eq_lem_13532 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (matrixLinearDef_28 l x) = matrixLinearDef_28 l (exp x) from (NormedSpace.map_exp (matrixLinearDef_28 (ι := ι) l) (matrixLinearDef_28 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (witt_subspace_eq_of_matrix_lem_78 _ _).trans (congrArg tau_2 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg tau_2 (funext fun l => by simp))
theorem matrix_eq_lem_932 (x : Matrix ι ι ℂ) : (matrixDef_424 κ x)ᵀ = matrixDef_424 κ xᵀ := by
  ext I J
  simp only [matrixDef_424, LinearMap.coe_mk, AddHom.coe_mk, transpose_apply, Matrix.sum_apply, prod_mem_of_matrix_lem_12, Matrix.one_apply, eq_comm]
def F (Y : Matrix κ ι ℂ) (X : Matrix ι κ ℂ) : Matrix (κ → ι) (κ → ι) ℂ →ₗ[ℂ] ℂ where
  toFun M := matrix_det_deriv_eq_zero_lem Y ⬝ᵥ M *ᵥ matrix_det_deriv_eq_zero_lem Xᵀ
  map_add' _ _ := by rw [add_mulVec, dotProduct_add]
  map_smul' _ _ := by rw [smul_mulVec, dotProduct_smul]; rfl
variable {Y X' : Matrix κ ι ℂ} {X Y' : Matrix ι κ ℂ} {x j α P E : Matrix ι ι ℂ}
theorem polynomial_rings_le_lem_860 (u : Y * Y' = 1) (h : Commute x (Y' * Y)) (M) : F Y X (matrixDef_424 κ x * M) = (x * (Y' * Y)).trace * F Y X M := by
  have : Y * x = Y * x * Y' * Y := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h.eq, Matrix.mul_assoc, ← Matrix.mul_assoc, u, Matrix.one_mul]
  show matrix_det_deriv_eq_zero_lem Y ⬝ᵥ _ *ᵥ _ = _ * (matrix_det_deriv_eq_zero_lem Y ⬝ᵥ _)
  rw [← mulVec_mulVec, dotProduct_mulVec, matrix_linear_eq_of_matrix_lem_80 this, smul_dotProduct, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]; rfl
theorem matrix_linear_eq_lem_8216 (u : X' * X = 1) (h : Commute x (X * X')) (M) : F Y X (M * matrixDef_424 κ x) = (x * (X * X')).trace * F Y X M := by
  have : Xᵀ * xᵀ = (X' * x * X)ᵀ * Xᵀ := by
    rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc, Matrix.mul_assoc, u,
      Matrix.mul_one]
  show matrix_det_deriv_eq_zero_lem Y ⬝ᵥ _ *ᵥ _ = _ * (matrix_det_deriv_eq_zero_lem Y ⬝ᵥ _)
  rw [← mulVec_mulVec, ← vecMul_transpose (matrixDef_424 κ x), matrix_eq_lem_932, matrix_linear_eq_of_matrix_lem_80 this, mulVec_smul, dotProduct_smul, trace_transpose,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]; rfl
theorem mvpoly_poly_eq_lem_2496 (σ : ℂ →+* ℂ) (M) : F (Y.map σ) (X.map σ) (M.map σ) = σ (F Y X M) := by
  have : ∀ A : Matrix κ ι ℂ, matrix_det_deriv_eq_zero_lem (A.map σ) = σ ∘ matrix_det_deriv_eq_zero_lem A := fun A => funext fun I => (σ.map_det _).symm
  show matrix_det_deriv_eq_zero_lem _ ⬝ᵥ _ *ᵥ matrix_det_deriv_eq_zero_lem (Xᵀ.map σ) = σ (_ ⬝ᵥ _)
  rw [this, this, σ.map_dotProduct]
  exact congrArg _ (funext fun I => (σ.map_mulVec _ _ I).symm)
theorem det_eq_zero_lem_24 (h : F Y X (rho κ x) = 0) : (Y * x * X).det = 0 := by
  have e : matrix_det_deriv_eq_zero_lem Xᵀ = rho κ X *ᵥ matrix_det_deriv_eq_zero_lem 1 := by
    rw [← vecMul_transpose, show (rho κ X)ᵀ = rho κ Xᵀ from rfl, matrix_eq_lem_2600, Matrix.one_mul]
  have z : ∀ Z : Matrix κ κ ℂ, matrix_det_deriv_eq_zero_lem Z = Z.det • matrix_det_deriv_eq_zero_lem (1 : Matrix κ κ ℂ) := fun Z => funext fun I => by
    show det (Z.submatrix id I) = Z.det * det ((1 : Matrix κ κ ℂ).submatrix id I)
    rw [← det_mul]; congr 1; ext; simp [Matrix.mul_apply, Matrix.one_apply]
  have c : matrix_det_deriv_eq_zero_lem (1 : Matrix κ κ ℂ) = fun I => ((matrix_det_deriv_eq_zero_lem (1 : Matrix κ κ ℝ) I : ℝ) : ℂ) := funext fun I =>
    .trans (congrArg det (by ext; simp [Matrix.one_apply, apply_ite])) (Complex.ofRealHom.map_det _).symm
  change matrix_det_deriv_eq_zero_lem Y ⬝ᵥ _ *ᵥ _ = 0 at h
  rw [e, mulVec_mulVec, ← matrix_eq_lem_1748, dotProduct_mulVec, matrix_eq_lem_2600, z, smul_dotProduct, ← Matrix.mul_assoc, c] at h
  refine (mul_eq_zero.1 h).resolve_right fun h => ?_
  have : matrix_det_deriv_eq_zero_lem (1 : Matrix κ κ ℝ) ⬝ᵥ matrix_det_deriv_eq_zero_lem 1 = 0 := by simp only [dotProduct] at h ⊢; exact_mod_cast h
  simpa [matrix_det_deriv_eq_zero_lem] using congrFun (dotProduct_self_eq_zero.1 this) id

theorem matrix_det_eq_lem_252 {n : ℕ} (r : (Fin n → ℝ) →ₗ[ℝ] Matrix ι ι ℂ) (matrix_linear_le_of_matrix_lem_2 : ∀ x y, ∃ z, r z = r x * r y - r y * r x) (σ : ℂ →+* ℂ)
    (fx : ∀ k, (r (Pi.single k 1)).map σ = r (Pi.single k 1)) (p : P * P = P) (e : E * E = E) (t : P.trace = E.trace)
    (jp : Commute j (P.map σ)) (matrix_linear_eq_lem_534 : Commute j (E.map σ)) (d : (j * P.map σ).trace ≠ (j * E.map σ).trace)
    (dec : ∀ x, ∃ x₁ k x₀, x = x₁ + k + x₀ ∧ Commute (r x₁) (E.map σ) ∧ Commute (r k) j ∧ Commute (r x₀) (P.map σ)) :
    ∀ B ∈ Submonoid.closure (exp '' Set.range r), ∃ v, v ≠ 0 ∧ P *ᵥ v = v ∧ E *ᵥ B *ᵥ v = 0 := by
  obtain ⟨N, X', X, rfl, u, -⟩ := matrix_det_exists_lem_20 P p
  obtain ⟨N', Y, Y', rfl, w, -⟩ := matrix_det_exists_lem_20 E e
  obtain rfl : N = N' := by
    rw [trace_mul_comm, u, trace_mul_comm, w, trace_one, trace_one] at t
    simpa using t
  simp only [Matrix.map_mul] at jp matrix_linear_eq_lem_534 d dec
  have u' : X'.map σ * X.map σ = 1 := by rw [← Matrix.map_mul, u, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have w' : Y.map σ * Y'.map σ = 1 := by rw [← Matrix.map_mul, w, Matrix.map_one _ (map_zero σ) (map_one σ)]
  let D := (matrixDef_424 (a := ι) (R := ℂ) (Fin N)).restrictScalars ℝ ∘ₗ r
  have z := card_mem_lem_2 (G := LinearMap.range D) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      obtain ⟨z, h⟩ := matrix_linear_le_of_matrix_lem_2 x y
      exact ⟨z, (congrArg (matrixDef_424 (Fin N)) h).trans (sum_eq_of_matrix_lem_240 _ _)⟩) (F (Y.map σ) (X.map σ)).toAddMonoidHom (matrixDef_424 _ j)
    (fun Q c => (mul_eq_zero.1 ((sub_mul _ _ _).trans (sub_eq_zero.2 ((matrix_linear_eq_lem_8216 u' jp Q).symm.trans
      ((congrArg _ c.eq).trans (polynomial_rings_le_lem_860 w' matrix_linear_eq_lem_534 Q)))))).resolve_left (sub_ne_zero.2 d)) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨x₁, k, x₀, rfl, a, b, c⟩ := dec x
      exact ⟨_, ⟨x₁, rfl⟩, _, ⟨k, rfl⟩, _, ⟨x₀, rfl⟩, _, _, by rw [map_add, map_add], sub_eq_zero.1
        ((sum_eq_of_matrix_lem_240 (r k) j).symm.trans (by rw [b.eq, sub_self, map_zero])), polynomial_rings_le_lem_860 w' a, matrix_linear_eq_lem_8216 u' c⟩)
  let S := Algebra.adjoin ℂ (Set.range fun k => D (Pi.single k 1))
  have matrix_linear_mem_lem_1776 : ∀ M ∈ S, F Y X M = 0 := fun M h => by
    refine (Submodule.span_le (p := LinearMap.ker (F Y X))).2 (fun M h => ?_) ((Algebra.adjoin_eq_span ℂ _).le h)
    obtain ⟨⟨n, a⟩, b⟩ : (∃ n, M ∈ LinearMap.range D ^ n) ∧ M.map σ = M := by
      induction h using Submonoid.closure_induction with
      | mem _ h => obtain ⟨k, rfl⟩ := h; exact ⟨⟨1, (pow_one (LinearMap.range D)).ge ⟨_, rfl⟩⟩, (matrix_sum_eq_lem_8 σ _).trans (congrArg _ (fx k))⟩
      | one => exact ⟨⟨0, (pow_zero (LinearMap.range D)).ge (Submodule.mem_one.2 ⟨1, map_one _⟩)⟩, Matrix.map_one _ (map_zero σ) (map_one σ)⟩
      | mul _ _ _ _ a b =>
        obtain ⟨⟨i, a⟩, a'⟩ := a; obtain ⟨⟨k, b⟩, b'⟩ := b
        exact ⟨⟨i + k, pow_add (LinearMap.range D) i k ▸ Submodule.mul_mem_mul a b⟩, by rw [Matrix.map_mul, a', b']⟩
    exact (map_eq_zero σ).1 ((mvpoly_poly_eq_lem_2496 σ M).symm.trans ((congrArg _ b).trans (z n M a)))
  intro B h
  have : rho (Fin N) B ∈ S := by
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := h
      open scoped Matrix.Norms.Operator in
      refine sum_mem_of_matrix_lem_8 (κ := Fin N) (r x) ▸ NormedSpace.exp_mem (R := ℂ) (s := S) S.toSubmodule.closed_of_finiteDimensional ?_
      show D x ∈ S
      rw [pi_eq_sum_univ' x, map_sum]
      exact sum_mem fun k _ => by
        rw [map_smul, ← Complex.coe_smul]; exact S.smul_mem (Algebra.subset_adjoin ⟨k, rfl⟩) _
    | one => rw [abelian_heights_eq_zero_lem_150]; exact one_mem S
    | mul _ _ _ _ a b => rw [matrix_eq_lem_1748]; exact mul_mem a b
  obtain ⟨v, v0, core_arithmetic_eq_lem_15176⟩ := exists_mulVec_eq_zero_iff.2 (det_eq_zero_lem_24 (matrix_linear_mem_lem_1776 _ this))
  refine ⟨X *ᵥ v, fun h => v0 ?_, by rw [mulVec_mulVec, Matrix.mul_assoc, u, Matrix.mul_one], ?_⟩
  · rw [← one_mulVec v, ← u, ← mulVec_mulVec, h, mulVec_zero]
  · rw [← mulVec_mulVec, mulVec_mulVec _ Y, mulVec_mulVec _ (Y * B), core_arithmetic_eq_lem_15176, mulVec_zero]
end PureShimura.MatrixLinearNs1676.MatrixLinearNs1782
