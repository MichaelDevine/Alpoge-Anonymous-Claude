module
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2320
open Matrix Polynomial

theorem det_ne_zero_of_matrix_lem_6 {F n : Type} [Field F] [Infinite F] [Fintype n] [DecidableEq n]
    (M₀ M₁ M₂ : Matrix n n F)
    (h : ∀ y₀ y₁ y₂ : n → F, M₀ *ᵥ y₀ = 0 → M₀ *ᵥ y₁ + M₁ *ᵥ y₀ = 0 →
      M₀ *ᵥ y₂ + M₁ *ᵥ y₁ + M₂ *ᵥ y₀ = 0 → y₀ = 0) :
    ∃ t : F, (M₀ + t • M₁ + t ^ 2 • M₂).det ≠ 0 := by
  classical
  let P : Matrix n n F[X] := M₀.map C + (X : F[X]) • M₁.map C + (X : F[X]) ^ 2 • M₂.map C
  have h_step_hyp_6792 : ∀ i j, P i j = C (M₀ i j) + X * C (M₁ i j) + X ^ 2 * C (M₂ i j) := by
    intro i j; simp [P]
  have heval : ∀ t : F, (evalRingHom t).mapMatrix P = M₀ + t • M₁ + t ^ 2 • M₂ := by
    intro t; ext i j; simp [h_step_hyp_6792]; ring
  by_contra core_arithmetic_eq_lem_7230
  push_neg at core_arithmetic_eq_lem_7230
  have diff_det_eq_of_matrix_lem_6 : P.det = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero, ← coe_evalRingHom, RingHom.map_det, heval, core_arithmetic_eq_lem_7230 t]
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr diff_det_eq_of_matrix_lem_6
  have hex : ∃ d, (fun i => (v i).coeff d) ≠ 0 := by
    by_contra hno
    push_neg at hno
    apply abs_sum_le_lem_246
    funext i
    ext d
    simpa using congrFun (hno d) i
  set d := Nat.find hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ e < d, ∀ i, (v i).coeff e = 0 := fun e he i =>
    congrFun (not_not.mp (Nat.find_min hex he)) i
  have hdvd : ∀ i, X ^ d ∣ v i := fun i => Polynomial.X_pow_dvd_iff.mpr fun e he => artin_galois_exists_of_submodule_matrix_lem e he i
  choose w hw using hdvd
  have hvw : v = (X : F[X]) ^ d • w := by funext i; simp [hw i]
  have h_eq_hyp_998 : P *ᵥ w = 0 := by
    have h1 : (X : F[X]) ^ d • (P *ᵥ w) = 0 := by rw [← mulVec_smul, ← hvw, core_arithmetic_eq_lem_15176]
    rcases smul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (pow_ne_zero _ X_ne_zero)
    · exact h2
  let y : ℕ → n → F := fun e i => (w i).coeff e
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply Nat.find_spec hex
    funext i
    have h_coeff_eq_zero_hyp_8 : (w i).coeff 0 = 0 := congrFun h0 i
    show (v i).coeff d = 0
    rw [hw i, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, h_coeff_eq_zero_hyp_8]
  have hc : ∀ i e, ((P *ᵥ w) i).coeff e = 0 := fun i e => by simp [h_eq_hyp_998]
  have deriv_eq_lem_426 : ∀ (a b c : F) (p : F[X]), ((C a + X ^ 1 * C b + X ^ 2 * C c) * p).coeff 0 = a * p.coeff 0 := by
    intro a b c p
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul']
    norm_num
  have artin_galois_eq_lem_6348 : ∀ (a b c : F) (p : F[X]), ((C a + X ^ 1 * C b + X ^ 2 * C c) * p).coeff 1 =
      a * p.coeff 1 + b * p.coeff 0 := by
    intro a b c p
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul']
    norm_num
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ (a b c : F) (p : F[X]), ((C a + X ^ 1 * C b + X ^ 2 * C c) * p).coeff 2 =
      a * p.coeff 2 + b * p.coeff 1 + c * p.coeff 0 := by
    intro a b c p
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_pow_mul']
    norm_num
  have h_step_hyp_27028 : ∀ i j, P i j = C (M₀ i j) + X ^ 1 * C (M₁ i j) + X ^ 2 * C (M₂ i j) := by
    intro i j; rw [pow_one]; exact h_step_hyp_6792 i j
  apply hy0
  apply h (y 0) (y 1) (y 2)
  · funext i
    have := hc i 0
    simp only [mulVec, dotProduct, h_step_hyp_27028, finset_sum_coeff, deriv_eq_lem_426] at this
    simpa [mulVec, dotProduct, y] using this
  · funext i
    have := hc i 1
    simp only [mulVec, dotProduct, h_step_hyp_27028, finset_sum_coeff, artin_galois_eq_lem_6348, Finset.sum_add_distrib] at this
    simpa [mulVec, dotProduct, y] using this
  · funext i
    have := hc i 2
    simp only [mulVec, dotProduct, h_step_hyp_27028, finset_sum_coeff, core_arithmetic_eq_of_matrix_lem_356, Finset.sum_add_distrib] at this
    simpa [mulVec, dotProduct, y] using this

def submoduleMatrixMatrixDef_4 {F τ n : Type} [Field F] [Fintype n] (B : τ → Matrix n n F) :
    Submodule F (Matrix n n F) :=
  Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t})

variable {F τ n : Type} [Field F] [Fintype n] [DecidableEq n]

theorem submodule_le_of_matrix_lem_2 (B : τ → Matrix n n F) :
    Submodule.span F (Set.range B) ≤ submoduleMatrixMatrixDef_4 B :=
  Submodule.span_mono Set.subset_union_left

theorem matrix_linear_mem_of_submodule_matrix_lem_10 (B : τ → Matrix n n F) (k : τ) (C : Matrix n n F) {A : Matrix n n F}
    (hA : A ∈ Submodule.span F (Set.range B)) : B k * C * A - A * C * B k ∈ submoduleMatrixMatrixDef_4 B := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact Submodule.subset_span (Or.inr ⟨k, t, C, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    have e : B k * C * (x + y) - (x + y) * C * B k =
        (B k * C * x - x * C * B k) + (B k * C * y - y * C * B k) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    rw [e]; exact add_mem hx hy
  | smul c x _ hx =>
    have e : B k * C * (c • x) - (c • x) * C * B k = c • (B k * C * x - x * C * B k) := by
      simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem matrix_linear_mem_of_matrix_lem_8 (B : τ → Matrix n n F) {P Q N : Matrix n n F} (hPQ : P * Q = 1)
    (hN : N ∈ submoduleMatrixMatrixDef_4 (fun t => Pᵀ * B t * P)) : Qᵀ * N * Q ∈ submoduleMatrixMatrixDef_4 B := by
  have e2 : ∀ X : Matrix n n F, Qᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, hPQ, transpose_one, Matrix.one_mul]
  induction hN using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩ | ⟨t, t', C, rfl⟩
    · refine Submodule.subset_span (Or.inl ⟨t, ?_⟩)
      simp only [Matrix.mul_assoc, hPQ, Matrix.mul_one, e2]
    · refine Submodule.subset_span (Or.inr ⟨t, t', P * C * Pᵀ, ?_⟩)
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hPQ, Matrix.mul_one, e2]
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

theorem matrix_linear_prop_of_submodule_matrix_lem_18 {B : τ → Matrix n n F} (hB : ∀ t, (B t).IsSymm) {A : Matrix n n F}
    (hA : A ∈ Submodule.span F (Set.range B)) : A.IsSymm := by
  induction hA using Submodule.span_induction with
  | mem x hx => obtain ⟨t, rfl⟩ := hx; exact hB t
  | zero => exact Matrix.isSymm_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

theorem matrix_linear_eq_of_matrix_lem_716 [Invertible (2 : F)] {A : Matrix n n F} (hA : A.IsSymm) :
    ∃ P Q : Matrix n n F, P * Q = 1 ∧ ∃ a : n → F, Pᵀ * A * P = diagonal a := by
  have hB : (Matrix.toBilin' A).IsSymm := by
    refine LinearMap.BilinForm.isSymm_def.mpr fun x y => ?_
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hB)
  let e : n ≃ Fin (Module.finrank F (n → F)) :=
    Fintype.equivFinOfCardEq (Module.finrank_fintype_fun_eq_card F).symm
  let b : Module.Basis n F (n → F) := v.reindex e.symm
  refine ⟨(Pi.basisFun F n).toMatrix b, b.toMatrix (Pi.basisFun F n),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, fun i => (Matrix.toBilin' A) (b i) (b i), ?_⟩
  have hentry : ∀ i j, (((Pi.basisFun F n).toMatrix b)ᵀ * A * (Pi.basisFun F n).toMatrix b) i j =
      Matrix.toBilin' A (b i) (b j) := by
    intro i j
    rw [Matrix.toBilin'_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  ext i j
  rw [hentry, diagonal_apply]
  split_ifs with hij
  · rw [hij]
  · have := core_arithmetic_eq_lem_15176 (e.injective.ne hij)
    simpa [b, Module.Basis.reindex_apply] using this

theorem matrix_linear_eq_zero_of_matrix_lem_74 [Infinite F] (a : n → F) (M : Matrix n n F)
    (hmax : ∀ s : F, (diagonal a + s • M).rank ≤ (diagonal a).rank) {i i' : n} (hi : a i = 0)
    (hi' : a i' = 0) : M i i' = 0 := by
  classical
  by_contra hM
  let r : Option {j // a j ≠ 0} → n := fun o => o.elim i Subtype.val
  let c : Option {j // a j ≠ 0} → n := fun o => o.elim i' Subtype.val
  have artin_galois_le_lem_3434 : ∀ (y : Option {j // a j ≠ 0} → F) (j : {j // a j ≠ 0}),
      ((diagonal a).submatrix r c *ᵥ y) (some j) = a j * y (some j) := by
    intro y j
    have coeff_ne_zero_of_val_lem : (j : n) ≠ i' := fun h => j.2 (h ▸ hi')
    simp [mulVec, dotProduct, Fintype.sum_option, r, c, diagonal_apply, coeff_ne_zero_of_val_lem, Subtype.val_inj]
  have hnone : ∀ y : Option {j // a j ≠ 0} → F, ((diagonal a).submatrix r c *ᵥ y) none = 0 := by
    intro y
    simp [mulVec, dotProduct, r, c, diagonal_apply, hi]
  obtain ⟨t, ht⟩ := det_ne_zero_of_matrix_lem_6 ((diagonal a).submatrix r c) (M.submatrix r c) 0 (by
    intro y₀ y₁ _ h0 h1 _
    have hs : ∀ j, y₀ (some j) = 0 := fun j => by
      have := congrFun h0 (some j)
      rw [artin_galois_le_lem_3434] at this
      exact (mul_eq_zero.mp this).resolve_left j.2
    have hn : y₀ none = 0 := by
      have := congrFun h1 none
      simp only [Pi.add_apply, hnone, zero_add, Pi.zero_apply] at this
      simp only [mulVec, dotProduct, Fintype.sum_option, hs, mul_zero, Finset.sum_const_zero,
        add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hM
    funext o
    cases o with
    | none => exact hn
    | some j => exact hs j)
  have hsub : (diagonal a).submatrix r c + t • M.submatrix r c + t ^ 2 • (0 : Matrix _ _ F) =
      (diagonal a + t • M).submatrix r c := by
    ext; simp
  rw [hsub] at ht
  have h1 := rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht))
  have h2 := rank_submatrix_le (diagonal a + t • M) r c
  have h3 := hmax t
  rw [rank_diagonal, h1, Fintype.card_option] at *
  omega

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2320
