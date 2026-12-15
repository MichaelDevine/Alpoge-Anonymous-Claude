import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Mathlib.RingTheory.Derivation.MapCoeffs

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting

namespace Arithmetic2.WittSubspaceNs904.WittSubspaceNs296

section WittSubspaceNs392

open Polynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_mem_lem_322 (D : Derivation k K K) {S : Set K}
    (hS : ∀ s ∈ S, D s ∈ IntermediateField.adjoin k S) {x : K}
    (hx : x ∈ IntermediateField.adjoin k S) : D x ∈ IntermediateField.adjoin k S := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

theorem artin_galois_mem_of_mvpoly_poly_lem_90 {F E : IntermediateField k K} (hFE : F ≤ E) {y : K} (hy : y ∈ E) (P : F[X]) :
    aeval y P ∈ E := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | monomial n c => rw [Polynomial.aeval_monomial]; exact mul_mem (hFE c.2) (pow_mem hy n)

theorem poly_mem_lem_36 (D : Derivation k K K) {F E : IntermediateField k K}
    (hF : ∀ x ∈ F, D x ∈ E) {y : K} (hy : y ∈ E) (P : F[X]) :
    PolynomialModule.eval y
      (PolynomialModule.map K LinearMap.id ((D.compAlgebraMap F).mapCoeffs P)) ∈ E := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add]; exact add_mem hP hQ
  | monomial n c =>
    rw [Derivation.mapCoeffs_monomial, PolynomialModule.map_single, PolynomialModule.eval_single,
      LinearMap.id_apply, smul_eq_mul, Derivation.compAlgebraMap_apply]
    exact mul_mem (pow_mem hy n) (hF _ c.2)

theorem linear_recurrence_mem_lem_134 [CharZero K] (D : Derivation k K K) {F E : IntermediateField k K}
    (hFE : F ≤ E) (hF : ∀ x ∈ F, D x ∈ E) {y : K} (hy : y ∈ E) (matrix_linear_ne_zero_lem_686 : IsAlgebraic F y) :
    D y ∈ E := by
  have hP : aeval y (minpoly F y) = 0 := minpoly.aeval F y
  have coeff_ne_zero_of_val_lem := ((minpoly.irreducible matrix_linear_ne_zero_lem_686.isIntegral).separable).aeval_derivative_ne_zero hP
  have key := D.apply_aeval_eq y (minpoly F y)
  rw [hP, map_zero, smul_eq_mul] at key
  have h_prod_mem_hyp_4 := poly_mem_lem_36 D hF hy (minpoly F y)
  have h_step_hyp_13630 : D y = -PolynomialModule.eval y
      (PolynomialModule.map K LinearMap.id ((D.compAlgebraMap F).mapCoeffs (minpoly F y))) *
      (aeval y (derivative (minpoly F y)))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ coeff_ne_zero_of_val_lem]
    linear_combination -key
  rw [h_step_hyp_13630]
  exact mul_mem (neg_mem h_prod_mem_hyp_4) (inv_mem (artin_galois_mem_of_mvpoly_poly_lem_90 hFE hy _))

end WittSubspaceNs392

theorem artin_galois_mem_lem_830 {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {p q : ℕ} (τ : Fin p → K)
    (f : Fin q → K) (D : Fin p → Derivation k K K) (hD : ∀ a i, D a (τ i) = if a = i then 1 else 0)
    (hf : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i)) (u : Fin p → K)
    (hu : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f)) :
    matrixDetDerivDef D u ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set E := IntermediateField.adjoin k (Set.range τ ∪ Set.range f)
  have hτ : ∀ (F : IntermediateField k K) a i, D a (τ i) ∈ F := fun F a i => by
    rw [hD]; split_ifs
    · exact one_mem F
    · exact zero_mem F
  have hFE : IntermediateField.adjoin k (Set.range τ) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have hDE : ∀ a x, x ∈ E → D a x ∈ E := by
    intro a x hx
    refine artin_galois_mem_lem_322 (D a) ?_ hx
    rintro s (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hτ E a i
    · refine linear_recurrence_mem_lem_134 (D a) hFE (fun x hx => hFE (artin_galois_mem_lem_322 (D a) ?_ hx))
        (IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)) (hf i)
      rintro s ⟨j, rfl⟩
      exact hτ _ a j
  have hM : ∀ a i, D a (u i) / u i ∈ E := fun a i => div_mem (hDE a _ (hu i)) (hu i)
  let M : Matrix (Fin p) (Fin p) E := Matrix.of fun a i => ⟨_, hM a i⟩
  have mvpoly_poly_coeff_eq_lem_106 : (Matrix.of fun a i => D a (u i) / u i) = (algebraMap E K).mapMatrix M := by
    ext; rfl
  rw [Arithmetic2.WittSubspaceNs904.matrixDetDerivDef, mvpoly_poly_coeff_eq_lem_106, ← RingHom.map_det]
  exact (Matrix.det M).2

end Arithmetic2.WittSubspaceNs904.WittSubspaceNs296
