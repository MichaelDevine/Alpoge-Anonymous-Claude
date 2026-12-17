module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq22
public import Proofs.NumberField.NumberFieldPlaceMatrixLe21

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain aux_sym_4157
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem prod_eq_lem_65 {R : Type*} [CommMonoid R] {m : ℕ} (u : Fin m → R) (γ : Fin m → ℕ)
    (a : Fin m) : ∏ c, u c ^ ((γ + Pi.single a 1 : Fin m → ℕ) c) = u a * ∏ c, u c ^ γ c := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm (∏ c, u c ^ γ c)]
  simp [Pi.single_apply, pow_ite]

theorem number_field_matrix_le_lem_6 (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (η : Frame F K) (k n D : ℕ) (b : Fin m → K)
      (H : ℝ), 0 ≤ H → η.aux_sym_327 ≤ n → LinearIndependent F b → (∀ a, η.AuxNs314 D (η.triv k (b a))) →
      (∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ i, ht ((η.polyTraceDef (∏ a, η.triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
        (∀ a r, ht (M a r) ≤ C * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.auxDef_6991 k b (γ r) (i r) (∑ e, x e • b e) := by
  obtain ⟨C, hC, aux_sym_10051⟩ := number_field_matrix_le_lem_12 m
  refine ⟨C, hC, ?_⟩
  intro F K _ _ _ _ η k n D b H hH hn hb aux_sym_7917 h_step_43670
  have hreg : ∀ a, η.AuxNs19 (η.triv k (b a)) := fun a => (aux_sym_7917 a).1
  let A : Matrix (Frame.sumDef_225 m n D) (Fin m) F :=
    Matrix.of fun p a => η.auxDef_6991 k b p.1.1 p.1.2 (b a)
  have hind : LinearIndependent F A.col :=
    Frame.matrix_lin_indep_of_submodule_lem hn aux_sym_7917 hb fun a => Submodule.subset_span ⟨a, rfl⟩
  have h_step_45033 : ∀ p a, ht (A p a) ≤ H := by
    intro p a
    have h := h_step_43670 (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [prod_eq_lem_65] at h
  obtain ⟨I, M, h_step_5088, hM⟩ := aux_sym_10051 F (Frame.sumDef_225 m n D) A H hH hind h_step_45033
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.sum_eq_lem_301 hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [h_step_5088, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end aux_sym_5167.aux_sym_3096
