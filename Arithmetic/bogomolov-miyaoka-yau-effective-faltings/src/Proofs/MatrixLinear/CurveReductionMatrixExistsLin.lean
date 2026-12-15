module
public import Proofs.WittSubspace.CurveReductionMatrixExistsLin
public import Proofs.MatrixLinear.CurveReductionProdEq228
import all Proofs.MatrixLinear.CurveReductionProdEq228

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem Frame.matrix_exists_of_lin_indep_coeff_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {J : ℝ} {η : Frame F K} {k m n D : ℕ} {u : Fin m → K} (hm : m ≤ G^[i] b)
    (hn : η.degree_2 ≤ n) (hu : LinearIndependent F u) (supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ a, η.MatrixLinearNs102 D (η.triv k (u a)))
    (matrix_linear_mem_lem_1702 : ∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ j,
      (coreArithmeticDef_1356 F J).size ((η.artinGaloisDef_116 (∏ a, η.triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
      (∀ a r, (coreArithmeticDef_1356 F J).size (M a r) ≤ G^[i + 5] b) ∧
      ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.primeSpectrumSubmoduleCoeffDef k u (γ r) (I r) (∑ e, x e • u e) := by
  have hreg : ∀ a, η.LinearRecurrenceNs (η.triv k (u a)) := fun a => (supp_coeff_le_of_mvpoly_poly_lem_80 a).1
  let A : Matrix (Frame.SumStruct172 m n D) (Fin m) F :=
    Matrix.of fun p a => η.primeSpectrumSubmoduleCoeffDef k u p.1.1 p.1.2 (u a)
  have hind : LinearIndependent F A.col :=
    Frame.lin_indep_matrix_eq_of_submodule_lem hn supp_coeff_le_of_mvpoly_poly_lem_80 hu fun a => Submodule.subset_span ⟨a, rfl⟩
  have hA : ∀ p a, (coreArithmeticDef_1356 F J).size (A p a) ≤ G^[i] b := by
    intro p a
    have h := matrix_linear_mem_lem_1702 (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [prod_eq_lem_228] at h
  obtain ⟨I, M, h_mem_hyp_444, hM⟩ := matrix_exists_of_lin_indep_lem_4 hG hm hind hA
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.sum_eq_lem_866 hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [h_mem_hyp_444, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end Arithmetic2.CurveReduction
