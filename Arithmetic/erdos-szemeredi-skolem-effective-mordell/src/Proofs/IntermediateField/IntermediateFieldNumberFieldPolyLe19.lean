module
public import Proofs.NumberField.NumberFieldPlaceMatrixLe19
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq18
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq18

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain aux_sym_4157
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

theorem Frame.matrix_sum_le_of_number_field_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {J : ℝ} {η : Frame F K} {k m n D : ℕ} {u : Fin m → K} (hm : m ≤ G^[i] b)
    (hn : η.aux_sym_327 ≤ n) (hu : LinearIndependent F u) (aux_sym_7917 : ∀ a, η.AuxNs314 D (η.triv k (u a)))
    (aux_sym_6778 : ∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ j,
      (auxDef_6454 F J).size ((η.polyTraceDef (∏ a, η.triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
      (∀ a r, (auxDef_6454 F J).size (M a r) ≤ G^[i + 5] b) ∧
      ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.auxDef_6991 k u (γ r) (I r) (∑ e, x e • u e) := by
  have hreg : ∀ a, η.AuxNs19 (η.triv k (u a)) := fun a => (aux_sym_7917 a).1
  let A : Matrix (Frame.sumDef_225 m n D) (Fin m) F :=
    Matrix.of fun p a => η.auxDef_6991 k u p.1.1 p.1.2 (u a)
  have hind : LinearIndependent F A.col :=
    Frame.matrix_lin_indep_of_submodule_lem hn aux_sym_7917 hu fun a => Submodule.subset_span ⟨a, rfl⟩
  have hA : ∀ p a, (auxDef_6454 F J).size (A p a) ≤ G^[i] b := by
    intro p a
    have h := aux_sym_6778 (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [prod_eq_lem_65] at h
  obtain ⟨I, M, h_step_5088, hM⟩ := matrix_le_of_lin_indep_lem_2 hG hm hind hA
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.sum_eq_lem_301 hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [h_step_5088, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end aux_sym_5167.aux_sym_3096
