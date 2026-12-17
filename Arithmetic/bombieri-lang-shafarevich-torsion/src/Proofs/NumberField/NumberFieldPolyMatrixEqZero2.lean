module
public import Proofs.Galois.GaloisNumberFieldMvpoly4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
open Polynomial NumberField IsDedekindDomain aux_sym_5167.One aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs6472

private theorem eq_zero_of_number_field_lem_23 (aux_sym_8385 : AuxNs3920) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F) :
    AuxNs336 x₀ (0 : Fin d → ℚ) = 0 := by
  have h := aux_sym_8385 F d x₀ 1 0 0
  simp only [one_smul, add_zero, Rat.cast_one, one_mul] at h
  simpa using h

private theorem sum_eq_of_number_field_finset_lem (aux_sym_8385 : AuxNs3920) {F : Type} [Field F] [NumberField F] {d : ℕ} (x₀ : F)
    {ι : Type} (t : Finset ι) (c : ι → ℚ) (u : ι → Fin d → ℚ) :
    AuxNs336 x₀ (∑ b ∈ t, c b • u b) = ∑ b ∈ t, (c b : F) * AuxNs336 x₀ (u b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using eq_zero_of_number_field_lem_23 aux_sym_8385 x₀
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_sym_8385 F d x₀ (c a) (u a), ih]

private theorem eq_of_matrix_lem_798 {s d : ℕ} (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) (a : Fin s) :
    (C * v) a = ∑ b, C a b • v b := by
  funext l
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem of_number_field_matrix_lem_4 (aux_sym_8385 : AuxNs3920) {F L : Type} [Field F] [NumberField F] [Field L] [CharZero L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → (F →ₐ[ℚ] L)) (C : Matrix (Fin s) (Fin s) ℚ) (v : Matrix (Fin s) (Fin d) ℚ) :
    numberFieldMatrixAlgHomDef_2 x₀ ψ (C * v) = (Rat.castHom L).mapMatrix C * numberFieldMatrixAlgHomDef_2 x₀ ψ v := by
  ext a a'
  rw [Matrix.mul_apply]
  simp only [numberFieldMatrixAlgHomDef_2, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.coe_castHom]
  rw [eq_of_matrix_lem_798, sum_eq_of_number_field_finset_lem aux_sym_8385 x₀ Finset.univ (C a) (fun b => v b), map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_mul, map_ratCast]

theorem aux_lem_29955 : auxDef_12034 := by
  intro aux_sym_8385 F L _ _ _ _ d s x₀ ψ C v
  rw [of_number_field_matrix_lem_4 aux_sym_8385, Matrix.det_mul, ← RingHom.map_det, Rat.coe_castHom]

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276
