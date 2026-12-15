module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct416

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open Matrix

namespace CoreArithmeticNs254

variable {F : Type} [Field F]

theorem abelian_heights_ne_zero_of_matrix_lem_4 (M : GL (Fin 2) F) {v : Fin 2 → F} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro h
  apply core_arithmetic_eq_lem_15176
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) h
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this

def matrixDef_56 (M : GL (Fin 2) F) (P : Projectivization F (Fin 2 → F)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (abelian_heights_ne_zero_of_matrix_lem_4 M P.rep_nonzero)

theorem matrix_eq_lem_2450 (M : GL (Fin 2) F) (v : Fin 2 → F) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    matrixDef_56 M (Projectivization.mk F v core_arithmetic_eq_lem_15176) =
      Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ v) (abelian_heights_ne_zero_of_matrix_lem_4 M core_arithmetic_eq_lem_15176) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v core_arithmetic_eq_lem_15176
  unfold matrixDef_56
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, Matrix.mulVec_smul]⟩

theorem inj_eq_lem_418 (M : GL (Fin 2) F) : Function.Injective (matrixDef_56 M) := by
  intro P Q h
  unfold matrixDef_56 at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨a, ?_⟩
  rw [Units.smul_def, ← Matrix.mulVec_smul] at ha
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ha
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  rwa [Units.smul_def]

theorem matrix_surj_eq_lem_2 (M : GL (Fin 2) F) : Function.Surjective (matrixDef_56 M) := by
  intro Q
  refine ⟨matrixDef_56 M⁻¹ Q, ?_⟩
  rw [show matrixDef_56 M⁻¹ Q = Projectivization.mk F (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec Q.rep)
      (abelian_heights_ne_zero_of_matrix_lem_4 M⁻¹ Q.rep_nonzero) from rfl, matrix_eq_lem_2450]
  conv_rhs => rw [← Q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by rw [one_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

theorem core_arithmetic_iff_lem_798 (hC : MatrixLinearNs802) (hS : PolynomialRingsStruct434) {δ : ℕ}
    {f g : AbelianHeightsNs180 F δ} {M : GL (Fin 2) F} (h : f.ArtinGaloisNs4 g M) (P : Projectivization F (Fin 2 → F)) :
    g.IsAbelianHeightsExistsPred148 (matrixDef_56 M P).rep ↔ f.IsAbelianHeightsExistsPred148 P.rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
    ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (abelian_heights_ne_zero_of_matrix_lem_4 M P.rep_nonzero)
  unfold matrixDef_56
  rw [← ha, Units.smul_def, hS F δ g _ _ a.ne_zero]
  exact hC F δ f g M h P.rep

end CoreArithmeticNs254

open CoreArithmeticNs254 in
theorem abs_eq_lem_480 : CoreArithmeticNs254 := by
  intro hC hS F _ δ f g M B h
  have h_closed_hyp_32 : {P : Projectivization F (Fin 2 → F) | g.IsAbelianHeightsExistsPred148 P.rep} =
      matrixDef_56 M '' {P | f.IsAbelianHeightsExistsPred148 P.rep} := by
    ext Q
    obtain ⟨P, rfl⟩ := matrix_surj_eq_lem_2 M Q
    rw [Set.mem_ofPred_eq, (inj_eq_lem_418 M).mem_set_image, Set.mem_ofPred_eq]
    exact core_arithmetic_iff_lem_798 hC hS h P
  unfold AbelianHeightsNs180.IsNcardAbsLePred4
  rw [h_closed_hyp_32, (inj_eq_lem_418 M).encard_image]

end Arithmetic2.PolynomialRingsNs518
