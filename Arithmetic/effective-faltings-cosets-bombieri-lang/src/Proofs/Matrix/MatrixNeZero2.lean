module
public import Proofs.NumberField.NumberFieldMvpolyMatrix4

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open Matrix

namespace AuxNs496

variable {F : Type} [Field F]

theorem matrix_ne_zero_lem_7 (M : GL (Fin 2) F) {v : Fin 2 → F} (aux_sym_6589 : v ≠ 0) :
    (M : Matrix (Fin 2) (Fin 2) F) *ᵥ v ≠ 0 := by
  intro h
  apply aux_sym_6589
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) h
  rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this

def matrixDef_17 (M : GL (Fin 2) F) (P : Projectivization F (Fin 2 → F)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (matrix_ne_zero_lem_7 M P.rep_nonzero)

theorem matrix_lem_118 (M : GL (Fin 2) F) (v : Fin 2 → F) (aux_sym_6589 : v ≠ 0) :
    matrixDef_17 M (Projectivization.mk F v aux_sym_6589) =
      Projectivization.mk F ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ v) (matrix_ne_zero_lem_7 M aux_sym_6589) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v aux_sym_6589
  unfold matrixDef_17
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, Matrix.mulVec_smul]⟩

theorem aux_injective_lem_308 (M : GL (Fin 2) F) : Function.Injective (matrixDef_17 M) := by
  intro P Q h
  unfold matrixDef_17 at h
  rw [Projectivization.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff]
  refine ⟨a, ?_⟩
  rw [Units.smul_def, ← Matrix.mulVec_smul] at ha
  have := congrArg (fun w => ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ w) ha
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
  rwa [Units.smul_def]

theorem aux_surjective_lem_52 (M : GL (Fin 2) F) : Function.Surjective (matrixDef_17 M) := by
  intro Q
  refine ⟨matrixDef_17 M⁻¹ Q, ?_⟩
  rw [show matrixDef_17 M⁻¹ Q = Projectivization.mk F (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec Q.rep)
      (matrix_ne_zero_lem_7 M⁻¹ Q.rep_nonzero) from rfl, matrix_lem_118]
  conv_rhs => rw [← Q.mk_rep]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by rw [one_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

theorem aux_iff_lem_1582 (hC : AuxNs2029) (hS : auxDef_13398) {δ : ℕ}
    {f g : AuxNs2124 F δ} {M : GL (Fin 2) F} (h : f.AuxNs39 g M) (P : Projectivization F (Fin 2 → F)) :
    g.auxDef_7416 (matrixDef_17 M P).rep ↔ f.auxDef_7416 P.rep := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F
    ((M : Matrix (Fin 2) (Fin 2) F) *ᵥ P.rep) (matrix_ne_zero_lem_7 M P.rep_nonzero)
  unfold matrixDef_17
  rw [← ha, Units.smul_def, hS F δ g _ _ a.ne_zero]
  exact hC F δ f g M h P.rep

end AuxNs496

open AuxNs496 in
theorem aux_lem_9957 : AuxNs496 := by
  intro hC hS F _ δ f g M B h
  have h_step_10179 : {P : Projectivization F (Fin 2 → F) | g.auxDef_7416 P.rep} =
      matrixDef_17 M '' {P | f.auxDef_7416 P.rep} := by
    ext Q
    obtain ⟨P, rfl⟩ := aux_surjective_lem_52 M Q
    rw [Set.mem_ofPred_eq, (aux_injective_lem_308 M).mem_set_image, Set.mem_ofPred_eq]
    exact aux_iff_lem_1582 hC hS h P
  unfold AuxNs2124.auxDef_2468
  rw [h_step_10179, (aux_injective_lem_308 M).encard_image]

end aux_sym_5167.AuxNs1607
