module
public import Proofs.NumberField.NumberFieldMvpolyMatrix4

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open Matrix

namespace AuxNs3233

variable {F : Type} [Field F]

def matrixDef_338 (a b c : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![aux_decl_39 a b * c 0, aux_decl_39 b c * a 0; aux_decl_39 a b * c 1, aux_decl_39 b c * a 1]

theorem det_eq_lem_76 (a b c : Fin 2 → F) :
    (matrixDef_338 a b c).det = -(aux_decl_39 a b * aux_decl_39 b c * aux_decl_39 a c) := by
  simp only [matrixDef_338, Matrix.det_fin_two_of, aux_decl_39]
  ring

theorem aux_eq_lem_13080 (a b c : Fin 2 → F) :
    matrixDef_338 a b c *ᵥ ![1, 0] = aux_decl_39 a b • c := by
  ext i
  fin_cases i <;> simp [matrixDef_338, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem aux_eq_lem_12559 (a b c : Fin 2 → F) :
    matrixDef_338 a b c *ᵥ ![0, 1] = aux_decl_39 b c • a := by
  ext i
  fin_cases i <;> simp [matrixDef_338, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem aux_eq_lem_11040 (a b c : Fin 2 → F) :
    matrixDef_338 a b c *ᵥ ![1, 1] = aux_decl_39 a c • b := by
  ext i
  fin_cases i <;> simp [matrixDef_338, Matrix.mulVec, dotProduct, Fin.sum_univ_two, aux_decl_39] <;> ring

theorem aux_eq_lem_6041 (P : GL (Fin 2) F) (v : Fin 2 → F) :
    ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ ((P : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

end AuxNs3233

open AuxNs3233 in
theorem aux_lem_4240 : AuxNs3233 := by
  intro h_step_15261 aux_sym_7519 h_step_53304 F _ δ f a b c ha hb hc hab hac hbc
  have aux_sym_6395 : (matrixDef_338 a b c).det ≠ 0 := by
    rw [det_eq_lem_76]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hab hbc) hac)
  set P : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (matrixDef_338 a b c) aux_sym_6395
  have h_step_4562 : (P : Matrix (Fin 2) (Fin 2) F) = matrixDef_338 a b c := rfl
  obtain ⟨g, hg⟩ := h_step_15261 F δ f P⁻¹
  have key : ∀ (v x : Fin 2 → F) (s : F), s ≠ 0 → matrixDef_338 a b c *ᵥ v = s • x → f.auxDef_7416 x →
      g.auxDef_7416 v := by
    intro v x s hs aux_sym_6589 hx
    have h := (aux_sym_7519 F δ f g P⁻¹ hg (s • x)).2 ((h_step_53304 F δ f s x hs).2 hx)
    rwa [← aux_sym_6589, ← h_step_4562, aux_eq_lem_6041] at h
  exact ⟨g, P⁻¹, hg, key _ a _ hbc (aux_eq_lem_12559 a b c) ha,
    key _ b _ hac (aux_eq_lem_11040 a b c) hb, key _ c _ hab (aux_eq_lem_13080 a b c) hc⟩

end aux_sym_5167.AuxNs1607
