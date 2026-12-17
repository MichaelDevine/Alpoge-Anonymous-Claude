import Proofs.Matrix.MatrixComplexFilter16
import Proofs.Matrix.MatrixSubmoduleLinearMap96

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902.aux_sym_8566
open aux_sym_6671.aux_sym_10665 (aux_sym_4497)
open NormedSpace (exp)

theorem mid : auxDef_9717 := fun D U y₁ h y hy => by
  obtain ⟨Y, m, p, rfl⟩ := exp_eq_of_submodule_lem h.1 (aux_lem_13239 h.2.1) (aux_sym_10238 h.2.2) hy.1 hy.2
  have h1 := aux_sym_10142 h.1
  have s2 := aux_eq_lem_5418 h1.1
  have aux_sym_2220 : ∀ Z, aux_sym_8204 D.L y₁ Z → aux_sym_2332 D.L y₁ * exp (ad D.L ℝ Z) = exp (-ad D.L ℝ Z) * aux_sym_2332 D.L y₁ := fun Z q =>
    calc _ = aux_sym_2332 D.L y₁ * (exp (ad D.L ℝ Z) * aux_sym_2332 D.L y₁) * aux_sym_2332 D.L y₁ := by rw [mul_assoc, mul_assoc, s2, mul_one]
      _ = _ := by rw [(q.ex h1).2.1, ← mul_assoc, s2, one_mul]
  have aux_sym_5026 : aux_sym_4497 D (aux_sym_2332 D.L y₁) := ⟨⟨isUnit_det_of_right_inverse s2, aux_lem_19859 h1.1⟩, fun x hx => by
    obtain ⟨Z, -, q, rfl⟩ := exp_eq_of_submodule_lem (V := ⊤) h.1 (fun _ _ _ _ => trivial) (fun _ _ => trivial) hx trivial
    rw [mulVec_mulVec, aux_sym_2220 Z q, ← mulVec_mulVec, aux_eq_lem_13542, ← aux_eq_lem_14178]
    exact exp_mem_lem_9 _ h.1⟩
  have aux_sym_638 := aux_sym_6450 (exp_mem_lem_10 D Y) aux_sym_5026
  refine ⟨_, aux_sym_638, ?_, by rw [← mulVec_mulVec, aux_eq_lem_13542], fun x hx => ⟨aux_sym_638.2 x hx.1, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (aux_sym_2332 D.L y₁), aux_sym_2220 Y p, mul_assoc, s2, mul_one, exp_eq_lem_88]
  have a : aux_sym_2332 D.L y₁ *ᵥ x - y₁ ∈ aux_sym_4713 U := by
    have e : aux_sym_2332 D.L y₁ *ᵥ x - y₁ = aux_sym_2332 D.L y₁ *ᵥ (x - y₁) := by rw [mulVec_sub, aux_eq_lem_13542]
    rw [e, aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem hx.2 (Submodule.smul_mem _ _ (aux_sym_10238 h.2.2 _ (aux_sym_10238 h.2.2 _ hx.2)))
  have b : ad D.L ℝ Y *ᵥ aux_sym_2332 D.L y₁ *ᵥ x ∈ aux_sym_4713 U := by
    rw [← sub_add_cancel (aux_sym_2332 D.L y₁ *ᵥ x) y₁, mulVec_add]
    exact add_mem (aux_lem_13239 h.2.1 Y m _ a) (aux_mem_lem_300 h m)
  rw [← mulVec_mulVec, ← sub_add_sub_cancel _ (aux_sym_2332 D.L y₁ *ᵥ x)]
  exact add_mem (aux_lem_6415 (aux_lem_13239 h.2.1 Y m) b) a

end aux_sym_6671.Z.aux_sym_4567
