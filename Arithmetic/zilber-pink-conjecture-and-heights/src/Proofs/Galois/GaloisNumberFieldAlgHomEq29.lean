module
public import Proofs.Galois.GaloisNumberFieldMatrixEq20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem eq_of_alg_hom_lem_274 (σ : L ≃ₐ[ℚ] L) : h.aux_sym_7594 σ Unit ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  calc (⊤ : h.W.M.Sub Unit) = h.aux_sym_7594 (σ * σ⁻¹) Unit ⊤ := by rw [mul_inv_cancel, h.aux_eq_lem_688]
    _ = h.aux_sym_7594 σ Unit (h.aux_sym_7594 σ⁻¹ Unit ⊤) := h.eq_of_alg_hom_lem_126 _ _ _
    _ ≤ h.aux_sym_7594 σ Unit ⊤ := h.le_of_alg_hom_lem_57 σ le_top

def alg_hom_aux_3 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  aux_sym_6440.aux_decl_211 ⟨h.aux_sym_7594 σ Unit, fun _ _ hS => h.le_of_alg_hom_lem_57 σ hS⟩ (fun S => h.eq_of_alg_hom_lem_250 σ S) (h.eq_of_alg_hom_lem_274 σ) y

theorem eq_of_alg_hom_lem_292 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) (a : ℝ) : (h.alg_hom_aux_3 σ y).step a = h.aux_sym_7594 σ Unit (y.step a) :=
  aux_sym_6440.aux_sym_824 _ _ _ y a

theorem dist_eq_of_alg_hom_lem (σ : L ≃ₐ[ℚ] L) (y z : h.W.M.F) : dist (h.alg_hom_aux_3 σ y) (h.alg_hom_aux_3 σ z) = dist y z :=
  (aux_sym_6440.aux_lem_12860 (L := h.W.M.Sub Unit) ⟨h.aux_sym_7594 σ Unit, fun _ _ hS => h.le_of_alg_hom_lem_57 σ hS⟩
    (fun S => h.eq_of_alg_hom_lem_250 σ S) (h.eq_of_alg_hom_lem_274 σ) (fun a b => h.eq_of_alg_hom_lem_72 σ a b)).dist_eq y z

theorem eq_zero_of_alg_hom_lem_27 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : (h.alg_hom_aux_3 σ y).aux_sym_181 = y.aux_sym_181 ∧ h.alg_hom_aux_3 σ 0 = 0 := by
  refine ⟨?_, aux_sym_6440.aux_eq_zero_lem_473 _ _ _⟩
  have hip := aux_sym_6440.aux_eq_lem_433 (L := h.W.M.Sub Unit) ⟨h.aux_sym_7594 σ Unit, fun _ _ hS => h.le_of_alg_hom_lem_57 σ hS⟩
    (fun S => h.eq_of_alg_hom_lem_250 σ S) (h.eq_of_alg_hom_lem_274 σ) (fun a b => h.eq_of_alg_hom_lem_72 σ a b) (aux_sym_6440.aux_sym_294 ⊤) y
  rw [aux_sym_6440.aux_eq_lem_1166] at hip
  have ht : ((⟨h.aux_sym_7594 σ Unit, fun _ _ hS => h.le_of_alg_hom_lem_57 σ hS⟩ : h.W.M.Sub Unit →o h.W.M.Sub Unit) ⊤) = ⊤ :=
    h.eq_of_alg_hom_lem_274 σ
  rw [ht] at hip
  rw [← aux_sym_6440.aux_eq_lem_4633, ← aux_sym_6440.aux_eq_lem_4633]
  exact hip

theorem eq_of_alg_hom_lem_245 (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.alg_hom_aux_3 (σ * τ) y = h.alg_hom_aux_3 σ (h.alg_hom_aux_3 τ y) ∧ h.alg_hom_aux_3 1 y = y := by
  refine ⟨aux_sym_6440.ext ?_, aux_sym_6440.ext ?_⟩ <;> funext a
  · rw [h.eq_of_alg_hom_lem_292, h.eq_of_alg_hom_lem_292, h.eq_of_alg_hom_lem_292, h.eq_of_alg_hom_lem_126]
  · rw [h.eq_of_alg_hom_lem_292, h.aux_eq_lem_688]

theorem eq_of_alg_hom_lem_275 (σ : L ≃ₐ[ℚ] L) (g : aux_sym_4202 aux_sym_247) (y : h.W.M.F) : h.alg_hom_aux_3 σ (g • y) = g • h.alg_hom_aux_3 σ y := by
  refine aux_sym_6440.ext ?_
  funext a
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, h.eq_of_alg_hom_lem_292, AuxStruct53.aux_sym_4406, AuxStruct53.aux_sym_4406,
    h.eq_of_alg_hom_lem_292, h.eq_of_alg_hom_lem_76]

end Ext

end aux_sym_9833.Field
