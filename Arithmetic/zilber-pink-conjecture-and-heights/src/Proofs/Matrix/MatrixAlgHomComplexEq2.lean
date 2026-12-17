import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs2
import Proofs.Matrix.MatrixRingHomComplex17
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_10572
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879 aux_sym_9078.aux_sym_6091 aux_sym_2832.aux_sym_7288
variable {g M : ℕ}

theorem aux_eq_lem_539 : @aux_sym_3795 g = aux_sym_2003 := by
  funext M τ c z
  rw [aux_sym_3795, complexSumDef_17, aux_sym_2003, aux_sym_2576, sum_eq_of_complex_lem_72]
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, aux_eq_lem_4516, aux_sym_2291, sub_eq_add_neg, neg_div, div_eq_inv_mul]

theorem aux_lem_2497 : sumDef_188 := fun g M h4 h a b c d e => by
  rw [aux_eq_lem_539]
  exact aux_sym_7227 (.trans ⟨2, rfl⟩ h4) h a b c d fun i => by have := e i; simp only [Pi.add_apply, aux_sym_2291]; omega

theorem aux_lem_13285 : aux_sym_7288.auxDef_1437 := fun g M h4 h Z c₀ c₁ => by
  obtain ⟨D, a⟩ := aux_decl_770 h4 h Z c₀ c₁
  obtain ⟨W, b⟩ := aux_lem_30336 h4 h Z c₀ c₁
  unfold aux_decl_452 aux_decl_328
  rw [aux_eq_lem_539]
  exact ⟨D, W, fun τ p q s z v t => ⟨a τ p q s z v 0 t, b τ p q s z v t⟩⟩

theorem aux_lem_13512 : matrixComplexExpDef_19 := fun g M h4 h => (aux_sym_2320 h4 h).imp fun n H τ hτ k c₀ c₁ z u x v κ hζ => by
  unfold aux_decl_452
  rw [aux_eq_lem_539]
  exact H τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v κ ⟨_, hζ⟩ rfl

end aux_sym_2832.aux_sym_10572
