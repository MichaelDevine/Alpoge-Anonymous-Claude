import Proofs.IntermediateField.IntermediateFieldPolyMatrix28
import Proofs.Polynomial.PolyMatrixDetEq51
import Proofs.Norm.NormLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.W.AuxNs2935
open Matrix aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_6529.aux_sym_5268 Submodule aux_sym_4729.aux_sym_10314
open aux_sym_6671.W (auxDef_2239 auxDef_194 aux_sym_8415 matrixDef_334)
abbrev aux_sym_2031 (D H : AuxStruct54) (t : aux_sym_5046 D.n ℚ) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : AuxStruct232 := (aux_sym_10453 D).aux_decl_400 ((aux_sym_10453 t).aux_decl_400 ((aux_sym_10453 H).aux_decl_400 (aux_sym_10453 φ)))
variable [Sc] {D H : AuxStruct54} {t : aux_sym_5046 D.n ℚ} {φ ψ} {z : aux_sym_3583 D.n ℝ} {q : ℚ}
theorem aux_decl_34 (Y : aux_sym_10140 D H t φ ψ z q) (tt : t * t = 1) (s₀ : auxDef_194 D) : (aux_sym_6738 (aux_sym_2031 D H t φ) (aux_sym_10453 q) 1 ∧ aux_sym_6738 (aux_sym_2031 D H t φ) (aux_sym_10453 q⁻¹) 1) ∧
    (aux_sym_2678 (aux_sym_2031 D H t φ) 2 aux_sym_10453 fun M : ℕ => matrixDef_334 M φ) ∧ (aux_sym_2678 (aux_sym_2031 D H t φ) 7 aux_sym_10453 fun R : ℕ => z ∈ span ℝ (aux_sym_6529.aux_sym_5268.aux_sym_4529 D t R)) ∧
    ∀ u, u = t ∨ u = φ * ψ → (∀ ω ∈ auxDef_2239 D, ω * u = u * ω) → aux_sym_2678 (aux_sym_2031 D H t φ) 12 aux_sym_10453 fun c : ℕ => ∀ D' ι N X, aux_sym_8415 D D' ι N X →
      ∃ t', t' * ι = ι * u ∧ (∀ ω ∈ auxDef_2239 D', ω * t' = t' * ω) ∧ matrixDef_334 ((N + 2) ^ c) t' := by
  have k := fun R (s : (aux_sym_2031 D H t φ).p R) => AuxStruct4.aux_decl_34 (aux_iff_lem_965.1 s.1).1 K.AuxNs366.aux_sym_1298 K.AuxNs366.aux_lem_5573 Y tt (aux_iff_lem_965.1 s.1).2.1 (aux_iff_lem_965.1 s.2.2.1).2.1
    (iff_of_matrix_lem_23.1 s.2.1) (iff_of_matrix_lem_23.1 s.2.2.2)
  refine ⟨⟨⟨fun R s => ⟨(k R s).1.2.1.trans (aux_sym_10314.aux_sym_4136 1 R), (k R s).1.2.2.1.trans (aux_sym_10314.aux_sym_4136 1 R)⟩⟩, 
    ⟨fun R s => (aux_sym_10453 q⁻¹).mono (aux_lem_15454 (AuxNs924.aux_lem_4805 (k R s).1.1)) (aux_sym_10314.aux_sym_4136 1 R)⟩⟩,
    .aux_decl_157 (aux_lem_739 φ) fun R s => ⟨_, aux_sym_10314.aux_sym_4136 2 R, (k R s).2.2.1.2.1⟩, .aux_decl_157 Y.aux_sym_9445 fun R s => ⟨_, aux_sym_10314.aux_sym_4136 7 R, (k R s).2.2.2⟩,
    fun u e c => .aux_decl_157 (aux_sym_6529.aux_sym_7990.ext s₀ c) fun R s => (AuxStruct4.aux_lem_20896 (aux_iff_lem_965.1 s.1).1 s₀ (aux_iff_lem_965.1 s.1).2.1 c ?_).imp fun _ h => ⟨h.1.trans (aux_sym_10314.aux_sym_4136 12 R), h.2⟩⟩
  rcases e with rfl | rfl
  exacts [(k R s).2.2.1.1, (k R s).2.2.1.2.2]
end aux_sym_4729.W.AuxNs2935
