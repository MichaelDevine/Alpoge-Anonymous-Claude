import Proofs.Matrix.MatrixDetSubmodule37

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_6529
open W (auxDef_194 aux_sym_8415 aux_sym_816 AuxNs79 Int)
def complexDef_533 : Prop := ∀ (D D' : AuxStruct54) p (N X : ℕ), auxDef_194 D → auxDef_194 D' → aux_sym_8415 D' D p N X → ∃ j : aux_sym_3583 D'.n ℝ → ℂ, D'.aux_sym_8435 j ∧
  (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ D'.aux_sym_5807 M', ∃ γ ∈ D.aux_sym_5807 M, aux_sym_10278.aux_sym_3395 γ * p = p * aux_sym_10278.aux_sym_3395 γ') → D.AuxStruct153 M w f →
    D'.AuxStruct153 M' (D.n / D'.n * w) fun y => j y ^ w * f (aux_sym_816 p y)) ∧ ∀ M w r (z : aux_sym_3583 D.n ℝ → Fin r → ℂ) Δ M' k f, AuxNs79 D M w z Δ →
      0 < M' → D'.AuxStruct153 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (aux_sym_816 p y)
end aux_sym_6671.aux_sym_6529
