import Proofs.PowerSeries.PowerSeriesMatrixIdeal

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix
def idealCoprimeDef : Prop := primeDef_117 fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : aux_sym_3628 e) b x h k x' h' k' Y,
  P.a ∈ aux_sym_8795 D p 3 → aux_decl_752 a P x h k → aux_sym_7106 P P' → aux_sym_2504 P' h' b → idealRingHomDef_20 a (Ideal.span {(p : e.W)}) x x' Y → auxDef_3608 e.H ⊤ k' →
  AuxNs6441 e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ aux_sym_8795 D p 3 ∧ normDef_41 (3 * M ^ 2) P.a Q.a ∧ aux_decl_752 a Q x' h' k'

end aux_sym_6671.aux_sym_4504
