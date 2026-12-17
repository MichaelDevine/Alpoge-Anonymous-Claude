import Proofs.Matrix.MatrixRingHomComplex14

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open aux_sym_6671 AuxNs1671 AuxNs1671.AuxNs6218
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_8218 : Prop := aux_sym_7508 S 6 fun _ M a _ R => ∀ (l : a.B.L a.r) V (T : Finset (a.B.P a.r)),
  aux_sym_3620.AuxNs6792 (a.B.X a.r) (aux_sym_2838 (aux_sym_2832.co M) ((S.C a.B.D).θ M)) Set.univ R V →
  (∀ p ∈ T, AuxNs893.auxDef_5027 p.1 ∧ aux_sym_4729.aux_sym_6687 a.B.D R p.2 ∧ aux_sym_7570 l p ∧ p ∈ V) → F R < T.card →
    ∃ x : ℂ → a.B.P a.r, AuxNs4853 x ∧ x 0 ∈ T ∧ ∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ V ∧ aux_sym_7570 l (x t)
def auxDef_9317 : Prop := ∀ g r (B : AuxNs6218 g) R, g ≤ R → aux_sym_8460 B R → ∀ x : B.P r, AuxNs893.auxDef_5027 x.1 → aux_sym_4729.aux_sym_6687 B.D R x.2 → aux_sym_4729.aux_sym_6687 B.E (aux_sym_3620.E 9 R) (B.aux_decl_311 x)
def auxDef_7586 : Prop := aux_sym_10509 auxDef_8218 auxDef_6716
end AuxNs5875
