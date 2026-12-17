import Proofs.NumberField.NumberFieldMvpolyPoly139

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000
variable (F : ℕ → ℕ)
def auxDef_663 : Prop := auxDef_2177 fun T m R => ∀ (ξ x : T.X) (g h : T.R), AuxStruct27 ξ → h ∈ T.aux_sym_35 m.Γ → T.ev x h ≠ 0 →
  aux_sym_9152 ℂ R (aux_sym_6799 m ξ) (T.ev ξ g / T.ev ξ h) → aux_sym_9152 ℂ (F R) (aux_sym_6799 m x) (T.ev x g / T.ev x h)
def auxDef_11301 : Prop := auxDef_2177 fun T m R => ∀ x I τ f b, aux_sym_2741 m R x → T.ev x (m.z (I 0) * m.J I) ≠ 0 → aux_sym_3296 m x I τ → AuxNs367 m R f →
  aux_sym_1701 (F R) (MvPowerSeries.coeff (.single b 1) (τ f))
def AuxNs4880 : Prop := ∀ (T : aux_sym_6157) (m : T.aux_sym_6412) R (E : Finset T.R), (∀ f ∈ E, AuxNs367 m R f) →
  ∃ A, aux_sym_3000.AuxNs34 m A ∧ (∀ f ∈ E, f ∈ T.aux_sym_35 A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card

end aux_sym_4729.M
