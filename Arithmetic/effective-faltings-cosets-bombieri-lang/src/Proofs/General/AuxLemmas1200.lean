module
public import Proofs.NumberField.NumberFieldMvpolyMatrix53
public import Proofs.MvPolynomial.MvpolyPolyAlgHom39

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

theorem aux_lem_21562 : auxDef_9963 := fun F _ δ f =>
  aux_lem_20294 F (f.form 0) (f.form 1) δ δ (f.homogeneous 0) (f.homogeneous 1)
    fun x h₀ h₁ => f.coprime x fun e => by fin_cases e <;> assumption

end aux_sym_5167.AuxNs1607
