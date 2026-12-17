module
public import Proofs.General.AuxLemmas259
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq4

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual.AuxNs912
open NumberField

def ringHomAlgHomDef_13 : Prop := ∀ (L K F : Type) [Field L] [Field K] [Algebra L K] [Field F] [Algebra aux_sym_7787 F]
  (a : L →+* aux_sym_7787) (ψ : K →+* F), AuxNs3603 a ψ → ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)

def intermediateFieldDef_56 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (m : AuxNs1953 L K g),
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K

end aux_sym_5167.aux_sym_6953.Dual.AuxNs912
