module
public import Proofs.MvPolynomial.MvpolyAlgHomList
public import Proofs.MvPolynomial.MvpolyRingHomFinset5
public import Proofs.Derivation.DerivationMvpolyMatrix73
public import Proofs.NumberField.NumberFieldPlaceMvpoly107
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace AuxNs3019.aux_sym_2892
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_28149 {G G' : ℕ → ℕ} (h : AuxNs156 1 G G') :
    ((numberFieldSumDef_15 G fun g d => G (g + d)) → auxDef_1089 G') ∧ (numberFieldPlaceMvpolyDef_14 G G → auxDef_8823 G') :=
  aux_lem_21283 aux_lem_6251 aux_lem_16161 aux_lem_11100 aux_lem_6853 G G' h

end AuxNs3019.aux_sym_2892
