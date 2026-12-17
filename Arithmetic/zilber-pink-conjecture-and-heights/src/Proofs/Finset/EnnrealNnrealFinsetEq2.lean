import Proofs.General.EnnrealNnreal2
import Proofs.Measure.MeasureIntegrableMatrixDefs2
import Proofs.General.LogEnnrealNnreal5

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

theorem aux_eq_lem_8786 {T : aux_sym_223} {Γ : Type} [Group Γ] (a : T.AuxStruct247 Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.aux_sym_3054 φ (a.app g S) = a.app g (T.aux_sym_3054 φ S) := by
  unfold aux_sym_223.aux_sym_3054
  rw [a.sup g _ hS _ (T.aux_sym_7336 _ _ aux_sym_223.aux_mem_lem_2553), a.aux_eq_lem_2090]

theorem aux_eq_lem_14991 (A : aux_sym_279) (ℓ : Nat.Primes) (g : aux_sym_4202 aux_sym_247) (φ : ℝ) (U U' : A.M.Sub Unit) :
    AuxNs6456.auxDef_12955 ℓ φ (aux_decl_657 A g U) (aux_decl_657 A g U') = AuxNs6456.auxDef_12955 ℓ φ U U' := by
  have hU : A.aux_sym_2528 ℓ U ∈ (A.pl ℓ).T.C Unit := (A.fld_288 ℓ U).1.1
  have hU' : A.aux_sym_2528 ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.fld_288 ℓ U').1.1
  have hW : (A.pl ℓ).T.aux_sym_3054 φ (A.aux_sym_2528 ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold aux_sym_223.aux_sym_3054
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.aux_sym_7336 _ _ aux_sym_223.aux_mem_lem_2553)
  unfold AuxNs6456.auxDef_12955 aux_decl_657
  rw [← A.fld_1185 ℓ g Unit U, ← A.fld_1185 ℓ g Unit U', aux_eq_lem_8786 (A.aux_sym_2198 ℓ) g φ hU',
    (A.aux_sym_2198 ℓ).rel g _ hU _ hW]

theorem aux_lem_7398 : aux_sym_7725 := by
  intro A g m φ U U'
  unfold AuxNs1675.logSumDef_29
  exact Finset.sum_congr rfl fun ℓ _ => by rw [aux_eq_lem_14991]

end aux_sym_5167.E.AuxNs124
