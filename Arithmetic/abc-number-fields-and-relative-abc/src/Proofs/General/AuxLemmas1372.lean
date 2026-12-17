import Proofs.Measure.MeasureFilterContinuousExists
import Proofs.General.AuxLemmas1303
import Proofs.WittVector.WittNumberFieldPolyNeZero2
import Proofs.WittVector.WittIntermediateFieldNumberFieldEq
import Proofs.NumberField.NumberFieldPlacePolyMem3
import Proofs.NumberField.NumberFieldMatrixFinrankExists5
import Proofs.General.AuxLemmas1395
import Proofs.General.AuxLemmas1389
import Proofs.General.AuxLemmas1380
import Proofs.NumberField.NumberFieldPlaceFinrankLe91
import Proofs.NumberField.NumberFieldFinrankLog38
import Proofs.NumberField.NumberFieldFinrankLog19
import Proofs.NumberField.NumberFieldMvpolyFinrank130
import Proofs.General.AuxLeLemmas156
import Proofs.General.AuxLemmas1379
import Proofs.NumberField.NumberFieldMvpolySubmoduleMem5
import Proofs.General.AuxLemmas1398

namespace aux_sym_5167.aux_sym_10058.aux_sym_388
open aux_sym_4249

theorem aux_lem_9890 : AuxNs21.AuxNs1676 := fun F _ _ T s m J hyp one aux_sym_5952 =>
  AuxNs4887.aux_sym_388.aux_lem_1086 (aux_lem_16742 (G.aux_sym_1987.elim aux_nonempty_lem_94))
      AuxNs4887.aux_sym_388.aux_lem_18198
    AuxNs263.aux_lem_28236
    (aux_lem_9910 aux_lem_12615 aux_lem_23403) aux_sym_8425 aux_lem_21790
        (aux_lem_28008 AuxNs4129.aux_lem_17218)
    AuxNs4887.aux_sym_388.aux_sym_6199 AuxNs4887.aux_sym_388.aux_sym_7389 F T s m J hyp one
        (by rwa [AuxNs4887.aux_sym_388.numberFieldFinrankLogDef_71, add_comm])

theorem aux_lem_24952 : InequalityFixedDegreeInternal := fun t F _ _ x h₀ h₁ => by
  have := AuxNs21.aux_lem_7324 aux_lem_9890 t F x h₀ h₁
  rwa [AuxNs21.aux_sym_217, add_comm _ (numberFieldFinrankLogDef_102 F)] at this

theorem aux_lem_14970 : auxDef_3366 fun t => aux_sym_4157.aux_sym_8097 2 (2 ^ 16 * (t + 2)) :=
  AuxNs21.aux_lem_787 aux_lem_9890

theorem aux_lem_23331 : numberFieldFinrankLogDef_40 := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : aux_sym_4157.aux_sym_8097 2 (2 ^ 16 * (t + 2)) ≤ aux_sym_4157.aux_sym_8097 3 (2 ^ 13 * (t + 2)) :=
    E.AuxNs6786.aux_lem_28060 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ aux_sym_4157.aux_sym_8097 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (AuxNs21.aux_lem_7324 aux_lem_9890 t F x h₀ h₁).trans (add_le_add le_rfl
    (((AuxNs21.aux_sym_6226 _ F).2.1 _ _ C).trans ((AuxNs21.aux_sym_6226 _ F).2.2.2.1 _ _ e)))
  rwa [AuxNs21.aux_sym_217, add_comm _ (numberFieldFinrankLogDef_102 F)] at this

end aux_sym_5167.aux_sym_10058.aux_sym_388
