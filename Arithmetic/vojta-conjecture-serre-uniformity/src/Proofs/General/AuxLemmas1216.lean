import Proofs.Measure.MeasureFilterContinuousExists
import Proofs.General.AuxLemmas93
import Proofs.NumberField.NumberFieldPoly2
import Proofs.NumberField.NumberFieldPolyLinearMap2
import Proofs.NumberField.NumberFieldPoly
import Proofs.Matrix.MatrixZmodPrimeEq6
import Proofs.General.AuxLemmas27
import Proofs.General.AuxLemmas190
import Proofs.General.AuxLemmas91
import Proofs.NumberField.NumberFieldPlaceFinrankLe13
import Proofs.NumberField.NumberFieldFinrankLog38
import Proofs.NumberField.NumberFieldFinrankLog19
import Proofs.NumberField.NumberFieldComputable4
import Proofs.General.AuxLemmas64
import Proofs.General.AuxLemmas585
import Proofs.General.AuxLemmas325

namespace aux_sym_5167.aux_sym_10058.aux_sym_388
open aux_sym_4249 AuxNs477

theorem aux_decl_722 : AuxNs21.AuxNs1676 := fun F _ _ T s m J hyp one aux_sym_5952 =>
  AuxNs4887.aux_sym_388.aux_lem_1086 (aux_lem_16742 (G.aux_sym_1987.elim aux_nonempty_lem_94)) AuxNs4887.aux_sym_388.aux_lem_18198
    AuxNs263.aux_lem_28236
    (aux_lem_9910 aux_lem_12615 aux_lem_23403) aux_sym_8425 aux_lem_21790 (aux_lem_28008 AuxNs4129.aux_lem_17218)
    AuxNs4887.aux_sym_388.aux_sym_6199 AuxNs4887.aux_sym_388.aux_sym_7389 F T s m J hyp one (by rwa [AuxNs4887.aux_sym_388.numberFieldFinrankLogDef_71, add_comm])

theorem aux_lem_24952 : InequalityFixedDegreeInternal := fun t F _ _ x h₀ h₁ => by
  have := AuxNs21.aux_lem_7324 aux_decl_722 t F x h₀ h₁
  rwa [AuxNs21.aux_sym_217, add_comm _ (numberFieldFinrankLogDef_102 F)] at this

theorem aux_lem_14970 : auxDef_3366 fun t => aux_sym_4157.aux_sym_8097 2 (2 ^ 16 * (t + 2)) := AuxNs21.aux_lem_787 aux_decl_722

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
  have := (AuxNs21.aux_lem_7324 aux_decl_722 t F x h₀ h₁).trans (add_le_add le_rfl
    (((AuxNs21.aux_sym_6226 _ F).2.1 _ _ C).trans ((AuxNs21.aux_sym_6226 _ F).2.2.2.1 _ _ e)))
  rwa [AuxNs21.aux_sym_217, add_comm _ (numberFieldFinrankLogDef_102 F)] at this

theorem aux_lem_1383 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    AuxNs21.numberFieldMvpolyAlgHomDef_2 q (1 / (t + 1)) (AuxNs21.auxDef_5922 (AuxNs21.aux_sym_10907 q t)) (AuxNs21.auxDef_795 q t) :=
  AuxNs21.aux_lem_4373 aux_decl_722 hq t

theorem aux_lem_814 : auxDef_14062 auxDef_14278 := aux_lem_12752 aux_decl_722

theorem aux_lem_10509 : auxDef_6710 auxDef_13629 := aux_lem_19704 aux_decl_722

theorem aux_lem_16821 : numberFieldMvpolyRingHomDef_20 auxDef_14036 := aux_lem_30036 aux_decl_722

theorem aux_lem_12533 : aux_sym_5681.AuxNs3439.AuxNs6293 fun g => ack 12 (g + 5) := aux_lem_4965 aux_decl_722

theorem aux_lem_6298 : logDef_151 := aux_lem_24857 aux_decl_722

end aux_sym_5167.aux_sym_10058.aux_sym_388
