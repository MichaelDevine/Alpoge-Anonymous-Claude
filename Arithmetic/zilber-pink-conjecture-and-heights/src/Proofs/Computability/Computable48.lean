import Proofs.General.AuxLemmas109
import Proofs.WittVector.WittMvpolyMatrix2
import Proofs.MvPolynomial.MvpolyAlgHomEq
import Proofs.MvPolynomial.MvpolyPrimeFinset4
import Proofs.MvPolynomial.MvpolySubmodulePrime
import Proofs.WittVector.WittMvpolySubmoduleMem6
import Proofs.WittVector.WittMvpolySubmodule14
import Proofs.MvPolynomial.MvpolySubmoduleLe
import Proofs.General.AuxLeLemmas42
import Proofs.Computability.ComputableEq
import Proofs.MvPolynomial.MvpolyEnnrealNnreal
import Proofs.WittVector.WittMvpolyMatrix24
import Proofs.General.AuxLemmas567

namespace aux_sym_5167.AuxNs477.AuxNs306

theorem aux_lem_22732 (m N : ℕ) (hN : 2 * m + 3 ≤ N) : mvpolyPrimeDef_10 m N ((N + 1) ^ (4 * m + 2)) := by
  have le : aux_sym_9444.aux_decl_936 2 m N ≤ (N + 1) ^ (4 * m + 2) :=
    calc _ ≤ (N + 1) * (N + 1) * (N + 1) ^ (2 * m) * (N + 1) ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
      _ = _ := by ring
  intro p _ hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨h, δ, a, b, c, e⟩ := aux_sym_9444.elim p K 2 m N Q γ (by omega) (le.trans_lt hp) h₀ h₁ h₂
  exact ⟨h, δ, a, b, c.trans le, e⟩

theorem aux_lem_19435 (q : ℕ) : auxDef_4770 q (auxDef_10092 q) (auxDef_9730 q) (auxDef_9187 q) :=
  aux_lem_5523 (aux_lem_32648 (aux_lem_15730 aux_lem_19734) aux_lem_33121) (aux_lem_4000 aux_lem_32269 aux_lem_22338)
    (fun q l => aux_sym_5167.E.AuxNs306.aux_sym_8188.aux_lem_5853 2 q _ _ l
      (aux_sym_5167.E.AuxNs306.aux_sym_8188.aux_decl_530 2 (q + 1) (auxDef_716 q) (auxDef_7654 q) (aux_lem_17149 q).1 (aux_lem_17149 q).2 l))
    aux_lem_22732 q

theorem computable_lem_370 (q : ℕ) : Computable (auxDef_9730 q) := (aux_lem_9320 q).1

theorem computable_lem_857 (q : ℕ) : Computable (auxDef_9187 q) := (aux_lem_9320 q).2

theorem computable_lem_707 :
    Computable (auxDef_9730 3) ∧ Computable (auxDef_9187 3) ∧ auxDef_4770 3 (auxDef_10092 3) (auxDef_9730 3) (auxDef_9187 3) :=
  ⟨computable_lem_370 3, computable_lem_857 3, aux_lem_19435 3⟩

end aux_sym_5167.AuxNs477.AuxNs306
