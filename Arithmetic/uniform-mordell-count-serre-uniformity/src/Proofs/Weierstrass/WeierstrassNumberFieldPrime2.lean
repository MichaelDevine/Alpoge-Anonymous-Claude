import Proofs.General.AuxLemmas1037
import Proofs.General.AuxLemmas1260
import Proofs.General.AuxLemmas342

namespace aux_sym_5167.AuxNs404.AuxNs2272

open aux_sym_4157 AuxNs3019 AuxNs3019.AuxNs4284 AuxNs3019.AuxNs6114

theorem aux_lem_30965 : weierstrassComplexDef_6 := aux_lem_29161 aux_sym_6140

theorem aux_lem_19793 : weierstrassNumberFieldZmodDef :=
  have hn := aux_lem_6794 aux_sym_6140
  aux_lem_887 aux_lem_33330
    (aux_lem_24543 aux_lem_17281) aux_lem_32284
    (aux_lem_16819
      (aux_lem_8649 aux_lem_12242
        (aux_lem_16008 aux_lem_30965 hn aux_lem_24228)
        aux_lem_19896 aux_lem_31418)
      (aux_lem_8585 aux_lem_12242 aux_lem_30965 hn aux_lem_23870))

theorem aux_decl_836 (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hp : p.Prime) (h3 : 3 ≤ p) (h : ¬ weierstrassMatrixZmodDef_4 W p) :
    finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + 80 := by
  simpa [auxDef_6670] using aux_lem_1626 F W p hΔ hp h3 h

def auxDef_5791 (d n : ℕ) : ℕ := 2 ^ 2 ^ (2500 * 2 ^ d * (n + 2))

theorem aux_lem_6027 (d n : ℕ) : aux_sym_6738 d (1 / (n + 1)) (auxDef_5791 d n) := aux_sym_5167.aux_lem_8185 d n

theorem aux_lem_19425 (d : ℕ) : aux_sym_6738 d (1 / 100) (auxDef_5791 d 99) := by
  have h := aux_lem_6027 d 99
  norm_num at h ⊢
  exact h

def bound (d D : ℕ) : ℕ := auxDef_4101 (10 ^ 700) 120 d (auxDef_5791 d 99) D

theorem aux_lem_5312 (hS : auxDef_4679) (hI : weierstrassNumberFieldFinrankDef_19) (hF : weierstrassNumberFieldPrimeDef_18)
    (hE : auxDef_7105) : weierstrassNumberFieldFinrankDef_56 bound ∧ weierstrassPrimeDef_52 (bound 1 1) :=
  aux_lem_4328 hS hI hF hE _ aux_lem_19425

end aux_sym_5167.AuxNs404.AuxNs2272
