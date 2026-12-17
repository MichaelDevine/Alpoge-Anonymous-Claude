import Proofs.General.Log5
import Proofs.MvPolynomial.MvpolyZmodPrime

noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249

def auxDef_12203 : Prop := ∀ n m : ℕ, n ≤ m → AuxNs5377 2000 n ≤ aux_decl_982 m

def auxDef_11760 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A), d.aux_decl_646 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (aux_decl_982 m : ℝ) ≤ J →
    ∃ W : AuxNs1686 d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = aux_sym_2422 2000 n ∧ W.C = aux_sym_4221 2000 n ∧ W ∈ {W : AuxNs1686 d n | aux_sym_8380 ≤ W.t}

theorem aux_lem_10094 (hW : auxDef_414) (hF : auxDef_12203) : auxDef_11760 := by
  intro A d hd n m J hnm aux_sym_5952
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) aux_sym_5952

end aux_sym_5167.E
