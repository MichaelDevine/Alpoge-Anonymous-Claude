import Proofs.General.AuxLemmas1674
import Proofs.MvPolynomial.MvpolySubgroupComplex5
import Proofs.General.AuxLemmas1590
import Proofs.Finset.SubgroupFinset4

set_option autoImplicit false
namespace AuxNs6871
open aux_sym_4729 aux_sym_4729.J AuxNs3604
theorem aux_sym_6661 (h : AuxNs3007.AuxNs4553) : AuxNs1028 :=
  have o := aux_sym_6542 h
  Q.H.aux_sym_6661 (aux_lem_24715 o) (aux_lem_28796 o) (aux_lem_16239 o) (aux_lem_24004 o) (aux_sym_1793 o) (aux_lem_18369 o) (aux_lem_106 h)
theorem aux_lem_11 (h : AuxNs3007.AuxNs4553) : AuxNs896 :=
  have o := aux_sym_6542 h
  aux_sym_226 h fun F k => AuxNs6148.aux_lem_27750 o (AuxNs6148.AuxNs2754.aux_sym_5190 (aux_lem_24715 o) (aux_lem_24004 o) (aux_lem_28796 o) (aux_sym_1793 o) (AuxNs6148.aux_sym_10648 o)) F (k 0 (by decide)).1.aux_sym_8744.1
    (aux_sym_5959 F ▸ (k 3 (by decide)).2.1) (aux_sym_6145 F ▸ (k 4 (by decide)).2.1) (aux_sym_6145 F ▸ (k 4 (by decide)).1)
end AuxNs6871
