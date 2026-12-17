import Proofs.WittVector.WittMvpolySubmodule7

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs1664

theorem witt_eq_lem_34 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    wittDef_14 p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end AuxNs1664

theorem aux_lem_20154 : AuxNs1664 := by
  intro p _ ι _ _ dep c K _ z
  unfold auxDef_253 prodDef_70
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [wittDef_21, AuxNs1664.witt_eq_lem_34, map_intCast]

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
