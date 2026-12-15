import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs258

theorem witt_eq_lem_224 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    wittWittDef_2 p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end WittSubspaceNs258

theorem witt_subspace_eq_lem_2164 : WittSubspaceNs258 := by
  intro p _ ι _ _ dep c K _ z
  unfold wittProdDef prodDef_148
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [wittDef_82, WittSubspaceNs258.witt_eq_lem_224, map_intCast]

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
