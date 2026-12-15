import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero
import Proofs.WittSubspace.WittSubspaceNs586WittSubspaceNs122Part2
import Proofs.WittSubspace.WittSubspaceFrobeniusNsFrobeniusWittCoeffEqPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586 MvPolynomial

namespace WittSubspaceNs174

private theorem witt_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (wittWittDef_2 p i ξ) = wittWittDef_2 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittWittDef_2, wittWittDef_2, WittSubspaceFrobeniusNs.witt_prop_lem_42 hS,
    WittSubspaceFrobeniusNs.witt_prop_lem_42 hS', map_pow, WittVector.map_coeff]

private theorem witt_subspace_eq_of_witt_prime_lem_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : wittWittDef_2 p (a + e) ξ = wittWittDef_2 p (b + e) η) :
    wittWittDef_2 p a ξ = wittWittDef_2 p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [wittWittDef_2, ← Function.iterate_add_apply, add_comm e] using h

end WittSubspaceNs174

open WittSubspaceNs174 in
theorem witt_subspace_lt_lem_132 (h : IsPrimeEqZeroPred18) : WittSubspaceNs174 := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [matrix_linear_eventually_lem_106, map_prod, absDef_100, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (prime_eq_zero_lem_26 K), e, witt_subspace_eq_of_witt_lem_34 hc.zero β.2 _ (hB.nil β _), ArtinGaloisNs1088.map,
    ← witt_eq_of_prime_lem_14 _ (CharP.cast_eq_zero K p) (prime_eq_zero_lem_26 K)]
  congr 2
  refine witt_subspace_eq_of_witt_prime_lem_2 (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
