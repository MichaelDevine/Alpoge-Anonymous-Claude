import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148 MvPolynomial

private theorem witt_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (wittWittDef_2 p i ξ) = wittWittDef_2 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittWittDef_2, wittWittDef_2, witt_prop_lem_20, witt_prop_lem_20, map_pow,
    WittVector.map_coeff]

theorem abs_eq_lem_288 (h : IsPrimeEqZeroPred18) : IsPrimeProdEqZeroPred := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← prod_mem_lem_230 (fun l i => coeffSumProdDef c (dep l) (wittWittDef_2 p i (ArtinGaloisNs1088.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, witt_subspace_lt_of_witt_lem hc]) hM, wittProdDef, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_eq_lem_118 c _ (gen dep K ν : CoreArithmeticNs16 K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : CoreArithmeticNs16 K dep →+* A).comp (C : K →+* CoreArithmeticNs16 K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : CoreArithmeticNs16 K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, witt_eq_of_prime_lem_14, RingHom.coe_coe, witt_subspace_mem_lem_484]
  rfl

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
