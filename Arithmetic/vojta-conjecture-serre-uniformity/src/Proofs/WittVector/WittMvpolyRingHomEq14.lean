import Proofs.WittVector.WittMvpolySubmodule7

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944 MvPolynomial

private theorem witt_eq_of_ring_hom_prime_lem_2 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (wittDef_14 p i ξ) = wittDef_14 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittDef_14, wittDef_14, witt_coeff_eq_lem_16, witt_coeff_eq_lem_16, map_pow,
    WittVector.map_coeff]

theorem aux_lem_5441 (h : primeDef_183) : algHomPrimeFinsetDef := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← finset_prod_eq_lem_13 (fun l i => wittFinsetCoeffDef_4 c (dep l) (wittDef_14 p i (aux_sym_3628.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, eq_of_witt_lem_19 hc]) hM, auxDef_253, map_prod]
  refine Finset.prod_congr rfl fun β _ => (witt_eq_of_ring_hom_lem_11 c _ (gen dep K ν : AuxStruct4 K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : AuxStruct4 K dep →+* A).comp (C : K →+* AuxStruct4 K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : AuxStruct4 K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, witt_eq_of_ring_hom_prime_lem_2, RingHom.coe_coe, aux_eq_lem_12299]
  rfl

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
