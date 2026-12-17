import Proofs.WittVector.WittMvpolySubmodule7
import Proofs.WittVector.WittMvpolyPolyDefs4
import Proofs.WittVector.WittMvpolyRingHomEq24

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496 MvPolynomial

namespace AuxNs1193

private theorem witt_eq_of_ring_hom_prime_lem_2 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (wittDef_14 p i ξ) = wittDef_14 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittDef_14, wittDef_14, AuxNs4078.witt_coeff_eq_lem_30 hS,
    AuxNs4078.witt_coeff_eq_lem_30 hS', map_pow, WittVector.map_coeff]

private theorem eq_of_witt_prime_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : wittDef_14 p (a + e) ξ = wittDef_14 p (b + e) η) :
    wittDef_14 p a ξ = wittDef_14 p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [wittDef_14, ← Function.iterate_add_apply, add_comm e] using h

end AuxNs1193

open AuxNs1193 in
theorem aux_lem_23258 (h : primeDef_183) : AuxNs1193 := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [aux_sym_6144, map_prod, aux_sym_1882, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (aux_eq_zero_lem_915 K), e, eq_of_witt_lem_13 hc.zero β.2 _ (hB.nil β _), aux_sym_3628.map,
    ← witt_eq_of_ring_hom_prime_lem_2 _ (CharP.cast_eq_zero K p) (aux_eq_zero_lem_915 K)]
  congr 2
  refine eq_of_witt_prime_lem (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
