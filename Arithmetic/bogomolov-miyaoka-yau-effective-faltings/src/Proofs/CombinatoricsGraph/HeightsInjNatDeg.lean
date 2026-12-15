module
public import Proofs.AbelianHeights.HeightsProdStruct4

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
open Polynomial

namespace CombinatoricsGraphNs840

theorem inj_nat_deg_prod_eq_lem {L : Type} [Field L] (g : L[X]) (hm : g.Monic) (hs : g.Splits)
    (hn : g.roots.Nodup) :
    ∃ e : Fin g.natDegree → L, Function.Injective e ∧ g = ∏ j, (X - C (e j)) := by
  classical
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hn, hs.natDegree_eq_card_roots]
  let σ : Fin g.natDegree ≃ g.roots.toFinset := (finCongr hcard.symm).trans g.roots.toFinset.equivFin.symm
  refine ⟨fun j => (σ j : L), Subtype.val_injective.comp σ.injective, ?_⟩
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, (X - C ((σ j : L))) = ∏ a ∈ g.roots.toFinset, (X - C a) := by
    rw [← Finset.prod_coe_sort g.roots.toFinset]
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [mvpoly_poly_tot_deg_le_lem_206, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
  exact hs.eq_prod_roots_of_monic hm

end CombinatoricsGraphNs840

theorem combinatorics_graph_eq_lem_1414 : CombinatoricsGraphNs840 := by
  intro F _ _ f hm hs
  let L := SplittingField f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have : NumberField L := ⟨⟩
  have mvpoly_poly_coeff_eq_lem_106 : (f.map (algebraMap F L)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap F L).injective f
  obtain ⟨e, he, mvpoly_poly_tot_deg_le_lem_206⟩ := CombinatoricsGraphNs840.inj_nat_deg_prod_eq_lem (f.map (algebraMap F L)) (hm.map _)
    (SplittingField.splits f) (nodup_roots (hs.map))
  exact ⟨L, inferInstance, inferInstance, inferInstance, e ∘ Fin.cast mvpoly_poly_coeff_eq_lem_106.symm,
    he.comp (Fin.cast_injective _), by
      refine mvpoly_poly_tot_deg_le_lem_206.trans ?_
      exact (Fintype.prod_equiv (finCongr mvpoly_poly_coeff_eq_lem_106.symm) _ _ (fun _ => rfl)).symm⟩

end Arithmetic2.AbelianHeightsRootsNs.Frame.Heights
