module
public import Proofs.NumberField.NumberFieldPolyFinrank5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.AuxNs1028
open Polynomial

namespace AuxNs5344

theorem poly_prod_eq_lem_4 {L : Type} [Field L] (g : L[X]) (hm : g.Monic) (hs : g.Splits)
    (hn : g.roots.Nodup) :
    ∃ e : Fin g.natDegree → L, Function.Injective e ∧ g = ∏ j, (X - C (e j)) := by
  classical
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hn, hs.natDegree_eq_card_roots]
  let σ : Fin g.natDegree ≃ g.roots.toFinset := (finCongr hcard.symm).trans g.roots.toFinset.equivFin.symm
  refine ⟨fun j => (σ j : L), Subtype.val_injective.comp σ.injective, ?_⟩
  have aux_sym_8200 : ∏ j, (X - C ((σ j : L))) = ∏ a ∈ g.roots.toFinset, (X - C a) := by
    rw [← Finset.prod_coe_sort g.roots.toFinset]
    exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
  rw [aux_sym_8200, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
  exact hs.eq_prod_roots_of_monic hm

end AuxNs5344

theorem aux_lem_8048 : AuxNs5344 := by
  intro F _ _ f hm hs
  let L := SplittingField f
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have : NumberField L := ⟨⟩
  have aux_sym_5060 : (f.map (algebraMap F L)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap F L).injective f
  obtain ⟨e, he, aux_sym_8200⟩ := AuxNs5344.poly_prod_eq_lem_4 (f.map (algebraMap F L)) (hm.map _)
    (SplittingField.splits f) (nodup_roots (hs.map))
  exact ⟨L, inferInstance, inferInstance, inferInstance, e ∘ Fin.cast aux_sym_5060.symm,
    he.comp (Fin.cast_injective _), by
      refine aux_sym_8200.trans ?_
      exact (Fintype.prod_equiv (finCongr aux_sym_5060.symm) _ _ (fun _ => rfl)).symm⟩

end aux_sym_5167.AuxNs4620.Frame.AuxNs1028
