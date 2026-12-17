import Proofs.Computability.Computable79
import Proofs.MvPolynomial.MvpolyMatrixSubalgebraMem
import Proofs.Valuation.ValuationDerivationMvpolyMem5
import Proofs.NumberField.NumberFieldMvpolyFinrank108
import Proofs.General.AuxLemmas764
import Proofs.Submodule.SubmoduleIdealLocalRingIff
import Proofs.NumberField.NumberFieldMvpolyIdeal2

namespace aux_sym_5167.AuxNs228

open V.aux_sym_7037 aux_sym_7962 aux_sym_7962.Cone aux_sym_6953.AuxNs4886.AuxNs6232

theorem aux_lem_28707 : aux_sym_8606 const := by
  have eq : const = aux_sym_1727^[14] V.AuxNs1934.auxDef_12757 := by
    rw [const, V.AuxNs1934.auxDef_12757, ← Function.iterate_add_apply]
  rw [eq]
  exact AuxNs105.AuxNs2938.AuxNs3168.aux_sym_4663.1.aux_sym_9103 14

theorem aux_lem_5366 {G : ℕ → ℕ} (h₀ : aux_sym_8606 G) : auxDef_8291 :=
  have t := AuxNs2938.aux_lem_27563 (h₀.aux_sym_9103 3) fun _ h => aux_lem_22941 _ _ ⟨h₀, h⟩
  aux_lem_1832 (fun B => AuxNs5260.of_local_ring_lem_4 ℚ B) aux_lem_653
    (Cone.aux_sym_7389.divisors Cone.aux_sym_7389.present
      (AuxNs2938.aux_sym_7389.fld_1548 t.fld_847 t.fld_657 t.fld_2448)
      (AuxNs2938.aux_sym_7389.fld_1853 t.fld_657 t.dual t.ext))

theorem aux_lem_252 : auxDef_163 :=
  have aux_sym_2006 := aux_lem_23302 aux_lem_293 (aux_lem_20522 aux_lem_293) (aux_lem_19867 aux_lem_293)
  aux_lem_21334 aux_lem_293 (aux_lem_20418 aux_lem_293 (aux_lem_28794 aux_lem_293)) (aux_lem_32362 aux_lem_293) aux_lem_27780
    (aux_lem_20522 aux_lem_293) aux_sym_2006 (aux_lem_4381 aux_lem_293) (aux_lem_13369 aux_lem_293 aux_sym_2006) (aux_lem_5366 aux_lem_28707)

theorem aux_lem_33323 : computableDef_189 :=
  have lift : ∀ {G}, aux_sym_8606 G → Lift G (aux_sym_1727 G) := fun h => ⟨h, h.aux_sym_1554 (i := 1) (by norm_num)⟩
  ⟨aux_sym_1529 _ aux_decl_435.1, aux_lem_26090 aux_lem_252 (lift aux_lem_28707) aux_decl_435.2.1,
    aux_lem_13729 aux_lem_252 (lift aux_lem_28707) aux_decl_435.2.2⟩

end aux_sym_5167.AuxNs228
