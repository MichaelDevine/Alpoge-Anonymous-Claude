import Proofs.NumberField.NumberFieldMvpolyPoly119
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Analysis.Complex.Polynomial.Basic

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609

open Polynomial

theorem aux_sym_1280 : AuxNs609.numberFieldPolyRingHomDef_4 := by
  classical
  intro x d hx hd
  set P := minpoly ℚ x with h_step_45036
  let F := P.SplittingField
  have hP : P.Monic := minpoly.monic hx
  have hsep : P.Separable := (minpoly.irreducible hx).separable
  let Q := P.map (algebraMap ℚ F)
  have hsplit : Splits Q := SplittingField.splits P
  have h_step_35044 : Q.roots.Nodup := nodup_roots hsep.map
  have hcard : Multiset.card Q.roots = Q.natDegree := hsplit.natDegree_eq_card_roots.symm
  have h_step_17269 : Q.natDegree = d := by rw [natDegree_map, hd]
  have aux_sym_8200 : (Q.roots.map fun r => X - C r).prod = Q :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP.map _) hcard
  let S := Q.roots.toFinset
  have hS : Fintype.card S = d := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup h_step_35044, hcard, h_step_17269]
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq hS).symm
  have : NumberField F := ⟨⟩
  refine ⟨F, inferInstance, inferInstance, (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom,
      fun a => (e a : F),
    Subtype.val_injective.comp e.injective, ?_⟩
  change Q = _
  rw [Equiv.prod_comp e (fun r : S => X - C (r : F)), Finset.prod_coe_sort S (fun r => X - C r),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, h_step_35044.dedup, aux_sym_8200]

end aux_sym_4781.aux_sym_2335.AuxNs609
