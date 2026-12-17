import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq25
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq33
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyMem4

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : AuxNs353 F K g)

theorem AuxNs353.aux_iff_lem_56 (f : K) :
    IsIntegral (Algebra.adjoin D.O {D.φ.1}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {D.φ.1}) f := by
  have le : Algebra.adjoin D.O {D.φ.1} ≤ (Algebra.adjoin F {D.φ.1}).restrictScalars D.O :=
    Algebra.adjoin_le Algebra.subset_adjoin
  refine ⟨fun h => ⟨D.aux_sym_10156 h, h.map_of_comp_eq
    ((Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict (Algebra.adjoin F {D.φ.1}) fun x => le x.2)
    (RingHom.id K) (RingHom.ext fun _ => rfl)⟩, fun ⟨hV, h⟩ => ?_⟩
  have := D.aux_lem_19810.2
  obtain ⟨p, hp, -, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (Algebra.adjoin D.O {D.φ.1}) K) (p := (minpoly F⟮D.φ.1⟯ f).map (algebraMap _ K))
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, D.aux_mem_lem_14
      (coeff_mem_lem_47 D.aux_lem_19810.1 h i) (D.coeff_mem_lem_35 hV i)⟩,
        by rw [Polynomial.coeff_map]; rfl⟩)
    ((minpoly.monic (Algebra.IsIntegral.isIntegral f)).map _)
  exact ⟨p, hm, by rw [← Polynomial.eval_map, hp, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩

theorem AuxNs353.aux_lem_21185 :
    Module.Finite (Algebra.adjoin D.O {D.φ.1}) (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) :=
  have := D.aux_lem_19810.2
  have := aux_lem_28791 fun a => (D.mem a).1
  have := aux_lem_18808 fun a => (D.mem a).1
  of_subring_lem_3 D.aux_lem_19810.1 D.O

theorem AuxNs2113 : AuxNs315 := by
  intro F K _ _ _ _ g D
  obtain ⟨τ, hτ, -⟩ := D.aux_lem_9818
  refine ⟨of_ring_hom_lem_110 (fun a => (D.mem a).1) τ hτ, D.aux_iff_lem_664, D.aux_lem_455, ?_⟩
  rintro ψ (rfl | rfl)
  exacts [⟨D.aux_lem_21185, D.aux_iff_lem_56⟩, ⟨D.swap.aux_lem_21185, D.swap.aux_iff_lem_56⟩]

end aux_sym_5167.aux_sym_7962.Field
