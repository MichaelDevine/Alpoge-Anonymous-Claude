module
public import Proofs.General.AuxDefs20
public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEq
public import Proofs.Valuation.ValuationAlgHomSubfield

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open IntermediateField

public theorem aux_lem_1660 : auxDef_13377 := by
  classical
  intro K _ F _ _ s v
  refine ⟨aux_lem_26304, fun g ⟨T, h⟩ => ?_⟩
  obtain ⟨y, hy⟩ := h.etale
  let E := adjoin aux_sym_7787 (Set.range T)
  let t : Fin g → E := fun i => ⟨T i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have top : adjoin aux_sym_7787 (Set.range t) = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have ev (P : MvPolynomial (Fin g) aux_sym_7787) : algebraMap E F (MvPolynomial.aeval t P) = MvPolynomial.aeval T P :=
    (MvPolynomial.aeval_algebraMap_apply F t P).symm
  obtain ⟨pl, fr⟩ := K.aux_sym_589 aux_sym_7787 E g t s s.v (v.comap (algebraMap E F)) (K.aux_sym_2341 s).1 top fun P => by
    rw [← h.aux_sym_3533 P, Valuation.comap_apply, ev]
  refine ⟨insert y (Finset.univ.image T), fun x hx => ?_, fun x _ hx => ?_⟩
  · obtain rfl | hx := Finset.mem_insert.1 hx
    · exact AuxNs5058.le_of_valuation_poly_lem_9 v (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h.frame.mem i
  obtain ⟨a, b, hab, hb, e⟩ := (K.aux_sym_933 E F s v y pl hy).2 x hx
  refine AuxNs5058.eq_of_valuation_poly_lem_4 v _ (fun z hz => ?_) (Subring.subset_closure (.inl (by simp)))
    (fun i => (hab i).1) (fun i => (hab i).2) hb e
  have mem : ∀ P : MvPolynomial (Fin g) aux_sym_7787, (∀ d, s.v (P.coeff d) ≤ 1) → MvPolynomial.aeval T P ∈ Subring.closure
      ((insert y (Finset.univ.image T) : Finset F) ∪ algebraMap aux_sym_7787 F '' {c | s.v c ≤ 1}) := fun P hP => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (Subring.subset_closure (.inr ⟨_, hP d, rfl⟩))
      (prod_mem fun i _ => pow_mem (Subring.subset_closure (.inl (by simp))) _)
  obtain ⟨P, Q, c, u, e'⟩ := fr z hz
  exact ⟨_, mem P fun d => (c d).1, _, mem Q fun d => (c d).2, ev Q ▸ u, by rw [← ev, ← ev, ← map_mul, e']⟩

end aux_sym_5167.aux_sym_6953.AuxNs4104
