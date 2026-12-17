module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3494

private theorem sum_eq_of_derivation_lem_32 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (t : Finset ι) (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem derivation_alg_hom_eq_lem_4 {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K]
    [Algebra C K] [IsScalarTower E C K] [CharZero E] {m : ℕ} {y : Fin m → C} (hy : IsTranscendenceBasis E y)
    (D : Derivation E K K) :
    ∃ (Dc : Fin m → Derivation E C C) (AuxStruct54 : Fin m → Derivation E K K) (v : Derivation C K K),
      (∀ i f, AuxStruct54 i (algebraMap C K f) = algebraMap C K (Dc i f)) ∧
        ∀ x, D x = ∑ i, D (algebraMap C K (y i)) * AuxStruct54 i x + v x := by
  classical
  choose Dc h_step_3241 using fun i : Fin m => IntermediateFieldDerivationNs38.derivation_eq_lem (K := C) hy.1
    fun j => if i = j then (1 : C) else 0
  choose AuxStruct54 h_step_21322 using fun i => IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := K) (Dc i)
  set aux_sym_1531 : Derivation E K K := D - ∑ i, D (algebraMap C K (y i)) • AuxStruct54 i with hD0
  have h_step_38933 : ∀ j, aux_sym_1531.compAlgebraMap C (y j) = 0 := by
    intro j
    simp [hD0, Derivation.compAlgebraMap_apply, sum_eq_of_derivation_lem_32, h_step_21322, h_step_3241]
  have h_step_15922 : ∀ f, aux_sym_1531 (algebraMap C K f) = 0 := fun f => by
    have := IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 (aux_sym_1531.compAlgebraMap C) (S := Set.range y)
      (by rintro _ ⟨j, rfl⟩; exact h_step_38933 j) (hy.isAlgebraic_field.isAlgebraic f)
    simpa [Derivation.compAlgebraMap_apply] using this
  obtain ⟨v, aux_sym_6589⟩ := IntermediateFieldDerivationNs38.aux_lem_5192 aux_sym_1531 h_step_15922
  refine ⟨Dc, AuxStruct54, v, h_step_21322, fun x => ?_⟩
  rw [aux_sym_6589, hD0]
  simp [Derivation.coe_sub, sum_eq_of_derivation_lem_32, smul_eq_mul]

end AuxNs3019.AuxNs3294.AuxNs3494
