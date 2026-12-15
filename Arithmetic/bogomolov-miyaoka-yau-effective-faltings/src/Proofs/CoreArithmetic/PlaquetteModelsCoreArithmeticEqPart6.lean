module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2
variable {ι : Type} {l coreArithmeticDef_352 : ℕ}

lemma core_arithmetic_eq_lem_10978 (sh : Fin l → ι) (u : BitHypercube l → ι) :
    CoreArithmeticNs2252 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) fun x p => x (u (p + fun i => x (sh i))) := by
  have tensor_liouville_prop_lem_132 := core_arithmetic_eq_lem_21078 (ι := ι ⊕ BitHypercube l) (σ := l + 1) (J := BitHypercube l) (K1 := Fin l) (K2 := Unit)
    (by simp [pow_succ]; omega) (fun p i => (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (sh i))).map (p i + ·))
    (fun p _ => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr p)) fun p _ => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (u p))
  refine tensor_liouville_prop_lem_132.mono (by simp) fun x => core_arithmetic_eq_lem_7614 ?_
  simp only [funext_iff, forall_const]
  rfl

lemma core_arithmetic_eq_lem_24168 (h_step_hyp_15438 : Fin coreArithmeticDef_352 → ι) (c : Fin coreArithmeticDef_352 → F) :
    CoreArithmeticNs2252 (5 * coreArithmeticDef_352 + 1) fun x (_ : Unit) => propIndicator ((fun i => x (h_step_hyp_15438 i)) = c) := by
  have cmp := PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 coreArithmeticDef_352 (ι := ι ⊕ Unit) (a := fun x i => x (.inl (h_step_hyp_15438 i)) - c i) (b := fun _ => 0)
    (fun i => (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (h_step_hyp_15438 i))).map (· - c i)) (fun _ => LinearRecurrenceNs152.const _) (LinearRecurrenceNs152.const 1) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ()))
  refine tensor_liouville_eq_lem_960 cmp fun x => core_arithmetic_eq_lem_7614 ?_
  have zero : matrixDef_726 (0 : Fin coreArithmeticDef_352 → F) = 0 := by simp [inj_sum_eq_lem_4]
  have gate : matrixDef_726 (fun i => x (.inl (h_step_hyp_15438 i)) - c i) = matrixDef_726 (0 : Fin coreArithmeticDef_352 → F) ↔ (fun i => x (.inl (h_step_hyp_15438 i))) = c := by
    simp only [inj_eq_lem_192.eq_iff, funext_iff, Pi.zero_apply, sub_eq_zero]
  rw [gate, zero]
  simp [funext_iff, core_arithmetic_iff_lem_458, Unique.forall_iff]

end
end PlacedTensorLiouville.PlaquetteModels
