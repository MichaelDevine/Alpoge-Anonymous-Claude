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
    CoreArithmeticNs2252 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2)
      fun x p => x (u (p + fun i => x (sh i))) := by
  unfold CoreArithmeticNs2252
  refine (core_arithmetic_eq_lem_21078 (ι := ι ⊕ BitHypercube l) (J := BitHypercube l) (K1 := Fin l) (K2 := Unit) (σ := l + 1)
    (a := fun x j k => j k + x (.inl (sh k))) (o := fun x j _ => x (.inr j))
    (g := fun x v _ => x (.inl (u v))) (by simp [pow_succ, mul_two])
    (fun j k => (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (j k + ·)) (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)).mono
    (by simp) fun x => core_arithmetic_eq_lem_7614 ?_
  (simp only [funext_iff, forall_const]) <;> exact Iff.rfl

lemma core_arithmetic_eq_lem_24168 (h_step_hyp_15438 : Fin coreArithmeticDef_352 → ι) (c : Fin coreArithmeticDef_352 → F) :
    CoreArithmeticNs2252 (5 * coreArithmeticDef_352 + 1) fun x (_ : Unit) => propIndicator ((fun i => x (h_step_hyp_15438 i)) = c) := by
  unfold CoreArithmeticNs2252
  have h2 : ∀ a b : F, a + b = 0 ↔ a = b := by decide
  refine (TensorLiouvilleNs80.TensorLiouvilleStruct24 coreArithmeticDef_352 (ι := ι ⊕ Unit) (a := fun x i => x (.inl (h_step_hyp_15438 i)) + c i)
    (b := fun _ _ => 0) (fun i => (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (· + c i)) (fun _ => LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 1)
    (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ()))).mono
    le_rfl fun x => core_arithmetic_eq_lem_7614 ?_
  beta_reduce
  rw [funext_iff, Unique.forall_iff, core_arithmetic_iff_lem_458, inj_eq_lem_192.eq_iff]
  simp [inj_sum_eq_lem_4, funext_iff, h2]

end
end PlacedTensorLiouville.PlaquetteModels
