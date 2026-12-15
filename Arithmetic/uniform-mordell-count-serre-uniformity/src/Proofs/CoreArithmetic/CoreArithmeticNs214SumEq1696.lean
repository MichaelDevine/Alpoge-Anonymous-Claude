module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearNs2886

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2
variable {R N ι B : Type} [Fintype ι] [Fintype B] {M S c c' : ℕ} {ν : (R → F) → N}

lemma CoreArithmeticNs16.sum_eq_lem_1696 (h : CoreArithmeticNs16 M S ν) (r : ι → B → R) (f : ι → N → (B → F) → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → B → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    CoreArithmeticNs16 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * (2 ^ card B * M) * 2 ^ (w + 1)) fun ω =>
            ∑ j, f j (ν ω) fun b => ω (r j b) := by
  obtain ⟨I, _, μ, d, hI, hν, hμ⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => normDef_18 _ (∑ j, f j (ν ω) fun b => ω (r j b)), matrixDef_726, by simp,
    fun ω => (abs_le_lem_134 (hw _ _)).symm, ?_⟩
  have absSumDef_26 := card_eq_lem_458 fun j : ι => core_arithmetic_prop_lem_2562 (K := B ⊕ I ⊕ Fin (w + 1))
    (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k =>
      x (k.elim (fun b => .inl (.inl (.inl (r j b)))) fun k => k.map Sum.inr (j, ·)))
    (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    fun u => propIndicator (matrixDef_726 (fun i => u (.inr (.inr i))) = f j (d fun i => u (.inr (.inl i))) fun b => u (.inl b))
  have k := CoreArithmeticNs2252.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (tensor_liouville_eq_lem_614 hμ (Sum.map Sum.inl id))
    (core_arithmetic_eq_lem_13424 (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) fun b => x (.inl (.inl (r j b))))
      (p := fun x v => matrixDef_726 (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _) absSumDef_26
      (sum_eq_lem_190 (fun _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _))
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 k ?_) fun x => core_arithmetic_eq_lem_7614 ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    have h0 : 0 < 2 ^ card B := by positivity
    simp only [Fintype.card_sum, Fintype.card_fin, pow_add 2 (card B), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have hM : M ≤ 2 ^ card B * M := Nat.le_mul_of_pos_left _ h0
    have h5 : 2 ^ card B * (2 ^ card I * t) ≤ 2 ^ card B * M * t := by rw [mul_assoc]; gcongr
    generalize 2 ^ card B * (2 ^ card I * t) = u at *
    generalize 2 ^ card B * M = M' at *
    have h3 : t ≤ M' * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M' ≤ M' * t := Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_assoc (400 * _)]
    generalize M' * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← hν]
    exact ⟨fun h => h ▸ abs_le_lem_134 (hw _ _), core_arithmetic_eq_lem_9354⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : CoreArithmeticNs104 (Fin z) z}

lemma CoreArithmeticNs1426.abs_eq_lem_748 (h : CoreArithmeticNs1426 Γ c ν) (r : ι → B → R) (p : ι → N → (B → F) → Prop) (hι : CoreArithmeticNs3798 z c' ι) :
    CoreArithmeticNs1426 Γ (2 * c + 2 * c' + card B + 410) fun ω => #{j | p j (ν ω) fun b => ω (r j b)} := by
  simp only [card_filter]
  have h0 : 0 < z ^ c' := core_arithmetic_le_lem_1202 (c := 0) zero_le
  have k : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ 2 * z ^ c' := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  have k' : 2 ^ (Nat.log 2 (z ^ c') + 1) ≤ z ^ (2 + c') := k.trans (abs_eq_lem_82 (core_arithmetic_le_lem_1094 2) le_rfl)
  have hB : 2 ^ card B ≤ z ^ card B := Nat.pow_le_pow_left hz.out _
  refine (CoreArithmeticNs16.sum_eq_lem_1696 h r (fun j n t => if p j n t then 1 else 0) (Nat.log 2 (z ^ c')) fun n b => ?_).mono
    (k'.trans (core_arithmetic_le_lem_1202 (by omega))) ?_
  · rw [← card_filter]
    exact ((card_le_univ _).trans hι).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  · exact (core_arithmetic_le_lem_1618 le_rfl ((abs_eq_lem_82 (abs_eq_lem_82 (abs_eq_lem_82 (core_arithmetic_le_lem_1094 400) (core_arithmetic_le_lem_4540 hι (core_arithmetic_le_lem_1202 (c := 0) le_rfl))) (abs_eq_lem_82 hB le_rfl)) k').trans
      core_arithmetic_le_lem_266)).trans (core_arithmetic_le_lem_6024 (by omega))

lemma CoreArithmeticNs1426.core_arithmetic_eq_lem_9788 (r : B → R) : CoreArithmeticNs1426 Γ (card B * 414 + 412) fun ω b => ω (r b) := CoreArithmeticNs1426.coreArithmeticDef_34 fun b => CoreArithmeticNs1426.core_arithmetic_eq_lem_110 (r b)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
