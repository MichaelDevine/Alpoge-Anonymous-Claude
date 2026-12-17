module
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldPolyMatrixLe5
public import Proofs.NumberField.NumberFieldPolyFinrankLe13
public import Proofs.NumberField.NumberFieldPlacePolyLe14
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe35
public import Proofs.NumberField.NumberFieldPolyLe5
public import Proofs.NumberField.NumberFieldPolyExp
public import Proofs.NumberField.NumberFieldPolyFinsetLe3
public import Proofs.NumberField.NumberFieldPolyFinrankEqZero
public import Proofs.NumberField.NumberFieldPolyFinrank13
public import Proofs.NumberField.NumberFieldPolyFinrank19
public import Proofs.NumberField.NumberFieldPoly8
public import Proofs.NumberField.NumberFieldPoly7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation69
public import Proofs.NumberField.NumberFieldValuationDerivationMem

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3019.aux_sym_2892 AuxNs3019.AuxNs6255

theorem of_trace_lem_9 (facts : AuxNs2496) (smooth : auxDef_5886) (aux_sym_4531 : kaehlerSubmoduleLinIndepDef_2)
    (trace : AuxNs1765) (G G' : ℕ → ℕ) (hG : aux_sym_8606 G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    (auxDef_1089 G → primeDef_36 (G' 0) ∧ numberFieldFinrankLogDef_32 G' ∧ auxDef_10317 G') ∧
      (auxDef_8823 G → numberFieldFinrankDef_12 G') ∧ (numberFieldPolyFinrankDef_11 G → numberFieldPolyFinrankDef_9 G') := by
  obtain ⟨-, -, -, h_step_25556, -, -, -, hlift, -, -, -⟩ := aux_lem_6251 G hG
  have hGG' : ∀ i ≤ 3, ∀ b, G^[99 ^ i] b ≤ G' b := fun i hi b =>
    (h_step_25556 _ _ b b (Nat.pow_le_pow_right (by norm_num) hi) le_rfl).trans (hG' b)
  have lift : ∀ i, i + 1 ≤ 3 → Lift G^[99 ^ i] G' := fun i hi =>
    ⟨(hlift i (i + 1) (by omega)).1, fun b => ((hlift i (i + 1) (by omega)).2 b).trans (hGG' (i + 1) hi b)⟩
  have lift₀ : Lift G G' := by have h := lift 0 (by norm_num); rwa [pow_zero, Function.iterate_one] at h
  have aux_sym_1834 : Lift G^[99] G' := by have h := lift 1 (by norm_num); rwa [pow_one] at h
  have h_step_50046 : Lift G^[99] G^[99 ^ 2] := by have h := hlift 1 2 (by norm_num); rwa [pow_one] at h
  have le₁ : ∀ b, G b ≤ G^[99] b := fun b => by
    have h := h_step_25556 1 99 b b (by norm_num) le_rfl; rwa [Function.iterate_one] at h
  have h_step_39885 : intermediateFieldNumberFieldFinrankDef_5 G^[99] := facts G G^[99] ⟨hG, fun b => le_rfl⟩
  have sum := aux_lem_16948 aux_lem_15273 aux_lem_12819 aux_lem_22681
  refine ⟨fun hF => ?_, fun hS => aux_lem_1584 aux_lem_12819 aux_lem_22681 sum G^[99] G' aux_sym_1834 h_step_39885
    (aux_lem_27717 hS le₁), fun hP => aux_lem_33463 aux_lem_6790 (aux_lem_14069 smooth aux_sym_4531 trace) G G'
    lift₀ hP⟩
  have weak := aux_lem_30373 aux_lem_12819 aux_lem_22681 sum G^[99] G' aux_sym_1834 h_step_39885 (aux_lem_16447 hF le₁)
  exact ⟨weak.1, weak.2, aux_lem_27350 _ G' (lift 2 (by norm_num)) (aux_lem_22482 G^[99] _ h_step_50046
    (aux_lem_7342 G G^[99] ⟨hG, fun b => le_rfl⟩) (aux_lem_16447 hF le₁))⟩

private theorem aux_le_lem_398 {G G' : ℕ → ℕ} (hG : aux_sym_8606 G) (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) :
    Lift G^[99] G' ∧ ∀ b, G b ≤ G^[99] b := by
  obtain ⟨-, -, -, h_step_25556, -, -, -, hlift, -, -, -⟩ := aux_lem_6251 G hG
  have h := hlift 1 2 (by norm_num)
  rw [pow_one] at h
  refine ⟨⟨h.1, fun b => (h.2 b).trans ((h_step_25556 _ _ b b (by norm_num) le_rfl).trans (hG' b))⟩, fun b => ?_⟩
  have h' := h_step_25556 1 99 b b (by norm_num) le_rfl
  rwa [Function.iterate_one] at h'

theorem aux_lem_10124 (facts : AuxNs2496) (G G' : ℕ → ℕ) (hG : aux_sym_8606 G)
    (hG' : ∀ b, G^[99 ^ 3] b ≤ G' b) (hF : auxDef_1089 G) : numberFieldFinrankLogDef_15 G' :=
  of_sum_lem_20 aux_lem_12819 aux_lem_22681
    (aux_lem_16948 aux_lem_15273 aux_lem_12819 aux_lem_22681) G^[99] G' (aux_le_lem_398 hG hG').1
    (facts G G^[99] ⟨hG, fun b => le_rfl⟩) (aux_lem_16447 hF (aux_le_lem_398 hG hG').2)

theorem of_trace_lem_4 (facts : AuxNs2496) (smooth : auxDef_5886) (aux_sym_4531 : kaehlerSubmoduleLinIndepDef_2)
    (trace : AuxNs1765) : auxDef_8742 := by
  intro G G' aux_sym_5952
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, -⟩ := aux_lem_6251 G aux_sym_5952.1
  exact of_trace_lem_9 facts smooth aux_sym_4531 trace G G' aux_sym_5952.1 fun b =>
    (hle 3 (by norm_num) b).trans (by have h := aux_sym_5952.2 b; rwa [Function.iterate_one] at h)

theorem computable_exists_of_trace_lem (facts : AuxNs2496) (smooth : auxDef_5886) (aux_sym_4531 : kaehlerSubmoduleLinIndepDef_2)
    (trace : AuxNs1765) (G : ℕ → ℕ) (hG : aux_sym_8606 G) (hc : Computable G) :
    ∃ G' : ℕ → ℕ, Computable G' ∧
      (auxDef_1089 G → primeDef_36 (G' 0) ∧ numberFieldFinrankLogDef_32 G' ∧ auxDef_10317 G' ∧ numberFieldFinrankLogDef_15 G') ∧
        (auxDef_8823 G → numberFieldFinrankDef_12 G') ∧ (numberFieldPolyFinrankDef_11 G → numberFieldPolyFinrankDef_9 G') := by
  obtain ⟨h₁, h₂, h₃⟩ := of_trace_lem_9 facts smooth aux_sym_4531 trace G G^[99 ^ 3] hG fun b => le_rfl
  refine ⟨G^[99 ^ 3], ?_, fun hF => ⟨(h₁ hF).1, (h₁ hF).2.1, (h₁ hF).2.2,
    aux_lem_10124 facts G _ hG (fun _ => le_rfl) hF⟩, h₂, h₃⟩
  induction 99 ^ 3 with
  | zero => exact Computable.id
  | succ n ih => exact (hc.comp ih).of_eq fun b => (Function.iterate_succ_apply' G n b).symm

end AuxNs3019.Integral
