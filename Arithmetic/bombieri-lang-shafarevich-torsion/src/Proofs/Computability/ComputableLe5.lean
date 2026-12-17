import Proofs.NumberField.NumberFieldMvpolyPolyEqZero
import Proofs.Matrix.MatrixMod7
import Proofs.Computability.Computable15
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldEq
import Proofs.IntermediateField.IntermediateFieldNumberField

namespace AuxNs4304

open SchemeGaloisNs

variable [Primcodable aux_sym_4014]

theorem AuxNs3176.computable_lem_567 (field : computableDef_38) {β : ℕ → ℕ} (h : AuxNs3176 β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → numberFieldFinrankListDef_5 R b := by
  have covers := aux_lem_25095 aux_lem_23764 (h.of_computable_lem_2 hβ)
  obtain ⟨q, H, hq, hH, q₀, aux_sym_3124⟩ := computable_ne_zero_lem_2 hβ aux_lem_23764 aux_lem_28313 covers
    (of_computable_lem_61 hβ (h.aux_sym_4143 hβ)) aux_lem_24394 aux_lem_26626 aux_lem_12097
  obtain ⟨B, hB, small⟩ := computable_exists_lem_11 hβ (of_computable_lem_27 hβ h)
  exact computable_le_lem_8 field (D := fun n q => 4 ^ B n (q * q))
    (aux_sym_9224.aux_sym_7783.pow (.const 4) (hB.comp .fst (aux_sym_9224.aux_sym_7783.mul .snd .snd))) hH hq q₀ covers aux_lem_8728 small.aux_lem_19559 aux_sym_3124

theorem computable_exists_lem_6 (field : computableDef_38) (h : AuxNs2565.AuxNs417 ∨ aux_sym_5167.aux_sym_6953.numberFieldMatrixFinrankDef_14) (b : ℕ) :
    ∃ R, Computable R ∧ numberFieldFinrankListDef_5 R b :=
  have ⟨_, _, h, level⟩ := aux_exists_lem_469 h
  ((aux_lem_10568 h level b).computable_lem_567 field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable aux_sym_4014] in
theorem aux_lem_21452 : computableDef_166 := fun field => ⟨fun h => computable_exists_lem_6 field (.inl h), fun h =>
  ((aux_lem_3599 h).computable_lem_567 field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end AuxNs4304

theorem AuxNs3857.aux_lem_21452 : AuxNs3857.computableDef_166 :=
  AuxNs3857.aux_lem_19989 AuxNs4304.aux_lem_21452
