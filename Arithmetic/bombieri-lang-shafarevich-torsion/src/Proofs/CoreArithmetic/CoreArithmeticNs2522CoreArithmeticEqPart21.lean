import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1608
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticLe

namespace CoreArithmeticNs2522

private theorem core_arithmetic_eq_lem_23448 : TowerConstants id 4 coreArithmeticDef_1608 :=
  have h : TowerConstants id 0 fun g : ℕ => g := .ArtinGaloisStruct12 .id fun _ => le_rfl
  have h₁ := h.add (.const (c := 1) (by decide))
  .mul (h₁.mono (by decide)) (.pow (h₁.mul (.const (by decide))) (h.mono (by decide)))

private theorem core_arithmetic_eq_lem_14958 :
    TowerConstants (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) 1 fun x => coreArithmeticDef_644 x.1 x.2.1 x.2.2 :=
  .mul (.ArtinGaloisStruct12 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_10 .snd) fun _ => by omega) (.ArtinGaloisStruct12 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.snd .snd) fun _ => by omega)

theorem computable_eq_lem_1156 : Computable coreArithmeticDef_1608 ∧ (Computable fun x : ℕ × ℕ × ℕ => coreArithmeticDef_644 x.1 x.2.1 x.2.2) ∧
    Computable coreArithmeticDef_1674 ∧ Computable₂ coreArithmeticDef_2858 :=
  ⟨core_arithmetic_eq_lem_23448.1, core_arithmetic_eq_lem_14958.1, core_arithmetic_eq_lem_4794.1, core_arithmetic_eq_lem_12024.1⟩

theorem core_arithmetic_le_lem_782 {r : ℕ} (hr : 5 ≤ r) : (∀ g, coreArithmeticDef_1608 g ≤ ack r (g + 5)) ∧
    (∀ g N k, coreArithmeticDef_644 g N k ≤ ack r (g + N + k + 5)) ∧ (∀ g, coreArithmeticDef_1674 g ≤ ack r (g + 5)) ∧
    ∀ g M, coreArithmeticDef_2858 g M ≤ ack r (g + M + 5) :=
  ⟨fun g => (core_arithmetic_eq_lem_23448.core_arithmetic_le_lem_4914 (by decide) g).trans (ack_mono_left _ hr),
    fun g N k => (core_arithmetic_eq_lem_14958.core_arithmetic_le_lem_4914 (by decide) (g, N, k)).trans (ack_mono_left _ hr),
    fun g => (core_arithmetic_eq_lem_4794.core_arithmetic_le_lem_4914 (by decide) g).trans (ack_mono_left _ hr),
    fun g M => (core_arithmetic_eq_lem_12024.core_arithmetic_le_lem_4914 (by decide) (g, M)).trans (ack_mono_left _ hr)⟩

end CoreArithmeticNs2522
