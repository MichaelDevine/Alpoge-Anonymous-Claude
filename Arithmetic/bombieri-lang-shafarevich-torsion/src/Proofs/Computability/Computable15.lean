import Proofs.NumberField.NumberFieldMatrixFinrankNeZero
import Proofs.NumberField.NumberFieldMvpolyMatrix62
import Proofs.NumberField.NumberFieldMatrixRingHomEq8

namespace AuxNs4304

variable {β D S : ℕ → ℕ}

theorem aux_lem_18263 (h : ∀ n, numberFieldFinrankRingHomDef_20 (β n) n fun F => AuxNs1000 F.complex (D n).factorial) :
    AuxNs2785 β fun n k => auxDef_14082 (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE h_step_42058 inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.matrix_lem_108 F F' (le_add_left (Nat.mul_le_mul_left 2 hg)) ((h n K A e g F hb hg hK good).aux_sym_339
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.aux_sym_339 d) (h_step_42058.aux_sym_339 d) inv inv'

theorem computable_exists_lem_11 (hβ : Computable β) (b : computableDef_148 β) : ∃ H, Computable₂ H ∧ AuxNs2785 β H := by
  obtain ⟨D, hD, b⟩ := b
  exact ⟨fun n k => auxDef_14082 (D n + k + 2 * β n), computable_lem_541.comp (by fun_prop),
    aux_lem_18263 fun n K _ A e g F hb hg hK good => (b n K A e g F hb hg hK good).1⟩

namespace AuxNs237

def auxDef_11887 (b S k : ℕ) : ℕ := auxDef_14082 (auxDef_3089 (S + 16 * b) + k + 2 * b)

theorem aux_lem_24111 (s : ∀ n, AuxNs1695 (β n) n (S n)) : AuxNs2785 β fun n k => auxDef_11887 (β n) (S n) k :=
  aux_lem_18263 (D := fun n => auxDef_3089 (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).aux_exists_lem_239 le_rfl K A e g F hb hg hK good).1

end AuxNs237

end AuxNs4304
