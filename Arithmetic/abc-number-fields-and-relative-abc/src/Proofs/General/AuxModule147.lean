import Proofs.General.AuxLeLemmas159
import Proofs.NumberField.NumberFieldMvpolyCardDefs
import Proofs.NumberField.NumberFieldMvpolyMatrix110
import Proofs.WittVector.WittNumberFieldMvpoly59

section

namespace aux_sym_5167.V.aux_sym_7037
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem AuxNs5983.at {i : ℕ} (h : AuxNs5983 G^[99 ^ i] P) (hG : aux_sym_8606 G) (j : ℕ) (hij : i ≤ j := by norm_num) :
    P G^[99 ^ j] :=
  h _ (hG.aux_sym_10940 hij)

theorem AuxNs5983.next {i : ℕ} (h : AuxNs5983 G^[99 ^ i] P) (hG : aux_sym_8606 G) (hi : i ≤ 99 := by norm_num) :
    AuxNs5983 (aux_sym_1727 G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.aux_sym_1554 hi b).trans (h' b)

end aux_sym_5167.V.aux_sym_7037
