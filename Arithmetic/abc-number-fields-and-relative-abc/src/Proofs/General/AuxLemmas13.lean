import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace aux_sym_5167.AuxNs1036

def auxDef_7771 (T g : ℕ) : ℕ := T * (g + 1) + g + 4

def auxDef_3181 (T g n : ℕ) : ℕ := g * (g + auxDef_7771 T g * (n * g + g + 1) + 1)

def auxDef_4641 (T g n len : ℕ) : ℕ :=
  ((g + n + g + auxDef_7771 T g + 2) * (auxDef_3181 T g n + 2) ^ len) ^ 10

def auxDef_1585 (T g n len : ℕ) : ℕ := auxDef_4641 T g n len ^ 3 + auxDef_7771 T g + 2 * g + 4

theorem aux_le_lem_4737 (T g n len : ℕ) {a : ℕ} (ha : a < len) :
    auxDef_3181 T g n * (auxDef_3181 T g n + 2) ^ a ≤ auxDef_1585 T g n len := by
  unfold auxDef_1585 auxDef_4641
  set H := auxDef_3181 T g n
  set K := g + n + g + auxDef_7771 T g + 2
  set c := (K * (H + 2) ^ len) ^ 10
  have h1 : H * (H + 2) ^ a ≤ (H + 2) ^ len :=
    calc H * (H + 2) ^ a ≤ (H + 2) * (H + 2) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (H + 2) ^ (a + 1) := by ring
      _ ≤ (H + 2) ^ len := Nat.pow_le_pow_right (by omega) ha
  have h2 : (H + 2) ^ len ≤ K * (H + 2) ^ len := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : K * (H + 2) ^ len ≤ c := Nat.le_self_pow (by norm_num) _
  have h4 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem aux_le_lem_6259 (T g n len : ℕ) :
    auxDef_4641 T g n len + 1 ≤ auxDef_1585 T g n len := by
  unfold auxDef_1585
  have h : auxDef_4641 T g n len ≤ auxDef_4641 T g n len ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  omega

end aux_sym_5167.AuxNs1036
