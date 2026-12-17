module

public import Proofs.Topology.FilterDistFinset2

@[expose] public section

open Finset

namespace aux_sym_4249

open AuxNs1051

namespace AuxNs2925

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def aux_sym_2772 (D : (aux_sym_7379 → Q) → ℚ) (Z : (aux_sym_7379 → Q) → ℤ) : Fin 3 → (aux_sym_7379 → Q) → ℚ :=
  ![(2 : ℚ) • D, fun z => aux_sym_4875 Q z - 2 * D z - 2 * Z z, fun z => 2 * Z z]

omit [DecidableEq Q] in
theorem sum_le_lem_320 {T : (aux_sym_7379 → Q) → ℚ} {t : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ t) :
    ∑ z, |(T z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ 4 * t :=
  (sum_le_card_nsmul _ _ _ fun z _ => h z).trans (le_of_eq (by simp))

theorem card_lem_144 (hQ : 2 ≤ Fintype.card Q) {K : ℕ} {D : (aux_sym_7379 → Q) → ℚ} {Z : (aux_sym_7379 → Q) → ℤ}
    (hE : ∀ z, |(aux_sym_4875 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6)
    (hD : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) :
    AuxStruct11 (aux_sym_2772 D Z) (1 / Fintype.card Q) ((Fintype.card Q : ℝ) ^ (K + 7)) := by
  have c2 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hQ
  set c : ℝ := (Fintype.card Q : ℝ)
  have c0 : 0 < c := by linarith
  have hK : 1 ≤ c ^ K := one_le_pow₀ (by linarith)
  have h_step_46974 : 1 / c ^ 6 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  have hL : ∀ z, |(aux_sym_2772 D Z 1 z : ℝ)| ≤ 2 * (1 / c ^ 6) ∧ |(aux_sym_2772 D Z 0 z : ℝ)| ≤
      2 ^ 3 * c ^ K ∧ |(aux_sym_2772 D Z 2 z : ℝ)| ≤ 2 ^ 3 * c ^ K := fun z => by
    cases abs_le.1 (hE z)
    cases abs_le.1 (hD z)
    obtain ⟨aux_sym_3055, aux_sym_2416⟩ : 0 ≤ (aux_sym_4875 Q z : ℝ) ∧ (aux_sym_4875 Q z : ℝ) ≤ 1 := by
      unfold aux_sym_4875; split_ifs <;> norm_num
    simp only [aux_sym_2772, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  have hB : c ^ 4 * (2 ^ 3 * c ^ K) ≤ c ^ (K + 7) := by
    rw [show c ^ (K + 7) = c ^ 4 * (c ^ 3 * c ^ K) by ring]
    gcongr
  refine ⟨funext fun z => ?_, fun z => ⟨Z z, by simp [aux_sym_2772]⟩, ?_,
    div_le_one_of_le₀ (by linarith) (by linarith), one_le_pow₀ (by linarith),
    (sum_le_lem_320 fun z => (hL z).2.1).trans hB, (sum_le_lem_320 fun z => (hL z).2.2).trans hB⟩
  · simp [aux_sym_2772]; ring
  · refine (sum_le_lem_320 fun z => (hL z).1).trans ?_
    field_simp
    nlinarith [pow_pos c0 4]

theorem aux_le_lem_1310 {c : ℝ} {K : ℕ} (hc : 2 * 3 ^ (2 * K + 1 + 2) ≤ c) :
    3 ^ (2 * K + 1 + 2) * (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 ≤ 1 / 2 := by
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h : (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 = 1 / c := by
    rw [← pow_mul, mul_comm K 2, one_div_pow, pow_succ]; field_simp
  rw [mul_assoc, h, mul_one_div, div_le_iff₀ c0]
  linarith

end AuxNs2925

end aux_sym_4249
