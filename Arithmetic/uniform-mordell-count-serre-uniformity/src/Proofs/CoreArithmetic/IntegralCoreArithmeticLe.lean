module
public import Proofs.WittSubspace.IntegralPrimeNcardAbs
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Corollaries.Curves

theorem core_arithmetic_le_lem_2388 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    n * G (2 * n + r + 6) + 2 * n + 4 ≤ G^[99] (n + r) ∧
    G n ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ G^[99] (n + r) ∧
    2 * (2 * n + r + 7) * G n + n + 1 ≤ G^[99] (n + r) := by
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, -⟩ := core_arithmetic_eq_lem_4820 G hG
  obtain ⟨b, hb⟩ : ∃ b, b = n + r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * n + r + 7 := ⟨_, rfl⟩
  rw [← hb, ← ha]
  have h_step_hyp_6448 : G (2 * n + r + 6) ≤ G a := hG.1 (by omega)
  have up : ∀ {x : ℕ} (i j : ℕ), x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b :=
    fun i j hx hij => hx.trans (hmono i j b b hij le_rfl)
  have core_arithmetic_le_lem_1142 : n ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hsq : 2 * b + 7 ≤ (b + 2) ^ 2 := by nlinarith
  have polynomial_rings_lt_lem_106 : a ≤ G^[1] b := by
    rw [Function.iterate_one]
    calc a ≤ 2 * b + 7 := by omega
      _ ≤ (b + 2) ^ 2 := hsq
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  have h_step_hyp_55716 : G n ≤ G^[3] b := up 1 3 (h_step_hyp_16020 0 b n n core_arithmetic_le_lem_1142 core_arithmetic_le_lem_1142).2.2.2.2.2 (by omega)
  have polynomial_rings_eq_lem_5864 : a ≤ G^[3] b := up 1 3 polynomial_rings_lt_lem_106 (by omega)
  have hn3 : n ≤ G^[3] b := up 0 3 core_arithmetic_le_lem_1142 (by omega)
  have h_le_hyp_4510 : G a ≤ G^[3] b := up 2 3 (h_step_hyp_16020 1 b a a polynomial_rings_lt_lem_106 polynomial_rings_lt_lem_106).2.2.2.2.2 (by omega)
  have h_step_hyp_34306 : 2 * a ≤ G^[4] b := by rw [two_mul]; exact (h_step_hyp_16020 3 b a a polynomial_rings_eq_lem_5864 polynomial_rings_eq_lem_5864).1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : n * G a ≤ G^[4] b := (h_step_hyp_16020 3 b n _ hn3 h_le_hyp_4510).2.1
    have h2 : n * G a + a ≤ G^[5] b := (h_step_hyp_16020 4 b _ a h1 (up 3 4 polynomial_rings_eq_lem_5864 (by omega))).1
    calc n * G (2 * n + r + 6) + 2 * n + 4 ≤ n * G a + a := by
          have := Nat.mul_le_mul_left n h_step_hyp_6448; omega
      _ ≤ G^[5] b := h2
      _ ≤ G^[99] b := up 5 99 le_rfl (by omega)
  · have h1 : G n ^ (2 * a) ≤ G^[5] b := (h_step_hyp_16020 4 b _ _ (up 3 4 h_step_hyp_55716 (by omega)) h_step_hyp_34306).2.2.1
    have h2 : G n ^ (2 * a) * n ≤ G^[6] b := (h_step_hyp_16020 5 b _ _ h1 (up 3 5 hn3 (by omega))).2.1
    have h3 : G n ^ (2 * a) * n * (2 * a) ≤ G^[7] b := (h_step_hyp_16020 6 b _ _ h2 (up 4 6 h_step_hyp_34306 (by omega))).2.1
    have h4 : a * G a ≤ G^[4] b := (h_step_hyp_16020 3 b _ _ polynomial_rings_eq_lem_5864 h_le_hyp_4510).2.1
    have h5 : 2 * (a * G a) ≤ G^[5] b := by rw [two_mul]; exact (h_step_hyp_16020 4 b _ _ h4 h4).1
    have core_arithmetic_eq_lem_23628 : 2 ^ (2 * (a * G a)) ≤ G^[7] b := up 6 7 (h_step_hyp_16020 5 b _ _ h5 h5).2.2.2.1 (by omega)
    have h7 : G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) ≤ G^[8] b := (h_step_hyp_16020 7 b _ _ h3 core_arithmetic_eq_lem_23628).2.1
    have h_le_hyp_6996 : 3 ^ (a * G a) ≤ 2 ^ (2 * (a * G a)) := by
      rw [pow_mul (2 : ℕ) 2 (a * G a)]; exact Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) _
    calc G n ^ (2 * a) * n * 16 * 3 ^ (a * G a)
        ≤ G n ^ (2 * a) * n * (2 * a) * 2 ^ (2 * (a * G a)) := by
          gcongr; omega
      _ ≤ G^[8] b := h7
      _ ≤ G^[99] b := up 8 99 le_rfl (by omega)
  · have h1 : 2 * a * G n ≤ G^[5] b := (h_step_hyp_16020 4 b _ _ h_step_hyp_34306 (up 3 4 h_step_hyp_55716 (by omega))).2.1
    have h2 : 2 * a * G n + a ≤ G^[6] b := (h_step_hyp_16020 5 b _ _ h1 (up 3 5 polynomial_rings_eq_lem_5864 (by omega))).1
    calc 2 * a * G n + n + 1 ≤ 2 * a * G n + a := by omega
      _ ≤ G^[6] b := h2
      _ ≤ G^[99] b := up 6 99 le_rfl (by omega)

end Corollaries.Integral
