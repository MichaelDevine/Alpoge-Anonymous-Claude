module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Corollaries.LogCotangent.PolynomialRingsNs1676
open Arithmetic2.V.EffectiveForm

theorem polynomial_rings_le_lem_630 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g : ℕ) :
    g * (16 * g ^ 3) ≤ G' g ∧ 2 ^ (g * (16 * g ^ 3) + g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) ≤ G' g := by
  obtain ⟨-, -, -, hmono, h_step_hyp_16020, h_eq_hyp_32, -, -, h_step_hyp_24042, -⟩ := core_arithmetic_eq_lem_4820 G matrix_eq_zero_lem_168.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have hc : ∀ {m : ℕ}, m ≤ 10 ^ 9 → m ≤ G^[3] g := fun hm => hm.trans (h_eq_hyp_32 g)
  have h0 : g ≤ G^[3] g := up (i := 0) le_rfl (by norm_num)
  have h4 : g ^ 3 ≤ G^[4] g := (h_step_hyp_16020 3 g g 3 h0 (hc (by norm_num))).2.2.1
  have h5 : 16 * g ^ 3 ≤ G^[5] g := (h_step_hyp_16020 4 g 16 (g ^ 3) (up (hc (by norm_num)) (by norm_num)) h4).2.1
  have core_arithmetic_eq_lem_23628 := h_step_hyp_16020 5 g g (16 * g ^ 3) (up h0 (by norm_num)) h5
  have h_ne_zero_hyp_922 := h_step_hyp_16020 5 g (16 * g ^ 3) (16 * g ^ 3) h5 h5
  have h7 := h_step_hyp_16020 6 g 1 (16 * g ^ 3 * (16 * g ^ 3)) (up (hc (by norm_num)) (by norm_num)) h_ne_zero_hyp_922.2.1
  have h_dvd_hyp_98 := h_step_hyp_16020 7 g g (1 + 16 * g ^ 3 * (16 * g ^ 3)) (up h0 (by norm_num)) h7.1
  have h_eq_hyp_8068 := h_step_hyp_16020 8 g (g * (16 * g ^ 3)) (g * (1 + 16 * g ^ 3 * (16 * g ^ 3))) (up core_arithmetic_eq_lem_23628.2.1 (by norm_num)) h_dvd_hyp_98.2.1
  have h_step_hyp_48100 := (h_step_hyp_16020 9 g _ _ h_eq_hyp_8068.1 h_eq_hyp_8068.1).2.2.2.1
  have hJ' : G^[99] g ≤ G' g := (h_step_hyp_24042 1 (by norm_num) g).trans (by simpa using matrix_eq_zero_lem_168.2 g)
  exact ⟨(up core_arithmetic_eq_lem_23628.2.1 (by norm_num)).trans hJ', (up h_step_hyp_48100 (by norm_num)).trans hJ'⟩

end Corollaries.LogCotangent.PolynomialRingsNs1676
