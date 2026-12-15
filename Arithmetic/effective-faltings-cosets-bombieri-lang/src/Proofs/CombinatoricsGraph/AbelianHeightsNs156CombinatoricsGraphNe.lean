module

public import Proofs.LinearRecurrence.AbelianHeightsNs156CoreArithmeticField
import Proofs.AbelianHeights.PolynomialRingsNs1300SumLe544
import Proofs.AbelianHeights.PolynomialRingsNs1300ValuationLeMvpolyPoly
import Proofs.AbelianHeights.CorollariesFinPlaceIdealPart3
import Proofs.AbelianHeights.CorollariesIdealNormIdealPart6
import Proofs.CombinatoricsGraph.CorollariesCardNatDeg
import Proofs.AbelianHeights.CorollariesFinrankLt38
import Proofs.AbelianHeights.CorollariesFinrankLt94

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open NumberField Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm

private theorem combinatorics_graph_ne_zero_lem_466 {F : Type} [Field F] [NumberField F] {p : ℤ[X]}
    {x : F} {J : ℕ} (hx : aeval x p = 0) (hp : ∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0) :
    aeval x (prodDef_96 J) ≠ 0 := by
  simp only [prodDef_96, map_prod, map_sub, aeval_X, map_natCast]
  refine Finset.prod_ne_zero_iff.mpr fun i hi h => hp i (Finset.mem_range.mp hi) ?_
  rw [sub_eq_zero] at h
  rw [h, aeval_def, eval₂_at_natCast, eq_intCast, Int.cast_eq_zero] at hx
  exact_mod_cast hx

private theorem log_sum_le_of_prime_lem_58 {g J : ℕ} (matrix_eq_zero_lem_168 : J ≤ g) :
    ∑ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) * (g + 1) := by
  have hJ' : (J : ℝ) ≤ g := by exact_mod_cast matrix_eq_zero_lem_168
  have h_abs_hyp_36 : ∀ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) + 1 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast (Finset.mem_range.mp hi).trans_le matrix_eq_zero_lem_168
    have h₁ := Real.log_le_sub_one_of_pos (x := (i : ℝ) + 1) (by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
    linarith
  refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr

private theorem combinatorics_graph_le_lem_1496 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G g + g * (g + 1) ≤ G' g := by
  have h₀ : g ≤ G^[0] g := le_rfl
  have h₁ : G g ≤ G^[1] g := hG.1.abelian_heights_le_lem_2 h₀
  have h₂ : g * G g ≤ G^[2] g := hG.1.tensor_liouville_le_lem_8 (hG.1.up h₀ (Nat.zero_le 1)) h₁
  have h₃ : G g + g * G g ≤ G^[3] g := hG.1.log_le_lem_14 (hG.1.up h₁ (by norm_num)) h₂
  have h₄ : g * (g + 1) ≤ g * G g := Nat.mul_le_mul_left _ (hG.1.core_arithmetic_le_lem_36 g)
  exact hG.le (i := 3) (by omega) (by norm_num)

theorem combinatorics_graph_eq_lem_5968 : IsLinearRecurrenceEqPred26 := by
  intro G G' hG h_eq_hyp_8652 g J F _ _ hd matrix_eq_zero_lem_168 p x D hD hdvd hx hp
  have h_step_hyp_45128 := h_eq_hyp_8652 g (finrank ℚ F) J hd matrix_eq_zero_lem_168 F rfl x
    (combinatorics_graph_ne_zero_lem_466 hx fun i hi => (hp i hi).1)
  rw [(card_nat_deg_eq_lem J).2] at h_step_hyp_45128
  have h_card_hyp_132 := PolynomialRingsNs1300.abelian_heights_ne_zero_lem_60 prime_spectrum_eq_lem_10
    ideal_ne_zero_lem_26 PolynomialRingsNs1300.val_le_lem_172 F p x J D hD hdvd hx hp
  have hsum : ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2 ≤
      ∑ i ∈ Finset.range J, (ht x / 2 + (Real.log (i + 1) + Real.log 2) / 2) :=
    Finset.sum_le_sum fun i _ => by
      linarith [finrank_lt_lem_38 F x i, finrank_lt_lem_94 F i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hC : ((G g : ℕ) : ℝ) + g * (g + 1) ≤ G' g := by exact_mod_cast combinatorics_graph_le_lem_1496 hG g
  have diff_on_diff_exists_lem_8 := log_sum_le_of_prime_lem_58 (g := g) matrix_eq_zero_lem_168
  linarith

end Corollaries.AbelianHeightsNs156
