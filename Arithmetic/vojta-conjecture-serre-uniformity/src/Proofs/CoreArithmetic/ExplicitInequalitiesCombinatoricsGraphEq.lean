import Proofs.PolynomialRings.PolynomialRingsNs1480MvpolyPolyPrime
import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRings502

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open NumberField Module Arithmetic2.V
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 Lift)
open Arithmetic2.V.WittSubspaceNs60 (CoreArithmeticNs596)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.PolynomialRingsNs1166 (DegStruct8 card_le_lem_500)
open Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs52.PolynomialRingsNs316 (polynomial_rings_prop_lem_502 polynomial_rings_prop_lem_1998 polynomial_rings_prop_lem_912 polynomial_rings_le_lem_18 polynomial_rings_le_lem_950 polynomial_rings_le_lem_782)
open Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities.PolynomialRingsNs1480 (polynomial_rings_prop_of_mvpoly_poly_lem_986)
open Fintype (card)

set_option maxHeartbeats 800000 in
theorem combinatorics_graph_eq_lem_338 : IsWittSubspaceEqPred898 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 cancel G G' hL wide algebra short bound γ α β σ _ _ _ _ den num e u n k a a' κ E g r hn hsize hden hnum
    hgr
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  have hg : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · subst h
      norm_num at hgr
    · exact h
  have h_eq_hyp_9244 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  set μ := DegStruct8 σ κ with hμ
  obtain ⟨c₀, h_le_hyp_8882, hc₀⟩ := algebra g n k a a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + a + a' + κ + E + Γ) + (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  have h_lt_hyp_1866 : 0 < k' := by
    have := hG.witt_subspace_le_lem_236 (g + n + k + a + a' + κ + E + Γ)
    omega
  obtain ⟨ρ', h_step_hyp_42170, h_le_hyp_10960⟩ := wide (MvpolyPolyAbsStruct α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn h_lt_hyp_1866
  set N := card (MvpolyPolyAbsStruct α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 + k' with hN
  have matrixLinearDef_900 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have abs_exists_lem_148 : k ≤ G^[0] g := by show k ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have h_le_hyp_1234 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have h_eq_hyp_9620 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have h_le_hyp_12734 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have sqrtNormIntegralDef : 2 ≤ G^[2] g := polynomial_rings_le_lem_782 hG 2
  have core_arithmetic_le_lem_1308 : 3 ≤ G^[3] g := polynomial_rings_le_lem_782 hG 3
  have core_arithmetic_le_lem_2090 : 4 ≤ G^[4] g := polynomial_rings_le_lem_782 hG 4
  have lm : m ≤ G^[2] g := (card_le_lem_500 σ κ).trans (polynomial_rings_prop_lem_912 hG (polynomial_rings_prop_lem_502 (l := 1) hG h_le_hyp_1234 l1) h_le_hyp_12734)
  have lcs : cs ≤ G^[3] g := polynomial_rings_le_lem_18 hG lm
  have h_le_hyp_10256 : g + n + k + a + a' + κ + E ≤ G^[6] g :=
    polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 5) hG (polynomial_rings_prop_lem_502 (l := 4) hG (polynomial_rings_prop_lem_502 (l := 3) hG (polynomial_rings_prop_lem_502 (l := 2) hG
      (polynomial_rings_prop_lem_502 (l := 1) hG matrixLinearDef_900 ln) abs_exists_lem_148) la) la') h_le_hyp_1234) lE
  have h_le_hyp_9622 : c₀ ≤ G^[7] g := h_le_hyp_8882.trans (polynomial_rings_le_lem_18 hG h_le_hyp_10256)
  have h_le_hyp_8242 : c₀ * k ≤ G^[8] g := polynomial_rings_prop_lem_1998 hG h_le_hyp_9622 abs_exists_lem_148
  have ideal_mem_lem_64 : W ≤ G^[5] g := polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 4) hG (polynomial_rings_prop_lem_1998 (l := 1) hG h_le_hyp_1234 abs_exists_lem_148) lcs) sqrtNormIntegralDef
  have h_step_hyp_38224 : Γ ≤ G^[11] g :=
    polynomial_rings_prop_lem_1998 hG (polynomial_rings_prop_lem_1998 (l := 3) hG sqrtNormIntegralDef matrixLinearDef_900) (polynomial_rings_prop_lem_502 (l := 10) hG (polynomial_rings_prop_lem_502 (l := 9) hG h_le_hyp_8242
      (polynomial_rings_prop_lem_1998 (l := 7) hG la' (polynomial_rings_prop_lem_502 (l := 6) hG ideal_mem_lem_64 l1))) l1)
  have h_le_hyp_2438 : G g ≤ G^[1] g := polynomial_rings_le_lem_18 hG matrixLinearDef_900
  have core_arithmetic_eq_lem_12858 : k + 1 ≤ G^[1] g := polynomial_rings_prop_lem_502 hG abs_exists_lem_148 l1
  have h_step_hyp_9838 : G g * (k + 1) ≤ G^[2] g := polynomial_rings_prop_lem_1998 hG h_le_hyp_2438 core_arithmetic_eq_lem_12858
  have logHeightFinrankDef_2 : h ≤ G^[5] g := polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 2) hG (polynomial_rings_prop_lem_1998 (l := 1) hG matrixLinearDef_900 matrixLinearDef_900) matrixLinearDef_900) core_arithmetic_le_lem_2090
  have h_le_hyp_6382 : W + cs ≤ G^[6] g := polynomial_rings_prop_lem_502 hG ideal_mem_lem_64 lcs
  have h_step_hyp_62784 : c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k + G g * (k + 1) + m * (W + cs) + m.factorial + h ≤
      G^[17] g :=
    polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 16) hG (polynomial_rings_prop_lem_502 (l := 15) hG (polynomial_rings_prop_lem_502 (l := 14) hG (polynomial_rings_prop_lem_502 (l := 13) hG
      (polynomial_rings_prop_lem_502 (l := 12) hG (polynomial_rings_prop_lem_502 (l := 11) hG (polynomial_rings_prop_lem_502 (l := 10) hG (polynomial_rings_prop_lem_502 (l := 9) hG h_le_hyp_8242 core_arithmetic_le_lem_2090)
        (polynomial_rings_prop_lem_1998 (l := 3) hG lE h_step_hyp_9838)) (polynomial_rings_prop_lem_1998 (l := 6) hG sqrtNormIntegralDef ideal_mem_lem_64)) lcs) abs_exists_lem_148) h_step_hyp_9838)
      (polynomial_rings_prop_lem_1998 (l := 7) hG lm h_le_hyp_6382)) (polynomial_rings_le_lem_950 (l := 3) hG lm)) logHeightFinrankDef_2
  have h_step_hyp_27198 : k' ≤ G^[18] g :=
    polynomial_rings_prop_lem_502 hG (polynomial_rings_le_lem_18 (l := 13) hG (polynomial_rings_prop_lem_502 (l := 12) hG h_le_hyp_10256 h_step_hyp_38224)) h_step_hyp_62784
  have h_le_hyp_12378 : card (MvpolyPolyAbsStruct α β μ) = card α + card β + (3 + (m + m * (m * 2))) := by
    simp only [MvpolyPolyAbsStruct, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hm]
  have h_mem_hyp_1262 : card (β ⊕ Unit ⊕ μ × μ) = card β + (1 + m * m) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, hm]
  have h_step_hyp_2840 : card (MvpolyPolyAbsStruct α β μ) ≤ G^[7] g := by
    rw [h_le_hyp_12378]
    exact polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 1) hG lα h_eq_hyp_9620) (polynomial_rings_prop_lem_502 (l := 6) hG core_arithmetic_le_lem_1308 (polynomial_rings_prop_lem_502 (l := 5) hG lm
      (polynomial_rings_prop_lem_1998 (l := 4) hG lm (polynomial_rings_prop_lem_1998 (l := 3) hG lm sqrtNormIntegralDef))))
  have h_step_hyp_60432 : card (β ⊕ Unit ⊕ μ × μ) ≤ G^[5] g := by
    rw [h_mem_hyp_1262]
    exact polynomial_rings_prop_lem_502 hG h_eq_hyp_9620 (polynomial_rings_prop_lem_502 (l := 4) hG l1 (polynomial_rings_prop_lem_1998 (l := 3) hG lm lm))
  have idealNormIdealDiscrDef_2 : N ≤ G^[19] g :=
    polynomial_rings_prop_lem_502 hG (polynomial_rings_prop_lem_502 (l := 10) hG (polynomial_rings_prop_lem_502 (l := 9) hG (polynomial_rings_prop_lem_502 (l := 8) hG h_step_hyp_2840 h_step_hyp_60432) ln) core_arithmetic_le_lem_1308) h_step_hyp_27198
  have h_le_hyp_6238 : G N ≤ G^[20] g := polynomial_rings_le_lem_18 hG idealNormIdealDiscrDef_2
  have h_le_hyp_14346 : G h ≤ G^[6] g := polynomial_rings_le_lem_18 hG logHeightFinrankDef_2
  have val_fld_5668 : 2 * g * (cs + 1) ≤ G' g := hL.le (polynomial_rings_prop_lem_1998 (l := 5) hG (polynomial_rings_prop_lem_1998 (l := 3) hG sqrtNormIntegralDef matrixLinearDef_900) (polynomial_rings_prop_lem_502 (l := 4) hG lcs l1))
    (by norm_num)
  have hL2 : G h * G N ≤ G' g := hL.le (polynomial_rings_prop_lem_1998 (l := 21) hG h_le_hyp_14346 h_le_hyp_6238) (by norm_num)
  have h_le_hyp_3652 : 1 ≤ G h := (hG.witt_subspace_le_lem_236 h).trans' (by omega)
  have h_le_hyp_12620 : (0 : ℝ) ≤ G N := Nat.cast_nonneg _
  have h_lt_hyp_2194 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos h_le_hyp_12620 (not_lt.1 hle)
    linarith
  have h_le_hyp_5210 : (1 : ℝ) ≤ G h := by exact_mod_cast h_le_hyp_3652
  have h_lt_hyp_1482 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have h_lt_hyp_894 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos h_lt_hyp_2194 (by linarith))
  have h_le_hyp_10326 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h_step_hyp_20148 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤ 1 / (2 * g * (cs + 1)))
      h_lt_hyp_1482.le
    rwa [one_div_mul_cancel h_lt_hyp_1482.ne'] at this
  have h_step_hyp_11380 : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h) (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have h_le_hyp_794 : ρ ≤ ρ' := by nlinarith
  have h_le_hyp_11490 : (1 : ℝ) ≤ G' g := by
    have : (2 * g * (cs + 1) : ℕ) ≤ G' g := val_fld_5668
    have h2 : (1 : ℝ) ≤ ((2 * g * (cs + 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (Nat.mul_pos two_pos hg) (Nat.succ_pos cs))
    exact h2.trans (by exact_mod_cast this)
  have val_fld_6034 : G N ≤ G' g := (Nat.le_mul_of_pos_left _ (by omega)).trans hL2
  refine ⟨ρ, ?_, ?_⟩
  ·
    have h_ne_zero_hyp_712 : (0 : ℝ) ≤ G' g := by linarith
    rw [hρ, mul_min_of_nonneg _ _ h_ne_zero_hyp_712, mul_min_of_nonneg _ _ h_ne_zero_hyp_712]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ h_lt_hyp_1482, one_mul]
      exact_mod_cast val_fld_5668
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * G N : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left h_step_hyp_42170 (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' h_eq_hyp_6070 h_step_hyp_14332
  have h_lt_hyp_1466 : 0 ≤ J := by
    have h1 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (G' g)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.IsLogPrimeEqPred)) h_lt_hyp_894.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, matrix_linear_eq_lem_10524, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_986 witt_subspace_eq_of_mvpoly_poly_lem_350 cancel hG bound short den num e u n k a a' κ E g c₀ W Γ
    k' (G' g) (1 / g) ρ ρ' hn hg hden hnum (by omega) (by omega) hc₀ rfl rfl le_rfl h_le_hyp_10960 (by exact_mod_cast h_le_hyp_11490)
    val_fld_6034 h_lt_hyp_894 h_le_hyp_10326 h_step_hyp_20148 h_step_hyp_11380 h_le_hyp_794 hr₀ F J γ' c z τ M hP hγ' h_eq_hyp_6070 h_step_hyp_14332
  exact ⟨H, hH, hhom, fun i => (matrix_linear_eq_lem_10524 i).trans (mul_le_mul_of_nonneg_right hr₀r h_lt_hyp_1466), matrix_linear_eq_of_mvpoly_poly_lem_12⟩

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
