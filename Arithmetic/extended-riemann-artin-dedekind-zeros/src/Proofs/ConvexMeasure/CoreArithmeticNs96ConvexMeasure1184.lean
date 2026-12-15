module

public import Proofs.ConvexMeasure.CoreArithmeticNs96ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648
public import Proofs.CoreArithmetic.CoreArithmeticNs3484CoreArithmetic492
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogExpSqrt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130

theorem convex_measure_prop_lem_1184 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) (hF : ArtinDedekindLSeries.Filter.IsLogExistsPred34) :
    ConvexMeasureNs1532.IsConvexMeasureExistsPred36 := by
  obtain ⟨h_step_hyp_7820, C₁, hA⟩ := core_arithmetic_le_lem_514 hH hT hF
  obtain ⟨h_step_hyp_46326, C₃', h_step_hyp_34586, hB⟩ := convex_measure_le_lem_482 hH
  refine ⟨max h_step_hyp_7820 h_step_hyp_46326, max C₁ (C₃' + 1), ?_⟩
  intro ce hce β₀ cp hβ₀ h_step_hyp_11720 hcp
  obtain ⟨h_le_hyp_2460, h_step_hyp_49240, h_step_hyp_61082⟩ := combinatorics_graph_le_lem_2876 hβ₀ h_step_hyp_11720
  have h_lt_hyp_2036 : 0 < coreArithmeticDef_1720 β₀ := by linarith
  obtain ⟨C, val_fld_5610, hA1⟩ := hA ce (le_of_max_le_left hce) (coreArithmeticDef_1720 β₀) cp h_lt_hyp_2036 h_step_hyp_61082 hcp
  have h_step_hyp_41694 : 0 < cp ^ 2 / 4 := by positivity
  obtain ⟨CoreArithmeticNs3844, zmodDef_324, hB1⟩ := hB ce (le_of_max_le_right hce) β₀ (cp ^ 2 / 4) C hβ₀ h_step_hyp_11720 h_step_hyp_41694 (by linarith)
  obtain ⟨cm, abs_eq_lem_1044, h_sum_hyp_258⟩ := sum_le_lem_698
  refine ⟨cm * β₀ ^ 4 * (cp ^ 2 / 4), cp ^ 2 / 4, CoreArithmeticNs3844, by positivity, h_step_hyp_41694, ?_⟩
  intro ϑ C' A'' cg val_fld_2606
  obtain ⟨A₁, h₁, hA₁, hh₁, val_fld_2436⟩ := hB1 ϑ C' A'' cg val_fld_2606
  obtain ⟨A', h₀', h_lt_hyp_1322, hA2⟩ := hA1 ϑ A₁ val_fld_2606 hA₁
  refine ⟨max A' A₁, max h₀' h₁, lt_max_of_lt_left h_lt_hyp_1322, ?_⟩
  intro a
  obtain ⟨combinatorics_graph_le_lem_1364, coreArithmeticDef_2748, val_fld_2980⟩ := hA2 a
  obtain ⟨core_arithmetic_mem_lem_248, artinGaloisDef_92, val_fld_5392⟩ := val_fld_2436 (a + 2 + |combinatorics_graph_le_lem_1364|)
  refine ⟨core_arithmetic_mem_lem_248, max coreArithmeticDef_2748 artinGaloisDef_92, ?_⟩
  intro B
  obtain ⟨xA, val_fld_5760⟩ := val_fld_2980 B
  obtain ⟨h_mem_hyp_2718, -, val_fld_3474⟩ := val_fld_5392 B
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 (CoreArithmeticNs3484.log_le_lem_450 (xA := xA) (h_mem_hyp_2718 := h_mem_hyp_2718) (C := C)
    (cp := cp) (cr := cp ^ 2 / 4) val_fld_2606 (lt_max_of_lt_left h_lt_hyp_1322 : 0 < max h₀' h₁) (by linarith : (0 : ℝ) < A₁)
    (by linarith : (0 : ℝ) ≤ C) hβ₀)
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂ m Λ _ _ _ f e₀ G G' h_le_hyp_2434 hmn hcard h_le_hyp_860 h_step_hyp_55084 hfm he₀ hG'
  obtain ⟨hxA, hxB, hx2, diff_on_diff_exists_lem_8, h_step_hyp_5366, h_eq_hyp_7020, h_le_hyp_2696, h_step_hyp_56530, hsum⟩ := hx₀ x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have h_step_hyp_22602 : η ≤ x ^ (-h₀') := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_abs_hyp_136 : η ≤ x ^ (-h₁) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have h_le_hyp_5626 : x ^ (-(a + 2 + |combinatorics_graph_le_lem_1364|)) ≤ η :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg combinatorics_graph_le_lem_1364])).trans hη₁
  have h_le_hyp_5230 : η ≤ β₀ ^ 2 / 10 ^ 6 := hη₂.trans h_step_hyp_56530
  have hb2 : β₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hβ₀.le h_step_hyp_11720 2
  have h_le_hyp_7742 : η ≤ 1 / 100 := by norm_num at hb2; linarith
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) (h_step_hyp_5366.trans hn₁)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hnpos
    · exact h
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_le_hyp_3764 : C ≤ n := h_le_hyp_2696.trans hn₁
  obtain ⟨hs1, det_eq_lem_132, h_le_hyp_13608, h_le_hyp_1842⟩ := CoreArithmeticNs3484.log_le_lem_436 (n := (n : ℝ)) (l := Real.log x) h_le_hyp_3954 (by linarith)
  refine ⟨⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊, hs1, det_eq_lem_132, ?_⟩
  obtain ⟨hr1, h_step_hyp_61656⟩ := CoreArithmeticNs3484.core_arithmetic_le_lem_2184 hcp hn1 h_le_hyp_2434 hmn (h_step_hyp_5366.trans hn₁)
  have norm_le_lem_480 : ⌊cp * m / 2⌋₊ ≤ n := by exact_mod_cast h_step_hyp_61656
  have h_step_hyp_15620 : 1 ≤ Real.log x := by linarith
  have h_le_hyp_4560 : e₀ ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
    have h1 : (e₀ : ℝ) ≤ n * Real.log x ^ 2 :=
      le_trans (by exact_mod_cast Nat.le_add_right e₀ ((G + 1) * m)) he₀
    have h2 : Real.log x ^ 2 ≤ Real.log x ^ 3 := pow_le_pow_right₀ h_step_hyp_15620 (by norm_num)
    have h3 : (e₀ : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by
      linarith [mul_le_mul_of_nonneg_left h2 hnpos.le, h_le_hyp_13608]
    exact_mod_cast h3
  obtain ⟨N₁, eq, eq₁, hN₁, h_step_hyp_10956, h_le_hyp_3394, heqs, hseq, h_step_hyp_19822, h_le_hyp_7178⟩ :=
    val_fld_5760 x hxA η hη₁ h_step_hyp_22602 n hn₁ hn₂ m h_le_hyp_2434 hmn Λ f e₀ _ hcard h_le_hyp_860 h_step_hyp_55084 hfm h_le_hyp_13608 h_le_hyp_1842 h_le_hyp_4560
  haveI : Nonempty (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₁) := by
    obtain ⟨ℓ⟩ := (inferInstance : Nonempty Λ)
    exact ⟨(⟨(ℓ, Fin.last m), by simp⟩, ⟨0, hN₁⟩)⟩
  have hΦ := CoreArithmeticNs3484.card_abs_le_lem_26 (r := ⌊cp * m / 2⌋₊) hx2 hcard h_step_hyp_10956 hmn hn1 hn₂
  have h_log_le_hyp_540 : Real.log x ≤ Real.log x ^ 3 := by
    simpa using pow_le_pow_right₀ h_step_hyp_15620 (show 1 ≤ 3 by norm_num)
  have h_log_le_hyp_960 : (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq := by
    linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_540 hnpos.le, mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 hnpos.le, hseq, h_le_hyp_13608]
  have h_log_le_hyp_1178 : (eq : ℝ) ≤ ⌈(n : ℝ) * Real.log x ^ 3 / Real.log 2⌉₊ := by exact_mod_cast heqs
  have h_log_le_hyp_16 : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 := h_log_le_hyp_1178.trans h_le_hyp_1842
  obtain ⟨h_step_hyp_44478, M', h_step_hyp_3376, hM', hNM, h2h, h_ne_zero_hyp_1798, hW⟩ :=
    val_fld_3474 x hxB η h_le_hyp_5626 h_abs_hyp_136 n hn₁ hn₂ ⌊cp * m / 2⌋₊ (ArtinGaloisNs2458 m ⌊cp * m / 2⌋₊ Λ × Fin N₁)
      (coreArithmeticDef_340 (m := m) (r := ⌊cp * m / 2⌋₊) (N₁ := N₁) f) eq eq₁ G' hr1 norm_le_lem_480 hΦ hG' h_log_le_hyp_960 h_log_le_hyp_16 h_le_hyp_3394 h_step_hyp_19822
  have h_le_hyp_10480 : 10 ^ 6 / β₀ ≤ (⌊cp * m / 2⌋₊ : ℝ) := by
    have := (div_le_iff₀ h_step_hyp_41694).1 (h_eq_hyp_7020.trans hn₁)
    linarith
  refine ⟨⌊cp * m / 2⌋₊, coreArithmeticDef_2400 (coreArithmeticDef_1720 β₀) ⌊cp * m / 2⌋₊ h_step_hyp_44478, M', coreArithmeticDef_484 η (coreArithmeticDef_1720 β₀) ⌊cp * m / 2⌋₊ h_step_hyp_44478,
    logDef_48 η (coreArithmeticDef_1720 β₀), h_step_hyp_3376, hr1, norm_le_lem_480, ?_, hM', hNM, fun t k => combinatorics_graph_ne_zero_lem_202 _ _ _ _ t k,
    combinatorics_graph_prop_lem_780 h_lt_hyp_1032 h_lt_hyp_2036.le h_step_hyp_61082, log_abs_le_lem_148 h_lt_hyp_1032 h_step_hyp_61082, abs_le_lem_220 h_lt_hyp_1032 h_le_hyp_7742 h_lt_hyp_2036.le h_step_hyp_61082,
    fun t k hk => combinatorics_graph_le_lem_2106 h_lt_hyp_1032 h_lt_hyp_2036.le h_step_hyp_49240 h_step_hyp_61082 t k hk, ?_, h_ne_zero_hyp_1798, ?_⟩
  · unfold coreArithmeticDef_2400
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  · calc cm * β₀ ^ 4 * (cp ^ 2 / 4) * n = cm * β₀ ^ 4 * (cp ^ 2 / 4 * n) := by ring
      _ ≤ cm * β₀ ^ 4 * ⌊cp * m / 2⌋₊ := mul_le_mul_of_nonneg_left hr1 (by positivity)
      _ ≤ _ := h_sum_hyp_258 hβ₀ h_step_hyp_11720 h_lt_hyp_1032 h_le_hyp_5230 h_le_hyp_10480 h2h
  intro w sc h E ρ o ε lo U δ hS h_step_hyp_39998
  have hSA : ConvexMeasureNs1532.LogStruct46 ce coreArithmeticDef_2748 B x sc h := core_arithmetic_prop_lem_3648 hx1 (le_max_left _ _) hS
  have hSB : ConvexMeasureNs1532.LogStruct46 ce artinGaloisDef_92 B x sc h := core_arithmetic_prop_lem_3648 hx1 (le_max_right _ _) hS
  obtain ⟨h_log_hyp_354, val_fld_2744⟩ := hW w sc h hSB h_step_hyp_39998
  refine ⟨h_log_hyp_354, ?_⟩
  intro h_step_hyp_4904 h_le_hyp_810 hρ hlo hU hε ho hδ hL
  subst hlo
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_prime_mem_hyp_6 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864 _
  have hL' := CoreArithmeticNs3484.core_arithmetic_prop_lem_492 (o' := sc.T ^ (-(7 / 10 : ℝ))) (ε' := (n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (U' := sc.T ^ (1 / 1000 : ℝ) / 4) (δ' := x ^ (-max A' A₁)) ho hε hU hδ hL
  have h_le_hyp_14570 : (n : ℝ) ^ (-max C₁ (C₃' + 1)) ≤ (n : ℝ) ^ (-C₁) :=
    Real.rpow_le_rpow_of_exponent_le h_le_hyp_3954 (neg_le_neg (le_max_left _ _))
  have h_mvpoly_poly_ne_zero_hyp_20 : x ^ (-max A' A₁) ≤ x ^ (-A') :=
    Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _))
  obtain ⟨S, ζ, hζ, h_step_hyp_47996⟩ := h_le_hyp_7178 w sc h E ρ (sc.T ^ (-(7 / 10 : ℝ))) ((n : ℝ) ^ (-max C₁ (C₃' + 1)))
    (sc.T ^ (1 / 1000 : ℝ) / 4) (x ^ (-max A' A₁)) hSA h_step_hyp_39998 h_step_hyp_4904 h_le_hyp_810 hρ le_rfl (by linarith)
    (Real.rpow_nonneg val_fld_2864 _) le_rfl (Real.rpow_nonneg hnpos.le _) h_le_hyp_14570 (Real.rpow_nonneg hx0.le _) h_mvpoly_poly_ne_zero_hyp_20 hL'
  have h_le_hyp_12628 : C * x ^ (-max A' A₁) + x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) := by
    have h1 : x ^ (-max A' A₁) ≤ x ^ (-A₁) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ C), hsum]
  have h_step_hyp_17690 : x ^ (-(A₁ / 3)) ≤ x ^ (-(A₁ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_hyp_6340 : C * (n : ℝ) ^ (-max C₁ (C₃' + 1)) + x ^ (-(A₁ / 3)) ≤ (n : ℝ) ^ (-C₃') + x ^ (-(A₁ / 3)) := by
    have := CoreArithmeticNs3484.schemes_curves_le_lem_58 h_le_hyp_3954 h_le_hyp_3764 (le_max_right C₁ (C₃' + 1)) (by linarith)
    linarith
  revert S
  rw [show (3 * (sc.n : ℝ) * Real.log sc.Y) = 3 * (n : ℝ) * Real.log sc.Y by rw [h_step_hyp_39998]]
  intro S h_step_hyp_47996
  exact val_fld_2744 E _ _ _ _ (sc.T ^ (1 / 1000 : ℝ) / 4 / 2) _ _ _ S ζ h_step_hyp_4904 h_le_hyp_810 le_rfl le_rfl le_rfl le_rfl
    (by linarith) (by linarith) h_le_hyp_12628 h_step_hyp_17690 hζ h_step_hyp_6340 h_step_hyp_47996

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96
