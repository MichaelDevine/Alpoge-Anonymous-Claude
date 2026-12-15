module
public import Proofs.WittSubspace.CurveReductionDiscrSubmoduleLe
public import Proofs.CombinatoricsGraph.CurveReductionLogSumEq
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3446Part2
public import Proofs.CoreArithmetic.CurveReductionCombinatoricsGraphNs782
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticExistsPart2

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement
open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {i b g d : ℕ} {X : SchemesCurvesNs262 g d}

theorem SchemesCurvesNs262.CoreArithmeticNs76.core_arithmetic_exists_lem_66 (hG : CoreArithmeticNs3170 G) (hg : g ≤ G^[i] b) (hd : d ≤ G^[i] b) {B : ℝ}
    (hB : 0 ≤ B) (h : X.CoreArithmeticNs76 B) : ∃ e, X.CoreArithmeticNs26 ((G^[i + 20] b : ℕ) * (B + X.size)) e := by
  obtain ⟨Λ, Λ', N, N', n', f, lam, f', h_step_hyp_60558, hf, hf', hloc, hΛ, hN, hmul, val_fld_4140, h_norm_lt_hyp_6⟩ := h
  have h_exists_hyp_210 := witt_subspace_prop_of_inf_place_submodule_lem hB hf hf' hΛ hN hmul val_fld_4140 h_norm_lt_hyp_6
  obtain ⟨N₀, hN₀, h_step_hyp_25414, hidx⟩ := hf.index
  obtain ⟨P, hP, h_mem_hyp_2074, h_eq_hyp_8408⟩ := discr_submodule_le_of_finrank_lem hG X.finrank_eq hd hf.mem hN₀ hidx
  set L : ℕ := G^[i + 10] b with hL
  set T : ℕ := G^[i + 15] b with hT
  have hm : 8 * g - 8 ≤ L := hG.up (core_arithmetic_le_lem_3288 hG hg) (by omega)
  have hn : 7 * (g - 1) ≤ L :=
    hG.up (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num)) (hG.up (hG.combinatorics_graph_le_lem_32 hg) (by omega))) (by omega)
  have h_eq_hyp_32 : 9 ≤ L := hG.up (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num)) (by omega)
  have hC : T * (8 * L) ≤ G^[i + 20] b :=
    hG.up (hG.tensor_liouville_le_lem_8 (le_refl T) (hG.up (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 8) (by norm_num)) (le_refl L))
      (by omega))) (by omega)
  have h_mem_hyp_258 : (T : ℝ) * (8 * L) ≤ (G^[i + 20] b : ℕ) := by exact_mod_cast hC
  have h_le_hyp_10594 : ((8 * g - 8 : ℕ) : ℝ) ≤ L := by exact_mod_cast hm
  have h_le_hyp_9100 : (9 : ℝ) ≤ L := by exact_mod_cast h_eq_hyp_32
  have hsize : 1 ≤ X.size := abelian_heights_le_of_prime_spectrum_lem_32 _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := discr_log_le_of_prime_spectrum_lem _
  have diff_on_diff_exists_lem_8 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact h_step_hyp_25414
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have h_le_hyp_4022 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  set B₁ := (2 * m + 8) * B + L * (B + X.size)
  have h_le_hyp_9908 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have h_step_hyp_1086 : ∀ j a, ht (P j a) ≤ B₁ := fun j a =>
    (hP j a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) h_le_hyp_4022])
  have he := CombinatoricsGraphNs914.sum_eq_lem_1878 (i := i + 10) hG (h_exists_hyp_210.mono h_le_hyp_9908) hm hn (by positivity) h_step_hyp_1086
  refine ⟨fun j => ∑ a, P j a • f a, ⟨⟨h_eq_hyp_8408.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ 8 * L * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg h_le_hyp_4022 hB, mul_nonneg h_le_hyp_4022 (by linarith : (0 : ℝ) ≤ X.size)]
    have val_fld_2864 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    show (T : ℝ) * (B₁ + 1) ≤ _
    calc (T : ℝ) * (B₁ + 1) ≤ T * (8 * L * (B + X.size)) := mul_le_mul_of_nonneg_left h1 val_fld_2864
      _ = T * (8 * L) * (B + X.size) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h_mem_hyp_258 (by linarith)
  · obtain ⟨hle, h_step_hyp_32146⟩ := hloc l hl
    exact matrix_linear_eq_of_ideal_submodule_lem h_mem_hyp_2074 hle (fun c hc h hh => (X.place l hl).schemes_curves_mem_lem_38 hc hh) h_step_hyp_32146

theorem CoreArithmeticNs1590.core_arithmetic_exists_lem_66 (hG : CoreArithmeticNs3170 G) (h : CoreArithmeticNs1590 G) (hg₂ : 2 ≤ g) (hg : g ≤ G^[i] b)
    (hd : d ≤ G^[i] b) (hX : X.IsIdealLePred8 (wittSubspaceDef_332 g)) (he : ∃ J e, X.CoreArithmeticNs26 J e) :
    ∃ e, X.CoreArithmeticNs26 ((G^[i + 30] b : ℕ) * X.size) e := by
  obtain ⟨J, e, h_step_hyp_48280⟩ := he
  set C₀ : ℕ := G^[i + 20] b with hC₀
  set b' : ℕ := G^[i + 23] b with hb'
  have h_le_hyp_11528 : 1 ≤ C₀ := hG.up (hG.matrix_linear_le_lem_14 (i := i)) (by omega)
  have hm : 4 * C₀ ≤ b' := hG.up (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i + 19) (by norm_num)) (hG.up le_rfl (by omega)))
    (by omega)
  have h_step_hyp_7972 : G b' = G^[i + 24] b := (Function.iterate_succ_apply' G (i + 23) b).symm
  have h_le_hyp_11588 : 4 * C₀ ≤ G^[i + 24] b := hm.trans (hG.core_arithmetic_le_lem_2330 (by omega) le_rfl)
  have hgb : g ≤ b' := hG.up hg (by omega)
  have hdb : d ≤ b' := hG.up hd (by omega)
  have hsize : 1 ≤ X.size := abelian_heights_le_of_prime_spectrum_lem_32 _
  have h_lt_hyp_1728 : (1 : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast (hG.up (hG.matrix_linear_le_lem_14 (i := i)) (by omega) :
    1 ≤ G^[i + 24] b)
  have h_finrank_le_hyp_52 : ((4 * C₀ : ℕ) : ℝ) ≤ (G^[i + 24] b : ℕ) := by exact_mod_cast h_le_hyp_11588
  have h_le_hyp_2300 : (1 : ℝ) ≤ C₀ := by exact_mod_cast h_le_hyp_11528
  obtain ⟨J', hJ', e', matrix_linear_eq_zero_lem_1192⟩ := core_arithmetic_exists_lem_70 (P := fun J => ∃ e, X.CoreArithmeticNs26 J e)
    (B := (G^[i + 24] b : ℕ) * X.size) (by positivity) ⟨J, e, h_step_hyp_48280⟩ fun J ⟨e, he⟩ matrix_eq_zero_lem_168 => by
      have h_eq_hyp_5164 : (G b' : ℝ) * X.size ≤ J := by rw [h_step_hyp_7972]; exact matrix_eq_zero_lem_168
      have h_step_hyp_48842 := h g d (4 * C₀) b' hg₂ (by omega) hgb hdb hm X hX J e he h_eq_hyp_5164
      have h4 : (4 * C₀ : ℝ) * X.size ≤ J := by
        push_cast at h_finrank_le_hyp_52
        nlinarith
      have h_lt_hyp_1466 : 0 ≤ J := le_trans (by positivity) h4
      obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := SchemesCurvesNs262.CoreArithmeticNs76.core_arithmetic_exists_lem_66 hG hg hd (by positivity) h_step_hyp_48842
      refine ⟨e', matrix_linear_eq_zero_lem_1192.mono ?_⟩
      have hq : (C₀ : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ)) = J / 4 := by
        push_cast
        field_simp
      calc ((G^[i + 20] b : ℕ) : ℝ) * (J / ((4 * C₀ : ℕ) : ℝ) + X.size)
          = J / 4 + C₀ * X.size := by rw [← hC₀, mul_add, hq]
        _ ≤ J / 2 := by linarith
  refine ⟨e', matrix_linear_eq_zero_lem_1192.mono (hJ'.trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))⟩
  exact_mod_cast hG.core_arithmetic_le_lem_2330 (by omega) le_rfl

end Arithmetic2.CurveReduction
