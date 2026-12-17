module

public import Proofs.Measure.MeasureEventuallyFilterLe44
public import Proofs.Matrix.MatrixDetLog5
public import Proofs.Matrix.MatrixDetCoprimeEq2
public import Proofs.Prime.PrimeCoprimeLogEq5
public import Proofs.Measure.MeasureMatrixSubmoduleLe6
public import Proofs.Finset.LogFinsetSumLe13

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs263
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

variable {A : aux_sym_279} (d : AuxNs273 A)

theorem log_le_lem_693 {R₀ R₁ n : ℕ} (hR₀ : 1 ≤ R₀) (hR₁ : 1 ≤ R₁) (hn : n = 3 * R₀ + R₁) :
    Real.log 2 * (4 * R₁ * (n + R₀)) + aux_sym_9945 (2 * n + 2 * R₁) +
        2 * R₁ * (160 * (R₀ : ℝ) ^ 2 * Real.log (2 * R₀) + 3 * aux_sym_9945 (4 * R₀ + 3)) +
        3 * aux_sym_9945 ((2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) +
        Real.log 2 * (R₁ * n) + 200 * (n : ℝ) ^ 2 * Real.log (2 * n) +
        90 * (2 * (n : ℝ)) ^ 2 * Real.log (2 * 1 * (2 * n)) ≤
      777 * (n : ℝ) ^ 3 * Real.log (2 * n) := by
  have h_step_29335 : 4 ≤ n := by omega
  have hnr : (4 : ℝ) ≤ n := by exact_mod_cast h_step_29335
  have h_step_47655 : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have h_step_36083 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hnR : (n : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have h_step_54353 : 0 ≤ Real.log (2 * (R₀ : ℝ)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 * 1 * (2 * (n : ℝ))) ≤ 2 * Real.log (2 * n) := by
    have := log_le_lem_167 (H := 1) (m := n) le_rfl (by linarith)
    simpa using this
  have m1 := AuxNs2728.aux_le_lem_5963 (m := 2 * n + 2 * R₁) (n := n) (by omega) (by nlinarith)
  have aux_sym_1112 := AuxNs2728.aux_le_lem_5963 (m := 4 * R₀ + 3) (n := R₀) hR₀ (by nlinarith)
  have aux_sym_9946 := AuxNs2728.aux_le_lem_5963 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * n + 2 * R₁)) (n := n) (by omega) (by nlinarith)
  have h_step_25146 : 0 ≤ Real.log (2 * (n : ℝ)) := le_trans aux_sym_7560 hL
  set L := Real.log (2 * (n : ℝ))
  set X := Real.log (2 * (R₀ : ℝ))
  have aux_sym_1323 : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ 8 * (n : ℝ) ^ 2 * L := by
    have : (4 * (R₁ : ℝ) * (n + R₀)) ≤ 8 * n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) h_step_25146
    linarith
  have aux_sym_1492 : Real.log 2 * (R₁ * n) ≤ (n : ℝ) ^ 2 * L := by
    have : ((R₁ : ℝ) * n) ≤ n ^ 2 := by nlinarith
    have := mul_le_mul hL this (by positivity) h_step_25146
    linarith
  have aux_sym_4257 : 2 * (R₁ : ℝ) * (160 * (R₀ : ℝ) ^ 2 * X + 3 * aux_sym_9945 (4 * R₀ + 3)) ≤ 512 * (n : ℝ) ^ 3 * L := by
    have aux_sym_6613 : 160 * (R₀ : ℝ) ^ 2 * X + 3 * aux_sym_9945 (4 * R₀ + 3) ≤ 256 * (R₀ : ℝ) ^ 2 * X := by
      push_cast at aux_sym_1112; linarith
    have hR : (R₀ : ℝ) ^ 2 * X ≤ (n : ℝ) ^ 2 * L :=
      mul_le_mul (by nlinarith) hX h_step_54353 (by positivity)
    have h1 : 2 * (R₁ : ℝ) * (256 * (R₀ : ℝ) ^ 2 * X) ≤ 2 * (n : ℝ) * (256 * ((n : ℝ) ^ 2 * L)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left aux_sym_6613 (by positivity : (0 : ℝ) ≤ 2 * R₁)
    nlinarith
  have aux_sym_9620 : (n : ℝ) ^ 2 * L ≤ (n : ℝ) ^ 3 * L / 4 := by
    have : (n : ℝ) ^ 2 * 4 ≤ n ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this h_step_25146
    linarith
  push_cast at m1 aux_sym_9946
  nlinarith

theorem aux_lem_28447 {C : ℝ} (hC : 777 ≤ C) : d.coprimeLogDef_2 C := by
  intro a b c E R₀ R₁ ν ha hab habc hcop hR₀ hR₁ hfin hrange hrows hoff
  have h : AuxNs2728.AuxNs391 a b c E R₀ R₁ ν := ⟨ha, hab, habc, hcop, hR₀, hR₁, hfin, hrange, hrows, hoff⟩
  have h_step_10213 := h.aux_sym_5734
  have h_step_15543 := h.aux_eq_lem_12829
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have aux_sym_4153 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hac : (a : ℝ) ≤ c := by exact_mod_cast (show a ≤ c by omega)
  have hca : (1 : ℚ) ≤ |((c : ℚ) / a)| := by
    rw [abs_of_pos (div_pos (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast (show 0 < a by omega)))]
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    rw [one_mul]; exact_mod_cast (show a ≤ c by omega)
  have h_step_18726 : aux_sym_10033.AuxNs2652 (E.z 0) R₀ := by simpa [hrange] using E.int 0
  have h_step_27921 := AuxNs3892.log_le_lem_195 d (hfin 0) h_step_18726 hca
  have aux_sym_5417 : Real.log |((((c : ℚ) / a : ℚ)) : ℝ)| = Real.log ((c : ℝ) / a) := by
    push_cast; rw [abs_of_pos (div_pos (by linarith) (by linarith))]
  rw [aux_sym_5417] at h_step_27921
  have hb := h.aux_sym_277 d h_step_27921
  have hab' := h.aux_sym_325 d (aux_lem_25186 d (le_refl 200))
  have hg := AuxNs6798.log_sum_le_lem_60 h.aux_sym_162 d ν (show 2 * h.aux_sym_162.aux_sym_5734 ≤ 2 * E.aux_sym_5734 by rw [h_step_15543, h_step_10213]; omega)
  have hH : h.aux_sym_162.H = 1 := rfl
  have h3 : ∑ v, -d.aux_sym_7532 ν (h.aux_sym_162.z v) = -(d.aux_sym_7532 ν (E.z 0) + d.aux_sym_7532 ν (E.z 1) + d.aux_sym_7532 ν (E.z 2)) := by
    rw [Fin.sum_univ_three]; simp only [neg_add]; rfl
  rw [hH, h3] at hg
  have hm := log_le_lem_693 hR₀ hR₁ h_step_10213
  have hlc : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have h_step_4184 : 8 * (R₁ : ℝ) ^ 2 * Real.log c ≤ 9 * (R₁ : ℝ) ^ 2 * Real.log c := by
    have : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := by positivity
    linarith
  have hL : 0 ≤ (E.aux_sym_5734 : ℝ) ^ 3 * Real.log (2 * E.aux_sym_5734) := by
    apply mul_nonneg (by positivity)
    have : (2 * (E.aux_sym_5734 : ℝ)) = ((2 * E.aux_sym_5734 : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact Real.log_natCast_nonneg _
  have aux_sym_7773 := mul_le_mul_of_nonneg_right hC hL
  push_cast at hg
  nlinarith

end aux_sym_9833.AuxNs263
