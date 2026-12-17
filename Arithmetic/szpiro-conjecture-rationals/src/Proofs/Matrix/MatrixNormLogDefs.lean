module

public import Proofs.Measure.MeasureIntegrableIntegral25

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4958
open aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {k : ℕ}

structure AuxNs448 (d : AuxNs273 A) (E : aux_sym_279.AuxNs3693 A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  aux_sym_9587 : ∀ v, E.aux_sym_9587 v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, aux_sym_2804 (E.z v).aux_sym_2728 = n₀

variable {E : aux_sym_279.AuxNs3693 A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

namespace AuxNs448

theorem aux_lem_68 (h : AuxNs448 d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [aux_sym_279.AuxNs3693.u, h.aux_sym_9587]

theorem aux_sym_90 (h : AuxNs448 d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.aux_sym_10349 (aux_sym_154 p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.aux_sym_378 v (aux_sym_154 p) = p.1 + (v : ℕ) * p.2 := by simp [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast, h.aux_sym_9587, aux_sym_9362, aux_sym_154]
  rw [this]
  positivity

theorem sum_le_lem_220 (h : AuxNs448 d E ρ D₀ n₀) (hF : d.logSumDef_27 C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (aux_sym_1175 : IsCoprime p.1 p.2) : ∑ v, A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) ≤
      A.aux_sym_5421 p.1 (E.aux_sym_347 (aux_sym_154 p)) (E.z 0) +
        k * (ht p * n₀ * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 + logDef_7 C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range aux_sym_1175 (h.aux_sym_90 h₁ h₂) (by simp [aux_sym_279.AuxNs3.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.aux_lem_68 0]
  simpa [mul_add] using tail

theorem sum_eq_lem_936 (h : AuxNs448 d E ρ D₀ n₀) : ∑ v, d.aux_sym_7532 (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.aux_eq_lem_2290, h.height]
end AuxNs448

theorem log_eq_lem_80 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem log_eq_lem_89 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]

theorem log_eq_zero_lem_2 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))

theorem AuxNs448.fin (h : AuxNs448 d E ρ D₀ n₀) (hF : d.logSumDef_27 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (u, 1))).aux_sym_2728 ^ 2 - k * (Real.log u * n₀ * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (u, 1))).aux_sym_2728) +
      d.D (E.aux_sym_347 (aux_sym_154 (u, 1))) - (k + 1) * D₀ - (k + 1) * logDef_7 C (k + 1) ρ E.H ≤
    A.aux_sym_5421 u (E.aux_sym_347 (aux_sym_154 (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.aux_sym_90 h₁ one_pos)
    (by simp [aux_sym_279.AuxNs3.triv])).1
  have aux_sym_6923 := h.sum_le_lem_220 hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have h_step_29011 : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [log_eq_lem_80 (by omega)]
      exact log_eq_zero_lem_2 (by omega) (by rw [h.aux_lem_68]; simp)
  rw [h_step_29011, h.sum_eq_lem_936, d.aux_eq_lem_2290] at main
  rw [log_eq_lem_80 (by omega)] at main aux_sym_6923
  linarith

theorem AuxNs448.aux_decl_208 (h : AuxNs448 d E ρ D₀ n₀) (hF : d.logSumDef_27 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (1, u))).aux_sym_2728 ^ 2 - k * (Real.log u * n₀ * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (1, u))).aux_sym_2728) +
      d.D (E.aux_sym_347 (aux_sym_154 (1, u))) - (k + 1) * D₀ - (k + 1) * logDef_7 C (k + 1) ρ E.H ≤
    d.aux_sym_8246 (E.aux_sym_347 (aux_sym_154 (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.aux_sym_90 one_pos h₂)
    (by simp [aux_sym_279.AuxNs3.triv])).2.2 0 (by rw [h.aux_sym_9587, Matrix.one_fin_two]; simp) (by simp; omega)
  have aux_sym_6923 := h.sum_le_lem_220 hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.aux_sym_5421 1 (E.aux_sym_347 (aux_sym_154 (1, u))) (E.z 0) = 0 := by
    simpa using aux_sym_279.log_le_lem_790 one_ne_zero (E.aux_sym_347 (aux_sym_154 (1, u))) (E.z 0)
  have h_step_29011 : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v aux_sym_6589 => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 aux_sym_6589).2 (Fin.ext e)
        omega
      rw [log_eq_lem_89 (by omega)]
      exact log_eq_zero_lem_2 (by omega) (by rw [h.aux_lem_68]; nlinarith)
  rw [h_step_29011, h.sum_eq_lem_936, d.aux_eq_lem_2290] at main
  rw [log_eq_lem_89 (by omega)] at main aux_sym_6923
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main aux_sym_6923
  linarith

end aux_sym_4249.AuxNs1028.AuxNs4958
