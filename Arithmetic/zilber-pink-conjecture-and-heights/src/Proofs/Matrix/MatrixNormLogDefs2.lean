module
public import Proofs.Measure.MeasureIntegrableIntegralLe53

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

private theorem aux_eq_zero_lem_749 (y z : A.M.F) : A.aux_sym_5421 1 y z = 0 := by
  have h0 : ∀ ℓ : Nat.Primes, A.logNnrealDef ℓ 1 y z = 0 := fun ℓ => by
    simp only [aux_sym_279.logNnrealDef, padicValInt.one, Nat.cast_zero, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_9762.aux_lem_1131, aux_sym_9762.aux_eq_zero_lem_492,
      mul_zero]
  simp only [aux_sym_279.aux_sym_5421, h0, finsum_zero]

namespace AuxNs448

theorem aux_lem_68 (h : AuxNs448 d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [aux_sym_279.AuxNs3693.u, h.aux_sym_9587 v]

theorem aux_sym_90 (h : AuxNs448 d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.aux_sym_10349 (aux_sym_154 p) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : ((p.1 : ℤ) : ℚ) = 0 := congrArg Prod.fst h0
    exact h₁.ne' (by exact_mod_cast h1)
  · have pos : (0 : ℤ) < p.1 + (v : ℕ) * p.2 := by positivity
    have hq : (0 : ℚ) < p.1 + (v : ℕ) * p.2 := by exact_mod_cast pos
    simpa [aux_sym_10033.AuxStruct29.aux_sym_378, E.cast v, h.aux_sym_9587 v, aux_sym_154] using hq.ne'

theorem sum_le_lem_220 (h : AuxNs448 d E ρ D₀ n₀) (hF : d.logSumDef_27 C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (aux_sym_1175 : IsCoprime p.1 p.2) : ∑ v, A.aux_sym_5421 (E.u v p) (E.aux_sym_347 (aux_sym_154 p)) (E.z v) ≤
      A.aux_sym_5421 p.1 (E.aux_sym_347 (aux_sym_154 p)) (E.z 0) +
        k * (ht p * n₀ * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 p)).aux_sym_2728 + logDef_7 C (k + 1) ρ E.H) := by
  obtain ⟨-, aux_sym_805, -⟩ := hF E ρ p (.triv A) h.range aux_sym_1175 (h.aux_sym_90 h₁ h₂) (by simp [aux_sym_279.AuxNs3.triv])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h.aux_lem_68 0 p]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  gcongr
  refine (Finset.sum_le_sum fun v _ => (aux_sym_805 v).trans_eq (by rw [h.norm v])).trans_eq ?_
  simp [Finset.card_erase_of_mem, mul_add]

theorem sum_eq_lem_936 (h : AuxNs448 d E ρ D₀ n₀) : ∑ v, d.aux_sym_7532 (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.aux_eq_lem_2290, h.height]
end AuxNs448

theorem log_eq_lem_80 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by
  simp [ht, max_eq_left hu]
theorem log_eq_lem_89 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by
  simp [ht, max_eq_right hu]

theorem log_eq_zero_lem_2 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  have le : (u : ℝ) ≤ |(m : ℝ)| := (by exact_mod_cast hm : ((u : ℤ) : ℝ) ≤ m).trans (le_abs_self _)
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log pos le))

theorem AuxNs448.fin (h : AuxNs448 d E ρ D₀ n₀) (hF : d.logSumDef_27 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (u, 1))).aux_sym_2728 ^ 2 - k * (Real.log u * n₀ * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (u, 1))).aux_sym_2728) +
      d.D (E.aux_sym_347 (aux_sym_154 (u, 1))) - (k + 1) * D₀ - (k + 1) * logDef_7 C (k + 1) ρ E.H ≤
    A.aux_sym_5421 u (E.aux_sym_347 (aux_sym_154 (u, 1))) (E.z 0) := by
  have hu1 : 1 ≤ u := by omega
  have h₁ : (0 : ℤ) < ((u : ℤ), (1 : ℤ)).1 := by
    simp only
    omega
  have aux_sym_1175 : IsCoprime ((u : ℤ), (1 : ℤ)).1 ((u : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  obtain ⟨low, -, -⟩ := hF E ρ ((u : ℤ), 1) (.triv A) h.range aux_sym_1175 (h.aux_sym_90 h₁ one_pos)
    (by simp [aux_sym_279.AuxNs3.triv])
  have up := h.sum_le_lem_220 hF h₁ one_pos aux_sym_1175
  have h_step_29011 : ∑ v, max (ht ((u : ℤ), 1) - Real.log |((E.u v ((u : ℤ), 1) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [log_eq_lem_80 hu1, h.aux_lem_68]
      exact log_eq_zero_lem_2 hu1 (by simp)
  rw [h_step_29011, h.sum_eq_lem_936, d.aux_eq_lem_2290, log_eq_lem_80 hu1] at low
  rw [log_eq_lem_80 hu1] at up
  linarith

theorem AuxNs448.aux_decl_208 (h : AuxNs448 d E ρ D₀ n₀) (hF : d.logSumDef_27 C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (1, u))).aux_sym_2728 ^ 2 - k * (Real.log u * n₀ * aux_sym_2804 (E.aux_sym_347 (aux_sym_154 (1, u))).aux_sym_2728) +
      d.D (E.aux_sym_347 (aux_sym_154 (1, u))) - (k + 1) * D₀ - (k + 1) * logDef_7 C (k + 1) ρ E.H ≤
    d.aux_sym_8246 (E.aux_sym_347 (aux_sym_154 (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have hu1 : 1 ≤ u := by omega
  have h₂ : (0 : ℤ) < ((1 : ℤ), (u : ℤ)).2 := by
    simp only
    omega
  have aux_sym_1175 : IsCoprime ((1 : ℤ), (u : ℤ)).1 ((1 : ℤ), (u : ℤ)).2 := isCoprime_one_left
  have aux_sym_6713 : E.aux_sym_9587 0 = 1 := by rw [h.aux_sym_9587, Matrix.one_fin_two]; simp
  obtain ⟨-, -, aux_sym_7233⟩ := hF E ρ ((1 : ℤ), u) (.triv A) h.range aux_sym_1175 (h.aux_sym_90 one_pos h₂)
    (by simp [aux_sym_279.AuxNs3.triv])
  have low := aux_sym_7233 0 aux_sym_6713 (by simp only [Int.natAbs_one, Int.natAbs_natCast]; omega)
  have up := h.sum_le_lem_220 hF one_pos h₂ aux_sym_1175
  have h_step_29011 : ∑ v with v ≠ 0, max (ht ((1 : ℤ), (u : ℤ)) - Real.log |((E.u v ((1 : ℤ), u) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v aux_sym_6589 => by
      have v1 : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 aux_sym_6589).2 (Fin.ext (by simp [e]))
        omega
      rw [log_eq_lem_89 hu1, h.aux_lem_68]
      exact log_eq_zero_lem_2 hu1 (by simp only; nlinarith)
  have x : ((((1 : ℤ), (u : ℤ)).2 : ℚ) / (((1 : ℤ), (u : ℤ)).1 : ℚ)) = (u : ℚ) := by simp
  rw [h_step_29011, h.sum_eq_lem_936, d.aux_eq_lem_2290, log_eq_lem_89 hu1, x] at low
  rw [log_eq_lem_89 hu1, aux_eq_zero_lem_749] at up
  linarith

end aux_sym_4249.AuxNs1028.AuxNs4958
