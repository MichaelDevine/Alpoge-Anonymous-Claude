module
public import Proofs.NumberField.NumberFieldPlaceFinrankNe3
public import Proofs.NumberField.NumberFieldPlaceFinrankLe63

@[expose] public section

namespace AuxNs599

open NumberField IsDedekindDomain Real Module aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

theorem log_of_finrank_lem {d : ℕ} {ε A : ℝ} (h : aux_sym_6738 d ε A) (hd : finrank ℚ F = d) :
    auxDef_907 F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx0 hx1 => h F hd x hx0 hx1

theorem log_le_lem_325 {κ c : ℝ} (habc : auxDef_907 F κ c) (hκ : 0 ≤ κ) {j : F} (hj0 : j ≠ 0)
    (hj1 : j ≠ 1728) {n M : ℕ} (aux_sym_10106 : 6 ∣ n) (hn : n ≠ 0) (hM : 0 < M) {η : ℝ}
    (hE : auxDef_3661 (auxDef_13828 n j) + auxDef_3661 (auxDef_4839 n M j) ≤ η * (ht j + 1))
    (hθ : κ * (5 / 6 + 1 / M + η) < 1) :
    ht j ≤ (κ * (log n + η + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + η)) := by
  set x : F := j / 1728 with h_step_5469
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := div_ne_zero hj0 h1728
  have hx1 : x ≠ 1 := by
    intro h
    apply hj1
    rw [h_step_5469, div_eq_one_iff_eq h1728] at h
    exact h
  have h1 := habc x hx0 hx1
  have h2 := log_le_lem_331 hj0 hj1 aux_sym_10106 hn hM
  have h3 : ht j ≤ ht x + log 1728 := by
    have := log_le_lem_177 j (n := 1728) (by norm_num)
    simpa using this
  have h_step_23956 : 0 < 1 - κ * (5 / 6 + 1 / M + η) := by linarith
  rw [le_div_iff₀ h_step_23956]
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ, mul_le_mul_of_nonneg_left hE hκ]

noncomputable def auxDef_5202 (κ : ℝ) : ℕ := ⌈36 * κ / (6 - 5 * κ)⌉₊ + 1

theorem aux_le_lem_7254 {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 6 / 5) :
    0 < auxDef_5202 κ ∧
      κ * (5 / 6 + 1 / auxDef_5202 κ + 2 / auxDef_5202 κ) ≤ 1 - (6 - 5 * κ) / 12 := by
  have hpos : 0 < 6 - 5 * κ := by linarith
  have hM : 36 * κ / (6 - 5 * κ) < (auxDef_5202 κ : ℝ) := by
    unfold auxDef_5202
    push_cast
    linarith [Nat.le_ceil (36 * κ / (6 - 5 * κ))]
  have h_step_52482 : (0 : ℝ) < auxDef_5202 κ :=
    lt_of_le_of_lt (div_nonneg (by linarith) hpos.le) hM
  refine ⟨by exact_mod_cast h_step_52482, ?_⟩
  have hlt : 36 * κ < auxDef_5202 κ * (6 - 5 * κ) := by rwa [div_lt_iff₀ hpos] at hM
  have key : 3 * κ / auxDef_5202 κ < (6 - 5 * κ) / 12 := by
    rw [div_lt_div_iff₀ h_step_52482 (by norm_num)]
    nlinarith
  have e : κ * (5 / 6 + 1 / (auxDef_5202 κ : ℝ) + 2 / auxDef_5202 κ) =
      5 * κ / 6 + 3 * κ / auxDef_5202 κ := by ring
  rw [e]
  linarith

end AuxNs599
