module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs6601

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.Filter aux_sym_10207.AuxNs77

open Classical

theorem aux_le_lem_10374 (aux_sym_9327 aux_sym_9258 : ℕ) (C₁ : ℝ) : ∃ C₀ : ℝ, ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (sc : AuxStruct286) (Θ : ℝ) (r : ℕ) (ε₁ o M a : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T → 1 ≤ r → 0 < ε₁ → 0 ≤ o → 0 ≤ M →
    0 ≤ a → a ≤ 1 →
    a * ((aux_sym_9327 : ℝ) * ((aux_sym_9258 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + aux_sym_7357.aux_decl_302 sc 5 + 0 + (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) +
        aux_sym_7357.aux_decl_302 sc 7) * √M) + 2 * 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + aux_sym_7357.aux_decl_302 sc 9) * √M := by
  refine ⟨(aux_sym_9327 : ℝ) * aux_sym_9258 + (aux_sym_9327 : ℝ) * |C₁|, (3 * aux_sym_9327 + 1) ^ 19683, ?_⟩
  intro C hC c hc sc Θ r ε₁ o M a hΘ hT hr hε ho hM ha0 aux_sym_4153
  have h_step_4322 : (0 : ℝ) ≤ aux_sym_9327 := Nat.cast_nonneg _
  have h_step_20556 : (0 : ℝ) ≤ aux_sym_9258 := Nat.cast_nonneg _
  have aux_sym_9176 : 0 ≤ C := le_trans (by positivity) hC
  have h_step_14040 : (((3 * aux_sym_9327 + 1) ^ 19683 : ℕ) : ℝ) ≤ sc.T := by
    have h1 : (3 * aux_sym_9327 + 1) ^ 19683 ≤ c := hc
    have h2 : c < 100 ^ c := by
      first
        | exact Nat.lt_pow_self (by norm_num)
        | exact Nat.lt_pow_self (by norm_num) c
    have h3 : (100 : ℝ) ^ c ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
    calc (((3 * aux_sym_9327 + 1) ^ 19683 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast h1
      _ ≤ ((100 ^ c : ℕ) : ℝ) := by exact_mod_cast h2.le
      _ = (100 : ℝ) ^ c := by norm_cast
      _ ≤ Θ ^ c := h3
      _ ≤ sc.T := hT
  have aux_sym_9572 : 1 ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_1806 : ∀ k : ℕ, aux_sym_7357.aux_decl_302 sc k = sc.T ^ (-((1 / 3 : ℝ) ^ k)) := fun k => rfl
  have hmono : ∀ x y : ℝ, x ≤ y → sc.T ^ x ≤ sc.T ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 h
  have aux_sym_6595 : aux_sym_7357.aux_decl_302 sc 5 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_step_1806]; exact hmono _ _ (by norm_num)
  have h_step_33036 : aux_sym_7357.aux_decl_302 sc 7 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_step_1806]; exact hmono _ _ (by norm_num)
  have h_step_15715 : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2187 : ℝ)) := hmono _ _ (by norm_num)
  have hs0 : 0 ≤ sc.T ^ (-(1 / 2187 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have hy0 : 0 ≤ sc.T ^ ((8 : ℝ) / 19683) := Real.rpow_nonneg aux_sym_4786.le _
  have hy : (3 * (aux_sym_9327 : ℝ) + 1) ≤ sc.T ^ ((8 : ℝ) / 19683) := by
    have aux_sym_5406 : (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [← Real.rpow_mul_natCast aux_sym_4786.le,
        show (8 : ℝ) / 19683 * ((19683 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle : (3 * (aux_sym_9327 : ℝ) + 1) ^ (19683 : ℕ) ≤ (sc.T ^ ((8 : ℝ) / 19683)) ^ (19683 : ℕ) := by
      rw [aux_sym_5406]
      calc (3 * (aux_sym_9327 : ℝ) + 1) ^ (19683 : ℕ) = (((3 * aux_sym_9327 + 1) ^ 19683 : ℕ) : ℝ) := by norm_cast
        _ ≤ sc.T := h_step_14040
        _ ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ aux_sym_9572 (by norm_num)
    exact (pow_le_pow_iff_left₀ (by positivity) hy0 (by norm_num)).1 hle
  have h_step_38540 : aux_sym_7357.aux_decl_302 sc 9 = sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) := by
    rw [h_step_1806, ← Real.rpow_add aux_sym_4786]
    congr 1
    norm_num
  have hE : (aux_sym_9327 : ℝ) * (aux_sym_7357.aux_decl_302 sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + aux_sym_7357.aux_decl_302 sc 7) ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    calc (aux_sym_9327 : ℝ) * (aux_sym_7357.aux_decl_302 sc 5 + sc.T ^ (-(9 / 10 : ℝ)) + aux_sym_7357.aux_decl_302 sc 7)
        ≤ (aux_sym_9327 : ℝ) * (3 * sc.T ^ (-(1 / 2187 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) h_step_4322
      _ ≤ (3 * (aux_sym_9327 : ℝ) + 1) * sc.T ^ (-(1 / 2187 : ℝ)) := by nlinarith
      _ ≤ sc.T ^ ((8 : ℝ) / 19683) * sc.T ^ (-(1 / 2187 : ℝ)) :=
          mul_le_mul_of_nonneg_right hy hs0
      _ = aux_sym_7357.aux_decl_302 sc 9 := h_step_38540.symm
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ (r : ℝ) ^ 3 * √ε₁ := by positivity
  have hB : (0 : ℝ) ≤ (r : ℝ) ^ 2 * o := by positivity
  have h1 : (aux_sym_9327 : ℝ) * aux_sym_9258 * ((r : ℝ) ^ 3 * √ε₁) ≤ C * ((r : ℝ) ^ 3 * √ε₁) :=
    mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hC) hA
  have h2 : (aux_sym_9327 : ℝ) * C₁ * ((r : ℝ) ^ 2 * o) ≤ C * ((r : ℝ) ^ 2 * o) := by
    have hc1 : (aux_sym_9327 : ℝ) * C₁ ≤ C := by
      have : (aux_sym_9327 : ℝ) * C₁ ≤ (aux_sym_9327 : ℝ) * |C₁| := mul_le_mul_of_nonneg_left (le_abs_self _) h_step_4322
      have : (0 : ℝ) ≤ (aux_sym_9327 : ℝ) * aux_sym_9258 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hc1 hB
  have h_step_53678 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by rw [h_step_1806]; exact Real.rpow_nonneg aux_sym_4786.le _
  have hY : (aux_sym_9327 : ℝ) * ((aux_sym_9258 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + aux_sym_7357.aux_decl_302 sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + aux_sym_7357.aux_decl_302 sc 7) ≤
      C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + aux_sym_7357.aux_decl_302 sc 9 := by
    nlinarith [h1, h2, hE]
  have hR : 0 ≤ C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + aux_sym_7357.aux_decl_302 sc 9 := by
    have : 0 ≤ C * ((r : ℝ) ^ 3 * √ε₁) := mul_nonneg aux_sym_9176 hA
    have : 0 ≤ C * ((r : ℝ) ^ 2 * o) := mul_nonneg aux_sym_9176 hB
    nlinarith
  have h_step_35520 : 0 ≤ √M := Real.sqrt_nonneg _
  have h_step_9368 := mul_le_mul_of_nonneg_right hY h_step_35520
  have h_step_14193 : 0 ≤ (C * (r : ℝ) ^ 3 * √ε₁ + C * (r : ℝ) ^ 2 * o + aux_sym_7357.aux_decl_302 sc 9) * √M := mul_nonneg hR h_step_35520
  rcases le_or_gt 0 ((aux_sym_9327 : ℝ) * ((aux_sym_9258 : ℝ) * (r : ℝ) ^ 3 * √ε₁ + aux_sym_7357.aux_decl_302 sc 5 + 0 +
        (C₁ * (r : ℝ) ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + aux_sym_7357.aux_decl_302 sc 7) * √M) with h | h
  · have := mul_le_of_le_one_left h aux_sym_4153
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos ha0 h.le
    linarith

end aux_sym_10207.AuxNs259.AuxNs6601
