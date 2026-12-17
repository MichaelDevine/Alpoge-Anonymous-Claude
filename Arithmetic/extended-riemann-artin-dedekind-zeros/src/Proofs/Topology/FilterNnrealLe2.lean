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

theorem aux_le_lem_5575 (aux_sym_9258 aux_sym_10075 : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (T ε₁ : ℝ) (κ r q₁ q' : ℕ), 100 ≤ T → 0 < ε₁ → ε₁ ≤ 1 / 10 → 1 ≤ r → 1 ≤ κ → 1 ≤ q₁ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ q' → (C / ε₁) ^ (2 * r) * T ^ c ≤ q₁ →
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ q' ∧ ((aux_sym_9258 : ℝ) / ε₁) ^ (2 * r) * ((κ : ℝ) * r) ^ aux_sym_9258 * T ^ aux_sym_10075 ≤ N ∧
      (N : ℝ) * (aux_sym_9258 : ℝ) ^ r * ((κ : ℝ) * r) ^ aux_sym_9258 * T ^ 4 ≤ q' ∧
      (q₁ : ℝ) * (aux_sym_9258 : ℝ) ^ r * ((κ : ℝ) * r) ^ aux_sym_9258 * T ^ aux_sym_10075 ≤ N ∧ ((aux_sym_9258 : ℝ) / ε₁) ^ r * T ^ aux_sym_10075 ≤ q₁ := by
  refine ⟨(aux_sym_9258 : ℝ) + 1, by have : (0 : ℝ) ≤ aux_sym_9258 := Nat.cast_nonneg _; linarith, aux_sym_10075 + 5, ?_⟩
  intro C hC c hc T ε₁ κ r q₁ q' hT hε hε' hr hκ hq₁ hq' h_step_24518
  have h_step_4322 : (0 : ℝ) ≤ aux_sym_9258 := Nat.cast_nonneg _
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_9197 : (1 : ℝ) ≤ C := by linarith
  have h_step_46483 : (aux_sym_9258 : ℝ) ≤ C := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (aux_sym_9258 : ℝ) 1 := ⟨_, rfl⟩
  have hD1 : (1 : ℝ) ≤ D := hD ▸ le_max_right _ _
  have h_step_7549 : D ≤ C := hD ▸ max_le h_step_46483 aux_sym_9197
  have h_step_23823 : (aux_sym_9258 : ℝ) ≤ D := hD ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (κ : ℝ) * r := ⟨_, rfl⟩
  have h_step_9480 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA1 : (1 : ℝ) ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le h_step_9480 hr1
  have aux_sym_1386 : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  rw [Nat.cast_mul, ← hA] at hq'
  rw [← hA]
  have h_step_9419 : (1 : ℝ) ≤ C / ε₁ := by rw [le_div_iff₀ hε]; linarith
  have h_step_13241 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_50820 : T ^ aux_sym_10075 ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_22706 : ((aux_sym_9258 : ℝ) / ε₁) ^ r ≤ (C / ε₁) ^ (2 * r) :=
    (pow_le_pow_left₀ (div_nonneg h_step_4322 hε.le) (div_le_div_of_nonneg_right h_step_46483 hε.le) r).trans
      (pow_le_pow_right₀ h_step_9419 (by omega))
  have h_step_11461 : ((aux_sym_9258 : ℝ) / ε₁) ^ (2 * r) ≤ q₁ :=
    calc ((aux_sym_9258 : ℝ) / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
          pow_le_pow_left₀ (div_nonneg h_step_4322 hε.le) (div_le_div_of_nonneg_right h_step_46483 hε.le) _
      _ ≤ (C / ε₁) ^ (2 * r) * T ^ c := le_mul_of_one_le_right (by positivity) h_step_13241
      _ ≤ q₁ := h_step_24518
  have h_step_21353 : (1 : ℝ) ≤ D ^ r := one_le_pow₀ hD1
  have h_step_24139 : (1 : ℝ) ≤ A ^ aux_sym_9258 := one_le_pow₀ hA1
  have h_step_31611 : (1 : ℝ) ≤ T ^ aux_sym_10075 := one_le_pow₀ aux_sym_9572
  have h_step_14497 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_37379 : (aux_sym_9258 : ℝ) ^ r ≤ D ^ r := pow_le_pow_left₀ h_step_4322 h_step_23823 r
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (q₁ : ℝ) * D ^ r * A ^ aux_sym_9258 * T ^ aux_sym_10075 := ⟨_, rfl⟩
  have hX1 : (1 : ℝ) ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le aux_sym_1386 h_step_21353) h_step_24139) h_step_31611
  have h_step_54353 : (0 : ℝ) ≤ X := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈X⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N, by omega, ?_⟩
  have hNX : X ≤ (N : ℝ) := by rw [hN]; push_cast; linarith [Nat.le_ceil X]
  have aux_sym_4271 : (N : ℝ) ≤ 3 * X := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one h_step_54353]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = D ^ r * A ^ aux_sym_9258 * T ^ 4 := ⟨_, rfl⟩
  have aux_sym_2568 : (1 : ℝ) ≤ F := hF ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h_step_21353 h_step_24139) h_step_14497
  have h_step_7688 : 3 * X * F ≤ q' := by
    have e1 : 3 * X * F = q₁ * (D ^ r * D ^ r) * (A ^ aux_sym_9258 * A ^ aux_sym_9258) * (3 * (T ^ aux_sym_10075 * T ^ 4)) := by
      rw [hX, hF]; ring
    have aux_sym_8407 : D ^ r * D ^ r ≤ C ^ (2 * r) := by
      rw [← pow_add, two_mul]; exact pow_le_pow_left₀ (by linarith) h_step_7549 _
    have aux_sym_6691 : A ^ aux_sym_9258 * A ^ aux_sym_9258 ≤ A ^ (2 * C) := by
      rw [← pow_add, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA1
      push_cast; linarith
    have aux_sym_5404 : 3 * (T ^ aux_sym_10075 * T ^ 4) ≤ T ^ (2 * c) := by
      rw [← pow_add]
      calc 3 * T ^ (aux_sym_10075 + 4) ≤ T * T ^ (aux_sym_10075 + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ (aux_sym_10075 + 5) := by ring
        _ ≤ T ^ (2 * c) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have aux_sym_2439 : (0 : ℝ) ≤ q₁ := by linarith
    have h_step_37854 : (0 : ℝ) ≤ A := by linarith
    rw [e1]
    refine le_trans ?_ hq'
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_8407 aux_sym_2439) aux_sym_6691 (by positivity)
      (by positivity)) aux_sym_5404 (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg h_step_37854 _))
  have h_step_43276 : (0 : ℝ) ≤ A ^ aux_sym_9258 := by linarith
  have h_step_994 : (0 : ℝ) ≤ T ^ aux_sym_10075 := by linarith
  have h_step_26069 : (0 : ℝ) ≤ T ^ 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (N : ℝ) ≤ 3 * X := aux_sym_4271
      _ ≤ 3 * X * F := le_mul_of_one_le_right (by linarith) aux_sym_2568
      _ ≤ q' := h_step_7688
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h_step_11461.trans (le_mul_of_one_le_right (by linarith) h_step_21353)) h_step_43276) h_step_994
  · calc (N : ℝ) * (aux_sym_9258 : ℝ) ^ r * A ^ aux_sym_9258 * T ^ 4 = N * ((aux_sym_9258 : ℝ) ^ r * A ^ aux_sym_9258 * T ^ 4) := by ring
      _ ≤ 3 * X * F := by
          rw [hF]
          exact mul_le_mul aux_sym_4271 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_37379 h_step_43276)
            h_step_26069) (by positivity) (by linarith)
      _ ≤ q' := h_step_7688
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_step_37379 (by linarith)) h_step_43276) h_step_994
  · exact le_trans (mul_le_mul h_step_22706 h_step_50820 h_step_994 (by positivity)) h_step_24518

end aux_sym_10207.AuxNs259.AuxNs6601
