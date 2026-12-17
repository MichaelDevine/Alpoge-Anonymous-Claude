module
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

namespace AuxNs3019

open NumberField aux_sym_4157 Height

theorem log_le_of_number_field_lem_31 {K : Type} [Field K] [NumberField K] (a b c d x z : K)
    (aux_sym_6395 : a * d - b * c ≠ 0) :
    ht (x / z) ≤ ht ((a * x + b * z) / (c * x + d * z)) + ht a + ht b + ht c + ht d +
      Real.log 2 := by
  set X : Fin 2 × Fin 2 → K := fun P => ![a, 1] P.1 * ![-b, 1] P.2 with hX
  set Z : Fin 2 × Fin 2 → K := fun P => ![-c, 1] P.1 * ![d, 1] P.2 with aux_sym_5944
  set Y : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) → K := fun P => X P.1 * Z P.2 with hY
  have aux_sym_8036 : ∀ t : K, ![t, 1] ≠ 0 := fun t h => by simpa using congrFun h 1
  have h_step_54353 : X ≠ 0 := fun h => by simpa [hX] using congrFun h (1, 1)
  have h_step_1054 : Z ≠ 0 := fun h => by simpa [aux_sym_5944] using congrFun h (1, 1)
  have h_step_25392 : logHeight Y = logHeight₁ a + logHeight₁ b + logHeight₁ c + logHeight₁ d := by
    rw [hY, logHeight_fun_mul_eq h_step_54353 h_step_1054, hX, aux_sym_5944, logHeight_fun_mul_eq (aux_sym_8036 a) (aux_sym_8036 (-b)),
      logHeight_fun_mul_eq (aux_sym_8036 (-c)) (aux_sym_8036 d), logHeight₁_eq_logHeight a,
      logHeight₁_eq_logHeight d, ← logHeight₁_neg b, ← logHeight₁_neg c,
      logHeight₁_eq_logHeight (-b), logHeight₁_eq_logHeight (-c)]
    ring
  set f : Fin 2 × Fin 2 → (Fin 2 × Fin 2) × (Fin 2 × Fin 2) := fun P =>
    ![![((1, 1), (1, 0)), ((1, 0), (1, 1))], ![((1, 1), (0, 1)), ((0, 1), (1, 1))]] P.1 P.2 with hf
  have aux_sym_8385 : (fun j => ∑ i, (Y ∘ f) (j, i) * ![a * x + b * z, c * x + d * z] i) =
      (a * d - b * c) • ![x, z] := by
    funext j
    fin_cases j <;> simp [hY, hX, aux_sym_5944, hf, Fin.sum_univ_two] <;> ring
  have key := logHeight_linearMap_apply_le (Y ∘ f) ![a * x + b * z, c * x + d * z]
  rw [aux_sym_8385, logHeight_smul_eq_logHeight _ aux_sym_6395] at key
  have hcomp := logHeight_comp_le f Y
  rw [← logHeight₁_div_eq_logHeight, ← logHeight₁_div_eq_logHeight, totalWeight_eq_finrank,
    Nat.card_eq_fintype_card, Fintype.card_fin] at key
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [ht]
  rw [← sub_nonneg]
  have e : logHeight₁ ((a * x + b * z) / (c * x + d * z)) / (Module.finrank ℚ K : ℝ) +
      logHeight₁ a / Module.finrank ℚ K + logHeight₁ b / Module.finrank ℚ K +
      logHeight₁ c / Module.finrank ℚ K + logHeight₁ d / Module.finrank ℚ K + Real.log 2 -
      logHeight₁ (x / z) / Module.finrank ℚ K =
      (Module.finrank ℚ K * Real.log 2 + (logHeight₁ a + logHeight₁ b + logHeight₁ c +
        logHeight₁ d) + logHeight₁ ((a * x + b * z) / (c * x + d * z)) -
        logHeight₁ (x / z)) / Module.finrank ℚ K := by
    field_simp
    ring
  rw [e]
  push_cast at key
  exact div_nonneg (by linarith) hd.le

end AuxNs3019
