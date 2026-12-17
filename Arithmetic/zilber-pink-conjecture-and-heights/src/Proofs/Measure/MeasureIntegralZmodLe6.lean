module

public import Proofs.Matrix.MatrixSubmoduleZmodEq5
public import Proofs.Measure.MeasureIntegrableIntegralLe89
public import Proofs.Measure.MeasureIntegralMatrixLe6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

theorem dist_nnreal_le_lem_9 {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q)
    {u u' : ℤ} (h_step_22072 : ((P : ℕ) : ℤ) ∣ u - u') (hu : D.aux_sym_10349 ((u : ℚ), 1)) (hu' : D.aux_sym_10349 ((u' : ℚ), 1)) :
    dist ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728))
        ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * aux_sym_83 P D.aux_sym_228 (u : ZMod P) q / (q * k) + 20 * (R₀ + 1)) := by
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i, hi⟩ := integral_le_lem_25 P D u hq (R₀ + 1)
  generalize h_step_2211 : u + ((P : ℕ) : ℤ) * ((i : ℕ) : ℤ) = s at hi
  generalize h_step_23368 : (∫ a, iInfDef_5 P (D.aux_sym_228.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at hi
  have hI0 : 0 ≤ I := by
    rw [← h_step_23368]
    exact MeasureTheory.integral_nonneg fun a => aux_le_lem_9908 P _ _ _
  have h_step_17208 : (0 : ℝ) ≤ 4 * R₀ + 2 * I / k := by positivity
  have side : ∀ t : ℤ, D.aux_sym_10349 ((t : ℚ), 1) → ((P : ℕ) : ℤ) ∣ s - t →
      dist ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((t : ℚ), 1)).aux_sym_2728))
        ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_2728)) ^ 2 ≤ 4 * R₀ + 2 * I / k := by
    intro t ht hP
    by_cases hst : s = t
    · subst hst
      simpa using h_step_17208
    · rw [← h_step_23368]
      exact integral_dist_le_lem_9 P D hk hR hst hP ht
  have hu1 : ((P : ℕ) : ℤ) ∣ s - u := ⟨(i : ℕ), by rw [← h_step_2211]; ring⟩
  have hu2 : ((P : ℕ) : ℤ) ∣ s - u' := by
    have : s - u' = (s - u) + (u - u') := by ring
    rw [this]
    exact dvd_add hu1 h_step_22072
  have ha := side u hu hu1
  have hb := side u' hu' hu2
  have h_step_35581 := dist_triangle_right ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728))
    ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728))
    ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_2728))
  have aux_sym_6653 := dist_nonneg (x := (A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728))
    (y := (A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728))
  have ha0 := dist_nonneg (x := (A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728))
    (y := (A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_2728))
  have aux_sym_989 := dist_nonneg (x := (A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728))
    (y := (A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_2728))
  generalize dist ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728))
    ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728)) = d at h_step_35581 aux_sym_6653 ⊢
  generalize dist ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u : ℚ), 1)).aux_sym_2728))
    ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_2728)) = a at h_step_35581 ha ha0
  generalize dist ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u' : ℚ), 1)).aux_sym_2728))
    ((A.pl P).aux_sym_344 ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)).aux_sym_2728)) = b at h_step_35581 hb aux_sym_989
  have hsq : d ^ 2 ≤ 4 * (4 * R₀ + 2 * I / k) := by
    have h1 : d ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ aux_sym_6653 h_step_35581 2
    nlinarith [sq_nonneg (a - b)]
  refine hsq.trans ?_
  have h_step_10213 : (D.aux_sym_5734 : ℝ) ≤ k * R₀ := by exact_mod_cast aux_le_lem_4562 D hR
  have h1 : 2 * I / k ≤ 2 * ((4 * q ^ 2 * D.aux_sym_5734 + 2 * ((R₀ + 1 : ℕ) : ℝ) * aux_sym_83 P D.aux_sym_228 (u : ZMod P) q) / q) / k := by
    gcongr
  have h2 : 2 * ((4 * q ^ 2 * D.aux_sym_5734 + 2 * ((R₀ + 1 : ℕ) : ℝ) * aux_sym_83 P D.aux_sym_228 (u : ZMod P) q) / q) / k =
      8 * q * (D.aux_sym_5734 / k) + 4 * (R₀ + 1) * aux_sym_83 P D.aux_sym_228 (u : ZMod P) q / (q * k) := by
    push_cast
    field_simp
    ring
  have h3 : (D.aux_sym_5734 : ℝ) / k ≤ R₀ := by rw [div_le_iff₀ h_step_17142]; linarith
  have h4 : 8 * (q : ℝ) * (D.aux_sym_5734 / k) ≤ 8 * q * R₀ := by gcongr
  have h5 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  nlinarith [h1, h2, h4]

end aux_sym_9833
