module
public import Proofs.CoreArithmetic.AbelianHeightsNs156PolynomialRingsNs942

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Arithmetic2.V.EffectiveForm MatrixLinearNs1572

private theorem polynomial_rings_eq_lem_4230 {x y : ℝ} {a b c d e f : ℚ} (diff_det_eq_of_matrix_lem_6 : a * d - b * c ≠ 0)
    (h₁ : (a : ℝ) * x + b * y = e) (h₂ : (c : ℝ) * x + d * y = f) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  have hdet' : (a : ℝ) * d - b * c ≠ 0 := by exact_mod_cast diff_det_eq_of_matrix_lem_6
  refine ⟨(e * d - b * f) / (a * d - b * c), (a * f - c * e) / (a * d - b * c), ?_, ?_⟩
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination d * h₁ - b * h₂
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination a * h₂ - c * h₁

private theorem polynomial_rings_eq_lem_3362 {P : Fin 4 → ℚ × ℚ} {i j k : Fin 4}
    (hc : ((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0)
    {x y : ℝ} (h : ∀ l, ∃ t : ℚ, (x - (P l).1) ^ 2 + (y - (P l).2) ^ 2 = (t : ℝ) ^ 2) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  obtain ⟨convexMeasureDef_126, hi⟩ := h i
  obtain ⟨norm_abs_exists_lem_4, hj⟩ := h j
  obtain ⟨idealDef_134, hk⟩ := h k
  refine polynomial_rings_eq_lem_4230 (a := 2 * ((P j).1 - (P i).1)) (b := 2 * ((P j).2 - (P i).2))
    (c := 2 * ((P k).1 - (P i).1)) (d := 2 * ((P k).2 - (P i).2))
    (e := convexMeasureDef_126 ^ 2 - norm_abs_exists_lem_4 ^ 2 + (P j).1 ^ 2 + (P j).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (f := convexMeasureDef_126 ^ 2 - idealDef_134 ^ 2 + (P k).1 ^ 2 + (P k).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (by contrapose! hc; linear_combination hc / 4) ?_ ?_
  · push_cast
    linear_combination hi - hj
  · push_cast
    linear_combination hi - hk

private theorem polynomial_rings_prop_lem_370 {e : ℕ} {x y : ℚ} (h : Exceptional e ![x, y]) :
    Exceptional e ![(x : ℝ), (y : ℝ)] := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have core_arithmetic_eq_lem_15176 : ![(x : ℝ), (y : ℝ)] = algebraMap ℚ ℝ ∘ ![x, y] := by
    ext i; fin_cases i <;> simp
  rw [core_arithmetic_eq_lem_15176, MvPolynomial.aeval_algebraMap_apply, hz, map_zero]

private def polynomialRingsDef_246 : Fin 4 → ℚ × ℚ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem polynomial_rings_eq_lem_7138 : IsCoreArithmeticEqPred1840 := by
  intro B hB
  have hR : CoreArithmeticFieldNs30 B := by
    intro g P hP ⟨i, j, k, hc⟩ hg x y h
    obtain ⟨x₀, y₀, rfl, rfl⟩ := polynomial_rings_eq_lem_3362 hc h
    refine polynomial_rings_prop_lem_370 (hB g P hP hg x₀ y₀ fun l ↦ ?_)
    obtain ⟨t, ht⟩ := h l
    exact ⟨t, by exact_mod_cast ht⟩
  refine ⟨hR, fun x y h₀ h₁ h₂ h₃ ↦ hR 1 polynomialRingsDef_246 ?_ ⟨0, 1, 2, by simp [polynomialRingsDef_246]⟩
    ?_ x y fun i ↦ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [polynomialRingsDef_246]
  · intro i
    fin_cases i <;> simp [polynomialRingsDef_246, AbelianHeightsFieldNs6]
  · fin_cases i <;> simpa [polynomialRingsDef_246]

end Corollaries.AbelianHeightsNs156
