import Proofs.CoreArithmetic.CoreArithmeticUnitPart46

noncomputable section

namespace Arithmetic2.Parshin.Val.ArtinGaloisNs528

open Arithmetic2.Parshin Arithmetic2.Parshin.Val Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal

variable {k : Type} [Field k]

theorem poly_prod_eq_lem {β : Valuation k ℝ≥0} {c : k} {ρ : ℝ} (h : CoeffStruct26 β c ρ) {s : ℕ}
    (b : Fin s → k) :
    matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (∏ j, (Polynomial.X - C (b j))) c ρ = ∏ j, max ρ (matrix_linear_le_lem_4 β (c - b j)) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simpa using h.const 1
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul, h.lin, ih]

theorem poly_eq_of_sum_lem {s : ℕ} (b r : Fin s → k) (c : k) (h : ∑ i, r i = 0) :
    mvpoly_poly_exists_lem_126 b (fun i => r i * (b i - c)) = (Polynomial.X - C c) * mvpoly_poly_exists_lem_126 b r := by
  have key : ∀ i, (Polynomial.X - C c) *
      (C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))) =
      C (r i) * ∏ j, (Polynomial.X - C (b j)) +
        C (r i * (b i - c)) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j)) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - C (b j)) (Finset.mem_univ i)]
    simp only [map_mul, map_sub]
    ring
  rw [mvpoly_poly_exists_lem_126, mvpoly_poly_exists_lem_126, Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ i, C (r i) = C (∑ i, r i) from (map_sum C _ _).symm,
    h, map_zero, zero_mul, zero_add]

end Arithmetic2.Parshin.Val.ArtinGaloisNs528

namespace Arithmetic2.Parshin.Val

open ArtinGaloisNs528 Module CoreArithmeticNs3662 IntermediateField Polynomial
open scoped NNReal

open scoped Classical in
theorem artin_galois_eq_lem_4896 : IsArtinGaloisEqPred2208 := by
  intro hPL h_eq_hyp_2228 hRS h_mem_hyp_3206 h_step_hyp_43846 k K _ _ _ _ X s b hb β η hη c ρ hρ
  have h_step_hyp_36616 := hPL k β c ρ hρ
  obtain ⟨-, -, IsPolyCoeffNatDegLePred6, -⟩ := h_eq_hyp_2228 k K X s b hb
  obtain ⟨hsum, -⟩ := hRS k K X s b hb η hη
  obtain ⟨-, -, matrix_linear_mem_lem_1702, -⟩ := h_mem_hyp_3206 k K X s b hb η hη
  set r : Fin s → k := fun i => matrixLinearDef_666 X (b i) η with hr
  set P : ℝ := ∏ j, max ρ (matrix_linear_le_lem_4 β (c - b j)) with h_step_hyp_50862
  set G : ℝ := matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_exists_lem_126 b r) c ρ with hG
  have hP : 0 < P := Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  have h0 : G * P ≤ ⨆ i : Fin (deg_ne_lem X), matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((η * derivDef_8 X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ)) := by
    have := le_ciSup (f := fun i : Fin (deg_ne_lem X) =>
      matrix_linear_dvd_of_ideal_prime_lem (matrix_linear_le_lem_4 β) (mvpoly_poly_eq_lem_4 X ((η * derivDef_8 X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) (Set.finite_range _).bddAbove ⟨0, IsPolyCoeffNatDegLePred6⟩
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, pow_one] at this
    rwa [matrix_linear_mem_lem_1702, h_step_hyp_36616.mul, poly_prod_eq_lem h_step_hyp_36616] at this
  have hgs : G * ρ ^ 2 / P ≤ subsetLogPrice (matrix_linear_le_lem_4 β) X b 2 η c ρ := by
    have e : G * ρ ^ 2 / P = G * P * (ρ / P) ^ 2 := by field_simp
    rw [e, subsetLogPrice]
    exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  have hM := h_step_hyp_43846 k β s b r c ρ hρ
  constructor
  · calc (β (∑ i with β (b i - c) < ρ, r i) : ℝ) * ρ
        = (β (∑ i with β (b i - c) < ρ, r i) * P) * ρ / P := by field_simp
      _ ≤ (ρ * G) * ρ / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact mul_le_mul_of_nonneg_right hM hρ.le
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs
  · have hM' := h_step_hyp_43846 k β s b (fun i => r i * (b i - c)) c ρ hρ
    rw [poly_eq_of_sum_lem b r c hsum, h_step_hyp_36616.mul, h_step_hyp_36616.lin, sub_self, map_zero, NNReal.coe_zero,
      max_eq_left hρ.le] at hM'
    calc (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) : ℝ)
        = (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) * P) / P := by field_simp
      _ ≤ (ρ * (ρ * G)) / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact hM'
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs

end Arithmetic2.Parshin.Val
