module
public import Proofs.CoreArithmetic.CurveReductionPointCoreArithmeticLt
public import Proofs.CoreArithmetic.CoreArithmeticNs3170CoreArithmeticLe
public import Proofs.ArtinGalois.CurveReductionPow

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic2.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
  {b : ℕ}
include hG

omit hG in
private theorem coeff_sum_mem_lem_72 {η : Frame F K} {u : K} (hu : η.LinearRecurrenceNs u) {r : ℕ} (hr0 : 0 < r)
    (hrn : r ≤ η.degree_2) :
    (η.coeffSumDef u).coeff (η.degree_2 - r) = C (-((r : F))⁻¹) *
      ∑ k ∈ Finset.range r, (η.coeffSumDef u).coeff (η.degree_2 - k) * η.artinGaloisDef_116 (u ^ (r - k)) := by
  rw [hu.coeff_sum_mem_lem_114 hrn, ← C_eq_natCast, ← mul_assoc, ← C_neg, ← C_mul]
  have : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  field_simp
  simp

theorem Frame.LinearRecurrenceNs.core_arithmetic_le_lem_6306 {η : Frame F K} {u : K} (hu : η.LinearRecurrenceNs u) (hη : η.degree_2 ≤ b)
    (h : ∀ j < η.degree_2, (coreArithmeticDef_1356 F J).witt_subspace_eq_of_mvpoly_poly_lem.size (η.artinGaloisDef_116 (u ^ (j + 1))) ≤ b) :
    (coreArithmeticDef_1356 F J).CombinatoricsGraphNs350.size (η.coeffSumDef u) ≤ jump G b := by
  set ν := coreArithmeticDef_1356 F J
  set n := η.degree_2
  have key : ∀ r, r ≤ n → ν.witt_subspace_eq_of_mvpoly_poly_lem.size ((η.coeffSumDef u).coeff (n - r)) ≤ G^[3 * r] b := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : (η.coeffSumDef u).coeff (n - 0) = 1 := by
        have hm := (η.artin_galois_eq_zero_lem_814 u).leadingCoeff
        rw [leadingCoeff, η.coeff_nat_deg_eq_lem_48] at hm
        exact hm
      rw [h1]
      exact ν.witt_subspace_eq_of_mvpoly_poly_lem.matrix_linear_le_lem_14 hG
    obtain ⟨i, hi⟩ : ∃ i, 3 * r = i + 3 := ⟨3 * r - 3, by omega⟩
    have hk : ∀ k ∈ Finset.range r, ν.witt_subspace_eq_of_mvpoly_poly_lem.size ((η.coeffSumDef u).coeff (n - k) * η.artinGaloisDef_116 (u ^ (r - k))) ≤
        G^[i + 1] b := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have h₁ : ν.witt_subspace_eq_of_mvpoly_poly_lem.size ((η.coeffSumDef u).coeff (n - k)) ≤ G^[i] b :=
        hG.up (ih k hk (by omega)) (by omega)
      have h₂ : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (η.artinGaloisDef_116 (u ^ (r - k))) ≤ G^[i] b := by
        have := h (r - k - 1) (by omega)
        rw [show r - k - 1 + 1 = r - k by omega] at this
        exact hG.core_arithmetic_le_lem_78 i this
      exact ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG h₁ h₂
    have hs := ν.witt_subspace_eq_of_mvpoly_poly_lem.log_card_sum_le_lem_2 hG (hG.core_arithmetic_le_lem_78 (i + 1) (by simpa using hrn.trans hη)) hk
    have hc : ν.witt_subspace_eq_of_mvpoly_poly_lem.size (C (-((r : F))⁻¹)) ≤ G^[i + 2] b := by
      refine (ν.core_arithmetic_le_lem_4606 _).trans ?_
      rw [ν.polynomial_rings_eq_lem_5638]
      show (coreArithmeticDef_1356 F J).size ((r : F))⁻¹ ≤ _
      rw [core_arithmetic_le_lem_1478]
      exact hG.core_arithmetic_le_lem_78 _ (((coreArithmeticDef_1356 F J).abs_le_lem_444 r).trans (hrn.trans hη))
    rw [coeff_sum_mem_lem_72 hu hr0 hrn, hi]
    exact ν.witt_subspace_eq_of_mvpoly_poly_lem.tensor_liouville_le_lem_8 hG hc hs
  have hcoeff : ∀ j, ν.witt_subspace_eq_of_mvpoly_poly_lem.size ((η.coeffSumDef u).coeff j) ≤ G^[3 * b] b := by
    intro j
    by_cases hj : j ≤ n
    · have := key (n - j) (Nat.sub_le n j)
      rw [Nat.sub_sub_self hj] at this
      exact hG.up this (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [η.coeff_nat_deg_eq_lem_48]; omega)]
      exact ν.witt_subspace_eq_of_mvpoly_poly_lem.convex_measure_le_lem_52 hG
  have IsPolyCoeffNatDegLePred6 : (η.coeffSumDef u).natDegree ≤ G^[3 * b] b := by
    rw [η.coeff_nat_deg_eq_lem_48]
    exact hG.core_arithmetic_le_lem_78 _ hη
  have hP : ν.CombinatoricsGraphNs350.size (η.coeffSumDef u) ≤ G^[3 * b + 1] b := ν.witt_subspace_eq_of_mvpoly_poly_lem.core_arithmetic_le_of_coeff_nat_deg_lem_4 hG IsPolyCoeffNatDegLePred6 hcoeff
  refine hP.trans (hG.core_arithmetic_le_lem_3712 ?_)
  have h3 : 3 ≤ G^[2] b := hG.combinatorics_graph_le_lem_30 (i := 0) (by norm_num)
  have hb : b ≤ G^[2] b := hG.core_arithmetic_le_lem_78 2 le_rfl
  have h4 : 3 * b + 1 ≤ G^[4] b := hG.combinatorics_graph_le_lem_26 (hG.tensor_liouville_le_lem_8 h3 hb)
  exact hG.up h4 (by norm_num)

end Arithmetic2.CurveReduction
