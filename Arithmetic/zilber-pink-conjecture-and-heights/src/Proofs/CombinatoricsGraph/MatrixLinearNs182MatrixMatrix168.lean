import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs182ConvexMeasureNs30
import Proofs.MatrixLinear.MatrixLinearNs424CoreArithmeticLt
import Proofs.MatrixLinear.MatrixLinearNs424PolynomialRingsMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.MatrixLinearNs182

open Metric Finset

noncomputable section

variable {n : ℕ}

def matrixMatrixDef_168 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Fin 8 → ℤ :=
  ![g 0 0, g 0 1, g 1 0, g 1 1, g' 0 0, g' 0 1, g' 1 0, g' 1 1]

theorem matrix_lt_lem_46 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : matrixDef_700 0 (matrixMatrixDef_168 g g') = g := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem combinatorics_graph_exists_of_matrix_lem_8 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : matrixDef_700 1 (matrixMatrixDef_168 g g') = g' := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem core_arithmetic_eq_lem_5406 (x : Fin 8 → ℤ) (j : Fin 8) : ∃ s a b : Fin 2, matrixDef_700 s x a b = x j := by
  have hj := j.isLt
  refine ⟨⟨j.val / 4, by omega⟩, ⟨j.val % 4 / 2, by omega⟩, ⟨j.val % 2, by omega⟩, ?_⟩
  simp only [matrixDef_700, Matrix.of_apply]
  exact congrArg x (Fin.ext (show 4 * (j.val / 4) + 2 * (j.val % 4 / 2) + j.val % 2 = j.val by omega))

theorem ncard_abs_le_lem_2 {P : ArtinGaloisNs1844 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : ConvexMeasureNs30 P S i k i' k' v1 v2) :
    (∀ s ∈ CoreArithmeticNs38 S i k i' k', P.e s = 0) ∨ ∃ polynomialRingsDef_1176 : ℝ, ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ IsMatrixDetAbsExistsPred2 P i k i' k' X ∧ polynomialRingsDef_1176 * X < u.im}.Finite ∧
      ({u | u ∈ IsMatrixDetAbsExistsPred2 P i k i' k' X ∧ polynomialRingsDef_1176 * X < u.im}.ncard : ℝ) ≤ polynomialRingsDef_1176 := by
  by_cases h0 : ∀ s ∈ CoreArithmeticNs38 S i k i' k', P.e s = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨s, hs0, core_arithmetic_eq_lem_4516⟩ := h0
  have hz : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∈ CoreArithmeticNs38 S i k i' k' ∨ P.e a = 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inl (Finset.mem_inter.2 ⟨haS, ha⟩)
    · exact Or.inr (supp_coeff_eq_zero_of_mvpoly_poly_lem P a (hs.1 a haS))
  have hpos : 0 < P.e s := Nat.pos_of_ne_zero core_arithmetic_eq_lem_4516
  have h_le_hyp_1842 : s = i ∨ s = k ∨ s = i' ∨ s = k' := by
    have := (Finset.mem_inter.1 hs0).2
    simpa using this
  have h_step_hyp_18170 : (0 < P.e i ∨ 0 < P.e k) ∨ (0 < P.e i' ∨ 0 < P.e k') := by
    rcases h_le_hyp_1842 with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hpos))
    · exact Or.inl (Or.inr (h ▸ hpos))
    · exact Or.inr (Or.inl (h ▸ hpos))
    · exact Or.inr (Or.inr (h ▸ hpos))
  rcases h_step_hyp_18170 with hp | hp
  · obtain ⟨C, hC⟩ := PolynomialRingsNs360.H.matrix_linear_eq_lem_6838 n P (CoreArithmeticNs38 S i k i' k') i k hs.2.1 (hz i (by simp))
      (hz k (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ IsMatrixDetAbsExistsPred2 P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          IsDetMatrixLtPred g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → IsMatrixMatrixExistsPred10 g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g, hm, hd, hn⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩
  · obtain ⟨C, hC⟩ := PolynomialRingsNs360.H.matrix_linear_eq_lem_6838 n P (CoreArithmeticNs38 S i k i' k') i' k' hs.2.1 (hz i' (by simp))
      (hz k' (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ IsMatrixDetAbsExistsPred2 P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          IsDetMatrixLtPred g (P.β u i') (P.β u k') ∧ (g.det : ℝ) ≤ X ∧ (i' = k' → IsMatrixMatrixExistsPred10 g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g', hm', hd', hn'⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩

theorem ideal_exists_of_prime_lem {P : ArtinGaloisNs1844 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : ConvexMeasureNs30 P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (IsMatrixDetAbsExistsPred2 P i k i' k' X).Finite ∧ ((IsMatrixDetAbsExistsPred2 P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε := by
  classical
  obtain ⟨ArtinGaloisNs714, T1, polynomial_rings_eq_lem_148⟩ := card_le_lem_1152 hs (ε / 42) (by positivity) 6 le_rfl 1 le_rfl
  obtain ⟨ArtinGaloisNs1898, h_eq_hyp_8464⟩ := PolynomialRingsNs360.H.abs_sum_eq_lem_16 n P
  obtain ⟨polynomialRingsDef_1176, hCF⟩ : ∃ polynomialRingsDef_1176 : ℝ, (∀ s ∈ CoreArithmeticNs38 S i k i' k', P.e s = 0) ∨ ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ IsMatrixDetAbsExistsPred2 P i k i' k' X ∧ polynomialRingsDef_1176 * X < u.im}.Finite ∧
      ({u | u ∈ IsMatrixDetAbsExistsPred2 P i k i' k' X ∧ polynomialRingsDef_1176 * X < u.im}.ncard : ℝ) ≤ polynomialRingsDef_1176 := by
    rcases ncard_abs_le_lem_2 hs with h | ⟨polynomialRingsDef_1176, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨polynomialRingsDef_1176, Or.inr h⟩
  have hK0 : 0 ≤ |ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6 := by positivity
  refine ⟨|polynomialRingsDef_1176| + |ArtinGaloisNs714| * (|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)), fun X hX => ?_⟩
  have h_norm_lt_hyp_42 : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have h_exists_hyp_84 : ∀ u ∈ IsMatrixDetAbsExistsPred2 P i k i' k' X, ∃ x : Fin 8 → ℤ, ((matrixDef_700 0 x).det : ℝ) ≤ X ∧
      ((matrixDef_700 1 x).det : ℝ) ≤ X ∧ IsDetMatrixLtPred (matrixDef_700 0 x) (P.β u i) (P.β u k) ∧
      IsDetMatrixLtPred (matrixDef_700 1 x) (P.β u i') (P.β u k') ∧ (i = k → IsMatrixMatrixExistsPred10 (matrixDef_700 0 x)) ∧
      (i' = k' → IsMatrixMatrixExistsPred10 (matrixDef_700 1 x)) := by
    rintro u ⟨-, g, g', hd, hd', hm, hm', hn, hn'⟩
    refine ⟨matrixMatrixDef_168 g g', ?_⟩
    rw [matrix_lt_lem_46, combinatorics_graph_exists_of_matrix_lem_8]
    exact ⟨hd, hd', hm, hm', hn, hn'⟩
  choose! IsSchemesCurvesNeZeroPred6 hxf using h_exists_hyp_84
  have h_le_hyp_4420 : T1 ≤ max (max ⌈(|ArtinGaloisNs1898| + 1) * X ^ 2⌉₊ ⌈(|polynomialRingsDef_1176| + 1) * X⌉₊) (max T1 2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_abs_le_hyp_18 : (|ArtinGaloisNs1898| + 1) * X ^ 2 ≤
      ((max (max ⌈(|ArtinGaloisNs1898| + 1) * X ^ 2⌉₊ ⌈(|polynomialRingsDef_1176| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
  have h_abs_le_hyp : (|polynomialRingsDef_1176| + 1) * X ≤
      ((max (max ⌈(|ArtinGaloisNs1898| + 1) * X ^ 2⌉₊ ⌈(|polynomialRingsDef_1176| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have h_abs_hyp_134 : ((max (max ⌈(|ArtinGaloisNs1898| + 1) * X ^ 2⌉₊ ⌈(|polynomialRingsDef_1176| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) ≤
      (|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) * X ^ 2 := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ (|ArtinGaloisNs1898| + 1) * X ^ 2 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ (|polynomialRingsDef_1176| + 1) * X by positivity)
    have mvpoly_poly_eq_lem_1986 := abs_nonneg ArtinGaloisNs1898
    have polynomial_rings_eq_lem_4406 := abs_nonneg polynomialRingsDef_1176
    have polynomial_rings_eq_lem_3516 : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    push_cast
    apply max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  set MatrixLinearNs1736 : ℕ := max (max ⌈(|ArtinGaloisNs1898| + 1) * X ^ 2⌉₊ ⌈(|polynomialRingsDef_1176| + 1) * X⌉₊) (max T1 2) with h_eq_hyp_5220
  have deriv_coeff_nat_deg_le_lem_6 : (MatrixLinearNs1736 : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1)) ≤
      (|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
    have e1 : 3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1) = 21 * (ε / 42) := by push_cast; ring
    rw [e1]
    calc (MatrixLinearNs1736 : ℝ) ^ (21 * (ε / 42)) ≤ ((|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) * X ^ 2) ^ (21 * (ε / 42)) :=
          Real.rpow_le_rpow (by positivity) h_abs_hyp_134 (by positivity)
      _ = (|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * (X ^ 2) ^ (21 * (ε / 42)) :=
          Real.mul_rpow hK0 (by positivity)
      _ = (|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
          congr 1
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul h_norm_lt_hyp_42.le]
          congr 1
          push_cast
          ring
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h_step_hyp_43858 : ∀ (Sub : Finset ℂ), (ArtinGaloisNs714 * (MatrixLinearNs1736 : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1))) ≤
      |ArtinGaloisNs714| * ((|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by
    intro _
    exact (mul_le_mul_of_nonneg_right (le_abs_self ArtinGaloisNs714) (by positivity)).trans
      (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (abs_nonneg _))
  have hsplit : (|polynomialRingsDef_1176| + |ArtinGaloisNs714| * (|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) ^ (21 * (ε / 42))) * X ^ ε =
      |polynomialRingsDef_1176| * X ^ ε + |ArtinGaloisNs714| * ((|ArtinGaloisNs1898| + |polynomialRingsDef_1176| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by ring
  have h_abs_le_hyp_88 : |polynomialRingsDef_1176| ≤ |polynomialRingsDef_1176| * X ^ ε := le_mul_of_one_le_right (abs_nonneg _) hXe
  apply ncard_le_of_card_lem_4
  intro MatrixLinearNs1282 h_mem_hyp_4102
  have hbound : ∀ u ∈ MatrixLinearNs1282, ∀ j, |(IsSchemesCurvesNeZeroPred6 u j : ℝ)| ≤ (MatrixLinearNs1736 : ℝ) := by
    intro u hu j
    have hu' := h_mem_hyp_4102 hu
    obtain ⟨hd, hd', hm, hm', -, -⟩ := hxf u hu'
    obtain ⟨s, a, b, hab⟩ := core_arithmetic_eq_lem_5406 (IsSchemesCurvesNeZeroPred6 u) j
    rw [← hab]
    have log_height_finrank_log_le_lem_8 : |(matrixDef_700 s (IsSchemesCurvesNeZeroPred6 u) a b : ℝ)| ≤ ArtinGaloisNs1898 * X ^ 2 := by
      fin_cases s
      · exact h_eq_hyp_8464 X u (matrixDef_700 0 (IsSchemesCurvesNeZeroPred6 u)) i k hX hu'.1 hm hd a b
      · exact h_eq_hyp_8464 X u (matrixDef_700 1 (IsSchemesCurvesNeZeroPred6 u)) i' k' hX hu'.1 hm' hd' a b
    have : ArtinGaloisNs1898 * X ^ 2 ≤ (|ArtinGaloisNs1898| + 1) * X ^ 2 := by nlinarith [le_abs_self ArtinGaloisNs1898]
    linarith
  have mk : ∀ Sub : Finset ℂ, Sub ⊆ MatrixLinearNs1282 → ((∀ s ∈ CoreArithmeticNs38 S i k i' k', P.e s = 0) ∨
      ∀ u ∈ Sub, u.im ≤ (MatrixLinearNs1736 : ℝ)) → MatrixLinearNs104 P S i k i' k' Sub IsSchemesCurvesNeZeroPred6 MatrixLinearNs1736 := by
    intro Sub hsub hlast
    exact ⟨fun u hu => (h_mem_hyp_4102 (hsub hu)).1, fun u hu => (hxf u (h_mem_hyp_4102 (hsub hu))).2.2.1,
      fun u hu => (hxf u (h_mem_hyp_4102 (hsub hu))).2.2.2.1,
      fun e u hu => (hxf u (h_mem_hyp_4102 (hsub hu))).2.2.2.2.1 e,
      fun e u hu => (hxf u (h_mem_hyp_4102 (hsub hu))).2.2.2.2.2 e,
      fun u hu => hbound u (hsub hu), hlast⟩
  by_cases hz : ∀ s ∈ CoreArithmeticNs38 S i k i' k', P.e s = 0
  · have hc := polynomial_rings_eq_lem_148 MatrixLinearNs1736 MatrixLinearNs1282 IsSchemesCurvesNeZeroPred6 h_le_hyp_4420 (mk MatrixLinearNs1282 (subset_refl _) (Or.inl hz)) (matrix_linear_eq_lem_3850 _ _ (by norm_num) _ _)
    have := h_step_hyp_43858 MatrixLinearNs1282
    have : 0 ≤ |polynomialRingsDef_1176| * X ^ ε := by positivity
    linarith
  · have hF := hCF.resolve_left hz
    obtain ⟨h_step_hyp_35148, h_card_le_hyp_56⟩ := hF X hX
    have hl := polynomial_rings_eq_lem_148 MatrixLinearNs1736 (MatrixLinearNs1282.filter (fun u => u.im ≤ (MatrixLinearNs1736 : ℝ))) IsSchemesCurvesNeZeroPred6 h_le_hyp_4420
      (mk _ (Finset.filter_subset _ _) (Or.inr fun u hu => (Finset.mem_filter.1 hu).2))
      (matrix_linear_eq_lem_3850 _ _ (by norm_num) _ _)
    have h_le_hyp_10856 : ((MatrixLinearNs1282.filter (fun u => ¬ u.im ≤ (MatrixLinearNs1736 : ℝ)) : Finset ℂ) : Set ℂ) ⊆
        {u | u ∈ IsMatrixDetAbsExistsPred2 P i k i' k' X ∧ polynomialRingsDef_1176 * X < u.im} := by
      intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      refine ⟨h_mem_hyp_4102 hu'.1, ?_⟩
      have h1 : polynomialRingsDef_1176 * X ≤ (|polynomialRingsDef_1176| + 1) * X := by nlinarith [le_abs_self polynomialRingsDef_1176]
      push Not at hu'
      linarith [hu'.2]
    have hh : ((MatrixLinearNs1282.filter (fun u => ¬ u.im ≤ (MatrixLinearNs1736 : ℝ))).card : ℝ) ≤ polynomialRingsDef_1176 := by
      have := Set.ncard_le_ncard h_le_hyp_10856 h_step_hyp_35148
      rw [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast this) h_card_le_hyp_56
    have hu : MatrixLinearNs1282 ⊆ MatrixLinearNs1282.filter (fun u => u.im ≤ (MatrixLinearNs1736 : ℝ)) ∪ MatrixLinearNs1282.filter (fun u => ¬ u.im ≤ (MatrixLinearNs1736 : ℝ)) := by
      intro u hu
      by_cases h : u.im ≤ (MatrixLinearNs1736 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have hcu := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have h_card_le_hyp_372 : (MatrixLinearNs1282.card : ℝ) ≤ ((MatrixLinearNs1282.filter (fun u => u.im ≤ (MatrixLinearNs1736 : ℝ))).card : ℝ) +
        ((MatrixLinearNs1282.filter (fun u => ¬ u.im ≤ (MatrixLinearNs1736 : ℝ))).card : ℝ) := by exact_mod_cast hcu
    have := h_step_hyp_43858 MatrixLinearNs1282
    have := le_abs_self polynomialRingsDef_1176
    linarith

end

end PolynomialRingsNs360.H.MatrixLinearNs182

namespace PolynomialRingsNs360.H

theorem combinatorics_graph_eq_lem_1818 : PolynomialRingsNs128 := by
  intro n P S i k i' k' v1 v2 hc hI h_mem_hyp_1638 hv1 h_ne_hyp_280 h_ne_hyp_232 h_mem_hyp_1862 matrix_linear_eq_lem_4296 ε hε
  exact MatrixLinearNs182.ideal_exists_of_prime_lem ⟨hc, hI, h_mem_hyp_1638, hv1, h_ne_hyp_280, h_ne_hyp_232, h_mem_hyp_1862, matrix_linear_eq_lem_4296⟩ ε hε

end PolynomialRingsNs360.H
