import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpEq92
import Proofs.CombinatoricsGraph.PNatDegExists
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P.CoreArithmeticNs888

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem combinatorics_graph_eq_lem_296 (h_step_hyp_8718 : IsCombinatoricsGraphExistsPred36) {w z : ℂ} (hw : w ∈ MatrixLinearNs4) (hz : z ∈ MatrixLinearNs4) (h : artinGaloisDef_834 z = artinGaloisDef_834 w) :
    ∃ g : SL(2, ℤ), z = artin_galois_eq_zero_of_mvpoly_poly_lem_20 g w := by
  let τ : ℍ := ⟨w, hw⟩
  let τ' : ℍ := ⟨z, hz⟩
  have h1 : discrDef_12 τ = discrDef_12 τ' := by
    rw [← norm_iff_lem_6, ← norm_iff_lem_6]
    exact h.symm
  obtain ⟨g, hg⟩ := h_step_hyp_8718 τ τ' h1
  refine ⟨g, ?_⟩
  have h2 : (τ' : ℂ) = ((g • τ : ℍ) : ℂ) := by rw [hg]
  rw [← core_arithmetic_mem_lem_692] at h2
  exact h2

theorem matrix_linear_prop_of_matrix_lem (h_step_hyp_8718 : IsCombinatoricsGraphExistsPred36) {n : ℕ} (V : CoreArithmeticNs2430 n) (i : Fin n) (hi : i ∈ V.S) (A B : CoreArithmeticNs16)
    (h_eq_hyp_3928 : WittSubspaceNs386 A B) :
    ∃ (M : ℕ+) (h_step_hyp_14964 : ℝ), 0 ≤ h_step_hyp_14964 ∧ ∀ core_arithmetic_le_lem_1694 : ℝ, h_step_hyp_14964 ≤ core_arithmetic_le_lem_1694 →
      ∀ (matrixLinearDef_166 : ℕ) (h_inj_hyp_290 : ℂ → ℂ), DifferentiableOn ℂ h_inj_hyp_290 (ball 0 1) →
        (∃ AbelianHeightsNs314 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖h_inj_hyp_290 q‖ ≤ AbelianHeightsNs314) →
        (∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (h_inj_hyp_290 q).im) →
      ∃ complexAnalyticDef_78 : Finset (ArtinGaloisNs1844 n),
        (∀ β ∈ complexAnalyticDef_78, β.e i = matrixLinearDef_166 ∧ β.φ i = h_inj_hyp_290 ∧
          ∀ k, k ∉ V.S → β.e k = 0 ∧ ∃ w : ℂ, ∀ q, β.φ k q = w) ∧
        ∀ z : Fin n → ℂ, (∀ k, z k ∈ MatrixLinearNs4) → artinGaloisDef_534 z ∈ V.V → ∀ u : ℂ, 0 < u.im →
          polynomial_rings_eq_lem_74 B (complexAnalyticDef_42 (u + Complex.I * core_arithmetic_le_lem_1694) ^ (M : ℕ)) ≠ 0 →
          artinGaloisDef_834 (z i) = polynomial_rings_eq_lem_74 A (complexAnalyticDef_42 (u + Complex.I * core_arithmetic_le_lem_1694) ^ (M : ℕ)) /
            polynomial_rings_eq_lem_74 B (complexAnalyticDef_42 (u + Complex.I * core_arithmetic_le_lem_1694) ^ (M : ℕ)) →
          ∃ β ∈ complexAnalyticDef_78, ∀ k, k ≠ i → ∃ g : SL(2, ℤ), z k = artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (β.β u k) := by
  classical
  have hw : ∀ k, ∃ w : ℂ, w ∈ MatrixLinearNs4 ∧ artinGaloisDef_834 w = V.c k := fun k => by
    obtain ⟨τ, hτ⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 (V.c k)
    exact ⟨τ, τ.im_pos, by rw [norm_iff_lem_6, hτ]⟩
  choose w hwH h_eq_hyp_1886 using hw
  set F : Fin n → Polynomial CoreArithmeticNs16 := fun k => artin_galois_eq_lem_1890 (V.poly_fld_2 i k) A B with h_step_hyp_33128
  have hF : ∀ k ∈ V.S, F k ≠ 0 := fun k hk => core_arithmetic_ne_zero_of_poly_lem h_eq_hyp_3928 (V.prop_fld_1472 i hi k hk)
  have h2 : ∀ k, ∃ (e : ℕ+) (m : Multiset CoreArithmeticNs16), k ∈ V.S → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ x : ℂ,
      (matrix_linear_eventually_of_cont_lem (F k) (s ^ (e : ℕ))).IsRoot x →
        ∃ y ∈ m, x = polynomial_rings_eq_lem_74 y s / polynomial_rings_eq_lem_74 (F k).leadingCoeff (s ^ (e : ℕ)) := by
    intro k
    by_cases hk : k ∈ V.S
    · obtain ⟨e, m, h⟩ := combinatorics_graph_eq_lem_5678 (F k) (hF k hk)
      exact ⟨e, m, fun _ => h⟩
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose coreArithmeticDef_660 matrix_linear_mem_lem_2048 hP using h2
  set matrixLinearDef_962 : Fin n → CoreArithmeticNs16 := fun k => matrix_linear_ne_zero_lem_412 (coreArithmeticDef_660 k) (F k).leadingCoeff with h_step_hyp_29368
  have h_le_hyp_774 : ∀ k ∈ V.S, matrixLinearDef_962 k ≠ 0 := fun k hk =>
    core_arithmetic_ne_zero_lem_274 _ (leadingCoeff_ne_zero.mpr (hF k hk))
  have h3 : ∀ k (y : CoreArithmeticNs16), ∃ f : ℕ+, k ∈ V.S → ∀ m : ℕ+, ∃ (e' : ℕ) (φ : CoreArithmeticNs16),
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ IsPolynomialRingsExistsPred146 : ℝ, ∀ u : ℂ, IsPolynomialRingsExistsPred146 ≤ u.im →
        polynomial_rings_eq_lem_74 y (complexAnalyticDef_42 u ^ ((f * m : ℕ+) : ℕ)) / polynomial_rings_eq_lem_74 (matrixLinearDef_962 k) (complexAnalyticDef_42 u ^ ((f * m : ℕ+) : ℕ)) =
          artinGaloisDef_834 ((e' : ℂ) * u + polynomial_rings_eq_lem_74 φ (complexAnalyticDef_42 u)) := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨f, hf⟩ := complex_analytic_eq_lem_798 y (matrixLinearDef_962 k) (h_le_hyp_774 k hk)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose fL h_le_hyp_8228 using h3
  have h4 : ∀ k (y : CoreArithmeticNs16) (m : ℕ+), ∃ (e' : ℕ) (φ : CoreArithmeticNs16) (IsPolynomialRingsExistsPred146 : ℝ), k ∈ V.S →
      (0 < e' ∨ 0 < (ev φ).im) ∧ ∀ u : ℂ, IsPolynomialRingsExistsPred146 ≤ u.im →
        polynomial_rings_eq_lem_74 y (complexAnalyticDef_42 u ^ ((fL k y * m : ℕ+) : ℕ)) / polynomial_rings_eq_lem_74 (matrixLinearDef_962 k) (complexAnalyticDef_42 u ^ ((fL k y * m : ℕ+) : ℕ)) =
          artinGaloisDef_834 ((e' : ℂ) * u + polynomial_rings_eq_lem_74 φ (complexAnalyticDef_42 u)) := by
    intro k y m
    by_cases hk : k ∈ V.S
    · obtain ⟨e', φ, h1, IsPolynomialRingsExistsPred146, h2⟩ := h_le_hyp_8228 k y hk m
      exact ⟨e', φ, IsPolynomialRingsExistsPred146, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, fun h => absurd h hk⟩
  choose eL h_step_hyp_54546 h_step_hyp_54554 hL using h4
  obtain ⟨MatrixLinearNs2886, h_step_hyp_39532⟩ : ∃ MatrixLinearNs2886 : ℕ, MatrixLinearNs2886 = (∏ k ∈ V.S, (coreArithmeticDef_660 k : ℕ)) *
      ∏ k ∈ V.S, ∏ y ∈ (matrix_linear_mem_lem_2048 k).toFinset, ((coreArithmeticDef_660 k : ℕ) * (fL k y : ℕ)) := ⟨_, rfl⟩
  have h_le_hyp_8008 : 0 < MatrixLinearNs2886 := by
    rw [h_step_hyp_39532]
    exact Nat.mul_pos (Finset.prod_pos fun k _ => PNat.pos _)
      (Finset.prod_pos fun k _ => Finset.prod_pos fun y _ => Nat.mul_pos (PNat.pos _) (PNat.pos _))
  have h_mem_hyp_2576 : ∀ k ∈ V.S, (coreArithmeticDef_660 k : ℕ) ∣ MatrixLinearNs2886 := fun k hk => by
    rw [h_step_hyp_39532]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem (fun k => (coreArithmeticDef_660 k : ℕ)) hk) _
  have h_prod_mem_hyp_12 : ∀ k ∈ V.S, ∀ y ∈ (matrix_linear_mem_lem_2048 k).toFinset, (coreArithmeticDef_660 k : ℕ) * (fL k y : ℕ) ∣ MatrixLinearNs2886 :=
    fun k hk y hy => by
      rw [h_step_hyp_39532]
      exact Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun y => (coreArithmeticDef_660 k : ℕ) * (fL k y : ℕ)) hy).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ y ∈ (matrix_linear_mem_lem_2048 k).toFinset, (coreArithmeticDef_660 k : ℕ) * (fL k y : ℕ)) hk)) _
  set IsHasSumEqPred : Fin n → ℕ := fun k => MatrixLinearNs2886 / (coreArithmeticDef_660 k : ℕ) with h_step_hyp_29648
  have hdk : ∀ k ∈ V.S, IsHasSumEqPred k * (coreArithmeticDef_660 k : ℕ) = MatrixLinearNs2886 := fun k hk => Nat.div_mul_cancel (h_mem_hyp_2576 k hk)
  have h_ne_zero_hyp_40 : ∀ k ∈ V.S, IsHasSumEqPred k ≠ 0 := fun k hk h => by
    have := hdk k hk
    rw [h, zero_mul] at this
    omega
  set mult : Fin n → CoreArithmeticNs16 → ℕ+ := fun k y => Nat.toPNat' (MatrixLinearNs2886 / ((coreArithmeticDef_660 k : ℕ) * (fL k y : ℕ)))
    with h_step_hyp_50104
  have h_step_hyp_6248 : ∀ k ∈ V.S, ∀ y ∈ (matrix_linear_mem_lem_2048 k).toFinset, ((fL k y * mult k y : ℕ+) : ℕ) = IsHasSumEqPred k := by
    intro k hk y hy
    obtain ⟨c, hc⟩ := h_prod_mem_hyp_12 k hk y hy
    have he : 0 < (coreArithmeticDef_660 k : ℕ) := PNat.pos _
    have hf : 0 < (fL k y : ℕ) := PNat.pos _
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, mul_zero] at hc
        omega
      · exact h
    have h1 : MatrixLinearNs2886 / ((coreArithmeticDef_660 k : ℕ) * (fL k y : ℕ)) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos he hf)
    have h2 : IsHasSumEqPred k = (fL k y : ℕ) * c := by
      simp only [h_step_hyp_29648]
      rw [hc, mul_assoc]
      exact Nat.mul_div_cancel_left _ he
    simp only [h_step_hyp_50104, PNat.mul_coe, h1, Nat.toPNat'_coe, if_pos hc0, h2]
  have h_step_hyp_61088 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ k ∈ V.S,
      (∀ x : ℂ, (matrix_linear_eventually_of_cont_lem (F k) ((q ^ IsHasSumEqPred k) ^ (coreArithmeticDef_660 k : ℕ))).IsRoot x →
        ∃ y ∈ matrix_linear_mem_lem_2048 k, x = polynomial_rings_eq_lem_74 y (q ^ IsHasSumEqPred k) / polynomial_rings_eq_lem_74 (F k).leadingCoeff ((q ^ IsHasSumEqPred k) ^ (coreArithmeticDef_660 k : ℕ))) ∧
      (∀ x y : ℂ, polynomial_rings_eq_lem_74 B (q ^ MatrixLinearNs2886) ≠ 0 → x = polynomial_rings_eq_lem_74 A (q ^ MatrixLinearNs2886) / polynomial_rings_eq_lem_74 B (q ^ MatrixLinearNs2886) →
        evalEval x y (V.poly_fld_2 i k) = 0 → (matrix_linear_eventually_of_cont_lem (F k) (q ^ MatrixLinearNs2886)).IsRoot y) ∧
      polynomial_rings_eq_lem_74 (matrixLinearDef_962 k) (q ^ IsHasSumEqPred k) = polynomial_rings_eq_lem_74 (F k).leadingCoeff ((q ^ IsHasSumEqPred k) ^ (coreArithmeticDef_660 k : ℕ)) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    refine ((ComplexAnalyticNs142.tendsto_ne_lem_14 (IsHasSumEqPred k) (h_ne_zero_hyp_40 k hk)).eventually (hP k hk)).and
      (((ComplexAnalyticNs142.tendsto_eq_lem_64 MatrixLinearNs2886 h_le_hyp_8008.ne').eventually (core_arithmetic_ne_zero_of_poly_lem_4 (V.poly_fld_2 i k) A B)).filter_mono
        nhdsWithin_le_nhds |>.and ?_)
    exact ((ComplexAnalyticNs142.tendsto_eq_lem_64 (IsHasSumEqPred k) (h_ne_zero_hyp_40 k hk)).eventually
      (ComplexAnalyticNs142.tendsto_ne_zero_lem_12 (coreArithmeticDef_660 k) (F k).leadingCoeff)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h_step_hyp_61088)
  obtain ⟨h_step_hyp_28212, h_step_hyp_6628, h_le_hyp_13054⟩ := exp_norm_le_lem_108 hε
  have h5 : ∀ k (y : CoreArithmeticNs16), ∃ h_mem_hyp_3988 : ℝ, k ∈ V.S → ∀ core_arithmetic_le_lem_1694 : ℝ, h_mem_hyp_3988 ≤ core_arithmetic_le_lem_1694 →
      DifferentiableOn ℂ (fun q => (eL k y (mult k y) : ℂ) * (Complex.I * core_arithmetic_le_lem_1694) +
        polynomial_rings_eq_lem_74 (h_step_hyp_54546 k y (mult k y)) ((Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) : ℂ) * q)) (ball 0 1) ∧
      (∃ AbelianHeightsNs314 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(eL k y (mult k y) : ℂ) * (Complex.I * core_arithmetic_le_lem_1694) +
        polynomial_rings_eq_lem_74 (h_step_hyp_54546 k y (mult k y)) ((Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) : ℂ) * q)‖ ≤ AbelianHeightsNs314) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((eL k y (mult k y) : ℂ) * (Complex.I * core_arithmetic_le_lem_1694) +
        polynomial_rings_eq_lem_74 (h_step_hyp_54546 k y (mult k y)) ((Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) : ℂ) * q)).im := by
    intro k y
    by_cases hk : k ∈ V.S
    · obtain ⟨h_mem_hyp_3988, h_log_le_hyp_598⟩ := core_arithmetic_le_of_diff_on_diff_lem_2 (h_step_hyp_54546 k y (mult k y)) (eL k y (mult k y))
        (hL k y (mult k y) hk).1
      exact ⟨h_mem_hyp_3988, fun _ => h_log_le_hyp_598⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose coreArithmeticDef_1412 h_exists_hyp_348 using h5
  set wittSubspaceDef_116 : Finset CoreArithmeticNs16 := V.S.biUnion (fun k => (matrix_linear_mem_lem_2048 k).toFinset) with h_step_hyp_26502
  obtain ⟨IsMvpolyPolyLePred38, h_le_hyp_1480⟩ := abs_sum_le_lem_28 (V.S ×ˢ wittSubspaceDef_116)
    (fun p => max (coreArithmeticDef_1412 p.1 p.2) (h_step_hyp_54554 p.1 p.2 (mult p.1 p.2)))
  refine ⟨⟨MatrixLinearNs2886, h_le_hyp_8008⟩, max (max h_step_hyp_28212 0) IsMvpolyPolyLePred38, le_trans (le_max_right _ _) (le_max_left _ _), ?_⟩
  intro core_arithmetic_le_lem_1694 hy1 matrixLinearDef_166 h_inj_hyp_290 h_step_hyp_39678 h_step_hyp_61144 h_step_hyp_59826
  have h_le_hyp_1016 : h_step_hyp_28212 ≤ core_arithmetic_le_lem_1694 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy1
  have h_le_hyp_7702 : 0 ≤ core_arithmetic_le_lem_1694 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy1
  have h_step_hyp_18170 : ∀ k ∈ V.S, ∀ y ∈ (matrix_linear_mem_lem_2048 k).toFinset, coreArithmeticDef_1412 k y ≤ core_arithmetic_le_lem_1694 ∧ h_step_hyp_54554 k y (mult k y) ≤ core_arithmetic_le_lem_1694 := by
    intro k hk y hy
    have h := h_le_hyp_1480 (k, y) (Finset.mem_product.mpr ⟨hk, Finset.mem_biUnion.mpr ⟨k, hk, hy⟩⟩)
    have h' := le_trans h (le_max_right _ _ |>.trans hy1)
    exact ⟨le_trans (le_max_left _ _) h', le_trans (le_max_right _ _) h'⟩
  set h_step_hyp_18308 : ℝ := Real.exp (-2 * Real.pi * core_arithmetic_le_lem_1694) with h_step_hyp_11174
  set T : Fin n → Finset CoreArithmeticNs16 := fun k => if k ∈ V.S ∧ k ≠ i then (matrix_linear_mem_lem_2048 k).toFinset else {0}
    with h_step_hyp_60652
  set h_step_hyp_6698 : (Fin n → CoreArithmeticNs16) → Fin n → ℕ := fun σ k =>
    if k = i then matrixLinearDef_166 else if k ∈ V.S then eL k (σ k) (mult k (σ k)) else 0 with h_step_hyp_9420
  set h_eq_hyp_872 : (Fin n → CoreArithmeticNs16) → Fin n → ℂ → ℂ := fun σ k =>
    if k = i then h_inj_hyp_290 else if k ∈ V.S then (fun q => (eL k (σ k) (mult k (σ k)) : ℂ) *
      (Complex.I * core_arithmetic_le_lem_1694) + polynomial_rings_eq_lem_74 (h_step_hyp_54546 k (σ k) (mult k (σ k))) ((h_step_hyp_18308 : ℂ) * q)) else fun _ => w k
    with h_step_hyp_48754
  have h_diff_on_diff_mem_hyp : ∀ σ ∈ Fintype.piFinset T, ∀ k, DifferentiableOn ℂ (h_eq_hyp_872 σ k) (ball 0 1) ∧
      (∃ AbelianHeightsNs314 : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖h_eq_hyp_872 σ k q‖ ≤ AbelianHeightsNs314) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (h_eq_hyp_872 σ k q).im := by
    intro σ hσ k
    by_cases hki : k = i
    · simp only [h_step_hyp_48754, if_pos hki]
      exact ⟨h_step_hyp_39678, h_step_hyp_61144, h_step_hyp_59826⟩
    · by_cases hk : k ∈ V.S
      · have h_le_hyp_8620 : σ k ∈ (matrix_linear_mem_lem_2048 k).toFinset := by
          have := Fintype.mem_piFinset.mp hσ k
          simpa only [h_step_hyp_60652, if_pos (And.intro hk hki)] using this
        simp only [h_step_hyp_48754, if_neg hki, if_pos hk]
        exact h_exists_hyp_348 k (σ k) hk core_arithmetic_le_lem_1694 (h_step_hyp_18170 k hk (σ k) h_le_hyp_8620).1
      · simp only [h_step_hyp_48754, if_neg hki, if_neg hk]
        exact ⟨differentiableOn_const _, ⟨‖w k‖, fun _ _ => le_rfl⟩,
          ⟨(w k).im, hwH k, fun _ _ => le_rfl⟩⟩
  let mk : (σ : Fin n → CoreArithmeticNs16) → σ ∈ Fintype.piFinset T → ArtinGaloisNs1844 n := fun σ hσ =>
    diffOnDiffDef (h_step_hyp_6698 σ) (h_eq_hyp_872 σ) (fun k => (h_diff_on_diff_mem_hyp σ hσ k).1)
      (convex_measure_exists_lem_396 _ (fun k => (h_diff_on_diff_mem_hyp σ hσ k).2.1) (fun k => (h_diff_on_diff_mem_hyp σ hσ k).2.2))
  refine ⟨(Fintype.piFinset T).attach.image (fun σ => mk σ.1 σ.2), ?_, ?_⟩
  · intro β hβ
    obtain ⟨⟨σ, hσ⟩, -, rfl⟩ := Finset.mem_image.mp hβ
    refine ⟨by simp [mk, diffOnDiffDef, h_step_hyp_9420], by simp [mk, diffOnDiffDef, h_step_hyp_48754], fun k hk => ?_⟩
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    refine ⟨by simp [mk, diffOnDiffDef, h_step_hyp_9420, hki, hk], w k, fun q => by
      simp [mk, diffOnDiffDef, h_step_hyp_48754, hki, hk]⟩
  · intro z hz hV u hu hB hA
    set q0 := complexAnalyticDef_42 (u + Complex.I * core_arithmetic_le_lem_1694) with h_step_hyp_47586
    have polynomial_rings_eq_lem_1442 : q0 ≠ 0 := complex_analytic_ne_zero_lem_80 _
    have h_lt_hyp_1460 : dist q0 0 < ε := by
      rw [dist_zero_right]
      exact h_le_hyp_13054 _ (by simp; linarith)
    have hE := hball h_lt_hyp_1460 (Set.mem_compl_singleton_iff.mpr polynomial_rings_eq_lem_1442)
    change polynomial_rings_eq_lem_74 B (q0 ^ MatrixLinearNs2886) ≠ 0 at hB
    change artinGaloisDef_834 (z i) = polynomial_rings_eq_lem_74 A (q0 ^ MatrixLinearNs2886) / polynomial_rings_eq_lem_74 B (q0 ^ MatrixLinearNs2886) at hA
    have hex : ∀ k, ∃ y : CoreArithmeticNs16, k ∈ V.S → k ≠ i → y ∈ matrix_linear_mem_lem_2048 k ∧
        artinGaloisDef_834 (z k) = polynomial_rings_eq_lem_74 y (q0 ^ IsHasSumEqPred k) / polynomial_rings_eq_lem_74 (F k).leadingCoeff ((q0 ^ IsHasSumEqPred k) ^ (coreArithmeticDef_660 k : ℕ)) := by
      intro k
      by_cases hk : k ∈ V.S
      · have witt_subspace_prop_of_mvpoly_poly_lem_138 := (hE k hk).2.1 (artinGaloisDef_834 (z i)) (artinGaloisDef_834 (z k)) hB hA (V.poly_eq_zero_fld i hi k hk (artinGaloisDef_534 z) hV)
        rw [← hdk k hk, pow_mul] at witt_subspace_prop_of_mvpoly_poly_lem_138
        obtain ⟨y, hy, hx⟩ := (hE k hk).1 (artinGaloisDef_834 (z k)) witt_subspace_prop_of_mvpoly_poly_lem_138
        exact ⟨y, fun _ _ => ⟨hy, hx⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose h_step_hyp_7516 h_le_hyp_11494 using hex
    set σ : Fin n → CoreArithmeticNs16 := fun k => if k ∈ V.S ∧ k ≠ i then h_step_hyp_7516 k else 0 with h_step_hyp_62168
    have hσ : σ ∈ Fintype.piFinset T := by
      rw [Fintype.mem_piFinset]
      intro k
      by_cases h : k ∈ V.S ∧ k ≠ i
      · simp only [h_step_hyp_62168, h_step_hyp_60652, if_pos h]
        exact Multiset.mem_toFinset.mpr (h_le_hyp_11494 k h.1 h.2).1
      · simp [h_step_hyp_62168, h_step_hyp_60652, if_neg h]
    refine ⟨mk σ hσ, Finset.mem_image.mpr ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩, fun k hki => ?_⟩
    have h_mem_hyp_3904 : (mk σ hσ).β u k ∈ MatrixLinearNs4 := core_arithmetic_mem_lem_1152 _ hu k
    apply combinatorics_graph_eq_lem_296 h_step_hyp_8718 h_mem_hyp_3904 (hz k)
    by_cases hk : k ∈ V.S
    · have h_le_hyp_8620 : σ k = h_step_hyp_7516 k := by simp [h_step_hyp_62168, hk, hki]
      obtain ⟨hy, hx⟩ := h_le_hyp_11494 k hk hki
      have polynomial_rings_eq_lem_5492 : h_step_hyp_7516 k ∈ (matrix_linear_mem_lem_2048 k).toFinset := Multiset.mem_toFinset.mpr hy
      have hlift := (hL k (h_step_hyp_7516 k) (mult k (h_step_hyp_7516 k)) hk).2 (u + Complex.I * core_arithmetic_le_lem_1694) (by
        have := (h_step_hyp_18170 k hk (h_step_hyp_7516 k)   polynomial_rings_eq_lem_5492).2
        simp
        linarith)
      rw [h_step_hyp_6248 k hk (h_step_hyp_7516 k) polynomial_rings_eq_lem_5492, ← h_step_hyp_47586, (hE k hk).2.2] at hlift
      rw [hx, hlift]
      congr 1
      simp only [mk, diffOnDiffDef, ArtinGaloisNs1844.β,    h_step_hyp_9420, h_step_hyp_48754, if_neg hki, if_pos hk, h_le_hyp_8620]
      rw [← exp_eq_lem_92, ← h_step_hyp_47586]
      ring
    · rw [show artinGaloisDef_834 (z k) = V.c k from V.const k hk (artinGaloisDef_534 z) hV, ← h_eq_hyp_1886 k]
      congr 1
      simp [mk, diffOnDiffDef, ArtinGaloisNs1844.β, h_step_hyp_9420, h_step_hyp_48754, hki, hk]

end

end PolynomialRingsNs360.P.CoreArithmeticNs888
