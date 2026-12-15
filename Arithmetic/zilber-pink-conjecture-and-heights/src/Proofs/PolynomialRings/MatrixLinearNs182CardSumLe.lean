import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs182MvpolyPolyStruct214
import Proofs.CoreArithmetic.CombinatoricsGraphNs164CoreArithmeticCard
import Proofs.CoreArithmetic.ACoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.MatrixLinearNs182

open Metric Finset

noncomputable section

variable {n : ℕ}

theorem card_sum_le_lem_50 (witt_subspace_eq_lem_2366 : ℕ) : Fintype.card (CardStruct152 witt_subspace_eq_lem_2366) ≤ 2 ^ 8 :=
  (Fintype.card_subtype_le _).trans (by simp [Fintype.card_finset])

theorem card_le_lem_768 (J : Finset (Fin 8)) (d : ℕ) :
    Fintype.card (MatrixLinearStruct356 J d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card := by
  rw [Fintype.card_coe]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem log_le_lem_1498 (T η : ℝ) (hT : 2 ≤ T) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 4) :
    0 ≤ Real.log (1 / η) ∧ Real.log (1 / η) ≤ Real.log (T / η) ^ 2 := by
  have h_dvd_hyp_98 : 8 ≤ T / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have val_fld_5668 : 1 ≤ Real.log (T / η) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h0 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have h1 : Real.log (1 / η) ≤ Real.log (T / η) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hη.le)
  exact ⟨h0, by nlinarith⟩

open scoped Classical in
theorem SchemesCurvesNs32 (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (E d : ℕ) :
    ∃ CoreArithmeticNs966 : ℝ, 0 ≤ CoreArithmeticNs966 ∧ ∀ (witt_subspace_eq_lem_2366 : ℕ) (Q : CardStruct152 witt_subspace_eq_lem_2366 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ),
      (∀ J' α s, (Q J' α).degreeOf s ≤ E) → (∀ J' : CardStruct152 witt_subspace_eq_lem_2366, ∃ α ∈ IsMatrixLinearEqZeroPred6 J'.1 d, Q J' α ≠ 0) →
      ∀ (MatrixLinearNs1282 : Finset ℂ) (T r η : ℝ), (MatrixLinearNs1282 : Set ℂ) ⊆ R → 2 ≤ T → 0 < r → r ≤ 1 / 4 → 0 < η →
      η ≤ 1 / 4 → ((∀ s ∈ S₀, P.e s = 0) ∨ ∀ u ∈ MatrixLinearNs1282, u.im ≤ T) →
      ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ CoreArithmeticNs966 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 ∧
        (∀ u ∈ MatrixLinearNs1282, ∃ j, u ∈ W j) ∧
        ∀ j, WittSubspaceNs76 (IsZmodLePred10 P d Q) r η (W j ∩ MatrixLinearNs1282) ∨ ((MatrixLinearNs1282.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
  obtain ⟨C0, val_fld_5594⟩ := PolynomialRingsNs360.A.core_arithmetic_eq_lem_12076 (WittSubspaceNs70 S₀ E) (diffOnDiffProdDef P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (diff_on_diff_prop_lem P S₀ E)
  obtain ⟨C1, val_fld_5610⟩ := PolynomialRingsNs360.A.core_arithmetic_eq_lem_16566 (WittSubspaceNs70 S₀ E) (n * E) (diffOnDiffProdDef P S₀ E)
    (Finset.Nat.antidiagonalTuple 8 d).card (2 ^ 8) (diff_on_diff_prop_lem P S₀ E)
  refine ⟨max C0 0 + max C1 0, by positivity, ?_⟩
  intro witt_subspace_eq_lem_2366 Q IsPolyCoeffNatDegLePred6 coeff_ne_zero_of_val_lem MatrixLinearNs1282 T r η h_mem_hyp_4102 hT hr hr' hη val_fld_128 h_mem_hyp_3830
  have hp := card_sum_le_lem_50 witt_subspace_eq_lem_2366
  have hm : ∀ J' : CardStruct152 witt_subspace_eq_lem_2366, Fintype.card (MatrixLinearStruct356 J'.1 d) ≤ (Finset.Nat.antidiagonalTuple 8 d).card :=
    fun J' => card_le_lem_768 J'.1 d
  obtain ⟨h_le_hyp_4022, hL⟩ := log_le_lem_1498 T η hT hη val_fld_128
  have hA : 0 ≤ r⁻¹ ^ 2 := by positivity
  have prop_fld_1538 : C0 ≤ max C0 0 := le_max_left _ _
  have hM1 : C1 ≤ max C1 0 := le_max_left _ _
  have h_le_hyp_13140 : 0 ≤ max C0 0 := le_max_right _ _
  have h_le_hyp_13224 : 0 ≤ max C1 0 := le_max_right _ _
  have hL2 : 0 ≤ Real.log (T / η) ^ 2 := by positivity
  rcases h_mem_hyp_3830 with h0 | polynomial_rings_le_of_mvpoly_poly_lem_152
  ·
    let matrix_linear_le_lem_368 : (J' : CardStruct152 witt_subspace_eq_lem_2366) → ℂ → MatrixLinearStruct356 J'.1 d → ℂ :=
      fun J' q α => MvPolynomial.eval (fun s : S₀ => P.φ s q) (Q J' α.1)
    have hct : ∀ J' u, IsZmodLePred10 P d Q J' u = matrix_linear_le_lem_368 J' (complexAnalyticDef_42 u) := by
      intro J' u
      funext α
      have hf : (fun s : S₀ => P.β u s) = (fun s : S₀ => P.φ s (complexAnalyticDef_42 u)) := by
        funext s
        simp [ArtinGaloisNs1844.β, h0 s.1 s.2]
      simp only [IsZmodLePred10, matrix_linear_le_lem_368, hf]
    choose w hw using fun (J' : CardStruct152 witt_subspace_eq_lem_2366) (α : MatrixLinearStruct356 J'.1 d) => mvpoly_poly_sum_eq_lem_30 P S₀ E (Q J' α.1) (IsPolyCoeffNatDegLePred6 J' α.1)
    have hnz : ∀ J' : CardStruct152 witt_subspace_eq_lem_2366, ∃ α, ∃ q ∈ ball (0 : ℂ) 1, matrix_linear_le_lem_368 J' q α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := coeff_ne_zero_of_val_lem J'
      obtain ⟨u, hu, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_exists_lem_144 P S₀ hI _ hQ
      refine ⟨⟨α, hα⟩, complexAnalyticDef_42 u, matrix_linear_lt_lem_274 hu, ?_⟩
      have := congrFun (hct J' u) ⟨α, hα⟩
      rw [← this]
      exact core_arithmetic_eq_lem_15176
    obtain ⟨m, W, hmN, hcov, hW⟩ := val_fld_5594 (CardStruct152 witt_subspace_eq_lem_2366) (fun J' => MatrixLinearStruct356 J'.1 d) matrix_linear_le_lem_368 w r η hp hm
      (fun J' α q _ => hw J' α q) hnz hr hr' hη val_fld_128
    refine ⟨m, fun j => complexAnalyticDef_42 ⁻¹' W j, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C0 * r⁻¹ ^ 2 * Real.log (1 / η) := hmN
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (1 / η) := by gcongr
        _ ≤ max C0 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (matrix_linear_le_lem_64 (h_mem_hyp_4102 hu)))
      exact ⟨j, hj⟩
    · intro j
      rcases hW j with hc | hs
      · left
        obtain ⟨t, ch, h1, h2, h3, h4, h5⟩ := hc
        refine ⟨t ∘ complexAnalyticDef_42, ch, fun u hu => h1 _ hu.1, h2, h3, h4, fun u hu a => ?_⟩
        obtain ⟨l, hl⟩ := h5 _ hu.1 a
        refine ⟨l, ?_⟩
        rw [hct a u]
        exact hl
      · right
        have : (MatrixLinearNs1282.filter (fun u => u ∈ complexAnalyticDef_42 ⁻¹' W j)).card ≤ 3 := by
          apply card_le_lem_820
          · intro u hu
            exact h_mem_hyp_4102 (Finset.mem_filter.1 hu).1
          · intro u hu v core_arithmetic_eq_lem_15176
            exact hs (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
        exact_mod_cast this
  ·
    choose w hw using fun (J' : CardStruct152 witt_subspace_eq_lem_2366) (α : MatrixLinearStruct356 J'.1 d) => mvpoly_poly_eq_lem_1414 P S₀ E (Q J' α.1) (IsPolyCoeffNatDegLePred6 J' α.1)
    have hnz : ∀ J' : CardStruct152 witt_subspace_eq_lem_2366, ∃ α, ∃ u ∈ MatrixLinearNs4, IsZmodLePred10 P d Q J' u α ≠ 0 := by
      intro J'
      obtain ⟨α, hα, hQ⟩ := coeff_ne_zero_of_val_lem J'
      obtain ⟨u, hu, core_arithmetic_eq_lem_15176⟩ := mvpoly_poly_exists_lem_144 P S₀ hI _ hQ
      exact ⟨⟨α, hα⟩, u, hu, core_arithmetic_eq_lem_15176⟩
    obtain ⟨m, W, hmN, hcov, hW⟩ := val_fld_5610 (CardStruct152 witt_subspace_eq_lem_2366) (fun J' => MatrixLinearStruct356 J'.1 d) (IsZmodLePred10 P d Q) w r η T hp hm
      (fun J' α u _ => hw J' α u) hnz hr hr' hη val_fld_128 hT
    refine ⟨m, W, ?_, ?_, ?_⟩
    · calc (m : ℝ) ≤ C1 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := hmN
        _ ≤ max C1 0 * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr
        _ ≤ (max C0 0 + max C1 0) * r⁻¹ ^ 2 * Real.log (T / η) ^ 2 := by gcongr; linarith
    · intro u hu
      exact Set.mem_iUnion.1 (hcov ⟨h_mem_hyp_4102 hu, polynomial_rings_le_of_mvpoly_poly_lem_152 u hu⟩)
    · intro j
      rcases hW j with hc | hs
      · left
        exact PolynomialRingsNs360.A.core_arithmetic_eq_lem_3426 (CardStruct152 witt_subspace_eq_lem_2366) _ (IsZmodLePred10 P d Q) r r η η (W j) (W j ∩ MatrixLinearNs1282) le_rfl le_rfl
          Set.inter_subset_left hc
      · right
        have : (MatrixLinearNs1282.filter (fun u => u ∈ W j)).card ≤ 1 :=
          Finset.card_le_one.2 (fun a ha b hb =>
            hs (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2)
        have h' : ((MatrixLinearNs1282.filter (fun u => u ∈ W j)).card : ℝ) ≤ 1 := by exact_mod_cast this
        linarith

end

end PolynomialRingsNs360.H.MatrixLinearNs182
