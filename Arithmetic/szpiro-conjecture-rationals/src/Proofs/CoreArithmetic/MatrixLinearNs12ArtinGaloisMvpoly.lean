module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Module AbcStatement Filter Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58

theorem artin_galois_prop_of_mvpoly_poly_lem_180 (𝒮 : MatrixLinearNs708) : 0 ≤ 𝒮.η := by
  obtain ⟨i, matrix_eq_zero_lem_168, hm⟩ := ((𝒮.tendsto.eventually_gt_atTop 0).and 𝒮.mass).exists
  have hS : 0 ≤ ∑ q ∈ 𝒮.E i, Real.log (q : ℕ) :=
    Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  by_contra h
  nlinarith [mul_neg_of_neg_of_pos (not_le.mp h) matrix_eq_zero_lem_168]

theorem core_arithmetic_le_lem_2900 (dichotomy : TensorLiouvilleLocalNs) (mono : IsMatrixLinearLePred66) (step : IsPrimeExistsPred66)
    (core_arithmetic_prop_lem_3652 : IsMatrixLinearLtPred18) (space : ArtinGaloisNs1686) (𝒮 : MatrixLinearNs708) :
    ∀ (r : ℕ) (X : MatrixLinearNs598 𝒮) (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K),
      X.CombinatoricsGraphNs372 Φ → X.IsSubmoduleMemPred18 v → X.matrixLinearDef_792 Φ v ≤ 𝒮.η := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro X Φ v hΦ core_arithmetic_eq_lem_15176
  by_contra hle
  have hlt := not_le.mp hle
  have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  obtain ⟨lam, h_step_hyp_62112⟩ : ∃ lam : ℝ, lam = (X.matrixLinearDef_792 Φ v - 𝒮.η) / (4 * ((r : ℝ) + 1)) := ⟨_, rfl⟩
  have val_fld_4140 : 0 < lam := by rw [h_step_hyp_62112]; exact div_pos (by linarith) (by positivity)
  have hint : X.IsMatrixLinearExistsPred284 v := by
    refine core_arithmetic_prop_lem_3652 𝒮 X Φ r v lam val_fld_4140 hΦ core_arithmetic_eq_lem_15176 ?_
    intro Φ' h_step_hyp_48670 hsub
    rcases dichotomy 𝒮 X Φ' r v (-2 * lam) h_step_hyp_48670 core_arithmetic_eq_lem_15176.1 lam val_fld_4140 with sumDef_264 | hbasis
    · exfalso
      obtain ⟨X'', h_step_hyp_3940, r'', v'', h_step_hyp_15236, h_step_hyp_55744, hv'', hex⟩ := step 𝒮 X Φ' r v (-2 * lam) h_step_hyp_48670 core_arithmetic_eq_lem_15176 sumDef_264
      have h1 := ih r'' h_step_hyp_15236 X'' h_step_hyp_3940 v'' h_step_hyp_55744 hv''
      have h2 := mono 𝒮 X Φ Φ' r v hΦ h_step_hyp_48670 hsub core_arithmetic_eq_lem_15176.1
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h3 : ((r : ℝ) + 1) * (-2 * lam) ≤ min (-2 * lam) ((r : ℝ) * (-2 * lam)) :=
        le_min (by nlinarith [mul_nonneg hr0 val_fld_4140.le]) (by nlinarith)
      have h4 : ((r : ℝ) + 1) * (-2 * lam) = -((X.matrixLinearDef_792 Φ v - 𝒮.η) / 2) := by
        rw [h_step_hyp_62112]; field_simp; ring
      linarith
    · have h : -2 * lam + lam = -lam := by ring
      rwa [h] at hbasis
  exact hle (space 𝒮 X Φ r v hΦ core_arithmetic_eq_lem_15176.1 hint)

theorem core_arithmetic_eq_lem_16380 : IsMatrixLinearEqPred982 := by
  intro deriv_sum_eq_of_analytic_lem dichotomy mono step core_arithmetic_prop_lem_3652 space 𝒮 X Φ hΦ ε hε
  have hη := artin_galois_prop_of_mvpoly_poly_lem_180 𝒮
  have hD : X.IsSubmoduleMemPred18 X.D := (deriv_sum_eq_of_analytic_lem 𝒮).2 X
  rcases dichotomy 𝒮 X Φ X.s X.D (𝒮.η + ε / 2) hΦ hD.1 (ε / 2) (by positivity) with sumDef_264 | hbasis
  · exfalso
    obtain ⟨X', Φ', r', v', hr', h_step_hyp_48670, hv', hex⟩ := step 𝒮 X Φ X.s X.D _ hΦ hD sumDef_264
    have h1 := core_arithmetic_le_lem_2900 dichotomy mono step core_arithmetic_prop_lem_3652 space 𝒮 r' X' Φ' v' h_step_hyp_48670 hv'
    have h0 : X.matrixLinearDef_792 Φ X.D = 0 := by simp [MatrixLinearNs598.matrixLinearDef_792]
    have hs : (1 : ℝ) ≤ X.s := by exact_mod_cast Nat.one_le_of_lt hr'
    have artin_galois_exists_of_submodule_matrix_lem : min (𝒮.η + ε / 2) ((X.s : ℝ) * (𝒮.η + ε / 2)) = 𝒮.η + ε / 2 :=
      min_eq_left (by nlinarith)
    rw [h0, artin_galois_exists_of_submodule_matrix_lem] at hex
    linarith
  · have h : 𝒮.η + ε / 2 + ε / 2 = 𝒮.η + ε := by ring
    rwa [h] at hbasis

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
