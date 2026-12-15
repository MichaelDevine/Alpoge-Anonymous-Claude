module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

private lemma witt_subspace_eq_lem_3022 {ι R : Type} [Field R] {y : ι → R} {I : Finset ι}
    (h : IsCardSumNeZeroPred y I) {c : R} (hc : c ≠ 0) :
    IsCardSumNeZeroPred (fun i => c * y i) I := by
  obtain ⟨hcard, coeff_ne_zero_of_val_lem, hsum, artin_galois_exists_of_submodule_matrix_lem⟩ := h
  refine ⟨hcard, fun i hi => mul_ne_zero hc (coeff_ne_zero_of_val_lem i hi), ?_, fun J matrix_eq_zero_lem_168 h_ideal_ne_zero_hyp => ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [← Finset.mul_sum]
    exact mul_ne_zero hc (artin_galois_exists_of_submodule_matrix_lem J matrix_eq_zero_lem_168 h_ideal_ne_zero_hyp)

private lemma witt_subspace_prop_of_fin_place_lem_2 {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {k : ℕ} {γ : Fin k → Kˣ}
    (hγ : ∀ i, IsFinPlaceFinPlaceNeZeroPred T (γ i : K)) (n : Fin k → ℤ) :
    IsFinPlaceFinPlaceNeZeroPred T (sumDef_510 γ n : K) := by
  refine ⟨Units.ne_zero _, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  simp only [sumDef_510, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
  exact Finset.prod_eq_one fun i _ => by rw [(hγ i).2 v core_arithmetic_eq_lem_15176, one_zpow]

private lemma witt_subspace_prop_of_fin_place_lem_22 {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {u w : Kˣ} (hu : IsFinPlaceFinPlaceNeZeroPred T (u : K))
    (hw : IsFinPlaceFinPlaceNeZeroPred T (w : K)) : IsFinPlaceFinPlaceNeZeroPred T ((u / w : Kˣ) : K) := by
  refine ⟨Units.ne_zero _, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  rw [Units.val_div_eq_div_val, map_div₀, hu.2 v core_arithmetic_eq_lem_15176, hw.2 v core_arithmetic_eq_lem_15176, div_one]

theorem witt_subspace_eq_lem_3050 (A : ℕ → ℕ → ℕ) : IsWittSubspaceEqPred428 A := by
  intro h_step_hyp_12948 h_step_hyp_20774 K _ _ d hd T r k a β hβ n hn
  set y : Fin r → K := fun j => a j * (sumDef_510 (β j) n : K) with hy
  obtain ⟨P, artin_galois_exists_of_submodule_matrix_lem, hdisj, hcov⟩ := h_step_hyp_12948 K (Fin r) y hn
  refine ⟨P, artin_galois_exists_of_submodule_matrix_lem, hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _)), ?_⟩
  intro I hI j₀ prop_fld_236 j hj
  set x : Fin r → K := fun j' =>
    ((sumDef_510 (β j') n / sumDef_510 (β j₀) n : Kˣ) : K) with hx
  have hx₀ : x j₀ = 1 := by simp [hx]
  have h_step_hyp_41714 : ∀ j' ∈ I, IsFinPlaceFinPlaceNeZeroPred T (x j') := fun j' _ =>
    witt_subspace_prop_of_fin_place_lem_22 (witt_subspace_prop_of_fin_place_lem_2 (hβ j') n)
      (witt_subspace_prop_of_fin_place_lem_2 (hβ j₀) n)
  have hax : (fun j' => a j' * x j') =
      fun j' => ((sumDef_510 (β j₀) n : K))⁻¹ * y j' := by
    funext j'
    simp only [hx, hy, Units.val_div_eq_div_val]
    ring
  have h_step_hyp_46082 : IsCardSumNeZeroPred (fun j' => a j' * x j') I := by
    rw [hax]
    exact witt_subspace_eq_lem_3022 (artin_galois_exists_of_submodule_matrix_lem I hI) (inv_ne_zero (Units.ne_zero _))
  exact h_step_hyp_20774 K d hd T r a x I j₀ prop_fld_236 hx₀ h_step_hyp_41714 h_step_hyp_46082 j hj

end Arithmetic2.Roth.Subspace2
