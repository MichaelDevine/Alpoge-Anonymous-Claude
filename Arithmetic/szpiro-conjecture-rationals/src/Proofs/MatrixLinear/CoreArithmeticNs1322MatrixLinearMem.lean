module
public import Proofs.WittSubspace.CoreArithmeticNs1322PolynomialRingsNs182

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

private theorem matrix_linear_mem_of_submodule_lem_122 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}
    (M : Submodule K (MatrixLinearNs166 K n ι)) {k₁ κ k₂ : ℝ} (hk : k₁ + κ ≤ k₂) {x y : MatrixLinearNs166 K n ι}
    (hx : x ∈ M * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k₁) (hy : y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 κ) :
    x * y ∈ M * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k₂ := by
  have hle : M * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k₁ * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 κ ≤
      M * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 k₂ := by
    rw [mul_assoc]
    refine Submodule.mul_le.2 fun m hm z hz => Submodule.mul_mem_mul hm ?_
    exact (Submodule.mul_le.2 fun u hu v core_arithmetic_eq_lem_15176 =>
      supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 (witt_subspace_mem_lem_190 hu core_arithmetic_eq_lem_15176) b hb).trans hk) hz
  exact hle (Submodule.mul_mem_mul hx hy)

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 in
theorem Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.inj_eq_lem_212 : Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.IsWittMvpolyPolyNeZeroPred2 := by
  intro s n k θ a κ h_step_hyp_41886 p _ h_step_hyp_31548 K _ _ _ α β _ _ den num σ _ _ e M E k₁ k₂ Q γ hn hcard hθ he h_step_hyp_56518 h_ne_zero_hyp_604 hQ hγ hk hH
  classical
  have matrix_linear_eq_zero_lem_1192 : Function.Injective fun x : σ => (Sum.inl (e x) : α ⊕ β) := Sum.inl_injective.comp he
  have h1 : ∀ _ : σ, 1 ≤ n := fun _ => hn
  have hsum : ∑ _l : σ, (n - 1) ≤ s * (n - 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcard
  have hγ' : ((a + θ : ℕ) : ℝ) * γ ≤ (((a + θ) * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hγ (Nat.cast_nonneg _)
  obtain ⟨h₀, δ, hh₀, hhom, hδ, h_eq_hyp_4562⟩ := h_step_hyp_41886 p h_step_hyp_31548 K σ (fun _ => n) (Q ^ (a + θ)) ((a + θ : ℕ) * γ) h1 hsum
    (pow_ne_zero _ h_ne_zero_hyp_604) (supp_abs_exists_lem_4 hQ _) hγ'
  have h_step_hyp_40868 : IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K h₀ ∈ submoduleAbsDef_16 p (fun _ : σ => n) K 1 δ := witt_subspace_mem_of_mvpoly_poly_lem_142 h1 hhom
  have hG := submodule_abs_exists_lem_22 (supp_abs_exists_lem_4 hQ _) h_step_hyp_40868 h_eq_hyp_4562
  obtain ⟨s₀⟩ := ‹Nonempty σ›
  set B := IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K (X s₀ ^ (κ - δ)) with h_step_hyp_21066
  have hB : B ∈ IsSubmoduleAbsLePred p (fun _ : σ => n) K 1 (κ - δ : ℕ) :=
    supp_iff_lem_50.2 fun b hb => (supp_iff_lem_32.1 (witt_subspace_mem_of_mvpoly_poly_lem_142 h1 (isHomogeneous_X_pow s₀ (κ - δ))) b hb).le
  have h_step_hyp_49788 : ((κ - δ : ℕ) : ℝ) + δ = κ := by rw [← Nat.cast_add, Nat.sub_add_cancel hδ]
  have h_step_hyp_27092 : (2 * ((s * (n - 1) : ℕ) : ℝ)) ≤ (θ : ℝ) - 1 := by
    have h2 : ((2 * (s * (n - 1)) + 1 : ℕ) : ℝ) ≤ θ := by
      exact_mod_cast (show 2 * (s * (n - 1)) + 1 ≤ θ by rw [← mul_assoc]; exact hθ)
    push_cast at h2 ⊢
    linarith
  let Φ : MatrixLinearNs166 K n σ →ₗ[K] MatrixLinearNs166 K n (α ⊕ β) :=
    (LinearMap.mulLeft K (coeffDef_64 p K n (β := β) den ^ E)).comp
      ((pull p K n fun x : σ => (Sum.inl (e x) : α ⊕ β)).toLinearMap.comp (LinearMap.mulLeft K B))
  have hΦ : Φ (IsPolynomialRingsExistsPred102 p (fun _ : σ => n) K h₀) ∈ M * IsSubmoduleAbsLePred p _ K 1 (k₂ : ℝ) := by
    refine (Submodule.span_le (p := (M * IsSubmoduleAbsLePred p _ K 1 (k₂ : ℝ)).comap Φ)).2 ?_ hG
    rintro x ⟨I, hI, A, hA, rfl⟩
    have h_eq_hyp_4238 : deg_ne_lem p 1 I ≤ (θ : ℝ) - 1 := by
      push_cast at hI h_step_hyp_27092 ⊢
      linarith
    have hBA : B * A ∈ IsSubmoduleAbsLePred p (fun _ : σ => n) K 1 κ := by
      have := witt_subspace_mem_lem_190 hB hA
      rwa [h_step_hyp_49788] at this
    have analyticMatrixDef := (h_step_hyp_56518 _ matrix_linear_eq_zero_lem_1192).1 1 κ (B * A) hBA
    have hk' : (k₁ : ℝ) + κ ≤ k₂ := by exact_mod_cast hk
    have hmem := matrix_linear_mem_of_submodule_lem_122 M hk' (hH I h_eq_hyp_4238) analyticMatrixDef
    show Φ (D p K I (Q ^ (a + θ)) * A) ∈ M * IsSubmoduleAbsLePred p _ K 1 (k₂ : ℝ)
    simp only [Φ, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    convert hmem using 1
    rw [map_mul, map_mul, map_mul]
    ring
  refine ⟨X s₀ ^ (κ - δ) * h₀, mul_ne_zero (pow_ne_zero _ (X_ne_zero s₀)) hh₀, ?_, ?_⟩
  · have := (isHomogeneous_X_pow s₀ (κ - δ)).mul hhom
    rwa [Nat.sub_add_cancel hδ] at this
  · rw [← (h_step_hyp_56518 _ matrix_linear_eq_zero_lem_1192).2.2.2.1, map_mul]
    exact hΦ
