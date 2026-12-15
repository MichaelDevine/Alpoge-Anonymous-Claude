module
public import Proofs.WittSubspace.CoreArithmeticNs1322PolynomialRingsNs182

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.MatrixLinearNs2480
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

theorem matrix_linear_le_lem_2118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (t : ℝ) (c : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun _ => t) c = t * deg_ne_lem p 1 c := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.MatrixLinearNs2480

open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322 in
theorem Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.matrix_linear_le_lem_410 : Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322.IsWittMvpolyPolyLePred2 := by
  intro p _ K _ _ n α β _ _ den num T k θ a P hT hP
  classical
  have hgen : ∀ (τ : α ⊕ β → ℝ) (B : ℝ), T (P ^ (a + θ)) ∈ IsSubmoduleAbsLePred p _ K τ B → (∀ l, 0 ≤ τ l) →
      IsWittMvpolyPolyExistsPred22 p K n T θ a P ≤ IsSubmoduleAbsLePred p _ K τ B := by
    intro τ B hB hτ
    refine Submodule.span_le.mpr ?_
    rintro x ⟨I, -, rfl⟩
    have h := witt_subspace_mem_lem_516 I hB
    exact supp_iff_lem_50.2 fun c hc => le_trans (supp_iff_lem_50.1 h c hc) (by linarith [witt_subspace_le_lem_98 (p := p) hτ I])
  refine ⟨fun k' hk' => ?_, fun τ t₀ γ ht₀ hτ hγ h_mem_hyp_1184 => ?_⟩
  · refine hgen 1 k' ?_ (fun _ => by simp)
    have h1 := hT.deg 1 1 _ _ zero_le_one (fun _ => ⟨by simp, by simp⟩) (abs_mem_lem_232 hP (a + θ))
    refine supp_iff_lem_50.2 fun c hc => le_trans (supp_iff_lem_50.1 h1 c hc) ?_
    have hk : ((wittSubspaceDef_560 n k θ a : ℕ) : ℝ) ≤ k' := by exact_mod_cast hk'
    simp only [wittSubspaceDef_560] at hk
    push_cast at hk ⊢
    linarith
  · have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
    have h_mem_hyp_1110 : P ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * k) := supp_iff_lem_50.2 fun c hc => by
      have e1 := sum_le_lem_1482 (p := p) (ω' := fun _ => t₀) (fun l => (hτ l).2) c
      rw [MatrixLinearNs2480.matrix_linear_le_lem_2118] at e1
      have e2 := supp_iff_lem_50.1 hP c hc
      linarith [mul_le_mul_of_nonneg_left e2 ht₀]
    have deriv_coeff_nat_deg_le_lem_6 : P ^ (a + θ) ∈ IsSubmoduleAbsLePred p _ K τ (a * γ + θ * (t₀ * k)) := by
      rw [pow_add]
      exact witt_subspace_mem_lem_190 (abs_mem_lem_232 h_mem_hyp_1184 a) (abs_mem_lem_232 h_mem_hyp_1110 θ)
    have h1 := hT.deg τ t₀ _ _ ht₀ hτ deriv_coeff_nat_deg_le_lem_6
    refine hgen τ _ (supp_iff_lem_50.2 fun c hc => le_trans (supp_iff_lem_50.1 h1 c hc) (le_of_eq ?_)) h_le_hyp_8702
    push_cast
    ring
