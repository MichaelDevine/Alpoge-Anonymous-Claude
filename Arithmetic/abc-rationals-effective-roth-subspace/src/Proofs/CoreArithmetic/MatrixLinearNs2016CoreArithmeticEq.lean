import Proofs.WittSubspace.MatrixLinearNs2016WittSubspace212
import Proofs.CoreArithmetic.MatrixLinearNs2016DiscrAbsLe
import Proofs.MatrixLinear.MatrixLinearNs2016NatDegLt
import Proofs.WittSubspace.MatrixLinearNs2016SubstitutionMvpolyPolySum
import Proofs.WittSubspace.MatrixLinearNs2016Sum90
import Proofs.PolynomialRings.MatrixLinearNs2016PolynomialRingsEq
import Proofs.ArtinGalois.MatrixLinearNs2016SubmoduleLe158
import Proofs.CoreArithmetic.Arithmetic2CardLePred122

section

noncomputable section

namespace ExplicitBounds.MatrixLinearNs2016


theorem core_arithmetic_eq_lem_16612 : Arithmetic2.IsCardLePred122 wittSubspaceDef_782 := by
  refine ⟨witt_subspace_le_lem_140, ?_⟩
  intro d ι κ _ _ n s k J₀ Q _ _ hdk core_arithmetic_le_lem_1142 hnk _ hC F _ _ hF J z ρ u g τ γ M hJ₀ matrix_eq_zero_lem_168 hz hρ hu hM h_matrix_hyp_10
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := poly_exists_of_finrank_lem F d hF
  obtain ⟨Nf, h_nat_deg_le_hyp_108, h_step_hyp_29664, h_step_hyp_60142⟩ := mvpoly_poly_sum_eq_lem_68 hT
  have hQ : (0 : ℝ) < ((Q + 1) * wittSubspaceDef_782 k : ℕ) := by
    have : 0 < wittSubspaceDef_782 k := by
      unfold wittSubspaceDef_782 wittSubspaceDef_212; positivity
    positivity
  obtain ⟨ρ', h_step_hyp_51958, h_step_hyp_16712, h_sum_hyp_162⟩ :=
    witt_subspace_eq_lem_3478 hT k ρ (J / ((Q + 1) * wittSubspaceDef_782 k : ℕ))
      (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQ).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, h_step_hyp_51160, hkp, h_mem_hyp_1406⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_566 F d ι κ n s k J₀ Q θ f Δ co
    Nf ρ' J z ρ u g τ γ M hT hdk core_arithmetic_le_lem_1142 hnk h_nat_deg_le_hyp_108 h_step_hyp_29664 h_step_hyp_60142 h_step_hyp_51958 h_step_hyp_16712 h_sum_hyp_162 hC hJ₀ matrix_eq_zero_lem_168 hz hρ hu
    hM h_matrix_hyp_10
  have h_not_hyp_16 : ¬ (p : ℤ) ∣ Δ := fun h => h_step_hyp_51160 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := witt_prod_eq_of_poly_prime_lem hT p h_not_hyp_16
  refine ⟨p, hp, σ, fun h => h_step_hyp_51160 (dvd_mul_of_dvd_left h Δ), ?_, hσ,
    artin_galois_prop_of_witt_mvpoly_lem_18 hT h_step_hyp_60142 (fun i => (hρ i).1) h_sum_hyp_162 h_not_hyp_16 hσ h_mem_hyp_1406⟩
  exact (Nat.le_self_pow two_ne_zero k).trans (witt_subspace_le_lem_140 k) |>.trans_lt hkp

end ExplicitBounds.MatrixLinearNs2016
