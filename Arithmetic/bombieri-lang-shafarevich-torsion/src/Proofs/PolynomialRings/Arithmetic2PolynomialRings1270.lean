module
public import Proofs.WittSubspace.Arithmetic2PolyFinrankStruct
public import Proofs.WittSubspace.Arithmetic2WittPrime26
public import Proofs.MatrixLinear.Arithmetic2FinrankLogNat

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField

theorem polynomial_rings_prop_lem_1270 (h1 : PolyFinrankStruct) (h2 : MvpolyPolyCoeffStruct56) (h3 : MvpolyPolyLogStruct) (h4 : WittPolyPrimeStruct) (h5 : MvpolyPolyCardStruct54) (core_arithmetic_eq_lem_23628 : WittMvpolyPolyStruct2) :
    IsCardLePred122 blockSize := by
  classical
  refine ⟨witt_subspace_le_lem_208, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd core_arithmetic_le_lem_1142 hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ h_le_hyp_6572 hz hρ hu hM h_step_hyp_53524
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, h_tot_deg_le_hyp_6, h_le_hyp_4490, hNe⟩ := h2 F d θ f Δ co hT
  have h_lt_hyp_742 : (0 : ℝ) < (((Q + 1) * blockSize k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (witt_subspace_le_lem_776 k))
  obtain ⟨ρ', h_step_hyp_29196, h_mem_hyp_3336, h_step_hyp_12360⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * blockSize k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' h_lt_hyp_742).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, h_not_hyp_16, hpk, h_mem_hyp_1406⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd core_arithmetic_le_lem_1142 hn hs
    h_tot_deg_le_hyp_6 h_le_hyp_4490 hNe h_step_hyp_29196 h_mem_hyp_3336 h_step_hyp_12360 hC hJ₀ h_le_hyp_6572 hz hρ hu hM h_step_hyp_53524
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => h_not_hyp_16 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => h_not_hyp_16 (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (witt_subspace_le_lem_208 k)) hpk, hσ, ?_⟩
  exact core_arithmetic_eq_lem_23628 F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd core_arithmetic_le_lem_1142 hNe (fun i => (hρ i).1) h_step_hyp_12360 hΔ hσ h_mem_hyp_1406

theorem polynomial_rings_prop_lem_874 (t0 : IsMatrixLinearEqPred1432) (t1 : FinrankLogNatDegStruct) (t2 : PolyFinrankLinIndepStruct4) (matrix_linear_le_lem_2088 : PolyFinrankLinIndepStruct) (matrix_linear_lt_lem_352 : PolyFinrankLinIndepStruct2)
    (n1 : MvpolyPolyCoeffStruct56) (r1 : MvpolyPolyLogStruct) (e0 : IsWittSubspaceEqPred1386) (e1 : IsWittPolyDerivExistsPred2) (a1 : MvpolyPolyCardStruct54)
    (x0 : IsWittSubspaceEqPred520) (x1 : IsWittPrimeMemPred) (core_arithmetic_le_lem_5742 : IsWittPrimeSumEqPred) (core_arithmetic_le_lem_5916 : IsWittPrimeCoeffEqPred4) (core_arithmetic_le_lem_306 : IsPrimeLePred44) (core_arithmetic_le_lem_2382 : IsPrimeLePred10) (core_arithmetic_le_lem_2118 : IsWittPrimeCoeffLtPred4)
    (core_arithmetic_le_lem_1870 : WittMvpolyPolyStruct) (core_arithmetic_le_lem_5120 : WittMvpolyPolyStruct40) : IsCardLePred122 blockSize :=
  polynomial_rings_prop_lem_1270 (t0 t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352) n1 r1 (e0 e1) a1 (x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 core_arithmetic_le_lem_2118 core_arithmetic_le_lem_1870 core_arithmetic_le_lem_5120)

end Arithmetic2
