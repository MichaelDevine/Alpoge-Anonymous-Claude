import Proofs.WittSubspace.PolynomialRingsNs100CalculusWittSubspace388
import Proofs.PolynomialRings.TowerConstantsCardLe770

noncomputable section
namespace Arithmetic2.PolynomialRingsNs100
open D E E.WittSubspaceNs908 MvPolynomial

theorem polynomial_rings_eq_lem_3822 : IsCardLePred60 := by
  intro ι κ φ _ _ _ n s k J₀ Q hι hκ hφ hn hnk hs hC
  obtain ⟨-, -, -, -, -, h_le_hyp_916, schemes_curves_mem_lem_272⟩ := core_arithmetic_le_lem_4802 ι κ φ n s k hι hκ hφ hn hnk hs
  intro J z ρ u g τ γ M matrix_eq_zero_lem_168 hz hρ hu hM h_matrix_hyp_10
  have hH : ConstantTuple.IsMvpolyPolyPropPred182 s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hX : 0 < (10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 :=
    pow_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos schemes_curves_mem_lem_272 8)) (Nat.succ_pos Q)) 2
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_right J₀ _)).trans matrix_eq_zero_lem_168
  have h_lt_hyp_600 : (0 : ℝ) < J := (Nat.cast_pos.mpr hX).trans_le hJ'
  have h_lt_hyp_1466 : ((J₀ : ℕ) : ℝ) ≤ polynomialRingsDef_1130 k * J := by
    have h1 : ((J₀ : ℕ) : ℝ) ≤ J := (Nat.cast_le.mpr (le_max_left J₀ _)).trans matrix_eq_zero_lem_168
    have h2 : (1 : ℝ) ≤ polynomialRingsDef_1130 k := by exact_mod_cast (show 1 ≤ polynomialRingsDef_1130 k by unfold polynomialRingsDef_1130; omega)
    exact h1.trans (le_mul_of_one_le_left h_lt_hyp_600.le h2)
  obtain ⟨hτ', matrix_linear_eq_lem_8968, prop_fld_1538, h_step_hyp_8770⟩ := core_arithmetic_eq_lem_17460 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ M h_lt_hyp_600 hH hM h_matrix_hyp_10
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hC (polynomialRingsDef_1130 k * J) (IsMvpolyPolyLtPred4 s) (fun j f => eval z (u j f)) g (mvpolyPolyDef_390 n k τ u) (polynomialRingsDef_592 k γ)
    (M' s z u M) h_lt_hyp_1466 hτ' matrix_linear_eq_lem_8968 prop_fld_1538 h_step_hyp_8770
  obtain ⟨hrel, h_step_hyp_11994⟩ := polynomial_rings_le_lem_1390 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ'
    le_rfl hH hq norm_le_lem_540
  obtain ⟨p, hp, h_step_hyp_3920, hkp, h_step_hyp_14332⟩ := core_arithmetic_eq_lem_7230 (y' n k q J z u) (e' n k q J τ z u) (mvpolyPolyAbsDef_80 n k τ ρ u)
    (polynomial_rings_le_lem_1622 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) Q J z ρ u g τ γ q hJ' le_rfl hH hq norm_le_lem_540) hrel h_step_hyp_11994
  refine ⟨p, hp, fun hd => h_step_hyp_3920 (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _),
    lt_trans h_le_hyp_916 hkp, ?_⟩
  exact TowerConstants.polynomial_rings_eq_lem_6306 ι κ φ n s k hι hκ hφ hn hnk hs (Q + 1) J z ρ u g τ γ q h_lt_hyp_600 hH p
    (fun h => h_step_hyp_3920 (Dvd.dvd.mul_right h _)) h_step_hyp_14332

end Arithmetic2.PolynomialRingsNs100
