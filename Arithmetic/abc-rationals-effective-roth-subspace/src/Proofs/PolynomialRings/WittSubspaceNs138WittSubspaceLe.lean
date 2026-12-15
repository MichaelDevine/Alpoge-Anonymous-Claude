import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.WittSubspace.WittSubspaceNs86CoeffEqZero
import Proofs.WittSubspace.WittSubspaceWeightsNs12WeightsCombinatoricsGraph460

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2 Arithmetic2.V PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.V.EffectiveForm

private theorem witt_subspace_le_lem_62 {a : ℕ} {G G' : ℕ → ℕ} (hG : CoreArithmeticNs24 a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hG
  have h_step_hyp_36490 : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (h_le_hyp_5482 b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (h_step_hyp_36490 b)
  have h_le_hyp_2648 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := matrix_linear_eq_of_mvpoly_poly_lem_444
    _ ≤ G g := h_step_hyp_36490 g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := h_le_hyp_2648
    _ ≤ G' g := core_arithmetic_le_of_exp_norm_lem g

theorem CombinatoricsGraphNs718.witt_subspace_eq_lem_1834 : MatrixLinearNs1300 WittSubspaceNs86.WittMvpolyPolyStruct8 := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨WittSubspaceWeightsNs12.mvpolyPolyDef_408 𝓜,
    (WittSubspaceNs86.witt_subspace_le_lem_928 hB).trans (witt_subspace_le_lem_62 hG g),
    WittSubspaceNs86.coeff_eq_zero_of_witt_mvpoly_lem_2 WittSubspaceWeightsNs12.witt_exists_lem_4 𝓜 I hH hC⟩

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
