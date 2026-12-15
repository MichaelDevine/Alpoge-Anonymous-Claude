import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.CombinatoricsGraph.TNormLe1096

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.T
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 hiding polynomial_rings_eq_of_matrix_lem_166 artin_galois_iff_lem_86 submoduleDef_248
open W (CombinatoricsGraphNs186 CoreArithmeticNs86)
open W.MatrixLinearNs852

theorem card_eq_lem_402 : PureShimuraBounds.B.IsCardMemPred4 := fun g M 𝒯 ⟨hM, _, _, _, _, _, _, _, _, _, b⟩ => by
  rw [← Fintype.card_perm]
  refine ⟨fun δ s τ hτ _ h => ?_, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38⟩ := b.mono δ
    obtain ⟨t, t2, matrix_linear_le_lem_2088⟩ := matrix_linear_ne_zero_lem_38 _ hτ
    obtain ⟨i, hi⟩ := combinatorics_graph_exists_lem_356 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (matrix_linear_le_lem_2088 ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, matrix_linear_mem_lem_1776, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (MatrixLinearNs1568 g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, linear_recurrence_eq_lem_476, v⟩ := (core_arithmetic_eq_lem_4440 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568 δ hτ (core_arithmetic_eq_lem_2592 matrix_linear_eq_lem_7998 (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero linear_recurrence_eq_lem_476, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := CoreArithmeticNs3844.matrix_exists_lem_76 h (CoreArithmeticNs3844.artinGaloisDef_324 c)
    have := v M _ (by positivity) dvd_rfl (CoreArithmeticNs3844.artinGaloisDef_324 c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      CoreArithmeticNs3844.artin_galois_eq_lem_6160 _ _ _ hM, ← CoreArithmeticNs3844.core_arithmetic_eq_lem_6676, ← CoreArithmeticNs3844.core_arithmetic_eq_lem_6676, ComplexAnalyticNs108.coreArithmeticDef_62, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), artin_galois_ne_zero_lem_124, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ linear_recurrence_eq_lem_476]

end PureShimura.CoreArithmeticNs3740.T
