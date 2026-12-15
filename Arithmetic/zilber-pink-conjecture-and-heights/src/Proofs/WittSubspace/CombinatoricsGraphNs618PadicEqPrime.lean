module
public import Proofs.WittSubspace.CombinatoricsGraphNs618PadicEqPrimePart2
public import Proofs.MatrixLinear.CombinatoricsGraphNs618PiMatrixLinearEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace WittSubspaceNs622
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : MatrixLinearNs110} (core_arithmetic_eq_lem_16174 : WittSubspaceNs622 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem padic_val_eq_of_prime_lem_20 (hb : ∀ j, b j = (ω j : L)) (deg : ConvexMeasureNs62 A) (ℓ : Nat.Primes) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ)
    (a : 𝓞 L) (ha : a ≠ 0) :
    core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 S) := by
  set N : ℕ := padicValInt ℓ (Algebra.norm ℤ a) with hN
  have hfin := core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S
  have h_step_hyp_38392 : ∀ S' : core_arithmetic_eq_lem_16174.W.M.Sub κ, core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 S' →
      (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S').toReal = (N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S' := by
    intro S' hS'
    rw [core_arithmetic_eq_lem_16174.padic_val_eq_of_prime_lem_16 ω hb deg ℓ S' hS' a ha, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (ConvexMeasureNs826.matrix_le_lem_220 _)]
  have hlg : ∀ S' : core_arithmetic_eq_lem_16174.W.M.Sub κ, |ConvexMeasureNs826.matrixLinearDef_900 S - ConvexMeasureNs826.matrixLinearDef_900 S'| ≤ ConvexMeasureNs2062.convexMeasureDef_34 S S' := by
    intro S'
    have h := ConvexMeasureNs2062.abs_le_lem_772 S S'
    simpa only [ConvexMeasureNs826.convex_measure_eq_lem_1920] using h
  have h_le_hyp_12796 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  set C : ℝ := (N : ℝ) * Fintype.card D + N + 1 with hC
  have h_lt_hyp_366 : 0 < C := by positivity
  have key : (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal = (N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨S', hS', hdist⟩ := core_arithmetic_eq_lem_16174.artin_galois_exists_lem_8 S (ε / C) (div_pos hε h_lt_hyp_366)
    have h1 := core_arithmetic_eq_lem_16174.padic_val_card_le_of_prime_lem_6 ω hb ℓ a ha S S'
    have h2 := hlg S'
    have h3 := h_step_hyp_38392 S' hS'
    have core_arithmetic_eq_lem_3242 : 0 ≤ ConvexMeasureNs2062.convexMeasureDef_34 S S' := ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _
    have h_eq_hyp_7304 : C * ConvexMeasureNs2062.convexMeasureDef_34 S S' ≤ ε := by
      have := (lt_div_iff₀ h_lt_hyp_366).1 hdist
      nlinarith
    rw [Real.dist_eq]
    have h4 : |(N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S' - (N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S| ≤ (N : ℝ) * ConvexMeasureNs2062.convexMeasureDef_34 S S' := by
      rw [← mul_sub, abs_mul, abs_of_nonneg h_le_hyp_12796, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h2 h_le_hyp_12796
    calc |(core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal - (N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S|
        = |((core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal - (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S').toReal) +
            ((N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S' - (N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S)| := by rw [h3]; ring_nf
      _ ≤ |(core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal - (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S').toReal| +
            |(N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S' - (N : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S| := abs_add_le _ _
      _ ≤ (N : ℝ) * Fintype.card D * ConvexMeasureNs2062.convexMeasureDef_34 S S' + (N : ℝ) * ConvexMeasureNs2062.convexMeasureDef_34 S S' := add_le_add h1 h4
      _ ≤ C * ConvexMeasureNs2062.convexMeasureDef_34 S S' := by rw [hC]; nlinarith
      _ ≤ ε := h_eq_hyp_7304
  rw [← ENNReal.ofReal_toReal hfin, key, ENNReal.ofReal_mul h_le_hyp_12796, ENNReal.ofReal_natCast]

end WittSubspaceNs622

end AnalyticZeroFree.Field
