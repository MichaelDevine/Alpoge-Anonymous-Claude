module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLogCard
public import Proofs.WittSubspace.FieldWittSubspaceNs634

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

theorem padic_val_eq_of_prime_lem_16 (hb : ∀ j, b j = (ω j : L)) (deg : ConvexMeasureNs62 A) (ℓ : Nat.Primes) (S : core_arithmetic_eq_lem_16174.W.M.Sub κ)
    (hS : core_arithmetic_eq_lem_16174.W.ConvexMeasureNs104 S) (a : 𝓞 L) (ha : a ≠ 0) :
    core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (ConvexMeasureNs826.matrixLinearDef_900 S) := by
  classical
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  have h_log_lt_hyp_10 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have hlg : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 S := ConvexMeasureNs826.matrix_le_lem_220 S
  have hd : (Module.finrank ℚ L : ℝ) = Fintype.card D := by
    rw [Module.finrank_eq_card_basis b]
  have h_lt_hyp_842 : (0 : ℝ) < Fintype.card D := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  obtain ⟨C, hC⟩ := core_arithmetic_eq_lem_16174.matrix_log_card_ne_zero_lem_2 ω hb deg S hS
  set χ : 𝓞 L → ℝ := fun x => Real.log (ℓ : ℕ) * (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ x S).toReal with h_step_hyp_9744
  have hχ : WittSubspaceNs634 χ := by
    intro x y hx hy
    simp only [h_step_hyp_9744]
    rw [core_arithmetic_eq_lem_16174.witt_subspace_eq_of_prime_lem_136 ω hb ℓ x y hx hy S,
      ENNReal.toReal_add (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ x hx S) (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ y hy S)]
    ring
  have hnn : ∀ x : 𝓞 L, x ≠ 0 → 0 ≤ χ x := fun x _ =>
    mul_nonneg h_log_lt_hyp_10.le ENNReal.toReal_nonneg
  have mvpoly_poly_ideal_exists_lem_42 : ∀ x : 𝓞 L, x ≠ 0 →
      χ x ≤ (Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S) * Real.log (NumberField.house (x : L)) + C := by
    intro x hx
    have hw : A.ConvexMeasureNs104 (core_arithmetic_eq_lem_16174.e κ S) := core_arithmetic_eq_lem_16174.finrank_prop_lem_20 S hS
    have hs := deg.summable (matrixDef_8 ω (x • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S) hw
    have hsum := A.log_prime_eq_of_matrix_lem hs
    have hle : Real.log (ℓ : ℕ) * A.matrixMatrixPrimeDef_2 ℓ (matrixDef_8 ω (x • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S) ≤
        A.tau_2 (matrixDef_8 ω (x • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S) :=
      hsum.le_tsum ℓ (fun j _ => mul_nonneg (Real.log_nonneg (by exact_mod_cast j.2.one_lt.le))
        (by rw [A.matrix_ne_lem_22]; exact ENNReal.toReal_nonneg))
    have h1 : χ x = Real.log (ℓ : ℕ) * A.matrixMatrixPrimeDef_2 ℓ (matrixDef_8 ω (x • (1 : Matrix κ κ (𝓞 L)))) (core_arithmetic_eq_lem_16174.e κ S) := by
      simp only [h_step_hyp_9744]; rw [A.matrix_ne_lem_22]; rfl
    rw [h1]
    exact hle.trans (hC x hx)
  have hint : ∀ q : ℤ, q ≠ 0 →
      χ (q : 𝓞 L) = (Fintype.card D * ConvexMeasureNs826.matrixLinearDef_900 S) * (padicValInt ℓ q : ℝ) * Real.log (ℓ : ℕ) := by
    intro q hq
    simp only [h_step_hyp_9744]
    rw [core_arithmetic_eq_lem_16174.padic_val_card_eq_of_prime_lem ω ℓ q hq S, ENNReal.toReal_ofReal (by positivity)]
    ring
  have key := hχ.padic_val_finrank_log_ne_zero_lem (ℓ := (ℓ : ℕ)) hnn mvpoly_poly_ideal_exists_lem_42 hint a ha
  simp only [h_step_hyp_9744] at key
  rw [hd] at key
  have hT : (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := by
    have h2 : Real.log (ℓ : ℕ) * (core_arithmetic_eq_lem_16174.matrixPrimeDef_12 ω ℓ a S).toReal =
        Real.log (ℓ : ℕ) * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S) := by
      rw [key]; field_simp
    exact mul_left_cancel₀ h_log_lt_hyp_10.ne' h2
  rw [← ENNReal.ofReal_toReal (core_arithmetic_eq_lem_16174.witt_subspace_ne_of_prime_lem_2 ω hb ℓ a ha S), hT,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end WittSubspaceNs622

end AnalyticZeroFree.Field
