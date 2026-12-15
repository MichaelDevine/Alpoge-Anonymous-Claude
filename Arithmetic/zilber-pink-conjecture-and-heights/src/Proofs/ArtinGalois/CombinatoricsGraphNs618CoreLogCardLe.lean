module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreConvexMeasureEq
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure710

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Core
variable {P : Nat.Primes} [Fact (P : ℕ).Prime] {W : primeZmodDef_40 (P : ℕ)} [W.IsDense] {D : ConvexMeasureNs90 W}
  (PolynomialRingsNs2078 : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ}

theorem log_card_le_of_zmod_lem_4 (w : CombinatoricsGraphNs232 L) {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} {V : σ → towerBound → 𝓞 L}
    (hV : ∀ α, Loc (V α)) {τ' : ℝ} (h_step_hyp_15398 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : w.CombinatoricsGraphNs150 P n τ' E V) :
    dist (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A fun o α => E α o) (absDef_484 (fun o α => V α o) (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * artinGaloisDef_72 (2 * τ') (n * Real.log ((P : ℕ) : ℝ)) :=
  convex_measure_prop_of_log_card_lem_52 PolynomialRingsNs2078 hA h_lt_hyp_82 hE.1 (Loc.coreArithmeticDef_34 hV) (f := fun α z => w.matrix_linear_exists_lem_470 P n (z α)) h_step_hyp_15398 hτ₁ fun α => hE.2 α

end Core

theorem log_le_lem_1400 (w : CombinatoricsGraphNs232 L) {S G : ℝ} (hS : 100 ≤ S) (hc : w.artinGaloisDef_1328 ≤ S) (hG : 1 ≤ G)
    (diff_on_diff_exists_lem_8 : Real.log G ≤ S) {N : ℕ} (hN : (N : ℝ) ≤ 2 * S ^ 20) :
    400 * w.artinGaloisDef_1328 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 :=
  by
  have hS0 : 0 < S := by linarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  have hX : 0 ≤ (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) := by positivity
  calc 400 * w.artinGaloisDef_1328 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      = 400 * w.artinGaloisDef_1328 * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) := by ring
    _ ≤ 400 * S * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ 400 * S * ((2 * S ^ 20) * (2 * S ^ 3) * (2 * S)) := by gcongr
    _ = 3200 * S ^ 25 := by ring
    _ ≤ S ^ 5 * S ^ 25 := by
        gcongr
        calc (3200 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ S ^ 5 := by gcongr
    _ = S ^ 30 := by ring

end AnalyticZeroFree.Field.Quantitative
