module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618WittSubspaceEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisEqPart4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace MatrixLinearNs1712
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_eq_of_prime_lem_34 {w : CombinatoricsGraphNs232 L} {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) (a : 𝓞 L) :
    w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := by
  unfold CombinatoricsGraphNs232.matrix_linear_exists_lem_470
  rw [dif_pos hP]
  rfl

theorem artin_galois_prop_of_prime_lem_84 {σ : Type} [Fintype σ] [DecidableEq σ] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {B B' e e' : ℝ} (hB : B ≤ B') (he : e ≤ e') (h : w.ConvexMeasureNs74 ω S n a β q B e) :
    w.ConvexMeasureNs74 ω S n b β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, hfe, hf⟩ := h X hX
  refine ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, core_arithmetic_eq_zero_lem_46, hfe.trans he, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem zmod_exists_lem_12 (w : CombinatoricsGraphNs232 L) (q₁ mvpolyPolyMvpolyDef_40 : ℕ) [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] :
    ∃ (X : towerBound → convexMeasureDef_696 w.D q₁) (Y : towerBound → convexMeasureDef_696 w.D mvpolyPolyMvpolyDef_40), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y) ∧ Loc (mvpoly_poly_eq_lem_28 X Y) := by
  exact convex_measure_exists_lem_202 (D := w.D) q₁ mvpolyPolyMvpolyDef_40

theorem matrix_linear_prop_of_zmod_lem_22 {w : CombinatoricsGraphNs232 L} {β : L ≃ₐ[ℚ] L} {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → convexMeasureDef_696 w.D q₁}
    {Y : towerBound → convexMeasureDef_696 w.D mvpolyPolyMvpolyDef_40} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (k : ℤ) :
    MatrixLinearNs1134 (w.zmodDef_188 β X fun o => (k : 𝓞 L) * w.artinGaloisDef_1058 β Y o) := by
  exact convex_measure_eq_lem_2696 (w.matrix_linear_eq_of_mvpoly_poly_lem β) h (k : 𝓞 L)

theorem convex_measure_eq_of_zmod_lem_464 {w : CombinatoricsGraphNs232 L} {β : L ≃ₐ[ℚ] L} {q₁ mvpolyPolyMvpolyDef_40 : ℕ} {X : towerBound → convexMeasureDef_696 w.D q₁} {Y : towerBound → convexMeasureDef_696 w.D mvpolyPolyMvpolyDef_40}
    (h : Loc (mvpoly_poly_eq_lem_28 X Y)) (k : ℤ) : Loc (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => (k : 𝓞 L) * w.artinGaloisDef_1058 β Y o)) := by
  exact convex_measure_eq_lem_2228 (w.matrix_linear_eq_of_mvpoly_poly_lem β) h (k : 𝓞 L)

theorem zmod_eq_lem_956 {w : CombinatoricsGraphNs232 L} {β : L ≃ₐ[ℚ] L} {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → convexMeasureDef_696 w.D q₁}
    {Y : towerBound → convexMeasureDef_696 w.D mvpolyPolyMvpolyDef_40} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {E₆ E' : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E')) {τ : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => E₆ ω ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o) ω)) +
      card_abs_prod_le_lem (fun ω => E' ω ≠ w.matrix_linear_exists_lem_470 P n (w.artinGaloisDef_1058 β Y ω)) + 12 * Fintype.card w.D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ τ)
    (v : ℕ) (core_arithmetic_eq_lem_15176 : v ≤ 6) :
    w.CombinatoricsGraphNs150 P n τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod ((P : ℕ) ^ n)) * E' ω)
      (fun _ => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => ((v : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 β Y o)) := by
  have hrd := artin_galois_eq_of_prime_lem_34 hP n
  have h := convex_measure_prop_of_card_zmod_lem_52 (w.matrix_linear_eq_of_mvpoly_poly_lem β) hXY (w.prime_zmod_mem_fld P hP n) hE (τ := τ) (by simpa only [hrd] using hτ) v core_arithmetic_eq_lem_15176
  unfold CombinatoricsGraphNs232.CombinatoricsGraphNs150
  simp only [hrd]
  exact h

theorem convex_measure_prop_of_prime_zmod_lem_34 {w : CombinatoricsGraphNs232 L} {β : L ≃ₐ[ℚ] L} {q₁ mvpolyPolyMvpolyDef_40 : ℕ} [NeZero q₁] [NeZero mvpolyPolyMvpolyDef_40] {X : towerBound → convexMeasureDef_696 w.D q₁}
    {Y : towerBound → convexMeasureDef_696 w.D mvpolyPolyMvpolyDef_40} (hXY : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) (hSp : P ∈ w.IsMultiplicativeSpectrumPoint)
    {E₆ E' : towerBound → ZMod ((P : ℕ) ^ 1)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₆ E'))
    (hind : Indep E' (mvpoly_poly_eq_lem_28 (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o)) E₆)) {τ : ℝ}
    (hτ : card_abs_prod_le_lem (fun ω => E₆ ω ≠ w.matrix_linear_exists_lem_470 P 1 (w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o) ω)) +
      card_abs_prod_le_lem (fun ω => E' ω ≠ w.matrix_linear_exists_lem_470 P 1 (w.artinGaloisDef_1058 β Y ω)) + 12 * Fintype.card w.D * (mvpolyPolyMvpolyDef_40 : ℝ) / q₁ ≤ τ) :
    w.CombinatoricsGraphNs150 P 1 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o))
          (fun (_ : Unit) => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => (((2 : ℕ) : ℤ) : 𝓞 L) * w.artinGaloisDef_1058 β Y o))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (mvpoly_poly_eq_lem_28 (fun o (_ : Unit) => w.artinGaloisDef_1058 β (w.zmodDef_188 β X fun o => 6 * w.artinGaloisDef_1058 β Y o) o)
          (fun o (_ : Unit) => E₆ o)) := by
  have hrd := artin_galois_eq_of_prime_lem_34 hSp 1
  have h := convex_measure_prop_of_prime_zmod_lem_20 (w.matrix_linear_eq_of_mvpoly_poly_lem β) hXY hP (w.prime_zmod_mem_fld P hSp 1) hE hind (τ := τ) (by simpa only [hrd] using hτ)
  refine ⟨?_, h.2⟩
  unfold CombinatoricsGraphNs232.CombinatoricsGraphNs150
  simp only [hrd]
  exact h.1

theorem artin_galois_prop_of_prime_zmod_lem_8 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : CombinatoricsGraphNs232 L}
    {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ} {E : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    {E' : σ' → towerBound → ZMod ((P : ℕ) ^ n)} {V : σ → towerBound → 𝓞 L} {V' : σ' → towerBound → 𝓞 L}
    (h : w.CombinatoricsGraphNs150 P n τ (Sum.elim E E') (Sum.elim V V')) : w.CombinatoricsGraphNs150 P n τ E V := by
  exact convex_measure_prop_of_zmod_lem_188 (f := fun a => w.matrix_linear_exists_lem_470 P n a) h

theorem convex_measure_prop_of_prime_zmod_lem_66 {σ : Type} [Fintype σ] [DecidableEq σ] {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n a) {V : σ → towerBound → 𝓞 L} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V) : w.ArtinGaloisNs2378 ω S n a V := by
  exact ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

end MatrixLinearNs1712

end AnalyticZeroFree.Field.Quantitative
