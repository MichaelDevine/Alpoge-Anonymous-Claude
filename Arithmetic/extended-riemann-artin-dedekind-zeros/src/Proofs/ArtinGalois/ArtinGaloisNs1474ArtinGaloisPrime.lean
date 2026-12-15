module
public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.QuantitativeMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem artin_galois_prop_of_prime_lem_16 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureShapesNs ω S n a) (hω : w.ArtinGaloisNs846 ω) {q : σ → ℕ}
    [∀ α, NeZero (q α)] {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) {B e : ℝ}
    (h : w.ConvexMeasureNs1088 ω S n a (zmodZmodDef_186 w X) B e) : ArtinGaloisNs3200 w ω S n a q B e := by
  intro X' hX'
  have h_step_hyp_32896 : MatrixLinearNs1134 fun o α => X' α o := by convert hX'
  obtain ⟨g, hg⟩ := MatrixLinearNs1134.conj hX h_step_hyp_32896
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (zmodZmodDef_186 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α.1 o) = α.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α.1 o')
      rw [h']⟩
  have key := CombinatoricsGraphNs232.ConvexMeasureNs1088.move hst hω hV h g
  have e : zmodZmodDef_186 w X' = fun α => convex_measure_eq_lem_1760 g (zmodZmodDef_186 w X α) := by
    funext α
    have hx : X' α.1 = fun o => (convex_measure_eq_lem_1760 g fun o α => X α o) o α.1 := by rw [hg]
    unfold zmodZmodDef_186
    rw [hx]
    rfl
  rw [e]
  convert key

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1474
