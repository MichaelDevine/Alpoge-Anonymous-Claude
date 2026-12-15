module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.QuantitativeAbsLeZmodPart2
public import Proofs.ArtinGalois.ArtinGaloisNs1880CardZmodEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1890
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_zmod_eq_of_prime_lem_2 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {Ω v : ℕ} [NeZero Ω] [NeZero v] {X : towerBound → convexMeasureDef_696 w.D (Ω * v)} (hX : MatrixLinearNs1134 X) (hm : (P : ℕ) ^ n ≤ Ω) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Ω) E (fun _ => w.artinGaloisDef_1058 1 X) ∧
        Indep (fun o i => E i o) fun o => (zmodDef_178 w.D Ω v (X o)).2 := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hU, -, hUV⟩ := convex_measure_eq_of_zmod_lem_458 hX
  have h_step_hyp_29060 : Loc fun o => (zmodDef_178 w.D Ω v (X o)).2 := hUV.2.1
  obtain ⟨E', h_exp_le_hyp_114, h_step_hyp_38644⟩ := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880.card_zmod_eq_of_prime_lem_4 w hP n hm hU h_step_hyp_29060 hUV
  let g : (w.D → Fin v) → (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := fun k i =>
    w.matrix_linear_exists_lem_470 P n (i.2 • ∑ c, (((Ω * (k c).val : ℕ) : ℤ)) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 c)
  obtain ⟨h_step_hyp_53932, h_step_hyp_8174⟩ := Indep.wittSubspaceDef_454 h_exp_le_hyp_114.1 h_step_hyp_38644 fun k => Equiv.addRight (g k)
  refine ⟨fun i o => E' i o + g ((zmodDef_178 w.D Ω v (X o)).2) i, ⟨h_step_hyp_53932, fun α τ' => ?_⟩, h_step_hyp_8174⟩
  refine le_trans (convex_measure_iff_lem_124 ?_) (h_exp_le_hyp_114.2 α τ')
  intro o coeff_ne_zero_of_val_lem heq
  apply coeff_ne_zero_of_val_lem
  show E' (α, τ') o + g ((zmodDef_178 w.D Ω v (X o)).2) (α, τ') = w.matrix_linear_exists_lem_470 P n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o))
  rw [heq, sum_eq_lem_2410 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X o), smul_add, map_add]

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs1890
