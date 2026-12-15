module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1256

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem core_arithmetic_eq_of_zmod_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ}
    [∀ α, NeZero (q α)] (N : ℕ) {a : τ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α))
    (X : towerBound → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : MatrixLinearNs1134 X) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o i α => X o (α, i)) =
      w.zmodDef_132 N J (fun k ω => X ω k) := by
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : τ × Fin N, ConvexMeasureConeNs14 ((J k.1).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun ω => X ω k) ∧
      ConvexMeasureConeNs2 (fun ω => X ω k) ((J k.1).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun ω => X ω k) := fun k =>
    ⟨convex_measure_mem_lem_406 w.A.prod ((J k.1).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ (hU k)), (J k.1).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hI hx
  have hp := hK.core_arithmetic_eq_lem_576 hmem
  have hc := hK.core_arithmetic_eq_lem_3778 (s := Finset.univ) (t := Finset.univ)
    (u := fun (α : τ) (i : Fin N) => (J α).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun ω => X ω (α, i))
    (fun α _ i _ => hmem (α, i))
  exact (hp.trans hc).symm

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1256

end
