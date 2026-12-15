module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2278
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_prop_lem_2184 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (p : 𝓞 L × 𝓞 L) (hp : p ≠ 0) :
    h.ConvexMeasureReductionNs2 (E.matrixLinearDef_38.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L))) := by
  classical
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have h1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have h2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨?_, fun a => ?_⟩
  · refine (E.toData2.matrix_linear_eq_lem_9752.image (fun b => b.convex_measure_eq_lem_120 ((p.1 : L), (p.2 : L)))).subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, (E.toData2.convex_measure_eq_lem_4358 _ a).symm⟩
  · rw [E.toData2.convex_measure_eq_lem_4358 _ a, E.toData2.matrix_linear_eq_lem_7538 _ hq]
    exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (E.toData2.matrix_linear_prop_lem_1748 (fun v b => (E.fin v).2 b) _ _).1

end AnalyticZeroFree.Field.ArtinGaloisNs2278
