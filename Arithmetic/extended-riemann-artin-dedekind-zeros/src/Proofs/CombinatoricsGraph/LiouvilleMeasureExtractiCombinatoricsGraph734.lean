module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraphStruct42Part2
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1106CombinatoricsGraph1578Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {I : Finset matrixDef_658} {E : Finset ℝ}

theorem combinatorics_graph_prop_lem_734 {x : ConvexMeasureNs406 matrixDef_658} (hx : Local2 I E x) {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)}
    (hg : Renaming g I) : Local2 I E (x.move g) := by
  obtain ⟨hc, hi⟩ := CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_642 ⟨hx.1, hx.2.1⟩ hg
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [ConvexMeasureNs406.move, hx.2.2.2 s t hs hst hE]

theorem combinatorics_graph_le_lem_1734 {x x' : ConvexMeasureNs406 matrixDef_658} (hx : Local2 I E x) (hx' : Local2 I E x') :
    Local2 I E (x.add x') := by
  obtain ⟨hc, hi⟩ := Finset.union_self I ▸ CombinatoricsGraphNs1106.combinatorics_graph_eq_lem_1902 ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [ConvexMeasureNs406.add, not_le.mpr hs, not_le.mpr (hs.trans_le hst), ↓reduceIte,
    hx.2.2.2 s t hs hst hE, hx'.2.2.2 s t hs hst hE]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
