module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart9
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart7
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic402

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module


theorem core_arithmetic_eq_lem_5538 : RepSumStruct2 := by
  intro G _ _ V _ _ _ ρ
  obtain ⟨ι, _, H, a, hq, h1⟩ := sum_eq_lem_926 G
  have key : ∀ g, ρ.character g =
      ∑ i ∈ Finset.univ, (a i : ℂ) * combinatorics_graph_prop_lem_596 (H i) (fun h => ρ.character (h : G)) g := by
    intro g
    calc ρ.character g = ρ.character g * ∑ i, (a i : ℂ) * artinGaloisDef_1276 (H i) 1 g := by
          rw [h1 g, mul_one]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← artin_galois_eq_of_rep_lem]
          ring
  have hc : CoreArithmeticNs3894 ρ.character := by
    have : CoreArithmeticNs3894 (fun g =>
        ∑ i ∈ Finset.univ, (a i : ℂ) * combinatorics_graph_prop_lem_596 (H i) (fun h => ρ.character (h : G)) g) := by
      refine CoreArithmeticNs3894.sum_mem_lem_1590 _ _ fun i _ => CoreArithmeticNs3894.abs_eq_lem_82 _ (CoreArithmeticNs3894.combinatorics_graph_prop_lem_596 (H i) ?_)
      exact artin_galois_prop_of_rep_lem (hq i) (ρ.comp (H i).subtype)
    convert this using 1
    funext g
    exact key g
  exact hc

end ArtinDedekindLSeries
