module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart25
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart63
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart75
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FinrankCardExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart94

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_exists_lem_768 (c₀ : ℝ) : ∃ (artinGaloisDef_1328 : ℝ) (m0 : ℕ), c₀ ≤ artinGaloisDef_1328 ∧ CoreArithmeticNs134 h artinGaloisDef_1328 m0 := by
  obtain ⟨c1, h1⟩ := h.artin_galois_eq_lem_2054
  obtain ⟨c2, h2⟩ := h.expDef_50
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := h.artin_galois_eq_lem_6704
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := h.artin_galois_eq_lem_1936
  obtain ⟨combinatoricsGraphDef_290, h5⟩ := h.artin_galois_eq_lem_6550
  obtain ⟨polynomial_rings_prop_lem_1164, core_arithmetic_eq_lem_23628⟩ := h.artin_galois_eq_lem_3058
  obtain ⟨matrix_linear_prop_lem_1382, h7⟩ := h.artin_galois_eq_lem_7392
  obtain ⟨matrix_linear_prop_lem_1058, h_dvd_hyp_98⟩ := h.artin_galois_eq_lem_6710
  obtain ⟨matrix_linear_eq_lem_12148, h_eq_hyp_32⟩ := h.artin_galois_eq_lem_3656
  obtain ⟨matrix_linear_le_lem_1420, h_step_hyp_48100⟩ := h.sum_eq_lem_592
  obtain ⟨core_arithmetic_eq_lem_17624, h_step_hyp_13094⟩ := h.artin_galois_eq_lem_7446
  obtain ⟨m0, h_le_hyp_14082, hm0, h12⟩ := h.artin_galois_exists_lem_520
  have hD : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m0 := Nat.cast_nonneg _
  have a0 := abs_nonneg c₀
  have ha := And.intro (And.intro (abs_nonneg c1) (abs_nonneg c2)) (And.intro (abs_nonneg matrix_linear_eq_lem_12938) (abs_nonneg combinatoricsGraphDef_634))
  have hb := And.intro (And.intro (abs_nonneg combinatoricsGraphDef_290) (abs_nonneg polynomial_rings_prop_lem_1164)) (And.intro (abs_nonneg matrix_linear_prop_lem_1382) (abs_nonneg matrix_linear_prop_lem_1058))
  have hc := And.intro (And.intro (abs_nonneg matrix_linear_eq_lem_12148) (abs_nonneg matrix_linear_le_lem_1420)) (And.intro (abs_nonneg core_arithmetic_eq_lem_17624) (abs_nonneg h_le_hyp_14082))
  obtain ⟨⟨a1, a2⟩, a3, polynomial_rings_le_lem_1128⟩ := ha
  obtain ⟨⟨polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩, a7, core_arithmetic_le_lem_6554⟩ := hb
  obtain ⟨⟨artin_galois_le_lem_2288, h_step_hyp_32394⟩, h_eq_hyp_9562, h_step_hyp_1558⟩ := hc
  set artinGaloisDef_1328 : ℝ := 100 + Fintype.card h.D + m0 + |c₀| + (|c1| + |c2| + |matrix_linear_eq_lem_12938| + |combinatoricsGraphDef_634| + |combinatoricsGraphDef_290| + |polynomial_rings_prop_lem_1164| + |matrix_linear_prop_lem_1382| + |matrix_linear_prop_lem_1058| + |matrix_linear_eq_lem_12148| +
    |matrix_linear_le_lem_1420| + |core_arithmetic_eq_lem_17624| + |h_le_hyp_14082|) with prop_fld_2202
  refine ⟨artinGaloisDef_1328, m0, by linarith [le_abs_self c₀], ?_⟩
  exact
    { hundred := by linarith
      convex_measure_le_lem_1108 := by linarith
      val_fld_5288 := hm0
      val_fld_1710 := by linarith
      coreArithmeticDef_2316 := h1 artinGaloisDef_1328 (by linarith [le_abs_self c1])
      box := h2 artinGaloisDef_1328 (by linarith [le_abs_self c2])
      schemes_curves_eq_lem_2522 := h3 artinGaloisDef_1328 (by linarith [le_abs_self matrix_linear_eq_lem_12938])
      primePrimeDef_28 := h4 artinGaloisDef_1328 (by linarith [le_abs_self combinatoricsGraphDef_634])
      val_fld_1778 := h5  artinGaloisDef_1328 (by linarith [le_abs_self combinatoricsGraphDef_290])
      node := core_arithmetic_eq_lem_23628 artinGaloisDef_1328 (by linarith [le_abs_self polynomial_rings_prop_lem_1164])
      val_fld_1874 := h7 artinGaloisDef_1328 (by linarith [le_abs_self matrix_linear_prop_lem_1382])
      val_fld_2278 := h_dvd_hyp_98 artinGaloisDef_1328 (by linarith [le_abs_self matrix_linear_prop_lem_1058])
      goodReduction := h_eq_hyp_32 artinGaloisDef_1328 (by linarith [le_abs_self matrix_linear_eq_lem_12148])
      cover := h_step_hyp_48100 artinGaloisDef_1328 (by linarith [le_abs_self matrix_linear_le_lem_1420])
      house := h_step_hyp_13094 artinGaloisDef_1328 (by linarith [le_abs_self core_arithmetic_eq_lem_17624])
      short := h12 artinGaloisDef_1328 (by linarith [le_abs_self h_le_hyp_14082]) }

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
