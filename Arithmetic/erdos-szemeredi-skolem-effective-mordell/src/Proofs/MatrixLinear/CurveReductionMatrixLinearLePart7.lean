module
public import Proofs.CoreArithmetic.CurveReductionMatrixLinearLe
public import Proofs.CombinatoricsGraph.CurveReductionMvpolyPolyEq

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace SchemesCurvesNs262

variable {g d c : ℕ} {X : SchemesCurvesNs262 g d} {J : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K}
  {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem matrix_linear_le_lem_1472 (hG : CoreArithmeticNs3170 G) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) :
    abelianHeightsDef_646 g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.combinatorics_graph_le_lem_26 hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (i := i) (by norm_num)) (hG.combinatorics_graph_le_lem_32 (hG.up hgb (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.tensor_liouville_le_lem_8 h₁ h₇

variable (hG : CoreArithmeticNs3170 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.CoreArithmeticNs10 J e)
  (hE : X.PolynomialRingsNs2092 e la E)
include hG hg hgb hd hc he hE

theorem PolynomialRingsNs2092.matrix_linear_prop_lem_2102 (a : Fin (abelianHeightsDef_646 g d)) :
    CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 70] b)
      (e a / artinGaloisDef_1340 e la 0) := by
  have hs0 : artinGaloisDef_1340 e la 0 ≠ 0 := hE.matrix_linear_ne_zero_lem_18.1
  have h_lt_hyp_2108 : e a ∈ X.SchemesCurvesStruct118 4 := he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨A, combinatoricsGraphDef_90, h_le_hyp_8720, hA⟩ := hE.mvpoly_poly_exists_lem_32 hg h_lt_hyp_2108
  have h_le_hyp_7034 : ArtinGaloisNs2758 (8 * g - 8) E := hE.coeff_nat_deg_le_lem_88 hg
  have core_arithmetic_le_lem_1142 : 8 * g - 8 ≠ 0 := by omega
  have h_dvd_hyp_98 : 8 * g ≤ G^[i + 3] b := hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.combinatorics_graph_le_lem_32 h_dvd_hyp_98
  have h_le_hyp_13056 : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size E ≤ G^[i + 30] b := PolynomialRingsNs2092.matrix_linear_le_lem_862 hG hg hgb hd hc he hE
  have hD : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size (derivative E) ≤ G^[i + 30 + 4] b :=
    (coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.deriv_coeff_eq_lem_20 hG h_le_hyp_13056
  have sumDef_264 : CoreArithmeticNs2940 X.F J e (8 * g - 8 - 1) (G^[i + 34 + 10] b)
      (coeffNatDegSumDef_20 (8 * g - 8 - 1) (derivative E) (artinGaloisDef_1340 e la 0) (artinGaloisDef_1340 e la 1) (artinGaloisDef_1340 e la 2)) :=
    combinatorics_graph_prop_lem_1076 (i := i + 34) hG (hG.up hc (by omega)) (hG.up ((Nat.sub_le _ _).trans hn) (by omega)) hD
  have mvpoly_poly_tot_deg_le_lem_206 : CoreArithmeticNs2940 X.F J e (8 * g - 8) (G^[i + 44] b)
      (coeffNatDegSumDef_20 (8 * g - 8) A (artinGaloisDef_1340 e la 0) (artinGaloisDef_1340 e la 1) (artinGaloisDef_1340 e la 2)) := by
    have hm := (CoreArithmeticNs2940.convexMeasureDef_638 (F := X.F) (J := J) (e := e) (n := 0) a).mul sumDef_264
    rw [zero_add, show 1 + (8 * g - 8 - 1) = 8 * g - 8 by omega] at hm
    convert hm using 1
    simp only [artinGaloisDef_278, artinGaloisDef_1564] at hA
    rw [h_le_hyp_8720.coeff_nat_deg_mem_of_poly_lem_4 hs0, h_le_hyp_7034.mvpoly_poly_deriv_mem_lem.coeff_nat_deg_mem_of_poly_lem_4 hs0, ← hA, ← pow_sub_one_mul core_arithmetic_le_lem_1142]
    field_simp
  have hAs : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size A ≤ G^[i + 44 + 20] b :=
    PolynomialRingsNs2092.combinatorics_graph_le_of_deg_lem (i := i + 44) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE combinatoricsGraphDef_90 h_le_hyp_8720 mvpoly_poly_tot_deg_le_lem_206
  exact ⟨A, derivative E, hG.up hAs (by omega), hG.up hD (by omega), hE.matrix_linear_ne_zero_lem_18.2.1, hA⟩

theorem PolynomialRingsNs2092.matrix_linear_prop_lem_1056 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (l l' : Fin (abelianHeightsDef_646 g d) → Fin (c' + 1)) :
    CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 74] b)
      (submoduleSumDef e l / submoduleSumDef e l') := by
  have hs0 : artinGaloisDef_1340 e la 0 ≠ 0 := hE.matrix_linear_ne_zero_lem_18.1
  have hcard : (Finset.univ : Finset (Fin (abelianHeightsDef_646 g d))).card ≤ G^[i + 71] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up (matrix_linear_le_lem_1472 hG hgb hd) (by omega)
  have hw : ∀ l'' : Fin (abelianHeightsDef_646 g d) → Fin (c' + 1),
      CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 71 + 1] b)
        (submoduleSumDef e l'' / artinGaloisDef_1340 e la 0) := by
    intro l''
    have hsum : submoduleSumDef e l'' / artinGaloisDef_1340 e la 0 = ∑ a, ((l'' a : ℕ) : X.K) * (e a / artinGaloisDef_1340 e la 0) := by
      simp only [submoduleSumDef, Finset.sum_div, mul_div_assoc]
    rw [hsum]
    refine CombinatoricsGraphNs782.core_arithmetic_prop_lem_8 hG hcard fun a _ => ?_
    have hl : ((l'' a : ℕ)) ≤ G^[i + 70] b :=
      hG.up ((Nat.lt_succ_iff.mp (l'' a).isLt).trans hc') (by omega)
    exact CombinatoricsGraphNs782.mul hG (CombinatoricsGraphNs782.natCast hl)
      (PolynomialRingsNs2092.matrix_linear_prop_lem_2102 hG hg hgb hd hc he hE a)
  rw [← div_div_div_cancel_right₀ hs0 (submoduleSumDef e l) (submoduleSumDef e l')]
  exact CombinatoricsGraphNs782.up hG (CombinatoricsGraphNs782.core_arithmetic_eq_lem_300 hG (hw l) (hw l')) (by omega)

theorem PolynomialRingsNs2092.matrix_linear_prop_lem_1938 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c' + 1)) :
    CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 74] b)
      (artinGaloisDef_278 (artinGaloisDef_1340 e la')) :=
  PolynomialRingsNs2092.matrix_linear_prop_lem_1056 hG hg hgb hd hc he hE hc' (la' 1) (la' 0)

theorem PolynomialRingsNs2092.matrix_linear_prop_lem_406 {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c' + 1)) :
    CombinatoricsGraphNs782 X.F J (artinGaloisDef_278 (artinGaloisDef_1340 e la)) (artinGaloisDef_1564 (artinGaloisDef_1340 e la)) (G^[i + 74] b)
      (artinGaloisDef_1564 (artinGaloisDef_1340 e la')) :=
  PolynomialRingsNs2092.matrix_linear_prop_lem_1056 hG hg hgb hd hc he hE hc' (la' 2) (la' 0)

end SchemesCurvesNs262

end Arithmetic2.CurveReduction
