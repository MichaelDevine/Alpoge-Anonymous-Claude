module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearEqPart3
public import Proofs.CombinatoricsGraph.CurveReductionCoeffEq530
public import Proofs.MatrixLinear.CurveReductionAbelianHeightsExists
public import Proofs.MatrixLinear.CurveReductionCoreArithmeticNs30
import all Proofs.MatrixLinear.CurveReductionCoreArithmeticNs30

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace SchemesCurvesNs262

variable {g d c : ℕ} {X : SchemesCurvesNs262 g d} {J : ℝ} {e : Fin (abelianHeightsDef_646 g d) → X.K}
  {la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem combinatorics_graph_prop_lem_794 (hG : CoreArithmeticNs3170 G) (hc : c ≤ G^[i] b) {n k l : ℕ} (hn : n ≤ G^[i] b)
    (artin_galois_exists_lem_838 : k + l ≤ n) : CoreArithmeticNs2940 X.F J e n (G^[i + 3] b)
      (artinGaloisDef_1340 e la 1 ^ k * artinGaloisDef_1340 e la 2 ^ l * artinGaloisDef_1340 e la 0 ^ (n - k - l)) := by
  have matrixLinearDef_1242 : ∀ j : Fin 3, CoreArithmeticNs2940 X.F J e 1 c (artinGaloisDef_1340 e la j) := fun j =>
    CoreArithmeticNs2940.polynomialRingsDef_18 (l := fun a => (la j a : ℕ)) fun a => Nat.lt_succ_iff.mp (la j a).isLt
  have h := (((matrixLinearDef_1242 1).pow k).mul ((matrixLinearDef_1242 2).pow l)).mul ((matrixLinearDef_1242 0).pow (n - k - l))
  rw [show k + l + (n - k - l) = n by omega] at h
  refine h.mono ?_
  have h1 : k * c ≤ G^[i + 1] b := hG.tensor_liouville_le_lem_8 ((show k ≤ n by omega).trans hn) hc
  have h2 : l * c ≤ G^[i + 1] b := hG.tensor_liouville_le_lem_8 ((show l ≤ n by omega).trans hn) hc
  have h3 : (n - k - l) * c ≤ G^[i + 1] b := hG.tensor_liouville_le_lem_8 ((show n - k - l ≤ n by omega).trans hn) hc
  exact hG.log_le_lem_14 (hG.log_le_lem_14 h1 h2) (hG.up h3 (by omega))

theorem combinatorics_graph_prop_lem_1076 (hG : CoreArithmeticNs3170 G) (hc : c ≤ G^[i] b) {n : ℕ} (hn : n ≤ G^[i] b) {q : X.F[X][Y]}
    (hq : (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size q ≤ G^[i] b) :
    CoreArithmeticNs2940 X.F J e n (G^[i + 10] b) (coeffNatDegSumDef_20 n q (artinGaloisDef_1340 e la 0) (artinGaloisDef_1340 e la 1) (artinGaloisDef_1340 e la 2)) := by
  unfold coeffNatDegSumDef_20
  have h_abs_hyp_36 : ∀ l ∈ Finset.range (n + 1), ∀ k ∈ Finset.range (n + 1 - l),
      CoreArithmeticNs2940 X.F J e n (G^[i + 4] b) (algebraMap X.F X.K ((q.coeff l).coeff k) * artinGaloisDef_1340 e la 1 ^ k *
        artinGaloisDef_1340 e la 2 ^ l * artinGaloisDef_1340 e la 0 ^ (n - k - l)) := by
    intro l hl k hk
    rw [Finset.mem_range] at hl hk
    have hm := combinatorics_graph_prop_lem_794 (X := X) (J := J) (e := e) (la := la) hG hc hn (show k + l ≤ n by omega)
    have hcf : (coreArithmeticDef_1356 X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 3] b :=
      hG.up ((coreArithmeticDef_1356 X.F J).coeff_abs_le_of_finrank_lem hG ((coreArithmeticDef_1356 X.F J).witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hq l) k) (by omega)
    have h := (hm.smul hcf).mono (hG.log_le_lem_14 (i := i + 3) le_rfl le_rfl)
    convert h using 1
    rw [Algebra.smul_def]
    ring
  have hinner : ∀ l ∈ Finset.range (n + 1), CoreArithmeticNs2940 X.F J e n (G^[i + 6] b)
      (∑ k ∈ Finset.range (n + 1 - l), algebraMap X.F X.K ((q.coeff l).coeff k) * artinGaloisDef_1340 e la 1 ^ k *
        artinGaloisDef_1340 e la 2 ^ l * artinGaloisDef_1340 e la 0 ^ (n - k - l)) := by
    intro l hl
    refine (CoreArithmeticNs2940.core_arithmetic_prop_lem_8 (h_abs_hyp_36 l hl)).mono ?_
    rw [Finset.card_range]
    exact hG.tensor_liouville_le_lem_8 (hG.up ((Nat.sub_le _ _).trans (hG.combinatorics_graph_le_lem_26 hn)) (by omega)) (hG.combinatorics_graph_le_lem_26 le_rfl)
  refine (CoreArithmeticNs2940.core_arithmetic_prop_lem_8 hinner).mono (hG.up ?_ (show i + 8 ≤ i + 10 by omega))
  rw [Finset.card_range]
  exact hG.tensor_liouville_le_lem_8 (hG.up (hG.combinatorics_graph_le_lem_26 hn) (by omega)) (hG.combinatorics_graph_le_lem_26 le_rfl)

variable (hG : CoreArithmeticNs3170 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.CoreArithmeticNs10 J e)
  (hE : X.PolynomialRingsNs2092 e la E)
include hG hg hgb hd hc he hE

theorem PolynomialRingsNs2092.combinatorics_graph_le_of_deg_lem {q : X.F[X][Y]} (hq : q.degree < (8 * g - 8 : ℕ))
    (h_le_hyp_12776 : ArtinGaloisNs2758 (8 * g - 8) q)
    (h : CoreArithmeticNs2940 X.F J e (8 * g - 8) (G^[i] b)
      (coeffNatDegSumDef_20 (8 * g - 8) q (artinGaloisDef_1340 e la 0) (artinGaloisDef_1340 e la 1) (artinGaloisDef_1340 e la 2))) :
    (coreArithmeticDef_1356 X.F J).CombinatoricsGraphNs350.size q ≤ G^[i + 20] b := by
  classical
  have hs0 : artinGaloisDef_1340 e la 0 ≠ 0 := hE.matrix_linear_ne_zero_lem_18.1
  have hnl : 8 * g - 8 ≤ G^[i + 3] b :=
    hG.combinatorics_graph_le_lem_32 (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (by norm_num)) (hG.up hgb (by omega)))
  have sumDef_588 : Nat.card (Fin (abelianHeightsDef_646 g d)) ≤ G^[i + 6] b :=
    hG.card_le_lem_784 (hG.up (hG.tensor_liouville_le_lem_8 (hG.up (hG.combinatorics_graph_le_lem_26 hd) (show i + 1 ≤ i + 3 by omega))
      (hG.tensor_liouville_le_lem_8 (hG.combinatorics_graph_le_lem_30 (by norm_num)) (hG.up (hG.combinatorics_graph_le_lem_32 hgb) (by omega)))) (by omega))
  have hcard : Nat.card (CoreArithmeticNs30 (8 * g - 8)) ≤ G^[i + 6] b :=
    hG.card_le_lem _ (hG.up (hG.card_le_lem_482 (hG.card_le_lem_784 (hG.combinatorics_graph_le_lem_26 hnl))
      (hG.card_le_lem_784 (hG.up hnl (by omega)))) (by omega))
  have hmono : ∀ p : CoreArithmeticNs30 (8 * g - 8), CoreArithmeticNs2940 X.F J e (8 * g - 8) (G^[i + 6] b)
      (artinGaloisDef_1340 e la 1 ^ (p.1.1 : ℕ) * artinGaloisDef_1340 e la 2 ^ (p.1.2 : ℕ) *
        artinGaloisDef_1340 e la 0 ^ (8 * g - 8 - p.1.1 - p.1.2)) := fun p =>
    (combinatorics_graph_prop_lem_794 hG (hG.up hc (show i ≤ i + 3 by omega)) hnl p.2).mono (hG.up le_rfl (by omega))
  have hmem := submodule_mem_of_coeff_lem_2 q (coeff_eq_zero_of_degree_lt hq) (artinGaloisDef_1340 e la)
  obtain ⟨cf, hcf, hsum⟩ := CombinatoricsGraphNs914.sum_le_of_submodule_card_lem hG he.val_fld_3600 sumDef_588 (hG.up hnl (by omega)) hcard hmono
    (h.mono (hG.up le_rfl (by omega))) hmem
  have h_eq_hyp_322 := sum_eq_lem_2630 cf (artinGaloisDef_1340 e la) hs0
  have hq' := h_le_hyp_12776.coeff_nat_deg_mem_of_poly_lem_4 hs0 (artinGaloisDef_1340 e la 1) (artinGaloisDef_1340 e la 2)
  have heq : q = mvpolyPolySumDef_16 cf := by
    rw [← sub_eq_zero]
    refine hE.artin_galois_eq_lem_3658.artin_galois_eq_zero_of_deg_nat_deg_lem_2 ?_ ?_
    · rw [hE.coeff_nat_deg_eq_lem hg]
      exact (degree_sub_le _ _).trans_lt (max_lt hq (submodule_deg_lt_lem_2 cf))
    · rw [map_sub, sub_eq_zero]
      refine mul_left_cancel₀ (pow_ne_zero (8 * g - 8) hs0) ?_
      simp only [artinGaloisDef_278, artinGaloisDef_1564] at h_eq_hyp_322 ⊢
      rw [h_eq_hyp_322, ← hsum, hq']
  have h_step_hyp_40776 : ∀ k l, (coreArithmeticDef_1356 X.F J).size ((q.coeff l).coeff k) ≤ G^[i + 17] b := by
    intro k l
    rw [heq, mvpolyPolySumDef_16, finsetSum_coeff, finsetSum_coeff]
    refine (coreArithmeticDef_1356 X.F J).log_card_sum_le_lem_2 hG (hG.card_le_lem_1088 (hG.up hcard (by omega))) fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [coeff_C_mul_X_pow]
      split_ifs
      · exact hG.up (hcf p) (by omega)
      · exact (coreArithmeticDef_1356 X.F J).convex_measure_le_lem_52 hG
    · rw [coeff_zero]
      exact (coreArithmeticDef_1356 X.F J).convex_measure_le_lem_52 hG
  exact hG.up ((coreArithmeticDef_1356 X.F J).combinatorics_graph_le_of_coeff_lem_8 hG h_le_hyp_12776 (hG.up hnl (by omega)) h_step_hyp_40776) (by omega)

end SchemesCurvesNs262

end Arithmetic2.CurveReduction
