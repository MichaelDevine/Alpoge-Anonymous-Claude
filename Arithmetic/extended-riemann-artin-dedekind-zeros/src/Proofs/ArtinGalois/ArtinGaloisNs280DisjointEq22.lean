module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.CoreArithmetic.CoreArithmeticNs1300Matrix10
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs760MatrixLinearLe
public import Proofs.ArtinGalois.QuantitativeCubeZmod178
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeSubmoduleLe94
public import Proofs.MatrixLinear.TopConeAbsEq1118Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs280
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative
open ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs1300 ArtinDedekindLSeries.ArtinGaloisNs36.CombinatoricsGraphNs760

section WittSubspaceNs1120

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

theorem disjoint_eq_lem_22 {κ : Type} [DecidableEq κ] {k : κ} {B : Finset κ} (h_zmod_hyp_30 : k ∉ B) (i : κ) :
    insert i (insert k B) = insert i B ∪ (if i = k then ∅ else {k}) ∧
      Disjoint (insert i B) (if i = k then ∅ else {k}) := by
  by_cases h : i = k
  · subst h
    simp
  · rw [if_neg h]
    refine ⟨?_, Finset.disjoint_singleton_right.2 ?_⟩
    · ext l
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    · simp [h_zmod_hyp_30, Ne.symm h]

include S in
theorem convex_measure_le_lem_4 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i))
    (h_step_hyp_7524 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → towerBound → ZMod (p ^ n)} (hE : ∀ τ, MatrixLinearNs1134 (E τ)) {X : towerBound → κ × T → ZMod (p ^ n)} (hX : MatrixLinearNs1134 X)
    (k : κ) (B : Finset κ) (h_zmod_hyp_30 : k ∉ B) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 (insert k B)) α.2) X =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 B) α.2) X ⊞₂
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (if α.1 = k then ∅ else {k}) α.2) (matrixDef_10 k X) := by
  have hs : ∀ (C : κ × T → Finset κ) α, ConvexMeasureNs1910 n (matrix_linear_le_lem_32 a (C α) α.2) := fun C α => convex_measure_prop_of_measurable_lem_74 a ha _ _
  have h_step_hyp_39358 := core_arithmetic_eq_of_zmod_lem_256 S k hX (A := fun α => matrix_linear_le_lem_32 a {k} α.2) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) fun _ _ _ _ _ => le_rfl
  have hU : MatrixLinearNs1134 (matrixDef_10 k X) := h_step_hyp_39358.1
  set U := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 B) α.2) X with prop_fld_1338
  set PolynomialRingsNs410 := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (if α.1 = k then ∅ else {k}) α.2) (matrixDef_10 k X) with h_step_hyp_13672
  set MatrixLinearNs2340 := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (if α.1 = k then ∅ else {k}) α.2) X with h_step_hyp_5268
  set x := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 (insert k B)) α.2) X with hxd
  have hx : x = U ⊞₂ MatrixLinearNs2340 := by
    rw [hxd, prop_fld_1338, h_step_hyp_5268, ← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) hX]
    congr 1
    funext α
    simp only [Pi.add_apply]
    rw [(disjoint_eq_lem_22 h_zmod_hyp_30 α.1).1, combinatorics_graph_eq_of_disjoint_lem_12 a (disjoint_eq_lem_22 h_zmod_hyp_30 α.1).2]
  have h_step_hyp_5600 : tensorLiouvilleDef_126 U MatrixLinearNs2340 = 0 := by
    rw [prop_fld_1338, h_step_hyp_5268, combinatorics_graph_eq_of_zmod_lem_88 S a ha h_step_hyp_7524 hE hX]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Finset.disjoint_iff_inter_eq_empty.1 (disjoint_eq_lem_22 h_zmod_hyp_30 α.1).2, Finset.sum_empty]
  have hQ : tensorLiouvilleDef_126 MatrixLinearNs2340 MatrixLinearNs2340 = tensorLiouvilleDef_126 PolynomialRingsNs410 PolynomialRingsNs410 := by
    rw [h_step_hyp_5268, h_step_hyp_13672, combinatorics_graph_eq_of_zmod_lem_88 S a ha h_step_hyp_7524 hE hX, combinatorics_graph_eq_of_zmod_lem_88 S a ha h_step_hyp_7524 hE hU]
  have h_le_hyp_10996 : tensorLiouvilleDef_126 U PolynomialRingsNs410 ≤ 0 := by
    have hVs : ∀ i, insert i B ⊆ (if i = k then Finset.univ else Finset.univ.erase k) := by
      intro i
      by_cases h : i = k
      · rw [if_pos h]
        exact Finset.subset_univ _
      · rw [if_neg h]
        intro l hl
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_insert.1 hl with h' | h'
        · exact h h'.symm
        · exact h_zmod_hyp_30 h'
    have h_step_hyp_53082 : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) X =
        U ⊞₂ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n
          (fun α => matrix_linear_le_lem_32 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X := by
      rw [prop_fld_1338, ← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← combinatorics_graph_eq_of_disjoint_lem_12 a Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (hVs α.1)]
    have h_eq_hyp_924 := (core_arithmetic_eq_of_zmod_lem_256 S k hX
      (A := fun α => matrix_linear_le_lem_32 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _)
      fun i τ m μ _ => combinatorics_graph_le_lem_334 a (by rw [if_pos rfl]; exact Finset.subset_univ _) τ m μ).2
    have h0 : tensorLiouvilleDef_126 PolynomialRingsNs410 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n
        (fun α => matrix_linear_le_lem_32 a (if α.1 = k then Finset.univ else Finset.univ.erase k) α.2) (matrixDef_10 k X)) = 0 := by
      rw [h_step_hyp_13672, combinatorics_graph_eq_of_zmod_lem_88 S a ha h_step_hyp_7524 hE hU]
      refine Finset.sum_eq_zero fun α _ => ?_
      by_cases h : α.1 = k
      · rw [if_pos h, if_pos h, Finset.empty_inter, Finset.sum_empty]
      · rw [if_neg h, if_neg h, Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), Finset.sum_empty]
    have hR : 0 ≤ tensorLiouvilleDef_126 PolynomialRingsNs410 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n
        (fun α => matrix_linear_le_lem_32 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X) :=
      combinatorics_graph_le_of_zmod_lem S (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) hU hX
    have prod_prop_lem := CoreArithmeticNs3666.convex_measure_le_lem_3684 PolynomialRingsNs410 U (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n
      (fun α => matrix_linear_le_lem_32 a ((if α.1 = k then Finset.univ else Finset.univ.erase k) \ insert α.1 B) α.2) X)
    rw [← h_step_hyp_53082, ← h_eq_hyp_924, h0] at prod_prop_lem
    rw [convex_measure_eq_lem_500]
    linarith
  have h_le_hyp_6544 : tensorLiouvilleDef_126 PolynomialRingsNs410 PolynomialRingsNs410 ≤ tensorLiouvilleDef_126 x PolynomialRingsNs410 := by
    have hsplit : x = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a {k} α.2) X ⊞₂
        AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a ((insert α.1 (insert k B)).erase k) α.2) X := by
      rw [hxd, ← AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) hX]
      congr 1
      funext α
      simp only [Pi.add_apply]
      rw [← combinatorics_graph_eq_of_disjoint_lem_12 a (Finset.disjoint_singleton_left.2 (Finset.notMem_erase k _)), ← Finset.insert_eq,
        Finset.insert_erase (Finset.mem_insert_of_mem (Finset.mem_insert_self k B))]
    have h1 : tensorLiouvilleDef_126 PolynomialRingsNs410 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a {k} α.2) (matrixDef_10 k X)) = tensorLiouvilleDef_126 PolynomialRingsNs410 PolynomialRingsNs410 := by
      rw [h_step_hyp_13672, combinatorics_graph_eq_of_zmod_lem_88 S a ha h_step_hyp_7524 hE hU, combinatorics_graph_eq_of_zmod_lem_88 S a ha h_step_hyp_7524 hE hU]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases h : α.1 = k <;> simp [h]
    have hR : 0 ≤ tensorLiouvilleDef_126 PolynomialRingsNs410 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a ((insert α.1 (insert k B)).erase k) α.2) X) :=
      combinatorics_graph_le_of_zmod_lem S (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) hU hX
    have prod_prop_lem := CoreArithmeticNs3666.convex_measure_le_lem_3684 PolynomialRingsNs410 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a {k} α.2) X)
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a ((insert α.1 (insert k B)).erase k) α.2) X)
    rw [← hsplit, ← h_step_hyp_39358.2, h1] at prod_prop_lem
    rw [convex_measure_eq_lem_500 x PolynomialRingsNs410]
    linarith
  have hnx : norm_integral_eq_of_measurable_lem x ^ 2 = norm_integral_eq_of_measurable_lem U ^ 2 + tensorLiouvilleDef_126 PolynomialRingsNs410 PolynomialRingsNs410 := by
    rw [hx, CoreArithmeticNs3666.convex_measure_le_lem_3988, h_step_hyp_5600, ← convex_measure_eq_zero_lem_266 MatrixLinearNs2340, hQ]
    ring
  have hxU : tensorLiouvilleDef_126 x U = norm_integral_eq_of_measurable_lem U ^ 2 := by
    rw [hx, convex_measure_eq_lem_500, Top.matrix_linear_le_lem_970, h_step_hyp_5600, add_zero]
  have hy : norm_integral_eq_of_measurable_lem (U ⊞₂ PolynomialRingsNs410) ^ 2 = norm_integral_eq_of_measurable_lem U ^ 2 + tensorLiouvilleDef_126 PolynomialRingsNs410 PolynomialRingsNs410 + 2 * tensorLiouvilleDef_126 U PolynomialRingsNs410 := by
    rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266 PolynomialRingsNs410]
  have hxy := CoreArithmeticNs3666.convex_measure_le_lem_3684 x U PolynomialRingsNs410
  apply Top.abs_eq_lem_1118
  · linarith
  · linarith

include S in
theorem artin_galois_prop_of_zmod_lem_12 [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i))
    (h_step_hyp_7524 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 p n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (E' : Unit × T → towerBound → ZMod (p ^ n)) (h_exp_le_hyp_114 : MatrixLinearNs1134 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × T → Δ → ZMod (p ^ n))
    (matrix_eq_zero_lem_168 : MatrixLinearNs1134 (fun o (i : κ × T) => E' ((), i.2) o + g i (Z o))) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun i => primeZmodDef_20 S n (a i) fun o => E' ((), i.2) o + g i (Z o)) (IsMvpolyPolyIdealEqZeroPred12 W Z) ≤ 0 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [show (Finset.univ : Finset (κ × T)) = ∅ from Finset.univ_eq_empty]
    simp [core_arithmetic_prop_lem_1546]
  set X : towerBound → κ × T → ZMod (p ^ n) := fun o i => E' ((), i.2) o + g i (Z o) with h_mem_hyp_2866
  have h_closed_hyp_24 : ∀ τ : T, MatrixLinearNs1134 (E' ((), τ)) := fun τ => ((convex_measure_iff_lem_316 (E := E')).1 h_exp_le_hyp_114).1 ((), τ)
  have h_step_hyp_45158 : ConvexMeasureConeNs2 Z (IsMvpolyPolyIdealEqZeroPred12 W Z) := convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82.1
  have hdiff : ∀ k (α : κ × T), α.1 ≠ k → ∀ ω, matrixDef_10 k X ω α = g α (Z ω) - g (k, α.2) (Z ω) := by
    intro k α h ω
    simp only [matrixDef_10, if_neg h, h_mem_hyp_2866]
    ring
  have h_step_hyp_33460 : ∀ k (α : κ × T), α.1 ≠ k → IsConvexMeasureEqPred184 (fun ω => matrixDef_10 k X ω α) Z := by
    intro k α h ω ω' e
    simp only [hdiff k α h, e]
  have h_step_hyp_50502 : ∀ k, MatrixLinearNs1134 (matrixDef_10 k X) := fun k =>
    (core_arithmetic_eq_of_zmod_lem_256 S k matrix_eq_zero_lem_168 (A := fun α => matrix_linear_le_lem_32 a {k} α.2) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _)
      fun _ _ _ _ _ => le_rfl).1
  have witt_subspace_eq_zero_lem_174 : ∀ k (α : κ × T), primeZmodDef_20 S n (matrix_linear_le_lem_32 a ∅ α.2) (fun ω => matrixDef_10 k X ω α) = 0 := by
    intro k α
    rw [show matrix_linear_le_lem_32 a (∅ : Finset κ) α.2 = 0 by simp [matrix_linear_le_lem_32], AnalyticZeroFree.Cone.artin_galois_eq_zero_lem_536 S (convex_measure_eq_lem_5760 (h_step_hyp_50502 k) α)]
  have hind : ∀ B : Finset κ, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 ∅) α.2) X) +
      ∑ k ∈ B, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (if α.1 = k then ∅ else {k}) α.2) (matrixDef_10 k X)) ≤
        tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 B) α.2) X) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert k B hk ih =>
      rw [Finset.sum_insert hk, convex_measure_le_lem_4 S a ha h_step_hyp_7524 h_closed_hyp_24 matrix_eq_zero_lem_168 k B hk]
      have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 B) α.2) X)
        (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (if α.1 = k then ∅ else {k}) α.2) (matrixDef_10 k X))
      linarith
  have matrix_linear_ne_zero_lem_686 : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else AnalyticZeroFree.Cone.mass_2 p n (a (k, α.2))) ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (if α.1 = k then ∅ else {k}) α.2) (matrixDef_10 k X)) := by
    intro k
    have hb := PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 (IsMvpolyPolyIdealEqZeroPred12 W Z) (Finset.univ : Finset (κ × T))
      fun α => primeZmodDef_20 S n (matrix_linear_le_lem_32 a (if α.1 = k then ∅ else {k}) α.2) fun ω => matrixDef_10 k X ω α
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k
    · rw [if_pos h, if_pos h, witt_subspace_eq_zero_lem_174, convex_measure_eq_zero_lem_128]
    · rw [if_neg h, if_neg h, show matrix_linear_le_lem_32 a {k} α.2 = a (k, α.2) by simp [matrix_linear_le_lem_32]]
      exact (combinatorics_graph_eq_of_zmod_lem_24 S IsConvexMeasureExistsPred82 (ha _) (convex_measure_eq_lem_5760 (h_step_hyp_50502 k) α) (h_step_hyp_33460 k α h)).symm
  have htop : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 Finset.univ) α.2) X) =
      ∑ α : κ × T, (if α.1 = k₀ then 0 else AnalyticZeroFree.Cone.mass_2 p n (matrix_linear_le_lem_32 a Finset.univ α.2)) := by
    have e1 : (fun α : κ × T => matrix_linear_le_lem_32 a (insert α.1 Finset.univ) α.2) = fun α => matrix_linear_le_lem_32 a Finset.univ α.2 := by
      funext α
      rw [Finset.insert_eq_of_mem (Finset.mem_univ _)]
    have e2 := (core_arithmetic_eq_of_zmod_lem_256 S k₀ matrix_eq_zero_lem_168 (A := fun α => matrix_linear_le_lem_32 a Finset.univ α.2) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _)
      fun _ _ _ _ _ => le_rfl).2
    have matrix_linear_eq_lem_9940 : (fun α : κ × T => matrix_linear_le_lem_32 a Finset.univ α.2) =
        (fun α => matrix_linear_le_lem_32 a (if α.1 = k₀ then Finset.univ else ∅) α.2) +
          fun α => matrix_linear_le_lem_32 a (if α.1 = k₀ then ∅ else Finset.univ) α.2 := by
      funext α
      simp only [Pi.add_apply]
      by_cases h : α.1 = k₀ <;> simp [h, matrix_linear_le_lem_32]
    rw [e1, ← e2, matrix_linear_eq_lem_9940, AnalyticZeroFree.Cone.convex_measure_eq_lem_3290 S (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) (fun α => convex_measure_prop_of_measurable_lem_74 a ha _ _) (h_step_hyp_50502 k₀)]
    set IsArtinGaloisExistsPred224 : towerBound → Unit × T → ZMod (p ^ n) := fun ω q => E' q ω + g (k₀, q.2) (Z ω) with h_step_hyp_25930
    have h_step_hyp_59316 : MatrixLinearNs1134 IsArtinGaloisExistsPred224 ∧ Indep IsArtinGaloisExistsPred224 Z :=
      Indep.wittSubspaceDef_454 h_exp_le_hyp_114 hi fun d => Equiv.addRight fun q : Unit × T => g (k₀, q.2) d
    have hfx : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        ConvexMeasureConeNs2 IsArtinGaloisExistsPred224 (primeZmodDef_20 S n (matrix_linear_le_lem_32 a (if α.1 = k₀ then Finset.univ else ∅) α.2) fun ω => matrixDef_10 k₀ X ω α) := by
      rintro ⟨i, τ⟩ -
      by_cases h : i = k₀
      · subst h
        rw [if_pos rfl]
        refine ConvexMeasureConeNs2.mono ((AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (convex_measure_prop_of_measurable_lem_74 a ha _ _)).eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_5760 (h_step_hyp_50502 i) (i, τ))) ?_
        intro ω ω' e
        have e' := congrFun e ((), τ)
        simp only [h_step_hyp_25930] at e'
        simp only [matrixDef_10, if_pos rfl, h_mem_hyp_2866]
        exact e'
      · rw [if_neg h]
        have hz := witt_subspace_eq_zero_lem_174 k₀ (i, τ)
        rw [hz]
        exact fun g _ => convex_measure_eq_zero_lem_972 g
    have hfy : ∀ α ∈ (Finset.univ : Finset (κ × T)).toList,
        ConvexMeasureConeNs2 Z (primeZmodDef_20 S n (matrix_linear_le_lem_32 a (if α.1 = k₀ then ∅ else Finset.univ) α.2) fun ω => matrixDef_10 k₀ X ω α) := by
      intro α _
      by_cases h : α.1 = k₀
      · rw [if_pos h, witt_subspace_eq_zero_lem_174]
        exact fun g _ => convex_measure_eq_zero_lem_972 g
      · rw [if_neg h]
        exact ConvexMeasureConeNs2.mono ((AnalyticZeroFree.Cone.convex_measure_eq_lem_180 S (convex_measure_prop_of_measurable_lem_74 a ha _ _)).eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_5760 (h_step_hyp_50502 k₀) α)) (h_step_hyp_33460 k₀ α h)
    have hx := AnalyticZeroFree.Cone.convex_measure_eq_lem_894 h_step_hyp_59316.1 _ _ hfx
    have hy := AnalyticZeroFree.Cone.convex_measure_eq_lem_894 IsConvexMeasureExistsPred82 _ _ hfy
    have hN := (AnalyticZeroFree.Cone.convex_measure_eq_lem_2708 S (fun α => convex_measure_prop_of_measurable_lem_74 a ha (if α.1 = k₀ then Finset.univ else ∅) α.2)).coreArithmeticDef_824 _
      (h_step_hyp_50502 k₀)
    simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, core_arithmetic_prop_lem_1546] at hN ⊢
    rw [convex_measure_eq_lem_500, CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_step_hyp_59316.2 hN hx.1 hy.1 h_step_hyp_45158, convex_measure_eq_lem_500]
    refine hy.2.trans ?_
    rw [Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases h : α.1 = k₀
    · rw [if_pos h, if_pos h, witt_subspace_eq_zero_lem_174, convex_measure_eq_zero_lem_128]
    · rw [if_neg h, if_neg h]
      exact combinatorics_graph_eq_of_zmod_lem_24 S IsConvexMeasureExistsPred82 (convex_measure_prop_of_measurable_lem_74 a ha _ _) (convex_measure_eq_lem_5760 (h_step_hyp_50502 k₀) α) (h_step_hyp_33460 k₀ α h)
  set M : T → ℝ := fun τ => ∑ l, AnalyticZeroFree.Cone.mass_2 p n (a (l, τ)) with h_log_hyp_324
  have h_mem_hyp_2526 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 Finset.univ) α.2) X) =
      (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ := by
    have hm : ∀ τ, AnalyticZeroFree.Cone.mass_2 p n (matrix_linear_le_lem_32 a Finset.univ τ) = M τ := fun τ => sum_mem_of_zmod_lem_16 S a ha (h_closed_hyp_24 τ) Finset.univ τ
    rw [htop]
    simp only [hm]
    exact eq_sub_of_add_eq (polynomial_rings_prop_of_sum_lem_40 k₀ M)
  have hsum : (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ ≤
      ∑ k, tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (if α.1 = k then ∅ else {k}) α.2) (matrixDef_10 k X)) := by
    have hk : ∀ k, ∑ α : κ × T, (if α.1 = k then 0 else AnalyticZeroFree.Cone.mass_2 p n (a (k, α.2))) =
        (Fintype.card κ : ℝ) * ∑ τ, AnalyticZeroFree.Cone.mass_2 p n (a (k, τ)) - ∑ τ, AnalyticZeroFree.Cone.mass_2 p n (a (k, τ)) :=
      fun k => eq_sub_of_add_eq (polynomial_rings_prop_of_sum_lem_40 k fun τ => AnalyticZeroFree.Cone.mass_2 p n (a (k, τ)))
    have hc : ∑ k, ∑ τ, AnalyticZeroFree.Cone.mass_2 p n (a (k, τ)) = ∑ τ, M τ := Finset.sum_comm
    calc (Fintype.card κ : ℝ) * ∑ τ, M τ - ∑ τ, M τ =
        ∑ k, ((Fintype.card κ : ℝ) * ∑ τ, AnalyticZeroFree.Cone.mass_2 p n (a (k, τ)) - ∑ τ, AnalyticZeroFree.Cone.mass_2 p n (a (k, τ))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
      _ = ∑ k, ∑ α : κ × T, (if α.1 = k then 0 else AnalyticZeroFree.Cone.mass_2 p n (a (k, α.2))) :=
          Finset.sum_congr rfl fun k _ => (hk k).symm
      _ ≤ _ := Finset.sum_le_sum fun k _ => matrix_linear_ne_zero_lem_686 k
  have h0 := hind Finset.univ
  have hu0 : AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun α => matrix_linear_le_lem_32 a (insert α.1 ∅) α.2) X =
      core_arithmetic_prop_lem_1546 Finset.univ fun i => primeZmodDef_20 S n (a i) fun o => X o i := by
    simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
    congr 1
    funext α
    simp [matrix_linear_le_lem_32]
  rw [hu0] at h0
  rw [convex_measure_eq_lem_500]
  linarith

end WittSubspaceNs1120

theorem core_arithmetic_eq_zero_lem_848 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {σ : Type} (s : Finset σ) :
    core_arithmetic_prop_lem_1546 s (fun _ : σ => (0 : W.M.F)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, List.foldr_cons, ih, CoreArithmeticNs3666.convex_measure_eq_lem_2852]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_prime_zmod_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) {n : ℕ} [NeZero ((P : ℕ) ^ n)] {κ : Type}
    [Fintype κ] [DecidableEq κ] [DecidableEq (L ≃ₐ[ℚ] L)] (a : κ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, ConvexMeasureNs1910 n (a i)) (polynomial_rings_lt_lem_106 : ∀ i j μ, a i j μ ≤ 1) (matrix_linear_le_lem_662 : ∀ i j μ, a i j μ = 0 ∨ a i j μ = 1)
    (h_step_hyp_7524 : ∀ k l τ, k ≠ l → AnalyticZeroFree.Cone.matrixMatrixDef_4 (P : ℕ) n (a (k, τ)) (a (l, τ)) = 0) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (E' : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) (h_exp_le_hyp_114 : MatrixLinearNs1134 (fun o i => E' i o))
    (hi : Indep (fun o i => E' i o) Z) (g : κ × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n))
    (matrix_eq_zero_lem_168 : MatrixLinearNs1134 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o + g i (Z o))) :
    tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun i : κ × (L ≃ₐ[ℚ] L) =>
             w.combinatoricsGraphDef_32.cone_2 P n (a i) (fun o => E' ((), i.2) o + g i (Z o))) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤ 0 := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · rw [w.artin_galois_eq_lem_9932 hP IsConvexMeasureExistsPred82.1]
    erw [← (w.combinatoricsGraphDef_32.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82.1]
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
    rw [← AnalyticZeroFree.convex_measure_eq_lem_4208, ((w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_6734 _ _).1]
    exact artin_galois_prop_of_zmod_lem_12 (w.combinatoricsGraphDef_32.sys P h7) a ha h_step_hyp_7524 IsConvexMeasureExistsPred82 E' h_exp_le_hyp_114 hi g matrix_eq_zero_lem_168
  · simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_neg h7, core_arithmetic_eq_zero_lem_848]
    exact le_of_eq (convex_measure_eq_zero_lem_578 _)

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs280
