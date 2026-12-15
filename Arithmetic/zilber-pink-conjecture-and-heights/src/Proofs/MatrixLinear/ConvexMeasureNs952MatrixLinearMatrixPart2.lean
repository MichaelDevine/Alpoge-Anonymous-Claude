module

public import Proofs.ConvexMeasure.ConvexMeasureNs952SumIff66Part2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs952
open ConvexMeasureNs826 CoreArithmeticNs170

section CoreArithmeticNs3872
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_prop_of_matrix_lem_110 (t : Matrix κ ι M.toCoreArithmeticNs170.matrixLinearDef_1282) :
    GaloisConnection (Sub.matrixMatrixDef_174 t : M.Sub ι → M.Sub κ) (Sub.matrixDef_742 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem matrix_linear_le_lem_1404 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) {A F : M.Sub ι} (h : F ≤ Sub.IsMatrixLinearIffPred130 f ⊥) :
    matrixLinearDef_900 (A.matrixLinearDef_58 f : M.Sub ι) + matrixLinearDef_900 F ≤ matrixLinearDef_900 (A ⊔ F) := by
  have h₁ := convex_measure_eq_lem_1664 f (A ⊔ F)
  have h₂ := tendsto_mono_exists_lem_2.monotone ((Sub.submodule_eq_lem_330 f).monotone_l (le_sup_left : A ≤ A ⊔ F))
  have h₃ := tendsto_mono_exists_lem_2.monotone (le_inf le_sup_right h : F ≤ (A ⊔ F) ⊓ Sub.IsMatrixLinearIffPred130 f ⊥)
  linarith

theorem matrix_linear_eq_of_matrix_lem_436 (t : Matrix κ ι M.toCoreArithmeticNs170.matrixLinearDef_1282) (A : M.Sub ι) (B : M.Sub κ) :
    matrixLinearDef_900 (A.matrixMatrixDef_174 t ⊔ B : M.Sub κ) - matrixLinearDef_900 B = matrixLinearDef_900 A - matrixLinearDef_900 (A ⊓ B.matrixDef_742 t) := by
  have h := congrArg ENNReal.toReal (CoreArithmeticNs3730.convex_measure_eq_of_matrix_lem_96 _ t A B)
  rwa [core_arithmetic_eq_lem_10086, core_arithmetic_eq_lem_10086, ConvexMeasureNs2062.rel, ConvexMeasureNs2062.rel, inf_eq_right.2 le_sup_right] at h

theorem matrix_linear_le_of_matrix_lem_50 (t : Matrix Unit ι M.toCoreArithmeticNs170.matrixLinearDef_1282) (U : M.Sub Unit) (i : ι) :
    U.matrixLinearDef_58 (t () i) ≤ (U.pow ι).matrixMatrixDef_174 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.submodule_iff_lem_6.2 fun j => ?_, funext fun u => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simp only [Pi.single_eq_of_ne hj]
      exact U.1.zero_mem
  · rw [matrix_sum_iff_lem_4, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
end CoreArithmeticNs3872

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : ConvexMeasureNs860 dep)
  (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)

theorem matrix_linear_eq_lem_7610 (f : S.m.N.toCoreArithmeticNs170.matrixLinearDef_1282) :
    (S.abelianHeightsDef_4 t).matrixLinearDef_58 f = Sub.matrixLinearDef_58 (f * S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem t)) ⊤ :=
  (Sub.matrix_linear_eq_lem_2128 f _ ⊤).symm

theorem mvpoly_poly_le_lem_306 {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504) :
    matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤
      matrixLinearDef_900 (((S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ (MvPolynomial.monomial a 1))).matrixLinearDef_58
        (S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a)))) := by
  rw [← Sub.matrix_linear_eq_lem_2128, matrix_linear_eq_lem_7610, S.mvpoly_poly_eq_lem_1968, ← matrix_linear_eq_lem_7610]
  have h₁ := convex_measure_eq_lem_1664 (S.h.μ (MvPolynomial.monomial a 1)) (S.abelianHeightsDef_4 t)
  have h₂ := tendsto_mono_exists_lem_2.monotone (inf_le_inf_left (S.abelianHeightsDef_4 t) (S.mvpoly_poly_le_lem_66 h))
  linarith

theorem mvpoly_poly_card_le_lem_34 (𝒜 : Finset (WittSubspaceNs1048.CombinatoricsGraphNs4 dep))
    (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504) :
    𝒜.card * (matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12)) ≤
      matrixLinearDef_900 (𝒜.sup fun a => (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WittSubspaceNs1048.affineHeight S.p) with
  | empty => simp [convex_measure_eq_zero_lem_754]
  | x_2 => infer_instance
  | insert a 𝒜 ha artin_galois_exists_of_submodule_matrix_lem ih =>
    simp only [Finset.sup_insert]
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add_one, add_one_mul]
    refine le_trans ?_ (matrix_linear_le_lem_1404 (S.m.a.G.card_abs_prod_le_lem (S.core_arithmetic_le_lem (t + a))) (Finset.sup_le fun a' ha' =>
      (Sub.submodule_eq_lem_330 _ _ _).1 (by rw [← Sub.matrix_linear_eq_lem_2128, matrix_linear_eq_lem_7610,
                     S.mvpoly_poly_eq_zero_lem_204 (by rintro rfl; exact ha ha') (artin_galois_exists_of_submodule_matrix_lem a' ha') t, Sub.matrix_linear_le_lem_1668])))
    linarith [mvpoly_poly_le_lem_306 S t (h a (by simp)), ih fun b hb => h b (by simp [hb])]

theorem mvpoly_poly_card_le_lem_32 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep}
    (ha : WittSubspaceNs1048.matrixLinearDef_1512 S.p 1 a <
      S.P.N - 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) :
    (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.core_arithmetic_prop_lem_12 {d | ∑ β, S.IsConvexMeasureLePred102 d β < S.P.N - 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)} := by
  refine (S.mvpoly_poly_abs_exists_lem_6 a t).trans (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d ⟨s, hs, hd⟩ _ => ?_)
  have hsum : ∑ β, S.IsConvexMeasureLePred102 d β ≤ ∑ β, (3 * S.P.Δ + (s β : ℝ) / (S.p : ℝ) ^ β.1.2 + 1) :=
    Finset.sum_le_sum fun β _ => by
      have h₁ := ((S.convex_measure_iff_lem_52.1 hd) β).2
      have h₂ := (div_le_one (by linarith [convex_measure_le_lem_26 S β])).2 (convex_measure_le_lem_26 S β)
      rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
      linarith [ht β]
  simp only [Finset.sum_add_distrib, ← sum_iff_lem_66, hs 1, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hb : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := Nat.cast_nonneg _
  show _ < _
  nlinarith [mul_nonneg hb (sub_nonneg.2 S.convex_measure_le_lem_1602)]

theorem card_ncard_le_lem_20 (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (matrix_linear_nonempty_lem_12 (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2) 0 0
      (S.P.N - 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)).ncard *
        (matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12)) + matrixLinearDef_900 (S.m.lift (S.X.CoreArithmeticNs16 S.P)) ≤
      matrixLinearDef_900 (((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 ⊔ S.m.lift (S.X.CoreArithmeticNs16 S.P) : S.m.N.Sub Unit) := by
  classical
  set N' := S.P.N - 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ
  have hN : N' ≤ S.P.N := by
    nlinarith [S.convex_measure_le_lem_1602, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))]
  have fin := convex_measure_eq_lem_1568 (fun β => convex_measure_le_lem_26 S β) 0 0 N'
  have low : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504 := fun a ha β => by
    have h₁ : (a β : ℝ) / (S.p : ℝ) ^ β.1.2 ≤ _ := (convex_measure_ne_lem_108 _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    have h₂ : S.P.N ≤ (S.CoreArithmeticNs3504 : ℝ) := Nat.le_ceil _
    have hp := convex_measure_le_lem_26 S β
    rw [div_le_iff₀ (by linarith)] at h₁
    exact_mod_cast (show (a β : ℝ) ≤ (S.p : ℝ) ^ β.1.2 * S.CoreArithmeticNs3504 by nlinarith)
  have deg := fun a (ha : a ∈ fin.toFinset) => convex_measure_iff_lem_96.1 (fin.mem_toFinset.1 ha)
  set F := fin.toFinset.sup fun a => (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.abelianHeightsDef_4 t).pow _).matrixMatrixDef_174 S.coreArithmeticDef_44 := Finset.sup_le fun a ha =>
    matrix_linear_le_of_matrix_lem_50 S.coreArithmeticDef_44 _ ⟨a, (deg a ha).trans_le hN⟩
  have meet := le_bot_iff.1 ((inf_le_inf (Finset.sup_le fun a ha => mvpoly_poly_card_le_lem_32 S t ht (deg a ha))
    S.card_abs_sum_le_lem_26).trans ((S.m.a.G.matrix_linear_le_lem_44 _ _).symm.le.trans ((S.m.a.G.matrix_linear_eq_zero_lem_30 fun d h _ => by
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at h
      exact (h.2.not_gt h.1).elim).trans S.m.a.G.matrix_linear_eq_lem_134.le)))
  have h₁ := convex_measure_eq_lem_6674 F (S.m.lift (S.X.CoreArithmeticNs16 S.P))
  have h₂ := tendsto_mono_exists_lem_2.monotone (sup_le_sup_right inside (S.m.lift (S.X.CoreArithmeticNs16 S.P)))
  have h₃ := mvpoly_poly_card_le_lem_34 S t _ low
  rw [meet, convex_measure_eq_zero_lem_754] at h₁
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs952
