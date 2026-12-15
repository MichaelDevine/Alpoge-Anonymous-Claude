import Proofs.PolynomialRings.EffectiveAbcEnginePrimeZmodExists
import Proofs.ConvexMeasure.ConvexMeasureNs952SumIff66

open scoped BigOperators
noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs826 PlacedTensorLiouville.CoreArithmeticNs170
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 (CombinatoricsGraphNs4 ConvexMeasureNs106 matrixLinearDef_1512)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456 InjSurjStruct)

section Images
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem combinatorics_graph_le_lem_1052 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (B C : M.Sub Unit) :
    B.matrixLinearDef_58 f ⊓ C ≤ (B ⊓ Sub.IsMatrixLinearIffPred130 f C).matrixLinearDef_58 f := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem combinatorics_graph_le_lem_1306 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (B C : M.Sub Unit) :
    matrixLinearDef_900 B - matrixLinearDef_900 (B ⊓ Sub.IsMatrixLinearIffPred130 f C) ≤ ConvexMeasureNs2062.rel (B.matrixLinearDef_58 f) C := by
  have det_exists_lem_30 : B ⊓ Sub.IsMatrixLinearIffPred130 f C ⊓ Sub.IsMatrixLinearIffPred130 f ⊥ = B ⊓ Sub.IsMatrixLinearIffPred130 f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((Sub.submodule_eq_lem_330 f).monotone_u bot_le)]
  have hB := convex_measure_eq_lem_1664 f B
  have hU := convex_measure_eq_lem_1664 f (B ⊓ Sub.IsMatrixLinearIffPred130 f C)
  have h_step_hyp_6472 := tendsto_mono_exists_lem_2.monotone (combinatorics_graph_le_lem_1052 f B C)
  rw [det_exists_lem_30] at hU
  rw [ConvexMeasureNs2062.rel, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]
  linarith

end Images

theorem combinatorics_graph_eq_lem_1964 : WittSubspaceValuesNs4 := by
  intro scale _ len log_eventually_lem_8 res sum_ne_zero_of_abs_lem word kernel val_fld_412 p _ ι _ _ dep n a e σ S z T x K hT hx hK h_submodule_eq_hyp_12
  set P := IsMatrixCoeffMatrixEqZeroPred (Fintype.card (ConvexMeasureNs106 dep)) n a e σ
  obtain ⟨hΔ, hN, heN, h_mem_hyp_574, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.abelian_heights_eq_lem_3072
  have val_fld_4070 : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have h_step_hyp_14808 : 3 * (Fintype.card (ConvexMeasureNs106 dep) : ℝ) ≤ 2 * Fintype.card (ConvexMeasureNs106 dep) * P.Δ := by nlinarith
  have h_le_hyp_4938 : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (ConvexMeasureNs106 dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ convexMeasureDef_572 p t β ∧ convexMeasureDef_572 p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval Z.convexMeasureDef_26
  set U := Z.G.core_arithmetic_prop_lem_12 H ⊓ Sub.IsMatrixLinearIffPred130 f C
  have hsum : ∀ t ∈ H, ∑ β, convexMeasureDef_572 p t β ≤ Fintype.card (ConvexMeasureNs106 dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (convexMeasureDef_572 p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.toConvexMeasureBlocksNs2 ⌈P.N⌉₊
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : U ≤ Z.G.core_arithmetic_prop_lem_12 {t | primeSumDef_6 p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (Z.G.matrix_linear_eq_zero_lem_30 fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, primeSumDef_6, Pi.one_apply, one_mul]
      linarith)
  have h_step_hyp_14332 := val_fld_412 p ι dep n a e σ S ρ z K U hK h_submodule_eq_hyp_12 polynomial_rings_le_of_mvpoly_poly_lem_152 ((Sub.submodule_eq_lem_330 f _ _).2 inf_le_right)
  have h_step_hyp_61588 := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => h_step_hyp_14332 _ (by
      rw [MatrixLinearNs1650.ConvexMeasureNs1770.ConvexMeasureNs952.sum_iff_lem_66]
      have := hsum t ht
      change ∑ β, convexMeasureDef_572 p t β < _
      linarith)
  have prod_prop_lem : expCardProdDef dep n a e - 3 / 2 * (Fintype.card (ConvexMeasureNs106 dep) : ℝ) / σ ≤
      matrixLinearDef_900 (Z.G.core_arithmetic_prop_lem_12 H) - matrixLinearDef_900 (Z.G.core_arithmetic_prop_lem_12 H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  have h_step_hyp_6472 : (Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f ≤ Z.L.lift (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T x)) := by
    refine le_trans ?_ (sum_ne_zero_of_abs_lem p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (ConvexMeasureNs2020.core_arithmetic_le_lem_2282 f (Z.G.matrix_linear_eq_zero_lem_30 fun t ht _ => ?_))
    have hcard : ((InjSurjStruct dep T).card : ℝ) ≤ Fintype.card (ConvexMeasureNs106 dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (InjSurjStruct dep T)
      (fun β => convexMeasureDef_572 p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have h_step_hyp_16150 : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx val_fld_4070.le
    have : ((InjSurjStruct dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (ConvexMeasureNs106 dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ InjSurjStruct dep T, (convexMeasureDef_572 p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, h_step_hyp_11146, -⟩ := log_eventually_lem_8 p ι dep n a e σ S
  obtain ⟨⟨h_eq_hyp_3968, hKM⟩, -, h_step_hyp_38392⟩ := word p ι dep n a e σ S K hK
  have h_step_hyp_12908 : coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T x) ≤ S.X.M P := sup_le inf_le_left h_step_hyp_11146
  have hlift := (len p (ConvexMeasureNs106 dep) _ S.Ω Z.N _ _ _ S.X.toCoreArithmeticNs1034 P Z.G _ Z.L _ _ h_step_hyp_12908).1
    (hK0.trans le_sup_right) (hK0.trans h_eq_hyp_3968) hKM
  have hrel : matrixLinearDef_900 (Z.G.core_arithmetic_prop_lem_12 H) - matrixLinearDef_900 U ≤ ConvexMeasureNs2062.rel ((Z.G.core_arithmetic_prop_lem_12 H).matrixLinearDef_58 f) C :=
    combinatorics_graph_le_lem_1306 f (Z.G.core_arithmetic_prop_lem_12 H) C
  have h_step_hyp_48828 : ConvexMeasureNs2062.rel (Z.L.lift (K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) C ≤
      (absDef_456 K : ℝ) * (5 * (Fintype.card (ConvexMeasureNs106 dep) : ℝ) / σ) := h_step_hyp_38392
  have hmono := ConvexMeasureNs2062.convex_measure_le_lem_2076 h_step_hyp_6472 C
  have h_eq_hyp_6180 := ConvexMeasureNs2062.convex_measure_le_lem_2974 (Z.L.lift (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T x)))
    (Z.L.lift (K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) C
  have habs : -(1 / (4 * σ)) ≤
      ConvexMeasureNs2062.rel (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T x)) (K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P)) -
      ConvexMeasureNs2062.rel (Z.L.lift (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P (.t z T x)))
        (Z.L.lift (K.eval (coreArithmeticDef_646 S.X.toCoreArithmeticNs1034 P))) :=
    (abs_le.1 hlift.1).1
  have h_sum_hyp_8 : 3 / 2 * (Fintype.card (ConvexMeasureNs106 dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (ConvexMeasureNs106 dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((absDef_456 K : ℝ) + 1) * (5 * (Fintype.card (ConvexMeasureNs106 dep) : ℝ) / σ) =
      (absDef_456 K : ℝ) * (5 * Fintype.card (ConvexMeasureNs106 dep) / σ) + 5 * Fintype.card (ConvexMeasureNs106 dep) / σ := by ring
  linarith

end Arithmetic2.EffectiveAbcEngine
