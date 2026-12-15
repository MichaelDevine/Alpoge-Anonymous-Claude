import Proofs.CoreArithmetic.CMFieldPropertiesCoreArithmetic1030
import Proofs.WittSubspace.AllDegreesFormAlgebraLiesOver2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 CMFieldProperties CMFieldProperties.CoreArithmeticNs3626

open E.ConstantFamily in
theorem witt_subspace_eq_lem_2302 : MatrixLinearNs2520 :=
  have card_le_lem_910 : CardStruct132 := convex_measure_eq_lem_6050 abs_subset_lem_38
  have count : CardStruct12 := convex_measure_le_lem_850 card_le_lem_910
  have total : CardAbsStruct2 := convex_measure_eq_lem_7256 (convex_measure_eq_lem_2478 abs_subset_lem_38)
  have submoduleDef_226 : ConvexMeasureStruct136 := convex_measure_le_lem_1952 total (convex_measure_eq_lem_5222 (convex_measure_eq_lem_5518 abs_subset_lem_38))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := core_arithmetic_prop_lem_1030
  core_arithmetic_eq_lem_24548 h₃ (witt_subspace_eq_lem_3312 (core_arithmetic_eq_lem_12344 h₁ h₂ h₃ h₄ polynomial_rings_eq_lem_3224 core_arithmetic_eq_lem_2140 witt_subspace_eq_lem_3224 witt_exists_lem)
    core_arithmetic_eq_lem_11694 core_arithmetic_mem_lem_918 abs_eq_lem_1492
    (h₆ card_exists_lem_76 (h₅ submoduleDef_226 card_le_lem_910 count) (matrix_linear_eq_lem_13392 submoduleDef_226 card_le_lem_910 count) (matrix_linear_eq_lem_4752 submoduleDef_226 total count) submoduleDef_226 total))

theorem prime_zmod_le_of_card_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (coeff_ne_zero_of_val_lem : Nonempty ι)
    (h_lin_indep_not_hyp : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : CoreArithmeticNs3364, s.A ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (w : G.MatrixLinearNs1586 dep → A → WittSubspaceNs46 p) {V : Type}
      (y : V → ι → WittSubspaceNs46 p), WittSubspaceNs702 ζ ξ (σ ^ 2) l → MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame (Matrix.of w) → E.ConstantFamily.comparisonConstant (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * wittSubspaceDef_712 ξ Z w σ s ∧ ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V), x.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) → x'.CoreArithmeticNs186 (CoreArithmeticNs2806.ConvexMeasureSitesNs2 k) →
        absDef_456 x + absDef_456 x' ≤ k →
        |ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (wittSubspaceDef_966 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          wittSubspaceDef_712 ξ Z w σ s * finrankDef_26 p dep (s.N * σ) y x x'| ≤ 1 / k * wittSubspaceDef_712 ξ Z w σ s := by
  have hnum : E.ConstantFamily.IsConvexMeasureLePred96 := E.ConstantFamily.core_arithmetic_le_lem_494 E.ConstantFamily.core_arithmetic_eq_lem_24524
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact le_trans (h_lin_indep_not_hyp l).1 (h_lin_indep_not_hyp l).2
  have : Nonempty (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by
    obtain ⟨l⟩ := coeff_ne_zero_of_val_lem
    exact ⟨⟨(l, 0), (h_lin_indep_not_hyp l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily.absDef dep := Fintype.card_pos
  have h_le_hyp_774 : E.ConstantFamily.absDef dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily.absDef dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have h_step_hyp_30152 : ∀ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, artinGaloisDef_1574 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (h_lin_indep_not_hyp β.1.1).2
  obtain ⟨hε0, prop_fld_734, h_step_hyp_28202, h_le_hyp_14570⟩ := E.ConstantFamily.core_arithmetic_eq_lem_24524.2 (E.ConstantFamily.absDef dep) k hk
  obtain ⟨hA1, hN, hAF, h_step_hyp_31844, h_le_hyp_18⟩ := hnum (E.ConstantFamily.absDef dep) n k hb1 hn1 hk
  obtain ⟨hA, core_arithmetic_eq_lem_15176, par⟩ := E.ConstantFamily.convex_measure_eq_lem_3410 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (artinGaloisDef_1574 dep) n
    (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k) hε0 h_step_hyp_28202 hn1 h_step_hyp_30152
  have core := witt_subspace_eq_lem_2302 dep n k coeff_ne_zero_of_val_lem h_lin_indep_not_hyp hk (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k) hε0 prop_fld_734 h_step_hyp_28202 h_le_hyp_14570
    (E.ConstantFamily.logSqrtDef_6 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k))
    (E.ConstantFamily.sqrtDef_12 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k))
    (E.ConstantFamily.coreArithmeticDef_748 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k))
    (E.ConstantFamily.coreArithmeticDef_2326 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k)) hA core_arithmetic_eq_lem_15176 par
  have hmono : (E.ConstantFamily.comparisonConstant (E.ConstantFamily.absDef dep) n k : ℝ) ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k := by
    exact_mod_cast E.ConstantFamily.core_arithmetic_eq_zero_lem_218 _ _ _ _ _ _ h_le_hyp_774 hn le_rfl
  refine ⟨⟨E.ConstantFamily.logSqrtDef_6 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k), E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k, hA, hε0⟩,
    hAF.trans hmono, prop_fld_734, ?_, ?_, ?_⟩
  · show E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k / E.ConstantFamily.logSqrtDef_6 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily.comparisonConstant (a ^ 2) a k : ℝ) *
      (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k / E.ConstantFamily.logSqrtDef_6 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, h_sum_hyp_72⟩ := core p W ζ ξ σ l Z w y hC hU hw ((h_le_hyp_18.trans hmono).trans hσ) hp
    refine ⟨?_, h_sum_hyp_72⟩
    calc (1 : ℝ) ≤ E.ConstantFamily.comparisonConstant (E.ConstantFamily.absDef dep) n k *
          (E.ConstantFamily.coreArithmeticDef_748 (E.ConstantFamily.absDef dep) n (E.ConstantFamily.coreArithmeticDef_2348 (E.ConstantFamily.absDef dep) k) / 2) := h_step_hyp_31844
      _ ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
