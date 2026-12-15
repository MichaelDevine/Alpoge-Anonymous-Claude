module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticLe
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} {p : CoreArithmeticNs226 L}
  (S : ConvexMeasureIncNs h c p)

theorem convex_measure_eq_lem_1212 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) : S.zmodZmodDef (g • y) = g • S.zmodZmodDef y := by
  apply FilteredRingGrading.ext; funext a
  show (S.res.primeDef_126 (h.W.matrix_linear_eq_lem_120 g y)).step a = (S.convexMeasureDef_382.convexMeasureDef_370 g (S.res.primeDef_126 y)).step a
  simp only [CoreArithmeticNs2216.primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466, ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs826.ConvexMeasureNs1594.convex_measure_eq_lem_1106]
  exact S.convex_measure_eq_zero_lem_36 g _

theorem artin_galois_eq_lem_3268 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    S.norm_iff_lem.val_fld_6074 (h.W.matrix_linear_eq_lem_120 g y) = S.polynomial_rings_eq_of_mvpoly_poly_lem_238.convexMeasureDef_598 g (S.norm_iff_lem.val_fld_6074 y) := by
  have h_cont_hyp_126 : (Set.range (h.W.matrix_linear_eq_lem_120 g y).step).Finite := by
    have e : Set.range (h.W.matrix_linear_eq_lem_120 g y).step = (fun U => (h.W.act.hom g).app Unit U) '' Set.range y.step := by
      ext U; simp [h.W.convex_measure_eq_lem_2926]
    rw [e]; exact hy.image _
  have hu := S.norm_iff_lem.prop_fld_572 y hy
  have hw := S.norm_iff_lem.prop_fld_572 _ h_cont_hyp_126
  have h_step_hyp_26798 : ∀ (U : h.W.M.Sub Unit) (β : ℝ), S.core_arithmetic_eq_lem_17920.T.tensorPower β (S.core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 U) ∈ S.core_arithmetic_eq_lem_17920.T.C Unit :=
    fun U β => S.core_arithmetic_eq_lem_17920.T.submodule_lt_lem_10 β _ (S.core_arithmetic_eq_lem_17920.prop_fld_224 U).1.1
  have key : ∀ β : ℝ, S.core_arithmetic_eq_lem_17920.T.tensorPower (-β) (S.core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 ((h.W.matrix_linear_eq_lem_120 g y).step β)) =
      S.polynomial_rings_eq_of_mvpoly_poly_lem_238.app g (S.core_arithmetic_eq_lem_17920.T.tensorPower (-β) (S.core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 (y.step β))) := by
    intro β
    rw [h.W.convex_measure_eq_lem_2926, ← S.convex_measure_prop_lem_1384 g]
    exact (S.polynomial_rings_eq_of_mvpoly_poly_lem_238.tensorPower g (-β) _ (S.core_arithmetic_eq_lem_17920.prop_fld_224 _).1.1).symm
  set u := (S.norm_iff_lem.val_fld_6074 y).pt.1 with h_step_hyp_27284
  set w := (S.norm_iff_lem.val_fld_6074 (h.W.matrix_linear_eq_lem_120 g y)).pt.1 with h_step_hyp_2108
  have coreArithmeticDef_854 : u ∈ S.core_arithmetic_eq_lem_17920.T.C Unit := S.core_arithmetic_eq_lem_17920.T.prop_fld_1106 Unit (S.norm_iff_lem.val_fld_6074 y).pt.2
  have sumDef_598 : w ∈ S.core_arithmetic_eq_lem_17920.T.C Unit := S.core_arithmetic_eq_lem_17920.T.prop_fld_1106 Unit (S.norm_iff_lem.val_fld_6074 (h.W.matrix_linear_eq_lem_120 g y)).pt.2
  have h_val_hyp_138 : w ≤ S.polynomial_rings_eq_of_mvpoly_poly_lem_238.app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show S.core_arithmetic_eq_lem_17920.T.tensorPower (-β) (S.core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 ((h.W.matrix_linear_eq_lem_120 g y).step β)) ≤ _
    rw [key, S.polynomial_rings_eq_of_mvpoly_poly_lem_238.val_iff_lem g (h_step_hyp_26798 _ _) coreArithmeticDef_854]
    exact hu.1 ⟨β, rfl⟩
  have h_mem_hyp_3866 : S.polynomial_rings_eq_of_mvpoly_poly_lem_238.app g⁻¹ w ∈ S.core_arithmetic_eq_lem_17920.T.C Unit := S.polynomial_rings_eq_of_mvpoly_poly_lem_238.mem g⁻¹ _ sumDef_598
  have h_sum_hyp_116 : S.polynomial_rings_eq_of_mvpoly_poly_lem_238.app g u ≤ w := by
    have e := S.polynomial_rings_eq_of_mvpoly_poly_lem_238.convex_measure_iff_lem_10 g sumDef_598
    have : u ≤ S.polynomial_rings_eq_of_mvpoly_poly_lem_238.app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show S.core_arithmetic_eq_lem_17920.T.tensorPower (-β) (S.core_arithmetic_eq_lem_17920.IsPolynomialRingsExistsPred102 (y.step β)) ≤ _
      rw [← S.polynomial_rings_eq_of_mvpoly_poly_lem_238.val_iff_lem g (h_step_hyp_26798 _ _) h_mem_hyp_3866, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact (S.polynomial_rings_eq_of_mvpoly_poly_lem_238.val_iff_lem g coreArithmeticDef_854 h_mem_hyp_3866).2 this
  exact Chain2.ext (Subtype.ext (le_antisymm h_val_hyp_138 h_sum_hyp_116))

theorem artin_galois_eq_lem_3554 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) (n : S.X) :
    S.norm_iff_lem.nu_2 (h.W.matrix_linear_eq_lem_120 g y) = S.polynomial_rings_eq_of_mvpoly_poly_lem_238.convexMeasureDef_598 g (S.norm_iff_lem.nu_2 y) ∧
      S.norm_iff_lem.b (h.W.matrix_linear_eq_lem_120 g y) (S.polynomial_rings_eq_of_mvpoly_poly_lem_238.convexMeasureDef_598 g n) = S.norm_iff_lem.b y n := by
  refine S.norm_iff_lem.convex_measure_eq_of_cont_lem_46 (S.polynomial_rings_eq_of_mvpoly_poly_lem_238.convexMeasureDef_598 g) (S.polynomial_rings_eq_of_mvpoly_poly_lem_238.convex_measure_eq_lem_5640 g) (h.W.matrix_linear_eq_lem_120 g)
    (h.W.convex_measure_eq_lem_2734 g).continuous (fun ξ y => h.W.convex_measure_eq_lem_4068 g ξ y) (fun y => ?_)
    (fun y hy => artin_galois_eq_lem_3268 S g y hy) y n
  show h.W.matrix_linear_eq_lem_120 g (y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem)) = (h.W.matrix_linear_eq_lem_120 g y).convex_measure_eq_lem_126 (-(h.W.matrix_linear_eq_lem_120 g y).integrable_integral_eq_of_tendsto_lem)
  rw [h.W.convex_measure_eq_lem_1200, h.W.convex_measure_eq_lem_6816]

theorem artin_galois_eq_lem_2948 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) : S.nu_2 (g • y) = g • S.nu_2 y :=
  (artin_galois_eq_lem_3554 S g y Chain2.o).1

theorem core_arithmetic_eq_lem_3396 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) (n : S.X) : S.b (g • y) (g • n) = S.b y n :=
  (artin_galois_eq_lem_3554 S g y n).2

theorem artin_galois_le_lem_3196 (y z : h.W.M.F) (s : ℝ≥0) :
    S.b y (S.nu_2 (s • z)) ≤ s * tensorLiouvilleDef_126 (S.zmodZmodDef y).matrix_linear_eq_lem_3254 (S.zmodZmodDef z).matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 :=
  AnalyticZeroFree.Field.TensorLiouvilleNs6.core_arithmetic_le_lem_2422 S.res y z s

theorem artin_galois_le_lem_2764 {Γ : Type} (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) : S.CoreArithmeticNs2796 (convex_measure_eq_lem_1760 g Z) = g • S.CoreArithmeticNs2796 Z := by
  show S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W (convex_measure_eq_lem_1760 g Z)) = g • S.zmodZmodDef (IsMvpolyPolyIdealEqZeroPred12 h.W Z)
  rw [← convex_measure_eq_lem_5350 g IsConvexMeasureExistsPred82, convex_measure_eq_lem_1212]

theorem _root_.ArtinDedekindLSeries.Indep.mono {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : 𝒢' ⊆ 𝒢) (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ A.2
  refine ⟨fun y u hm => hS.size y u (h𝒢 hm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hm z hz hap m hm0 h_finrank_le_hyp_74
    linarith [hS.sup y u (h𝒢 hm) z hz hap m hm0 h_finrank_le_hyp_74]
  · intro y u hm z hz hap o ho hR
    linarith [hS.matrix_linear_eq_zero_lem_1342 y u (h𝒢 hm) z hz hap o ho hR]
  · intro y u hm z w hz hw hap
    exact (hS.coreArithmeticDef_1080 y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    exact (hS.drop y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    linarith [hS.sub y u (h𝒢 hm) z w hz hw hap]
  · intro y u hm z w hz hw hap o ho hR
    linarith [hS.strip y u (h𝒢 hm) z w hz hw hap o ho hR]

end ArtinDedekindLSeries.ConvexMeasureIncNs
