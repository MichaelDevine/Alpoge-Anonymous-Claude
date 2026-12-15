module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeZmodLt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72
import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94
import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_prop_lem_710 {X : Type*} [MetricSpace X] [CoreArithmeticNs176 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    CoreArithmeticNs176.ConvexMeasureNs650 (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := CoreArithmeticNs176.convex_measure_le_lem_3406 y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have matrix_linear_exists_lem_1318 : 0 ≤ t := ht.1
  have core_arithmetic_eq_lem_1284 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284) (sq_nonneg _)
  have hsq : dist x (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 core_arithmetic_eq_lem_1284, mul_le_mul_of_nonneg_left hz2 matrix_linear_exists_lem_1318]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

private theorem log_card_le_of_zmod_lem_2 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ α i μ, A α i μ ≤ ϱ) {F F' : towerBound → σ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) (hF' : MatrixLinearNs1134 F') {τ'' : ℝ}
    (hτ : ∀ α, card_abs_prod_le_lem (fun o => F o α ≠ F' o α) ≤ τ'') :
    dist (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F) (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F') ≤
      4 * ϱ * Fintype.card σ * artinGaloisDef_72 τ'' (n * Real.log p) := by
  have hu := (convex_measure_iff_lem_316 (E := fun α o => F o α)).1 hF
  have hu' := (convex_measure_iff_lem_316 (E := fun α o => F' o α)).1 hF'
  have h_abs_hyp_36 : ∀ α, dist (primeZmodDef_20 PolynomialRingsNs2078 n (A α) fun o => F o α) (primeZmodDef_20 PolynomialRingsNs2078 n (A α) fun o => F' o α) ≤
      4 * ϱ * artinGaloisDef_72 τ'' (n * Real.log p) := by
    intro α
    have hm := Cone.convex_measure_le_of_zmod_lem_106 (S := PolynomialRingsNs2078) (hA α) (ϱ := ϱ) (fun μ _ => h_lt_hyp_82 α 0 μ) (hu.1 α) (hu'.1 α)
    refine hm.trans ?_
    gcongr
    have hloc : Loc fun o => F o α - F' o α :=
      ((hu.1 α).1.mvpoly_poly_eq_lem_28 (hu'.1 α).1).comp fun x : ZMod (p ^ n) × ZMod (p ^ n) => x.1 - x.2
    have hH := log_card_ne_lem_2 hloc 0
    have hpr : (card_abs_prod_le_lem fun o => F o α - F' o α ≠ 0) = card_abs_prod_le_lem fun o => F o α ≠ F' o α :=
      CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun o => sub_ne_zero
    rw [hpr, ZMod.card, Nat.cast_pow, Real.log_pow] at hH
    have h0 := CombinatoricsGraphNs104.convex_measure_le_lem_3616 (fun o => F o α ≠ F' o α)
    have h1 := CombinatoricsGraphNs104.convex_measure_le_lem_142 (fun o => F o α ≠ F' o α)
    have hb := abs_le_lem_1040 h0 h1
    have hr : (card_abs_prod_le_lem fun o => F o α ≠ F' o α) ^ ((3 : ℝ) / 4) ≤ τ'' ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow h0 (hτ α) (by norm_num)
    have hl : 0 ≤ (n : ℝ) * Real.log p :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg _)
    rw [artinGaloisDef_72]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right (hτ α) hl]
  calc dist (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F) (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F')
      ≤ ∑ α ∈ Finset.univ, dist (primeZmodDef_20 PolynomialRingsNs2078 n (A α) fun o => F o α) (primeZmodDef_20 PolynomialRingsNs2078 n (A α) fun o => F' o α) :=
        sum_le_lem_206 _ _ _
    _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), 4 * ϱ * artinGaloisDef_72 τ'' (n * Real.log p) :=
        Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
    _ = 4 * ϱ * Fintype.card σ * artinGaloisDef_72 τ'' (n * Real.log p) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem convex_measure_prop_of_log_card_lem_52 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ∀ α i μ, A α i μ ≤ ϱ) {F : towerBound → σ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z)
    {f : σ → Γ → ZMod (p ^ n)} {τ' : ℝ} (h_step_hyp_15398 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4)
    (hf : ∀ α, card_abs_prod_le_lem (fun o => F o α ≠ f α (Z o)) ≤ τ') :
    dist (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F) (absDef_484 Z (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F)) ≤
      4 * ϱ * Fintype.card σ * artinGaloisDef_72 (2 * τ') (n * Real.log p) := by
  have hu := (convex_measure_iff_lem_316 (E := fun α o => F o α)).1 hF
  have h_lt_hyp_1032 : 0 ≤ 4 * (ϱ : ℝ) * Fintype.card σ * artinGaloisDef_72 (2 * τ') (n * Real.log p) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have matrix_linear_mem_of_ideal_lem_42 : ∀ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g Z = Z → ∀ α, card_abs_prod_le_lem (fun o => F o α ≠ convex_measure_eq_lem_1760 g F o α) ≤ 2 * τ' := by
    intro g hg α
    have hZ' : ∀ o, Z (g.1.symm o) = Z o := fun o => congrFun hg o
    have hloc : Loc (fun o => F o α ≠ f α (Z o)) :=
      ConvexMeasureNs72.convex_measure_eq_lem_6678 (hu.1 α).1 IsConvexMeasureExistsPred82 (fun x y => x ≠ f α y)
    have hC : card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g F o α ≠ f α (Z o)) = card_abs_prod_le_lem (fun o => F o α ≠ f α (Z o)) := by
      rw [← convex_measure_eq_lem_3330 g hloc]
      congr 1
      funext o
      simp only [convex_measure_eq_lem_1760, Function.comp_apply, hZ']
    calc card_abs_prod_le_lem (fun o => F o α ≠ convex_measure_eq_lem_1760 g F o α)
        ≤ card_abs_prod_le_lem (fun o => F o α ≠ f α (Z o)) + card_abs_prod_le_lem (fun o => convex_measure_eq_lem_1760 g F o α ≠ f α (Z o)) :=
          ConvexMeasureNs72.convex_measure_le_lem_1206 fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ' := by rw [hC]; linarith [hf α]
  obtain ⟨I, hI⟩ := IsConvexMeasureExistsPred82
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hF.1
  have h_eq_hyp_4166 : DependsOn F ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    matrix_eq_zero_lem_168.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_step_hyp_33460 : DependsOn Z ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
    hI.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_step_hyp_23722 : ConvexMeasureConeNs26 (I ∪ J) (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F) := (Cone.convex_measure_eq_lem_2588 PolynomialRingsNs2078 hA hF).convex_measure_prop_lem_1182 h_eq_hyp_4166
  have hmem := CoreArithmeticNs3634.core_arithmetic_mem_of_disjoint_lem (I₀ := ∅) (Finset.disjoint_empty_right _) h_step_hyp_33460 h_step_hyp_23722
    (convex_measure_prop_lem_710 (Cone.ideal_mem_of_mvpoly_poly_lem PolynomialRingsNs2078 n A F) h_lt_hyp_1032) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, (Cone.convex_measure_eq_lem_2708 PolynomialRingsNs2078 hA).eqv g F hF, dist_comm]
      exact log_card_le_of_zmod_lem_2 PolynomialRingsNs2078 hA h_lt_hyp_82 hF (hF.convex_measure_eq_lem_1760 g) (matrix_linear_mem_of_ideal_lem_42 g hg))
  rw [Metric.mem_closedBall] at hmem
  rw [dist_comm]
  exact hmem

end AnalyticZeroFree
